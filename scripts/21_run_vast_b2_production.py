#!/usr/bin/env python3
"""
Phase 2B (Vast.ai 4x RTX 4090 Production Launcher):
Executes ALL 12 unique Sub-band B2 two-temperature GPU jobs (n = 4..10, 4 seams = 336 raw JSON enclosures)
strictly under budget & safety cutoffs:
  - Offer filters: 4x RTX 4090, verified, on-demand, dph <= $2.50/hr, disk >= 30GB, rel >= 0.98,
    inet_down >= 200, inet_up >= 100, bw_dn <= $0.05/GB, bw_up <= $0.05/GB, host_id != 136815.
  - Hard cutoffs: upload <= 0.05 GB, download <= 0.15 GB, first-job n=10 timeout <= 180s,
    hard wall-clock deadline <= 45 min (2700s, max <= $1.95 << $5.00 tripwire << $15.00 hard cap).
  - Mandatory remote gate FIRST: compile CPU + CUDA, CPU --selftest, negative --gpu-id -1 test,
    and 4/4 individual-GPU bit-exact CPU vs CUDA parity (68 checks across all 4 GPUs & all 4 seams).
  - Strict instance isolation: NEVER touch any pre-existing instance ID; ALWAYS destroy ONLY our own
    newly created `instance_id` inside `finally`, verify removal via `GET /instances/`, and save
    `results/vast_billing_receipt.json` + SHA-256 manifest of all 336 local raw JSON enclosures!

Reads VAST_API_KEY strictly from environment (via ~/Developer/bin/rs9-key get shared/VAST_API_KEY).
NEVER prints or logs the API key!
"""
import datetime
import hashlib
import json
import os
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s17 = importlib.import_module("17_phase1_preflight_arb_and_bloch")

ROOT = Path(__file__).resolve().parent.parent
KEY = os.environ["VAST_API_KEY"]
SSH_KEY = sys.argv[1] if len(sys.argv) > 1 else str(Path.home() / ".ssh" / "forge_ed25519")

BLACKLIST_HOSTS = {136815}
MAX_DPH_USD = 2.50
HARD_SPEND_STOP_USD = 5.00   # Tripwire << $15.00 authorized cap!
MAX_WALL_S = 2700            # 45-minute hard wall-clock stop!
FIRST_N10_TIMEOUT_S = 180    # 180s hard timeout on first n=10 timing job!
PRIOR_ATTEMPTS_USD = 0.0541  # Transparently track failed boot attempt 63735926!

BUNDLE_DIR = ROOT / "results" / "gpu_bundle"
RAW_GPU_DIR = ROOT / "results" / "raw_gpu" / "B2"
RECEIPT_JSON = ROOT / "results" / "vast_billing_receipt.json"


def api(method: str, path: str, body=None):
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(
        f"https://console.vast.ai/api/v0{path}",
        data=data,
        headers={
            "Authorization": f"Bearer {KEY}",
            "Content-Type": "application/json",
            "Accept": "application/json",
        },
        method=method,
    )
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            raw = r.read().decode()
            return json.loads(raw) if raw else {}
    except urllib.error.HTTPError as e:
        err_body = e.read().decode(errors="replace")
        raise RuntimeError(f"Vast API {method} {path} -> HTTP {e.code}: {err_body}")


def build_local_bundle() -> Path:
    """Pre-generate exact Bareiss windows + 80-digit Arb coeff files for all 12 B2 GPU jobs locally ($0)."""
    print("=== 1. Building Local $0 Bareiss-Window + Arb-Coeff GPU Bundle for ALL 12 B2 Jobs ===", flush=True)
    mpath = ROOT / "data" / "phase1_24chord_manifest.json"
    manifest = json.loads(mpath.read_text())
    b2_jobs_raw = manifest["unique_b2_gpu_jobs"]
    assert len(b2_jobs_raw) == 12

    coeffs_dir = BUNDLE_DIR / "coeffs"
    coeffs_dir.mkdir(parents=True, exist_ok=True)
    bareiss_cache = {}
    jobs = []
    for entry in b2_jobs_raw:
        Jp_q = Fraction(entry["Jp"])
        b1, b2 = int(entry["b1"]), int(entry["b2"])
        # Use exact S_H=40 at Jp=1 (or S_H=80 uniformly across all B2 — note S_H=40 at Jp=1 is even tighter!)
        if Jp_q == 1:
            S_H, S_leg, c_v = 40, 20, 40
        else:
            p40 = int(Jp_q * 40)
            assert Fraction(p40, 40) == Jp_q
            S_H, S_leg, c_v = 80, 40, 2 * p40
        p40_tag = int(Jp_q * 40)
        tag = f"Jp_{p40_tag:02d}o40_b{b1:02d}_{b2:02d}"
        windows = {}
        for n in range(4, 11):
            m_open = 4 if n == 4 else 5
            bk = (m_open, S_leg, c_v)
            if bk not in bareiss_cache:
                bareiss_cache[bk] = s17.certify_open_chain_bounds(m_open, S_leg, c_v)
            L_op, U_op = bareiss_cache[bk]
            E_lo, E_hi, c_int, r_half = s17.ring_bounds_from_open(n, m_open, L_op, U_op)
            K, c1_u64, c2_u64, t1_arb, t2_arb = s17.build_cheb_coeffs_arb(b1, b2, S_H, c_int, r_half)
            cf_rel = f"coeffs/{tag}_n{n:02d}.txt"
            with open(BUNDLE_DIR / cf_rel, "w") as f:
                for k in range(K + 1):
                    f.write(f"{c1_u64[k]} {c2_u64[k]}\n")
            windows[str(n)] = {
                "m_open": m_open, "L_open": L_op, "U_open": U_op,
                "E_lo_int": E_lo, "E_hi_int": E_hi, "c_int": c_int, "r_half": r_half,
                "K": K, "coeff_file": cf_rel,
                "t1_upper": str(t1_arb.upper()), "t2_upper": str(t2_arb.upper()),
            }
        jobs.append({
            "tag": tag, "Jp": str(Jp_q), "b1": b1, "b2": b2,
            "S_H": S_H, "S_leg": S_leg, "c_v": c_v, "windows": windows,
        })
    (BUNDLE_DIR / "jobs.json").write_text(json.dumps({"jobs": jobs}, indent=2) + "\n")

    tar_path = BUNDLE_DIR / "b2_work_bundle.tar.gz"
    with tarfile.open(tar_path, "w:gz") as tar:
        tar.add(ROOT / "scripts" / "chebyshev_ladder_cpu.cpp", arcname="chebyshev_ladder_cpu.cpp")
        tar.add(ROOT / "scripts" / "chebyshev_ladder_cuda.cu", arcname="chebyshev_ladder_cuda.cu")
        tar.add(ROOT / "scripts" / "vast_worker_b2.py", arcname="vast_worker_b2.py")
        tar.add(BUNDLE_DIR / "jobs.json", arcname="jobs.json")
        tar.add(coeffs_dir, arcname="coeffs")
    size_mb = tar_path.stat().st_size / (1024 * 1024)
    assert size_mb <= 50.0, f"Bundle too large: {size_mb:.2f} MB > 50 MB upload cap!"
    print(f"  Built {tar_path.name} ({size_mb:.3f} MB << 50 MB upload cap) covering {len(jobs)} jobs (84 coeff files)!", flush=True)
    return tar_path


def pick_offer():
    q = {
        "verified": {"eq": True},
        "rentable": {"eq": True},
        "rented": {"eq": False},
        "num_gpus": {"eq": 4},
        "gpu_name": {"eq": "RTX 4090"},
        "dph_total": {"lte": MAX_DPH_USD},
        "disk_space": {"gte": 30},
        "reliability2": {"gte": 0.98},
        "cuda_max_good": {"gte": 12.2},
        "inet_down": {"gte": 200},
        "inet_up": {"gte": 100},
        "type": "on-demand",
        "order": [["dph_total", "asc"]],
        "limit": 25,
    }
    offers = api("POST", "/bundles/", q).get("offers", [])
    # Prefer North America / Japan / HK / Europe high-reliability hosts (avoid Thailand host 136815 & slow CN links)
    filtered = []
    for o in offers:
        hid = int(o.get("host_id", -1))
        if hid in BLACKLIST_HOSTS:
            continue
        if float(o.get("inet_down_cost", 99)) > 0.05 or float(o.get("inet_up_cost", 99)) > 0.05:
            continue
        loc = str(o.get("geolocation") or "")
        # Put non-CN/non-TH high-reliability hosts first (e.g. Quebec CA $1.496/hr rel=0.999!)
        prio = 0 if not any(x in loc for x in ("CN", "China", "TH", "Thailand")) else 1
        filtered.append((prio, float(o["dph_total"]), o))
    filtered.sort(key=lambda x: (x[0], x[1]))
    if not filtered:
        raise RuntimeError("No verified 4x RTX 4090 offer satisfies strict §6.4 pre-rental filters!")
    chosen = filtered[0][2]
    print(f"Selected offer {chosen['id']}: 4x RTX 4090 @ ${chosen['dph_total']:.3f}/hr "
          f"(host={chosen['host_id']}, rel={chosen.get('reliability2',0):.3f}, cuda={chosen.get('cuda_max_good')}, "
          f"loc={chosen.get('geolocation')}, bw_dn=${chosen.get('inet_down_cost',0):.4f}/GB)", flush=True)
    return chosen


def main():
    tar_path = build_local_bundle()
    RAW_GPU_DIR.mkdir(parents=True, exist_ok=True)

    t_wall0 = time.monotonic()
    utc_start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    credit_before = float(api("GET", "/users/current/").get("credit", 0.0))
    pre_existing = api("GET", "/instances/").get("instances", [])
    pre_existing_ids = sorted(int(x["id"]) for x in pre_existing)
    print(f"\n=== 2. Provisioning ONE 4x RTX 4090 Instance (credit=${credit_before:.2f}, protected pre-existing={pre_existing_ids}) ===", flush=True)

    offer = pick_offer()
    offer_id = int(offer["id"])
    dph_est = float(offer["dph_total"])
    max_wall_s = min(MAX_WALL_S, int((HARD_SPEND_STOP_USD / max(dph_est, 0.10)) * 3600))
    print(f"Hard stop: max_wall={max_wall_s}s ({max_wall_s/60:.1f}m), max_spend=${dph_est*max_wall_s/3600:.2f} << ${HARD_SPEND_STOP_USD:.2f} << $15.00 cap!", flush=True)

    inst_id = None
    final_inst_info = {}
    jobs_completed = []
    parity_passed = False

    def check_deadline() -> int:
        elapsed = time.monotonic() - t_wall0
        rem = int(max_wall_s - elapsed)
        if rem < 45:
            raise RuntimeError(f"HARD WALL-CLOCK DEADLINE TRIGGERED: elapsed={elapsed:.1f}s >= {max_wall_s}s")
        return rem

    try:
        resp = api("PUT", f"/asks/{offer_id}/", {
            "client_id": "me",
            "image": "nvidia/cuda:12.4.1-devel-ubuntu22.04",
            "disk": 24,
            "runtype": "ssh",
            "ssh": True,
            "direct": True,
            "label": "rs9-ladder-b2-n10",
        })
        inst_id = int(resp["new_contract"])
        assert inst_id not in pre_existing_ids, f"FATAL: new_contract {inst_id} collided with pre-existing ID!"
        print(f"Created instance {inst_id}! Waiting for SSH...", flush=True)

        ssh_host = ssh_port = None
        for attempt in range(90):
            check_deadline()
            time.sleep(5)
            info = api("GET", f"/instances/{inst_id}/")
            inst = info.get("instances", info)
            if isinstance(inst, list):
                inst = inst[0]
            # Wait strictly for ACTUAL status == "running" (NEVER fall back to desired cur_state!)
            actual_status = inst.get("actual_status")
            ssh_host = inst.get("ssh_host")
            ssh_port = inst.get("ssh_port")
            if attempt % 4 == 0:
                print(f"  [{attempt*5:3d}s] actual_status={actual_status} ssh={ssh_host}:{ssh_port}", flush=True)
            if actual_status == "running" and ssh_host and ssh_port:
                final_inst_info = inst
                live_dph = float(inst.get("dph_total") or dph_est)
                max_wall_s = min(MAX_WALL_S, int((HARD_SPEND_STOP_USD / max(live_dph, 0.10)) * 3600))
                break
        else:
            raise RuntimeError("Timed out waiting for instance actual_status==running!")

        ssh_opts = [
            "-i", SSH_KEY,
            "-o", "StrictHostKeyChecking=no",
            "-o", "UserKnownHostsFile=/dev/null",
            "-o", "ConnectTimeout=15",
            "-o", "BatchMode=yes",
        ]

        def ssh_run(cmd: str, timeout_cap: int = 900):
            rem = min(check_deadline(), timeout_cap)
            full = ["ssh", *ssh_opts, "-p", str(ssh_port), f"root@{ssh_host}", cmd]
            p = subprocess.run(full, timeout=rem)
            if p.returncode != 0:
                raise RuntimeError(f"Remote command failed (rc={p.returncode}): {cmd}")

        # Wait for SSH daemon readiness (up to 120s after container is running)
        for _ in range(30):
            try:
                ssh_run("echo SSH_READY && nvidia-smi --query-gpu=index,name,memory.total --format=csv,noheader", timeout_cap=30)
                break
            except Exception:
                time.sleep(4)
        else:
            raise RuntimeError("SSH never became ready!")

        # Ensure python3 is available, upload bundle, & compile BOTH binaries
        print("\n=== 3. Uploading Bundle & Compiling CPU + CUDA Engines ===", flush=True)
        ssh_run("mkdir -p /root/work && (command -v python3 >/dev/null 2>&1 || (apt-get update -qq && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq python3))", timeout_cap=180)
        subprocess.run([
            "scp", *ssh_opts, "-P", str(ssh_port), str(tar_path), f"root@{ssh_host}:/root/work/b2_work_bundle.tar.gz"
        ], check=True, timeout=120)
        ssh_run(
            "cd /root/work && tar xzf b2_work_bundle.tar.gz && "
            "g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread chebyshev_ladder_cpu.cpp -o chebyshev_ladder_cpu && "
            "nvcc -O3 -std=c++17 -arch=native -DBATCH_SIZE=32 chebyshev_ladder_cuda.cu -o chebyshev_ladder_cuda && "
            "ls -la chebyshev_ladder_cpu chebyshev_ladder_cuda",
            timeout_cap=240,
        )

        # MANDATORY 4/4 INDIVIDUAL-GPU BIT-EXACT PARITY GATE!
        print("\n=== 4. Running Mandatory 4/4 Individual-GPU Bit-Exact Parity Gate ===", flush=True)
        ssh_run("cd /root/work && python3 -u vast_worker_b2.py --mode parity", timeout_cap=300)
        parity_passed = True

        # Helper to sync all outputs down locally
        def sync_down():
            ssh_run("cd /root/work && tar czf /root/work/out_b2.tar.gz -C /root/work/out_b2 .", timeout_cap=60)
            loc_tar = BUNDLE_DIR / "out_b2_downloaded.tar.gz"
            subprocess.run([
                "scp", *ssh_opts, "-P", str(ssh_port), f"root@{ssh_host}:/root/work/out_b2.tar.gz", str(loc_tar)
            ], check=True, timeout=120)
            dl_mb = loc_tar.stat().st_size / (1024 * 1024)
            assert dl_mb <= 150.0, f"Download {dl_mb:.2f} MB exceeded 150 MB cap!"
            with tarfile.open(loc_tar, "r:gz") as tar:
                tar.extractall(path=RAW_GPU_DIR)
            cnt = len(list(RAW_GPU_DIR.glob("*.json")))
            print(f"  [SYNCED] {cnt}/336 raw JSON enclosures locally ({dl_mb:.3f} MB)", flush=True)

        # Run job 11 (Jp=1, b=(9,15)) FIRST as our timing gate, then jobs 0..10!
        order = [11] + list(range(11))
        print(f"\n=== 5. Running All 12 Unique B2 GPU Jobs (timing gate job 11 first, <= {FIRST_N10_TIMEOUT_S}s for n=10!) ===", flush=True)
        for pos, jidx in enumerate(order):
            check_deadline()
            n10_to = FIRST_N10_TIMEOUT_S if pos == 0 else 240
            ssh_run(f"cd /root/work && python3 -u vast_worker_b2.py --mode job --job-idx {jidx} --n10-timeout {n10_to}", timeout_cap=420)
            jobs_completed.append(jidx)
            if pos == 0 or (pos + 1) % 4 == 0 or pos == len(order) - 1:
                sync_down()

        # Verify all 336 files locally and write SHA-256 manifest
        files = sorted(RAW_GPU_DIR.glob("*.json"))
        assert len(files) == 336, f"Expected 336 raw B2 JSONs locally, found {len(files)}!"
        hashes = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
        (RAW_GPU_DIR.parent / "sha256_manifest.json").write_text(json.dumps(hashes, indent=2) + "\n")
        print(f"\n[SUCCESS] ALL 12/12 B2 GPU JOBS (336/336 raw JSON enclosures) SYNCED & SHA-256 HASHED in {time.monotonic()-t_wall0:.1f}s!", flush=True)

    finally:
        destroyed_verified = False
        remaining_ids = []
        if inst_id is not None:
            assert inst_id not in pre_existing_ids, "SAFETY ABORT: refusing to touch pre-existing instance!"
            try:
                info = api("GET", f"/instances/{inst_id}/")
                inst = info.get("instances", info)
                if isinstance(inst, list) and inst:
                    inst = inst[0]
                if isinstance(inst, dict):
                    final_inst_info = inst
            except Exception:
                pass
            print(f"\n=== 6. Destroying ONLY Our Temporary Instance {inst_id} ===", flush=True)
            try:
                api("DELETE", f"/instances/{inst_id}/")
            except Exception as e:
                print(f"WARNING on DELETE {inst_id}: {e}", flush=True)
            for _ in range(20):
                time.sleep(2)
                cur = api("GET", "/instances/").get("instances", [])
                remaining_ids = sorted(int(x["id"]) for x in cur)
                if inst_id not in remaining_ids:
                    destroyed_verified = True
                    break
            print(f"Destroy verification: inst_id={inst_id} removed={destroyed_verified}, remaining_ids={remaining_ids}", flush=True)

        time.sleep(3)
        credit_after = float(api("GET", "/users/current/").get("credit", 0.0))
        utc_end = datetime.datetime.now(datetime.timezone.utc).isoformat()
        elapsed_s = round(time.monotonic() - t_wall0, 2)
        dph = float(final_inst_info.get("dph_total") or offer.get("dph_total") or 0.0)
        est_cost = round(dph * (elapsed_s / 3600.0), 4)
        local_cnt = len(list(RAW_GPU_DIR.glob("*.json"))) if RAW_GPU_DIR.exists() else 0
        receipt = {
            "task": "RS9-1487 2-Leg Spin-1/2 Ladder Sub-band B2 (Jp in [0.75, 1.00], n=4..10, 12 unique 2-temp jobs, 336 raw JSON enclosures)",
            "utc_start": utc_start,
            "utc_end": utc_end,
            "wall_elapsed_s": elapsed_s,
            "offer_id": offer_id,
            "host_id": int(offer.get("host_id", -1)),
            "geolocation": offer.get("geolocation"),
            "instance_id": inst_id,
            "gpu_name": final_inst_info.get("gpu_name") or offer.get("gpu_name"),
            "num_gpus": final_inst_info.get("num_gpus") or offer.get("num_gpus"),
            "dph_total_usd": dph,
            "hard_spend_stop_usd": HARD_SPEND_STOP_USD,
            "authorized_cap_usd": 15.00,
            "estimated_our_instance_cost_usd": est_cost,
            "prior_failed_boot_cost_usd": PRIOR_ATTEMPTS_USD,
            "cumulative_our_spend_usd": round(est_cost + PRIOR_ATTEMPTS_USD, 4),
            "account_credit_before_usd": round(credit_before, 4),
            "account_credit_after_usd": round(credit_after, 4),
            "account_credit_delta_usd": round(credit_before - credit_after, 4),
            "note_credit_delta": "Account credit delta includes any concurrent pre-existing instances owned by other workers; estimated_our_instance_cost_usd reflects our isolated instance runtime.",
            "pre_existing_protected_ids": pre_existing_ids,
            "remaining_instance_ids_after_destroy": remaining_ids,
            "our_instance_destroyed_verified": destroyed_verified,
            "parity_gate_4of4_gpus_passed": parity_passed,
            "jobs_completed_indices": jobs_completed,
            "local_raw_json_count": local_cnt,
        }
        RECEIPT_JSON.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT_JSON.write_text(json.dumps(receipt, indent=2) + "\n")
        print(f"Saved billing receipt to {RECEIPT_JSON}: est_our_cost=${est_cost:.4f} (cap $15.00), local_files={local_cnt}/336", flush=True)


if __name__ == "__main__":
    main()
