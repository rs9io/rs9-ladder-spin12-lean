#!/usr/bin/env python3
"""
Remote Vast.ai 4x RTX 4090 Worker for RS9-1487 Sub-band B2 (n = 4..10, 12 unique 2-temp jobs).
Runs inside /root/work on the temporary Vast instance:
  --mode parity : 4/4 individual-GPU bit-exact CPU vs CUDA parity across ALL 4 seams (n=4..6 + n=4 uncomp + n=7 Z[omega]) + negative CLI guard test!
  --mode job --job-idx <idx> [--n10-timeout <sec>] : runs one B2 (Jp, b1, b2) job across n=4..10, all 4 seams!
"""
import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path

WORK = Path("/root/work")
CPU_BIN = WORK / "chebyshev_ladder_cpu"
CUDA_BIN = WORK / "chebyshev_ladder_cuda"
OUT_DIR = WORK / "out_b2"


def run_cmd(cmd, timeout=None):
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if p.returncode != 0:
        raise RuntimeError(f"Command failed (rc={p.returncode}): {' '.join(cmd)}\nSTDERR:\n{p.stderr}\nSTDOUT:\n{p.stdout}")
    return json.loads(p.stdout), time.time() - t0


def run_parity_gate(jobs_data):
    print("=== REMOTE PARITY GATE: CPU selftest + negative CLI guard + 4/4 GPU bit-exact parity ===", flush=True)
    p_self = subprocess.run([str(CPU_BIN), "--selftest"], capture_output=True, text=True, check=True)
    print(f"  CPU --selftest: {p_self.stdout.strip()}", flush=True)

    # Pick weak-end job Jp=3/4 b=(13,21) for toughest S_H=80 parity tests!
    job0 = jobs_data["jobs"][0]
    w4 = job0["windows"]["4"]
    c4 = str(WORK / w4["coeff_file"])

    # Negative CLI guard test: --gpu-id -1 MUST be rejected with nonzero exit!
    p_neg = subprocess.run([
        str(CUDA_BIN), "4", "0", str(job0["S_leg"]), str(job0["c_v"]), str(w4["c_int"]),
        str(w4["r_half"]), "88", str(w4["K"]), c4, "4", "--gpu-id", "-1"
    ], capture_output=True, text=True)
    assert p_neg.returncode != 0, "FATAL: CUDA accepted --gpu-id -1!"
    print(f"  [PASS] Negative CLI guard rejected --gpu-id -1 (rc={p_neg.returncode})", flush=True)

    # Parity test matrix:
    #   n=4 all 4 seams (compressed AND uncompressed) = 8 cases
    #   n=5 all 4 seams (compressed) = 4 cases
    #   n=6 all 4 seams (compressed) = 4 cases
    #   n=7 seam 3 (Z[omega], compressed) = 1 case
    # Total = 17 cases x 4 individual GPUs = 68 bit-exact checks!
    cases = []
    for s in range(4):
        cases.append((4, s, True))
        cases.append((4, s, False))
    for s in range(4):
        cases.append((5, s, True))
    for s in range(4):
        cases.append((6, s, True))
    cases.append((7, 3, True))

    n_ok = 0
    for n, seam, comp in cases:
        w = job0["windows"][str(n)]
        cf = str(WORK / w["coeff_file"])
        cpu_cmd = [
            str(CPU_BIN), str(n), str(seam), str(job0["S_leg"]), str(job0["c_v"]),
            str(w["c_int"]), str(w["r_half"]), "88", str(w["K"]), cf, "16",
        ]
        if not comp:
            cpu_cmd.append("--uncompressed")
        if n == 4 and comp:
            cpu_cmd.append("--verify-first-col")
        ref, _ = run_cmd(cpu_cmd, timeout=120)

        for gid in range(4):
            gpu_cmd = [
                str(CUDA_BIN), str(n), str(seam), str(job0["S_leg"]), str(job0["c_v"]),
                str(w["c_int"]), str(w["r_half"]), "88", str(w["K"]), cf, "1", "--gpu-id", str(gid),
            ]
            if not comp:
                gpu_cmd.append("--uncompressed")
            got, _ = run_cmd(gpu_cmd, timeout=120)
            for k in ("W1", "W2", "WV1", "WV2"):
                if got[k] != ref[k]:
                    raise RuntimeError(
                        f"BIT-EXACT PARITY FAIL on GPU {gid} (n={n}, seam={seam}, comp={comp}, key={k}): "
                        f"gpu={got[k]} != cpu={ref[k]}"
                    )
            n_ok += 1
    print(f"  [PASS] 4/4 INDIVIDUAL-GPU BIT-EXACT PARITY PASSED ({n_ok}/{n_ok} checks, 0 diffs across all 4 GPUs & 4 seams!)", flush=True)


def run_single_job(jobs_data, job_idx: int, n10_timeout: int):
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    job = jobs_data["jobs"][job_idx]
    tag = job["tag"]
    t_job0 = time.time()
    t_n10 = 0.0
    print(f"=== GPU JOB {job_idx}/{len(jobs_data['jobs'])-1}: {tag} (Jp={job['Jp']}, b=({job['b1']},{job['b2']}), S_H={job['S_H']}) ===", flush=True)
    for n in range(4, 11):
        w = job["windows"][str(n)]
        cf = str(WORK / w["coeff_file"])
        t_n_start = time.time()
        for seam in range(4):
            fpath = OUT_DIR / f"{tag}_n{n:02d}_s{seam}.json"
            if fpath.exists():
                continue
            per_seam_to = max(60, n10_timeout) if n == 10 else 180
            cmd = [
                str(CUDA_BIN), str(n), str(seam), str(job["S_leg"]), str(job["c_v"]),
                str(w["c_int"]), str(w["r_half"]), "88", str(w["K"]), cf, "4",
            ]
            raw, dt = run_cmd(cmd, timeout=per_seam_to)
            raw["meta"] = {
                "tag": tag, "param": "J_perp", "p_q": job["Jp"], "S_H": job["S_H"],
                "b1": job["b1"], "b2": job["b2"], "m_open": w["m_open"],
                "L_open": w["L_open"], "U_open": w["U_open"],
                "E_lo_int": w["E_lo_int"], "E_hi_int": w["E_hi_int"],
                "t1_upper": w["t1_upper"], "t2_upper": w["t2_upper"],
                "engine": "chebyshev_ladder_cuda_4x4090", "elapsed_s": round(dt, 3),
            }
            fpath.write_text(json.dumps(raw, indent=2) + "\n")
        dt_n = time.time() - t_n_start
        if n == 10:
            t_n10 = dt_n
            if n10_timeout > 0 and dt_n > n10_timeout:
                raise RuntimeError(f"FIRST-JOB N=10 TIMEOUT EXCEEDED: {dt_n:.1f}s > {n10_timeout}s!")
        if n >= 8:
            print(f"  {tag} n={n:2d} (all 4 seams, K={w['K']}): {dt_n:.2f}s", flush=True)
    print(f"  [JOB DONE] {tag}: total={time.time()-t_job0:.2f}s (n=10 all 4 seams: {t_n10:.2f}s)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["parity", "job"], required=True)
    ap.add_argument("--job-idx", type=int, default=0)
    ap.add_argument("--n10-timeout", type=int, default=180)
    args = ap.parse_args()
    jobs_data = json.loads((WORK / "jobs.json").read_text())
    if args.mode == "parity":
        run_parity_gate(jobs_data)
    else:
        run_single_job(jobs_data, args.job_idx, args.n10_timeout)


if __name__ == "__main__":
    main()
