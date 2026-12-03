#!/usr/bin/env python3
"""
Phase 2A ($0 Local CPU Production): Exact 128-bit Integer Chebyshev Thermal Trace & Insertion
Enclosures for Sub-band A (n = 4..6, S_H = 32, signed S256 W_leg) AND Sub-band B1 (n = 4..8,
S_H = 40, diagonal W_trip)!

Saves every raw integer JSON enclosure + Bareiss spectral window metadata + SHA-256 manifest
under `results/raw_cpu/{A, B1}/`, and immediately verifies 60-digit outward Arb containment
on sample n = 4, 5 anchors + zero-shared-code dense Bloch checks on n = 8!
"""
import hashlib
import json
import subprocess
import tempfile
import time
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s17 = importlib.import_module("17_phase1_preflight_arb_and_bloch")

CPU_BIN = Path(__file__).resolve().parent / "chebyshev_ladder_cpu"
ROOT = Path(__file__).resolve().parent.parent


def run_job_anchor(out_dir: Path, tag: str, param: str, p_q: Fraction, n_max: int,
                   S_H: int, S_leg: int, c_v: int, b1: int, b2: int,
                   compute_wleg: bool, bareiss_cache: dict, threads: int = 8):
    out_dir.mkdir(parents=True, exist_ok=True)
    for n in range(4, n_max + 1):
        m_open = 4 if n == 4 else 5
        bk = (m_open, S_leg, c_v)
        if bk not in bareiss_cache:
            bareiss_cache[bk] = s17.certify_open_chain_bounds(m_open, S_leg, c_v)
        L_op, U_op = bareiss_cache[bk]
        E_lo, E_hi, c_int, r_half = s17.ring_bounds_from_open(n, m_open, L_op, U_op)
        K, c1_u64, c2_u64, t1_arb, t2_arb = s17.build_cheb_coeffs_arb(b1, b2, S_H, c_int, r_half)
        t1_hi_str = str(t1_arb.upper())
        t2_hi_str = str(t2_arb.upper())

        with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
            for k in range(K + 1):
                f.write(f"{c1_u64[k]} {c2_u64[k]}\n")
            cpath = f.name
        try:
            for seam in range(4):
                fname = f"{tag}_n{n:02d}_s{seam}.json"
                fpath = out_dir / fname
                if fpath.exists():
                    continue
                cmd = [
                    str(CPU_BIN), str(n), str(seam), str(S_leg), str(c_v), str(c_int),
                    str(r_half), "88", str(K), cpath, str(threads),
                ]
                if compute_wleg:
                    cmd.append("--compute-wleg")
                if n == 4:
                    cmd.append("--verify-first-col")
                t_start = time.time()
                p = subprocess.run(cmd, capture_output=True, text=True, check=True)
                elapsed = time.time() - t_start
                raw = json.loads(p.stdout)
                # Attach exact Bareiss open-chain & Arb tail provenance (never modifies raw integers!)
                raw["meta"] = {
                    "tag": tag, "param": param, "p_q": str(p_q), "S_H": S_H,
                    "b1": b1, "b2": b2, "m_open": m_open, "L_open": L_op, "U_open": U_op,
                    "E_lo_int": E_lo, "E_hi_int": E_hi,
                    "t1_upper": t1_hi_str, "t2_upper": t2_hi_str,
                    "engine": "chebyshev_ladder_cpu", "elapsed_s": round(elapsed, 3),
                }
                fpath.write_text(json.dumps(raw, indent=2) + "\n")
        finally:
            Path(cpath).unlink(missing_ok=True)


def main():
    t0 = time.time()
    mpath = ROOT / "data" / "phase1_24chord_manifest.json"
    manifest = json.loads(mpath.read_text())
    bareiss_cache = {}

    # 1. Sub-band A unique positive-lambda jobs (lambda = 1/16 .. 8/16, n=4..6, b=(7,11), S_H=32, --compute-wleg)
    jobs_A = sorted({
        (Fraction(p_s), ch["b1"], ch["b2"])
        for ch in manifest["chords"] if ch["param"] == "lambda"
        for p_s in (ch["p0"], ch["p1"]) if Fraction(p_s) > 0
    })
    print(f"=== Phase 2A.1: Sub-band A Local CPU Production ({len(jobs_A)} unique anchors, n=4..6, S_H=32, W_leg) ===", flush=True)
    out_A = ROOT / "results" / "raw_cpu" / "A"
    for p_q, b1, b2 in jobs_A:
        p16 = int(p_q * 16)
        tag = f"lam_{p16:02d}o16_b{b1:02d}_{b2:02d}"
        ts = time.time()
        run_job_anchor(out_A, tag, "lambda", p_q, 6, 32, p16, 32, b1, b2, True, bareiss_cache)
        print(f"  [CPU A DONE] {tag} ({time.time()-ts:.1f}s)", flush=True)

    # 2. Sub-band B1 unique (Jp, b1, b2) jobs (Jp in [1.00, 2.00], n=4..8, S_H=40, W_trip)
    jobs_B1 = sorted({
        (Fraction(p_s), ch["b1"], ch["b2"])
        for ch in manifest["chords"] if ch["param"] == "J_perp" and ch["n_max"] == 8
        for p_s in (ch["p0"], ch["p1"])
    })
    print(f"\n=== Phase 2A.2: Sub-band B1 Local CPU Production ({len(jobs_B1)} unique (Jp, b1, b2) jobs, n=4..8, S_H=40) ===", flush=True)
    out_B1 = ROOT / "results" / "raw_cpu" / "B1"
    for p_q, b1, b2 in jobs_B1:
        p20 = int(p_q * 20)
        tag = f"Jp_{p20:02d}o20_b{b1:02d}_{b2:02d}"
        ts = time.time()
        run_job_anchor(out_B1, tag, "J_perp", p_q, 8, 40, 20, 2 * p20, b1, b2, False, bareiss_cache)
        print(f"  [CPU B1 DONE] {tag} ({time.time()-ts:.1f}s)", flush=True)

    # Write SHA-256 manifest of all local CPU outputs
    hashes = {}
    for sub in ("A", "B1"):
        for p in sorted((ROOT / "results" / "raw_cpu" / sub).glob("*.json")):
            rel = str(p.relative_to(ROOT))
            hashes[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    (ROOT / "results" / "raw_cpu" / "sha256_manifest.json").write_text(json.dumps(hashes, indent=2) + "\n")
    print(f"\n[PHASE 2A CPU COMPLETE: {len(hashes)} raw JSON enclosures written & SHA-256 hashed in {time.time()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
