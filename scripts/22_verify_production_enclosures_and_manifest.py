#!/usr/bin/env python3
"""
Phase 2C: Full Production 128-Bit Integer CPU+GPU Enclosure Reconstruction, Independent
Cross-Checks (CPU/GPU Bit-Exact Parity, 60-Digit Outward Arb, Dense n=8 Bloch), and
Exact-Q Production 24-Chord Manifest Synthesis!

Zero-float outward-rounded `flint.arb` reconstruction across ALL 752 raw JSON files:
  - Sub-band A  (96 CPU files):  8 anchors lam in {1/16..8/16}, n=4..6, S_H=32, W_leg
                                 + exact closed-form outward-Arb lam=0 (proved in-kernel in Lean!)
  - Sub-band B1 (320 CPU files): 16 unique (Jp, b1, b2) jobs, n=4..8, S_H=40, W_trip
  - Sub-band B2 (336 GPU files): 12 unique (Jp, b1, b2) jobs, n=4..10, S_H=80 (40 at Jp=1), W_trip

Independent verification gates on actual production outputs:
  1. 752/752 SHA-256 digest verification and Q_bits<=92/schema/scale/window integrity
     (CUDA enforces a runtime recurrence-overflow abort guard; CPU uses bit-budgeted 128-bit arithmetic).
  2. CPU vs GPU BIT-EXACT parity on shared anchor Jp=1, b=(9,15), n=4..8, all 4 seams (20 files = 0 diffs!).
  3. Zero-shared-code 60-digit outward `flint.arb` exact matrix-exponential containment on n=4, 5
     across Sub-bands A, B1, and B2 (lam=1/16, 4/16, 8/16; Jp=2, 1.45, 1.0, 0.85, 0.75).
  4. Zero-shared-code full-spectrum dense Bloch diagonalization on n=8 (65,536 levels) at
     Jp=0.75, 0.85, 1.00, 1.45, 2.00 across all 4 octahedral seams!
  5. Exact-Q production 24-chord manifest synthesis using ONLY the certified production enclosures
     (freezing the exact manifest (a0, a1) shifts from Phase 1 so the MPS trial vectors match cleanly!),
     verified end-to-end by pure-stdlib `19_replay_manifest_exact_q.py`!
"""
import hashlib
import importlib
import json
import math
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import flint
import numpy as np
from scipy.linalg import eigh

SCRIPTS_DIR = Path(__file__).resolve().parent
ROOT_DIR = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")
s16 = importlib.import_module("16_phase1_exact_q_24chord_manifest")
s17 = importlib.import_module("17_phase1_preflight_arb_and_bloch")

RAW_A = ROOT_DIR / "results" / "raw_cpu" / "A"
RAW_B1 = ROOT_DIR / "results" / "raw_cpu" / "B1"
RAW_B2 = ROOT_DIR / "results" / "raw_gpu" / "B2"
PHASE1_MANIFEST = ROOT_DIR / "data" / "phase1_24chord_manifest.json"
OUT_PROD_MANIFEST = ROOT_DIR / "data" / "production_24chord_manifest.json"
OUT_VERIF_REPORT = ROOT_DIR / "data" / "phase2c_enclosure_verification.json"


def arb_floor_q(x: flint.arb, den: int = 10**9) -> Fraction:
    """Exact outward lower rational bound <= x.lower() on 1/den grid (ZERO float rounding!)."""
    flint.ctx.dps = 80
    val = (x * flint.arb(den)).lower().floor().unique_fmpz()
    return Fraction(int(val), den)


def arb_ceil_q(x: flint.arb, den: int = 10**9) -> Fraction:
    """Exact outward upper rational bound >= x.upper() on 1/den grid (ZERO float rounding!)."""
    flint.ctx.dps = 80
    val = (x * flint.arb(den)).upper().ceil().unique_fmpz()
    return Fraction(int(val), den)


def arb_closed_form_lam0_boxes(n_max: int, b: int, a_q: Fraction):
    """
    Exact outward-rounded Arb boxes for decoupled lambda = 0 (Jp = 1, Jl = 0):
      Z_ladder(n, 1, 0, a, g, b) = (exp(-b*(a - 3/4)) + 3*exp(-b*(a + 1/4)))^n
      Z_H_leg (n, 1, 0, a, g, b) = 0  (proved unconditionally in-kernel in Lean!)
    """
    flint.ctx.dps = 80
    a_a = flint.arb(a_q.numerator) / flint.arb(a_q.denominator)
    b_a = flint.arb(b)
    z1 = (-b_a * (a_a - flint.arb(3) / flint.arb(4))).exp() + flint.arb(3) * (-b_a * (a_a + flint.arb(1) / flint.arb(4))).exp()
    tbl = {}
    for n in range(4, n_max + 1):
        zn = z1 ** n
        zLo = max(Fraction(0), arb_floor_q(zn, 10**9))
        zHi = arb_ceil_q(zn, 10**9)
        assert zLo <= zHi
        # All 4 seams are identical at lambda = 0 and W_leg == 0 identically!
        tbl[n] = [(zLo, zHi, Fraction(0), Fraction(0)) for _ in range(4)]
    return tbl


def job_tag(is_lam: bool, p_q: Fraction, b1: int, b2: int, subband: str) -> str:
    if is_lam:
        p16 = int(p_q * 16)
        assert p_q == Fraction(p16, 16)
        return f"lam_{p16:02d}o16_b{b1:02d}_{b2:02d}"
    elif subband == "B1":
        p20 = int(p_q * 20)
        assert p_q == Fraction(p20, 20)
        return f"Jp_{p20:02d}o20_b{b1:02d}_{b2:02d}"
    else:
        p40 = int(p_q * 40)
        assert p_q == Fraction(p40, 40)
        return f"Jp_{p40:02d}o40_b{b1:02d}_{b2:02d}"


def main():
    t0 = time.time()
    flint.ctx.dps = 80

    # 1. Verify raw file counts, exact SHA-256 inventories, and schema/scale integrity across ALL 752 raw JSONs!
    files_A = sorted(RAW_A.glob("*.json"))
    files_B1 = sorted(RAW_B1.glob("*.json"))
    files_B2 = sorted(RAW_B2.glob("*.json"))
    print(f"=== Phase 2C: Production Enclosure Verification ({len(files_A)} A + {len(files_B1)} B1 + {len(files_B2)} B2 = {len(files_A)+len(files_B1)+len(files_B2)} files) ===", flush=True)
    assert len(files_A) == 96, f"Expected 96 A files, got {len(files_A)}"
    assert len(files_B1) == 320, f"Expected 320 B1 files, got {len(files_B1)}"
    assert len(files_B2) == 336, f"Expected 336 B2 files, got {len(files_B2)}"

    sha_cpu = json.loads((ROOT_DIR / "results" / "raw_cpu" / "sha256_manifest.json").read_text())
    sha_gpu = json.loads((ROOT_DIR / "results" / "raw_gpu" / "sha256_manifest.json").read_text())
    expected_sha = {}
    expected_sha.update(sha_cpu)
    expected_sha.update(sha_gpu)
    assert len(sha_cpu) == 416 and len(sha_gpu) == 336 and len(expected_sha) == 752

    all_raw = {}
    seen_rel = set()
    for band, flist in [("A", files_A), ("B1", files_B1), ("B2", files_B2)]:
        for fp in flist:
            rel = fp.relative_to(ROOT_DIR).as_posix()
            assert rel in expected_sha, f"Untracked raw file {rel}"
            raw_bytes = fp.read_bytes()
            got_sha = hashlib.sha256(raw_bytes).hexdigest()
            assert got_sha == expected_sha[rel], f"SHA-256 mismatch on {rel}: {got_sha} != {expected_sha[rel]}"
            seen_rel.add(rel)
            data = json.loads(raw_bytes.decode("utf-8"))
            if "overflow" in data:
                assert data["overflow"] == 0, f"OVERFLOW in {fp}!"
            assert data["Q_bits"] <= 92, f"Q_bits > 92 in {fp}!"
            assert data["dim"] == 4 ** data["n"], f"dim mismatch in {fp}!"
            assert data["compressed"] is True, f"uncompressed in {fp}!"
            all_raw[(band, fp.name)] = data
    assert seen_rel == set(expected_sha.keys()), "SHA-256 inventory mismatch!"
    print("  [PASS] All 752 raw CPU+GPU JSON files verified: 752/752 SHA-256 match, Q_bits<=92, dim=4^n, compressed=True!", flush=True)

    # 2. Independent CPU vs GPU BIT-FOR-BIT parity check on Jp = 1, b = (9, 15), n = 4..8, all 4 seams!
    cpu_gpu_diffs = 0
    cpu_gpu_checked = 0
    for n in range(4, 9):
        for s in range(4):
            dc = all_raw[("B1", f"Jp_20o20_b09_15_n{n:02d}_s{s}.json")]
            dg = all_raw[("B2", f"Jp_40o40_b09_15_n{n:02d}_s{s}.json")]
            assert dc["meta"]["S_H"] == dg["meta"]["S_H"] == 40
            for k in ("S_leg", "c_v", "c_int", "r_half", "Q_bits", "K", "W1", "W2", "WV1", "WV2"):
                if str(dc[k]) != str(dg[k]):
                    cpu_gpu_diffs += 1
                    print(f"  [DIFF] n={n} s={s} key={k}: CPU={dc[k]} vs GPU={dg[k]}")
            cpu_gpu_checked += 1
    assert cpu_gpu_diffs == 0 and cpu_gpu_checked == 20
    print(f"  [PASS] Independent CPU (Mac) vs GPU (Vast 4x4090) BIT-EXACT parity on Jp=1, b=(9,15), n=4..8: {cpu_gpu_checked}/20 files, 0 diffs!", flush=True)

    # 3. Precompute exact Bareiss open-chain bounds & Chebyshev Arb tails for every unique (band, tag, n)
    bareiss_cache = {}
    def get_open_bounds(m, S_leg, c_v):
        key = (m, S_leg, c_v)
        if key not in bareiss_cache:
            bareiss_cache[key] = s17.certify_open_chain_bounds(m, S_leg, c_v)
        return bareiss_cache[key]

    tail_cache = {}
    def get_reconstructed_box(band: str, tag: str, is_lam: bool, p_q: Fraction, b1: int, b2: int, n: int, seam: int, a_q: Fraction):
        fn = f"{tag}_n{n:02d}_s{seam}.json"
        raw = all_raw[(band, fn)]
        S_H = raw["meta"]["S_H"]
        m_open = 4 if n == 4 else 5
        if is_lam:
            S_leg = int(p_q * S_H) // 2
            c_v = S_H
            assert 2 * S_leg == p_q * S_H
        else:
            S_leg = S_H // 2
            c_v = int(p_q * S_H)
            assert 2 * S_leg == S_H and c_v == p_q * S_H
        assert raw["S_leg"] == S_leg and raw["c_v"] == c_v, f"Coupling mismatch in {fn}"
        L_open, U_open = get_open_bounds(m_open, S_leg, c_v)
        E_lo, E_hi, c_int, r_half = s17.ring_bounds_from_open(n, m_open, L_open, U_open)
        assert raw["c_int"] == c_int and raw["r_half"] == r_half, f"Window mismatch in {fn}: raw=({raw['c_int']},{raw['r_half']}) vs Bareiss=({c_int},{r_half})"
        tkey = (b1, b2, S_H, c_int, r_half)
        if tkey not in tail_cache:
            K_chk, _, _, t1, t2 = s17.build_cheb_coeffs_arb(b1, b2, S_H, c_int, r_half)
            tail_cache[tkey] = (K_chk, t1, t2)
        K_chk, t1_arb, t2_arb = tail_cache[tkey]
        assert raw["K"] == K_chk, f"K mismatch in {fn}: {raw['K']} vs {K_chk}"
        rec = s17.reconstruct_enclosure_arb(raw, b1, b2, S_H, p_q, a_q, t1_arb, t2_arb, is_lam)
        return rec

    p1 = json.loads(PHASE1_MANIFEST.read_text())
    # Look up actual manifest endpoint shifts so Cross-Checks 2 & 3 evaluate at the EXACT physical O(1) scale!
    def manifest_shift(is_lam: bool, p_q: Fraction):
        for ch in p1["chords"]:
            if (ch["param"] == "lambda") == is_lam:
                if Fraction(ch["p0"]) == p_q or Fraction(ch["p1"]) == p_q:
                    return Fraction(ch["a0"]) + Fraction(ch["a1"]) * p_q
        raise KeyError((is_lam, p_q))

    # 4. Zero-shared-code 60-digit outward Arb containment on actual production files (n=4, 5 across A, B1, B2!)
    print("\n=== Cross-Check 2: 60-Digit Outward Arb Exact Matrix-Exponential Containment on Production Files ===", flush=True)
    arb_checks = [
        ("A",  True,  Fraction(1, 16),  7, 11, manifest_shift(True,  Fraction(1, 16))),
        ("A",  True,  Fraction(4, 16),  7, 11, manifest_shift(True,  Fraction(4, 16))),
        ("A",  True,  Fraction(8, 16),  7, 11, manifest_shift(True,  Fraction(8, 16))),
        ("B1", False, Fraction(2, 1),   5,  8, manifest_shift(False, Fraction(2, 1))),
        ("B1", False, Fraction(29, 20), 6, 10, manifest_shift(False, Fraction(29, 20))),
        ("B1", False, Fraction(1, 1),   9, 15, manifest_shift(False, Fraction(1, 1))),
        ("B2", False, Fraction(34, 40), 11, 18, manifest_shift(False, Fraction(34, 40))),
        ("B2", False, Fraction(30, 40), 13, 21, manifest_shift(False, Fraction(30, 40))),
    ]
    n_arb_pass = 0
    max_arb_rad_Z = 0.0
    max_arb_rad_W = 0.0
    for band, is_lam, p_q, b1, b2, a_q in arb_checks:
        tag = job_tag(is_lam, p_q, b1, b2, band)
        Jp_q, Jl_q = (Fraction(1), p_q) if is_lam else (p_q, Fraction(1))
        for n in (4, 5):
            for s in range(4):
                rec = get_reconstructed_box(band, tag, is_lam, p_q, b1, b2, n, s, a_q)
                ref = s17.exact_arb_reference_blocked(n, s, Jp_q, Jl_q, b1, b2, a_q)
                for b in (b1, b2):
                    # Strict native Arb ball containment (zero binary64 truncation!):
                    assert rec[b]["Z_enc"].contains(ref[b]["Z"]), \
                        f"Native Arb Z containment fail {tag} n={n} s={s} b={b}"
                    max_arb_rad_Z = max(max_arb_rad_Z, rec[b]["Z_rad"])
                    if is_lam:
                        assert rec[b]["WL_enc"].contains(ref[b]["WL"]), \
                            f"Native Arb WL containment fail {tag} n={n} s={s} b={b}"
                        max_arb_rad_W = max(max_arb_rad_W, rec[b]["WL_rad"])
                    else:
                        assert rec[b]["WV_enc"].contains(ref[b]["WV"]), \
                            f"Native Arb WV containment fail {tag} n={n} s={s} b={b}"
                        max_arb_rad_W = max(max_arb_rad_W, rec[b]["WV_rad"])
                    n_arb_pass += 1
    print(f"  [PASS] {n_arb_pass}/{n_arb_pass} strict 60-digit outward Arb containments across A/B1/B2 production files (max rad_Z={max_arb_rad_Z:.2e}, max rad_W={max_arb_rad_W:.2e})!", flush=True)

    # 5. Zero-shared-code dense Bloch n=8 (65,536 levels) cross-check on production CPU + GPU files!
    print("\n=== Cross-Check 3: Full-Spectrum Dense Bloch n=8 (65,536 levels) on Production Files ===", flush=True)
    h_sz = s2.build_sz_basis_bond_op()
    orbits8 = s2.build_bloch_orbits(8)
    dense8 = {sn: s2.compute_exact_spectrum_and_vrung(8, h_sz, sp, orbits8) for sn, sp in s4.SEAMS_4}
    bloch_checks = [
        ("B1", Fraction(2, 1),   5,  8, manifest_shift(False, Fraction(2, 1))),
        ("B1", Fraction(29, 20), 6, 10, manifest_shift(False, Fraction(29, 20))),
        ("B2", Fraction(1, 1),   9, 15, manifest_shift(False, Fraction(1, 1))),
        ("B2", Fraction(34, 40), 11, 18, manifest_shift(False, Fraction(34, 40))),
        ("B2", Fraction(30, 40), 13, 21, manifest_shift(False, Fraction(30, 40))),
    ]
    max_bloch_err_Z = 0.0
    max_bloch_err_W = 0.0
    n_bloch_pass = 0
    for band, Jp_q, b1, b2, a_q in bloch_checks:
        tag = job_tag(False, Jp_q, b1, b2, band)
        Jp_f = float(Jp_q); a_f = float(a_q)
        for s_idx, (sn, _) in enumerate(s4.SEAMS_4):
            rec = get_reconstructed_box(band, tag, False, Jp_q, b1, b2, 8, s_idx, a_q)
            Z_ref = {b1: 0.0, b2: 0.0}; W_ref = {b1: 0.0, b2: 0.0}
            for mult, H_leg, V_trip in dense8[sn]:
                ev, vec = eigh(H_leg + np.diag(Jp_f * (V_trip - 6.0)))
                vt_exp = np.sum((vec.conj() * vec).real * V_trip[:, None], axis=0)
                for b in (b1, b2):
                    w = np.exp(-b * (ev + 8.0 * a_f))
                    Z_ref[b] += mult * float(np.sum(w))
                    W_ref[b] += mult * float(np.sum(w * vt_exp))
            for b in (b1, b2):
                ez = abs(rec[b]["Z_mid"] - Z_ref[b])
                ew = abs(rec[b]["WV_mid"] - W_ref[b])
                max_bloch_err_Z = max(max_bloch_err_Z, ez)
                max_bloch_err_W = max(max_bloch_err_W, ew)
                assert ez < 1e-11 and ew < 1e-10, f"Bloch n=8 mismatch {tag} s={s_idx} b={b}: ez={ez}, ew={ew}"
                n_bloch_pass += 1
    print(f"  [PASS] {n_bloch_pass}/{n_bloch_pass} n=8 dense Bloch checks passed (max |Z_diff|={max_bloch_err_Z:.2e}, max |WV_diff|={max_bloch_err_W:.2e})!", flush=True)

    # 6. Synthesize PRODUCTION exact-Q 24-chord manifest using ONLY certified production boxes!
    print("\n=== Synthesizing PRODUCTION Exact-Q 24-Chord Manifest from Certified 128-Bit Enclosures ===", flush=True)
    prod_chords = []
    max_prod_rad_Z = 0.0
    max_prod_rad_W = 0.0

    def build_prod_table(band: str, is_lam: bool, p_q: Fraction, b1: int, b2: int, n_max: int, a_q: Fraction):
        nonlocal max_prod_rad_Z, max_prod_rad_W
        if is_lam and p_q == 0:
            return arb_closed_form_lam0_boxes(n_max, b1, a_q), arb_closed_form_lam0_boxes(n_max, b2, a_q)
        tag = job_tag(is_lam, p_q, b1, b2, band)
        tbl1 = {}; tbl2 = {}
        for n in range(4, n_max + 1):
            row1 = []; row2 = []
            for s in range(4):
                rec = get_reconstructed_box(band, tag, is_lam, p_q, b1, b2, n, s, a_q)
                for b, row in [(b1, row1), (b2, row2)]:
                    z_enc = rec[b]["Z_enc"]
                    w_enc = rec[b]["WL_enc"] if is_lam else rec[b]["WV_enc"]
                    max_prod_rad_Z = max(max_prod_rad_Z, rec[b]["Z_rad"])
                    max_prod_rad_W = max(max_prod_rad_W, rec[b]["WL_rad"] if is_lam else rec[b]["WV_rad"])
                    # 100% outward-rounded rational endpoints on 10^9 grid (ZERO float rounding!):
                    zLo = max(Fraction(0), arb_floor_q(z_enc, 10**9))
                    zHi = arb_ceil_q(z_enc, 10**9)
                    wLo = arb_floor_q(w_enc, 10**9)
                    wHi = arb_ceil_q(w_enc, 10**9)
                    if not is_lam:
                        wLo = max(Fraction(0), wLo)
                    assert zLo <= zHi and wLo <= wHi
                    row.append((zLo, zHi, wLo, wHi))
            tbl1[n] = row1
            tbl2[n] = row2
        return tbl1, tbl2

    for ch in p1["chords"]:
        cid = ch["id"]
        is_lam = (ch["param"] == "lambda")
        band = "A" if is_lam else ("B1" if cid.startswith("B1_") else "B2")
        p0 = Fraction(ch["p0"]); p1_val = Fraction(ch["p1"])
        nm = ch["n_max"]; b1 = ch["b1"]; b2 = ch["b2"]
        a0_q = Fraction(ch["a0"]); a1_q = Fraction(ch["a1"])
        a1_eff = a1_q if is_lam else (a1_q - Fraction(3, 4))
        assert a1_eff == Fraction(ch["a1_eff"])

        t0_1, t0_2 = build_prod_table(band, is_lam, p0, b1, b2, nm, a0_q + a1_q * p0)
        t1_1, t1_2 = build_prod_table(band, is_lam, p1_val, b1, b2, nm, a0_q + a1_q * p1_val)

        rL, mL = s16.verify_subchord_exact_q(p0, p1_val, a1_eff, Fraction(0), Fraction(1, 2), 0, b1, b2, nm, t0_1, t1_1, t0_2, t1_2)
        rR, mR = s16.verify_subchord_exact_q(p0, p1_val, a1_eff, Fraction(1, 2), Fraction(1), 1, b1, b2, nm, t0_1, t1_1, t0_2, t1_2)
        assert rL is not None and rR is not None, f"PRODUCTION CHORD {cid} FAILED: L={mL} | R={mR}"

        Lm = max(rL["L_min"], rR["L_min"])
        L0 = max(rL["L_trial"], rR["L_trial"])
        rnd = max(rL["rounds"], rR["rounds"])
        gf = min(rL["gap_floor"], rR["gap_floor"])
        gexpr = rL["gap_exact_expr"] if rL["gap_floor"] <= rR["gap_floor"] else rR["gap_exact_expr"]
        print(f"  [PROD EXACT-Q PASS] {cid:4s} {'lam' if is_lam else 'Jp '}[{str(p0):5s},{str(p1_val):5s}] n={nm:2d} b=({b1:2d},{b2:2d}): "
              f"L_tr={L0:2d} rnd={rnd} L_min={Lm:3d} gap>={gf:.4f} ({gexpr}) p0={max(rL['p0'],rR['p0']):.4f} q0={max(rL['q0'],rR['q0']):.4f}", flush=True)

        def ser_tbl(tbl):
            return {str(n): [[str(x) for x in seam_box] for seam_box in tbl[n]] for n in sorted(tbl.keys())}

        prod_chords.append({
            "id": cid, "subband": band, "param": "lambda" if is_lam else "J_perp",
            "p0": str(p0), "p1": str(p1_val), "n_max": nm, "b1": b1, "b2": b2,
            "a0": str(a0_q), "a1": str(a1_q), "a1_eff": str(a1_eff),
            "mps_margin": ch["mps_margin"], "L_trial": L0, "rounds": rnd, "L_min": Lm,
            "gap_floor": gf, "gap_exact_expr": gexpr,
            "boxes_p0_b1": ser_tbl(t0_1), "boxes_p1_b1": ser_tbl(t1_1),
            "boxes_p0_b2": ser_tbl(t0_2), "boxes_p1_b2": ser_tbl(t1_2),
            "left": rL, "right": rR,
        })

    OUT_PROD_MANIFEST.write_text(json.dumps({
        "status": "production_certified_128bit_integer_enclosures",
        "source": "752 full-Hilbert-space 128-bit integer C++/CUDA enclosures (96 CPU A + 320 CPU B1 + 336 Vast 4x4090 GPU B2) + exact outward-Arb closed-form lam=0",
        "max_certified_Z_radius": max_prod_rad_Z,
        "max_certified_W_radius": max_prod_rad_W,
        "chords": prod_chords,
    }, indent=2) + "\n")
    print(f"\nWrote PRODUCTION 24-chord manifest to {OUT_PROD_MANIFEST} (max rad_Z={max_prod_rad_Z:.2e}, max rad_W={max_prod_rad_W:.2e})", flush=True)

    # 7. Replay production manifest through pure-stdlib zero-dependency verifier!
    rep = subprocess.run([sys.executable, str(SCRIPTS_DIR / "19_replay_manifest_exact_q.py"), str(OUT_PROD_MANIFEST)],
                         capture_output=True, text=True, check=True)
    print("\n=== Pure-Stdlib Exact-Q Replay of PRODUCTION Manifest ===")
    print(rep.stdout.strip())

    # 8. Save compact verification audit JSON
    verif = {
        "total_raw_json_files": 752,
        "sha256_verified_files": len(seen_rel),
        "schema_and_qbits_verified_files": len(all_raw),
        "cpu_vs_gpu_bit_exact_Jp1_files_checked": cpu_gpu_checked,
        "cpu_vs_gpu_bit_exact_diffs": cpu_gpu_diffs,
        "arb_native_ball_containments_passed": n_arb_pass,
        "arb_native_balls_checked": 2 * n_arb_pass,
        "arb_max_rad_Z": max_arb_rad_Z,
        "arb_max_rad_W": max_arb_rad_W,
        "dense_bloch_n8_checks_passed": n_bloch_pass,
        "dense_bloch_n8_max_Z_diff": max_bloch_err_Z,
        "dense_bloch_n8_max_W_diff": max_bloch_err_W,
        "production_chords_passed": len(prod_chords),
        "production_max_Z_radius": max_prod_rad_Z,
        "production_max_W_radius": max_prod_rad_W,
        "isotropic_B2_8_L_min": [c["L_min"] for c in prod_chords if c["id"] == "B2_8"][0],
        "isotropic_B2_8_b_fin": max(c["left"]["b_fin"] for c in prod_chords if c["id"] == "B2_8"),
        "ray_max_L_min": max(c["L_min"] for c in prod_chords),
        "ray_max_b_fin": max(max(c["left"]["b_fin"], c["right"]["b_fin"]) for c in prod_chords),
        "elapsed_s": round(time.time() - t0, 2),
    }
    OUT_VERIF_REPORT.write_text(json.dumps(verif, indent=2) + "\n")
    print(f"\n[ALL PHASE 2C CHECKS PASSED in {verif['elapsed_s']}s!] Report: {OUT_VERIF_REPORT}", flush=True)


if __name__ == "__main__":
    main()
