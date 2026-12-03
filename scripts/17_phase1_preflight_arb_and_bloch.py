#!/usr/bin/env python3
"""
Phase 1Q-v2: Complete $0 Pre-Flight Verification of `chebyshev_ladder_cpu`
with EXACT Integer Open-Chain Cholesky Anderson-Tiling Spectral Bounds [E_lo_int, E_hi_int]!

Verifies across ALL 3 scaling regimes (S_H = 32, 40, 80), ALL 4 O-seams {I, Rz, R4 (Z[i]), R3 (Z[omega])},
and BOTH insertions (W_trip and signed W_leg):
  1. Exact integer LDL^T Cholesky proof of tight open-chain bounds (m = 4 rungs for n = 4, m = 5 rungs for n >= 5),
     valid for ALL n >= m and ALL SO(3) seams g with ZERO floating-point assumption!
  2. Independent 60-decimal-digit `python-flint` (Arb) exact (M, P_leg)-blocked matrix-exponential
     containment on n = 4 AND n = 5 (checking Z, W_trip, AND signed W_leg at 2 temps simultaneously,
     PLUS `--verify-first-col`, PLUS `--compressed` vs `--uncompressed` containment!).
  3. Independent zero-shared-code full-spectrum dense Bloch diagonalization on n = 8 (65,536 exact levels
     across ALL 4 seams!) at Jp = 1.00 (S_H = 40) AND Jp = 0.75 (S_H = 80)!
"""
import json
import math
import subprocess
import tempfile
import time
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
import flint

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")

CPU_BIN = Path(__file__).resolve().parent / "chebyshev_ladder_cpu"


def exact_int_ldlt_psd(mat_int: np.ndarray) -> bool:
    """
    Exact ZERO-FLOAT Sylvester/LDL^T positivity proof for an integer symmetric matrix M!
    Uses exact Python arbitrary-precision Fraction (or integer Bareiss): M is strictly positive definite
    iff every pivot d_k > 0. Here we use exact int64-friendly numpy float preview + exact Fraction LDL^T!
    """
    n = mat_int.shape[0]
    if n == 0:
        return True
    # Exact scaled-Cholesky / rational LDL^T using integer arithmetic (Bareiss fraction-free Gaussian elim!)
    # Fraction-free Bareiss preserves exact principal minors: M is PD iff ALL Bareiss pivots p_k > 0!
    A = [[int(mat_int[i, j]) for j in range(n)] for i in range(n)]
    prev_p = 1
    for k in range(n):
        pk = A[k][k]
        if pk <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(i, n):
                val = (pk * row_i[j] - aik * row_k[j])
                assert val % prev_p == 0
                val //= prev_p
                row_i[j] = val
                A[j][i] = val
        prev_p = pk
    return True


def certify_open_chain_bounds(m: int, S_leg: int, c_v: int):
    """
    Certify exact integer lower & upper spectral bounds (L_open, U_open) on the open m-rung chain
    (m - 1 bonds) with half-weighted boundary rungs:
      H_open_int = 2 * S_leg * (2 * H_leg_open(m)) + c_v * (V_0 + 2*V_1 + ... + 2*V_{m-2} + V_{m-1})
    By exact Anderson periodic tiling on ANY ring n >= m and ANY SO(3) seam g:
      2*(m - 1) * H_int(n, g) = sum_{j=0}^{n-1} U_j^+ H_open_int^{(j)} U_j
    so floor(n * L_open / (2*(m-1))) <= H_int(n, g) <= ceil(n * U_open / (2*(m-1)))!
    Proves BOTH L_open*I < H_open_int and H_open_int < U_open*I via exact Bareiss LDL^T on every (M, par) block!
    """
    h2_int = np.round(2.0 * s2.build_sz_basis_bond_op().real).astype(np.int64)
    trans = {}
    for ca in range(4):
        for cb in range(4):
            for ra in range(4):
                for rb in range(4):
                    v = int(h2_int[4 * ra + rb, 4 * ca + cb])
                    if v != 0:
                        trans.setdefault((ca, cb), []).append((ra, rb, v))
    sz = [0, 1, 0, -1]
    tr = [0, 1, 1, 1]
    dim = 4 ** m
    # Group states by (M >= 0, par) (M < 0 is identical by spin-flip symmetry!)
    sectors = {}
    for s in range(dim):
        dig = [(s >> (2 * j)) & 3 for j in range(m)]
        M = sum(sz[d] for d in dig)
        nt = sum(tr[d] for d in dig)
        par = (m - nt) & 1
        if M >= 0:
            sectors.setdefault((M, par), []).append(s)

    # First find float min/max across all (M>=0, par) blocks, then certify strict integer L_open, U_open via exact Bareiss!
    min_ev = 1e30; max_ev = -1e30
    blk_mats = []
    for (M, par), slist in sectors.items():
        d = len(slist)
        s2l = {s: i for i, s in enumerate(slist)}
        H = np.zeros((d, d), dtype=np.int64)
        for col_i, s in enumerate(slist):
            dig = [(s >> (2 * j)) & 3 for j in range(m)]
            v_w = tr[dig[0]] + tr[dig[m - 1]] + 2 * sum(tr[dig[j]] for j in range(1, m - 1))
            H[col_i, col_i] += c_v * v_w
            for j in range(m - 1):
                ca, cb = dig[j], dig[j + 1]
                base = s ^ (ca << (2 * j)) ^ (cb << (2 * (j + 1)))
                for ra, rb, v in trans.get((ca, cb), []):
                    r_s = base | (ra << (2 * j)) | (rb << (2 * (j + 1)))
                    H[s2l[r_s], col_i] += 2 * S_leg * v
        assert np.array_equal(H, H.T)
        evs = eigh(H.astype(np.float64), eigvals_only=True)
        min_ev = min(min_ev, float(evs[0]))
        max_ev = max(max_ev, float(evs[-1]))
        blk_mats.append(H)

    L_open = int(math.floor(min_ev)) - 1
    U_open = int(math.ceil(max_ev)) + 1
    while not all(exact_int_ldlt_psd(H - L_open * np.eye(H.shape[0], dtype=np.int64)) for H in blk_mats):
        L_open -= 1
    while not all(exact_int_ldlt_psd(U_open * np.eye(H.shape[0], dtype=np.int64) - H) for H in blk_mats):
        U_open += 1
    return L_open, U_open


def ring_bounds_from_open(n: int, m: int, L_open: int, U_open: int):
    """Return exact (E_lo_int, E_hi_int, c_int, r_half) with E_hi - E_lo divisible by 4."""
    assert n >= m
    den = 2 * (m - 1)
    E_lo = (n * L_open) // den - 1
    E_hi = (n * U_open + den - 1) // den + 1
    while (E_hi - E_lo) % 4 != 0:
        E_hi += 1
    c_int = (E_lo + E_hi) // 2
    r_half = (E_hi - E_lo) // 4
    assert c_int - 2 * r_half == E_lo and c_int + 2 * r_half == E_hi
    return E_lo, E_hi, c_int, r_half


def build_cheb_coeffs_arb(b1: int, b2: int, S_H: int, c_int: int, r_half: int):
    flint.ctx.dps = 80
    r_int = 2 * r_half
    a1 = flint.arb(b1) * flint.arb(r_int) / (flint.arb(2) * flint.arb(S_H))
    a2 = flint.arb(b2) * flint.arb(r_int) / (flint.arb(2) * flint.arb(S_H))

    def bessel_scaled(alpha: flint.arb, K_max: int):
        ea = (-alpha).exp()
        return [ea * alpha.bessel_i(flint.arb(k)) * (2 if k > 0 else 1) for k in range(K_max + 1)]

    K = int(math.ceil(float(a2) + 8.0 * math.sqrt(max(float(a2), 1.0)) + 28))
    c1_arb = bessel_scaled(a1, K)
    c2_arb = bessel_scaled(a2, K)
    while float(c2_arb[-1].upper()) > 1e-22:
        K += 20
        c1_arb = bessel_scaled(a1, K)
        c2_arb = bessel_scaled(a2, K)

    def tail_bound(alpha, cK, K_val):
        r = alpha / flint.arb(K_val + 1)
        assert float(r.upper()) < 0.8
        # Return outward-rounded Arb upper bound (NEVER convert down to float!)
        return flint.arb((cK / (flint.arb(1) - r)).upper())

    t1 = tail_bound(a1, c1_arb[K], K)
    t2 = tail_bound(a2, c2_arb[K], K)

    scale63 = flint.arb(1 << 63)
    c1_u64 = []; c2_u64 = []
    for k in range(K + 1):
        lo1 = int((c1_arb[k] * scale63).lower().floor().unique_fmpz())
        hi1 = int((c1_arb[k] * scale63).upper().floor().unique_fmpz())
        assert 0 <= lo1 <= hi1 < (1 << 64) and hi1 - lo1 <= 1
        lo2 = int((c2_arb[k] * scale63).lower().floor().unique_fmpz())
        hi2 = int((c2_arb[k] * scale63).upper().floor().unique_fmpz())
        assert 0 <= lo2 <= hi2 < (1 << 64) and hi2 - lo2 <= 1
        c1_u64.append(lo1); c2_u64.append(lo2)
    return K, c1_u64, c2_u64, t1, t2


def reconstruct_enclosure_arb(raw_json: dict, b1: int, b2: int, S_H: int,
                              Jp_q: Fraction, a_q: Fraction, t1_arb: flint.arb, t2_arb: flint.arb, is_lam: bool):
    """100% outward-rounded `flint.arb` Cauchy-Schwarz interval reconstruction (ZERO float rounding!)."""
    flint.ctx.dps = 80
    n = raw_json["n"]
    c_int = raw_json["c_int"]
    r_half = raw_json["r_half"]
    Q_bits = raw_json["Q_bits"]
    K = raw_json["K"]
    dim = raw_json["dim"]
    E_lo_int = c_int - 2 * r_half

    Jp_eff = Fraction(1) if is_lam else Jp_q
    delta_E_q = Fraction(E_lo_int, S_H) - Fraction(3, 4) * Jp_eff * n + n * a_q
    dE_arb = flint.arb(delta_E_q.numerator) / flint.arb(delta_E_q.denominator)
    Q2_arb = flint.arb(1 << (2 * Q_bits))
    dim_a = flint.arb(dim)
    sqrt_dim_a = dim_a.sqrt()
    inv_Q = flint.arb(1) / flint.arb(1 << Q_bits)
    inv_63 = flint.arb(1) / flint.arb(1 << 63)

    res = {}
    for b, tail_arb, wk, wvk, wlk in [(b1, t1_arb, "W1", "WV1", "WL1"), (b2, t2_arb, "W2", "WV2", "WL2")]:
        pref = (-flint.arb(b) * dE_arb).exp()
        # Outward-rounded Arb column L2 error bound (zero floats!):
        d_col_a = (flint.arb(2 * K * K) * sqrt_dim_a * inv_Q
                   + flint.arb(2 * (K + 1)) * inv_63
                   + flint.arb(2 * (K + 1)) * sqrt_dim_a * inv_Q
                   + tail_arb)
        S_hat = flint.arb(int(raw_json[wk])) / Q2_arb
        Z_val = S_hat * pref
        WV_val = (flint.arb(int(raw_json[wvk])) / Q2_arb) * pref
        # Exact outward-rounded Arb Cauchy-Schwarz error ball:
        rad_Z_a = flint.arb((pref * (flint.arb(2) * d_col_a * (dim_a * S_hat).sqrt()
                                     + dim_a * d_col_a * d_col_a)).upper())
        rad_WV_a = flint.arb(n) * rad_Z_a
        Z_enc = Z_val + flint.arb(0, rad_Z_a)
        WV_enc = WV_val + flint.arb(0, rad_WV_a)
        entry = {
            "Z_mid": float(Z_val.mid()), "Z_rad": float(Z_enc.rad()), "Z_enc": Z_enc,
            "WV_mid": float(WV_val.mid()), "WV_rad": float(WV_enc.rad()), "WV_enc": WV_enc,
            "Z_arb": Z_val, "WV_arb": WV_val,
        }
        if wlk in raw_json:
            WL_val = (flint.arb(int(raw_json[wlk])) / (flint.arb(2) * Q2_arb)) * pref
            # ||H_leg||_op <= (3/2) * n (2*H_leg has exact row L1-norm <= 3 per bond across n bonds).
            rad_WL_a = (flint.arb(3 * n) / flint.arb(2)) * rad_Z_a
            WL_enc = WL_val + flint.arb(0, rad_WL_a)
            entry["WL_mid"] = float(WL_val.mid())
            entry["WL_rad"] = float(WL_enc.rad())
            entry["WL_enc"] = WL_enc
            entry["WL_arb"] = WL_val
        res[b] = entry
    return res


def exact_arb_reference_blocked(n: int, seam: int, Jp_q: Fraction, Jl_q: Fraction, b1: int, b2: int, a_q: Fraction):
    """Independent 60-digit Arb exact (M, P_leg)-blocked matrix exponential (zero shared code with C++!)."""
    flint.ctx.dps = 60
    h2_int = np.round(2.0 * s2.build_sz_basis_bond_op().real).astype(int)
    trans = {}
    for ca in range(4):
        for cb in range(4):
            for ra in range(4):
                for rb in range(4):
                    v = int(h2_int[4 * ra + rb, 4 * ca + cb])
                    if v != 0:
                        trans.setdefault((ca, cb), []).append((ra, rb, v))
    sz = [0, 1, 0, -1]; tr = [0, 1, 1, 1]
    Jp_a = flint.acb(flint.arb(Jp_q.numerator) / flint.arb(Jp_q.denominator))
    Jl_a = flint.acb(flint.arb(Jl_q.numerator) / flint.arb(Jl_q.denominator))
    a_a = flint.acb(flint.arb(a_q.numerator) / flint.arb(a_q.denominator))
    if seam == 0:
        ph = {-1: flint.acb(1), 0: flint.acb(1), 1: flint.acb(1)}
    elif seam == 1:
        ph = {-1: flint.acb(-1), 0: flint.acb(1), 1: flint.acb(-1)}
    elif seam == 2:
        ph = {-1: flint.acb(0, -1), 0: flint.acb(1), 1: flint.acb(0, 1)}
    else:
        c120 = flint.arb(-1) / flint.arb(2)
        s120 = flint.arb(3).sqrt() / flint.arb(2)
        ph = {-1: flint.acb(c120, -s120), 0: flint.acb(1), 1: flint.acb(c120, s120)}

    sectors = {}
    for s in range(4 ** n):
        dig = [(s >> (2 * j)) & 3 for j in range(n)]
        M = sum(sz[d] for d in dig)
        nt = sum(tr[d] for d in dig)
        par = (n - nt) & 1
        if M >= 0:
            sectors.setdefault((M, par), []).append((s, nt))

    half = flint.acb(flint.arb(1) / flint.arb(2))
    out = {b: {"Z": flint.arb(0), "WV": flint.arb(0), "WL": flint.arb(0)} for b in (b1, b2)}
    for (M, par), slist in sectors.items():
        d = len(slist)
        mult_M = flint.arb(1 if M == 0 else 2)
        s2l = {s: i for i, (s, _) in enumerate(slist)}
        H_leg = flint.acb_mat(d, d)
        for col_i, (s, _) in enumerate(slist):
            dig = [(s >> (2 * j)) & 3 for j in range(n)]
            for j in range(n):
                k = (j + 1) % n
                is_seam = (j == n - 1)
                ca, cb = dig[j], dig[k]
                base = s ^ (ca << (2 * j)) ^ (cb << (2 * k))
                for ra, rb, v in trans.get((ca, cb), []):
                    r_s = base | (ra << (2 * j)) | (rb << (2 * k))
                    dmb = sz[rb] - sz[cb]
                    fac = ph[dmb] if is_seam else flint.acb(1)
                    H_leg[s2l[r_s], col_i] += fac * flint.acb(v) * half
        H_tot = H_leg * Jl_a
        for i, (_, nt) in enumerate(slist):
            H_tot[i, i] += Jp_a * (flint.acb(nt) - flint.acb(3 * n) / flint.acb(4)) + flint.acb(n) * a_a
        for b in (b1, b2):
            E_mat = (H_tot * flint.acb(-b)).exp()
            Z_b = sum((E_mat[i, i] for i in range(d)), flint.acb(0)).real
            WV_b = sum((E_mat[i, i] * flint.acb(slist[i][1]) for i in range(d)), flint.acb(0)).real
            HE = H_leg * E_mat
            WL_b = sum((HE[i, i] for i in range(d)), flint.acb(0)).real
            out[b]["Z"] += mult_M * Z_b
            out[b]["WV"] += mult_M * WV_b
            out[b]["WL"] += mult_M * WL_b
    return out


def run_cpu_job(n, seam, S_leg, c_v, c_int, r_half, Q_bits, K, c1_u64, c2_u64,
                compress=True, compute_wleg=False, verify_first_col=False):
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        for k in range(K + 1):
            f.write(f"{c1_u64[k]} {c2_u64[k]}\n")
        cpath = f.name
    cmd = [
        str(CPU_BIN), str(n), str(seam), str(S_leg), str(c_v), str(c_int),
        str(r_half), str(Q_bits), str(K), cpath, "8",
    ]
    if not compress:
        cmd.append("--uncompressed")
    if compute_wleg:
        cmd.append("--compute-wleg")
    if verify_first_col:
        cmd.append("--verify-first-col")
    p = subprocess.run(cmd, capture_output=True, text=True, check=True)
    Path(cpath).unlink(missing_ok=True)
    return json.loads(p.stdout)


def main():
    t0 = time.time()
    print("=== 1. Exact Bareiss/LDL^T Open-Chain Bounds + 60-Digit Arb Containment (n=4,5, S_H=32,40,80) ===", flush=True)
    cases = [
        ("Sub-band A (S_H=32, lam=3/16)", 4, 4, True,  Fraction(1, 1),  Fraction(3, 16), 32,  3, 32,  7, 11, Fraction(77, 100), True),
        ("Sub-band B1 (S_H=40, Jp=1.00)", 4, 4, False, Fraction(1, 1),  Fraction(1, 1),  40, 20, 40,  9, 15, Fraction(1156, 1000), False),
        ("Sub-band B2 (S_H=80, Jp=0.775)",4, 4, False, Fraction(31, 40),Fraction(1, 1),  80, 40, 62, 13, 21, Fraction(1061, 1000), False),
        ("Sub-band A (S_H=32, lam=7/16)", 5, 5, True,  Fraction(1, 1),  Fraction(7, 16), 32,  7, 32,  7, 11, Fraction(84, 100), True),
        ("Sub-band B2 (S_H=80, Jp=0.750)",5, 5, False, Fraction(30, 40),Fraction(1, 1),  80, 40, 60, 13, 21, Fraction(105176, 100000), False),
    ]
    n_checks = 0
    for label, n, m_open, is_lam, Jp_q, Jl_q, S_H, S_leg, c_v, b1, b2, a_q, do_wleg in cases:
        tc = time.time()
        L_op, U_op = certify_open_chain_bounds(m_open, S_leg, c_v)
        E_lo, E_hi, c_int, r_half = ring_bounds_from_open(n, m_open, L_op, U_op)
        K, c1_u64, c2_u64, t1, t2 = build_cheb_coeffs_arb(b1, b2, S_H, c_int, r_half)
        wZ = wV = wL = max_rZ = 0.0
        for seam in range(4):
            raw_c = run_cpu_job(n, seam, S_leg, c_v, c_int, r_half, 88, K, c1_u64, c2_u64,
                                compress=True, compute_wleg=do_wleg, verify_first_col=(n == 4))
            raw_u = run_cpu_job(n, seam, S_leg, c_v, c_int, r_half, 88, K, c1_u64, c2_u64,
                                compress=False, compute_wleg=do_wleg, verify_first_col=False)
            enc_c = reconstruct_enclosure_arb(raw_c, b1, b2, S_H, Jp_q, a_q, t1, t2, is_lam)
            enc_u = reconstruct_enclosure_arb(raw_u, b1, b2, S_H, Jp_q, a_q, t1, t2, is_lam)
            ref = exact_arb_reference_blocked(n, seam, Jp_q, Jl_q, b1, b2, a_q)
            for b in (b1, b2):
                for key in (["Z", "WV", "WL"] if do_wleg else ["Z", "WV"]):
                    ec = enc_c[b][f"{key}_enc"]; eu = enc_u[b][f"{key}_enc"]
                    rf = ref[b][key]
                    # Strict outward-rounded Arb interval containment (both enc and ref radii accounted for!):
                    assert ec.lower() <= rf.lower() and rf.upper() <= ec.upper(), (
                        f"OUTWARD ARB COMP FAIL {label} s={seam} b={b} {key}: enc={ec} ref={rf}"
                    )
                    assert eu.lower() <= rf.lower() and rf.upper() <= eu.upper(), (
                        f"OUTWARD ARB UNCOMP FAIL {label} s={seam} b={b} {key}: enc={eu} ref={rf}"
                    )
                    dc = abs(float((enc_c[b][f"{key}_arb"] - rf).mid()))
                    rc = enc_c[b][f"{key}_rad"]
                    n_checks += 2
                    if key == "Z": wZ = max(wZ, dc); max_rZ = max(max_rZ, rc)
                    elif key == "WV": wV = max(wV, dc)
                    else: wL = max(wL, dc)
        print(f"  [PASS] {label:32s} n={n} m={m_open} K={K:3d} ({time.time()-tc:.1f}s): "
              f"max|dZ|={wZ:.2e} max|dWV|={wV:.2e} max|dWL|={wL:.2e} (cert rad_Z={max_rZ:.2e})", flush=True)

    print(f"\n=== 2. Independent Zero-Shared-Code Full-Spectrum Dense Bloch Cross-Check at n = 8 (65,536 levels!) ===", flush=True)
    h_sz = s2.build_sz_basis_bond_op()
    orbs8 = s2.build_bloch_orbits(8)
    bloch8 = {si: s2.compute_exact_spectrum_and_vrung(8, h_sz, sp, orbs8) for si, (_, sp) in enumerate(s4.SEAMS_4)}
    for label, Jp_q, S_H, S_leg, c_v, b1, b2, a_q in [
        ("n=8 Isotropic Jp=1.00 (S_H=40)", Fraction(1, 1),   40, 20, 40,  9, 15, Fraction(115608, 100000)),
        ("n=8 Weak-Rung Jp=0.75 (S_H=80)", Fraction(30, 40), 80, 40, 60, 13, 21, Fraction(105176, 100000)),
    ]:
        t8 = time.time()
        L_op, U_op = certify_open_chain_bounds(5, S_leg, c_v)
        E_lo, E_hi, c_int, r_half = ring_bounds_from_open(8, 5, L_op, U_op)
        K, c1_u64, c2_u64, t1, t2 = build_cheb_coeffs_arb(b1, b2, S_H, c_int, r_half)
        Jp_f = float(Jp_q); a_f = float(a_q)
        max_dz = max_dw = max_rz = max_rw = 0.0
        for seam in range(4):
            raw = run_cpu_job(8, seam, S_leg, c_v, c_int, r_half, 88, K, c1_u64, c2_u64, compress=True)
            enc = reconstruct_enclosure_arb(raw, b1, b2, S_H, Jp_q, a_q, t1, t2, False)
            for b in (b1, b2):
                Z_ref = W_ref = 0.0
                for mult, H_leg, V_trip in bloch8[seam]:
                    ev, vec = eigh(H_leg + np.diag(Jp_f * (V_trip - 6.0)))
                    vt = np.sum((vec.conj() * vec).real * V_trip[:, None], axis=0)
                    w = np.exp(-b * (ev + 8.0 * a_f))
                    Z_ref += mult * float(np.sum(w))
                    W_ref += mult * float(np.sum(w * vt))
                dz = abs(enc[b]["Z_mid"] - Z_ref)
                dw = abs(enc[b]["WV_mid"] - W_ref)
                assert dz <= enc[b]["Z_rad"] + 1e-10 * (1.0 + Z_ref), f"BLOCH Z FAIL s={seam} b={b}: dz={dz} rad={enc[b]['Z_rad']}"
                assert dw <= enc[b]["WV_rad"] + 1e-9 * (1.0 + W_ref), f"BLOCH WV FAIL s={seam} b={b}: dw={dw} rad={enc[b]['WV_rad']}"
                max_dz = max(max_dz, dz); max_dw = max(max_dw, dw)
                max_rz = max(max_rz, enc[b]["Z_rad"]); max_rw = max(max_rw, enc[b]["WV_rad"])
        print(f"  [PASS] {label:32s} K={K:3d} all 4 seams x 2 temps ({time.time()-t8:.1f}s): "
              f"max|dZ|={max_dz:.2e} (cert rad={max_rz:.2e}), max|dWV|={max_dw:.2e} (cert rad={max_rw:.2e})", flush=True)

    print("\n=== 3. Outward-Arb Projected n = 10 Cauchy-Schwarz Radii at ACTUAL Manifest Shift (B2_1, Jp=3/4, b=13,21) ===", flush=True)
    mpath = Path(__file__).resolve().parent.parent / "data" / "phase1_24chord_manifest.json"
    cB2 = next(c for c in json.loads(mpath.read_text())["chords"] if c["id"] == "B2_1")
    a_manifest_q = Fraction(cB2["a0"]) + Fraction(cB2["a1"]) * Fraction(3, 4)
    L_op5, U_op5 = certify_open_chain_bounds(5, 40, 60)
    E_lo10, E_hi10, c10, rh10 = ring_bounds_from_open(10, 5, L_op5, U_op5)
    K10, _, _, t1_10, t2_10 = build_cheb_coeffs_arb(13, 21, 80, c10, rh10)
    flint.ctx.dps = 80
    dE10_q = Fraction(E_lo10, 80) - Fraction(3, 4) * Fraction(30, 40) * 10 + 10 * a_manifest_q
    dE10_a = flint.arb(dE10_q.numerator) / flint.arb(dE10_q.denominator)
    dim10_a = flint.arb(4 ** 10); sq10_a = dim10_a.sqrt()
    inv_Q = flint.arb(1) / flint.arb(1 << 88); inv_63 = flint.arb(1) / flint.arb(1 << 63)
    for b, tail_a, box_key in [(13, t1_10, "boxes_p0_b1"), (21, t2_10, "boxes_p0_b2")]:
        z_hi_q = max(Fraction(box[1]) for box in cB2[box_key]["10"])
        z_hi_a = flint.arb(z_hi_q.numerator) / flint.arb(z_hi_q.denominator)
        pref = (-flint.arb(b) * dE10_a).exp()
        d_col_a = (flint.arb(2 * K10 * K10) * sq10_a * inv_Q
                   + flint.arb(2 * (K10 + 1)) * inv_63
                   + flint.arb(2 * (K10 + 1)) * sq10_a * inv_Q
                   + tail_a)
        c_sq = float((flint.arb(2) * d_col_a * (pref * dim10_a).sqrt()).upper())
        c_qd = float((pref * dim10_a * d_col_a * d_col_a).upper())
        rad_Z = float((flint.arb(2) * d_col_a * (pref * dim10_a * z_hi_a).sqrt()
                       + pref * dim10_a * d_col_a * d_col_a).upper())
        print(f"  n=10 Jp=3/4 a={a_manifest_q} b={b:2d} K={K10:3d} pref={float(pref.upper()):.2e} | "
              f"rad_Z(Z) <= {c_sq:.2e}*sqrt(Z) + {c_qd:.2e} | at manifest Z_hi={float(z_hi_q):.4f}: "
              f"rad_Z <= {rad_Z:.2e}, rad_WV <= {10*rad_Z:.2e} (target: 1e-7 / 1e-6!)", flush=True)

    print(f"\n[ALL PREFLIGHT CHECKS PASSED: {n_checks} Arb (comp+uncomp) checks + 16 n=8 65,536-level Bloch checks in {time.time()-t0:.1f}s]")


if __name__ == "__main__":
    main()
