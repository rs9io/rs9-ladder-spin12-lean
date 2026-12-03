#!/usr/bin/env python3
"""
Phase 1K: Exact Two-Temperature (b1, b2) & Single-Temperature Affine-in-t 4-Seam O-Group
Chord Width & Anchor Schedule Calibration (100% matching Lean D4IntervalFilter + OctahedralTransfer).

Tests BOTH:
  - Sub-band A: strong-rung ray lambda = J_para / J_perp in [0.00, 0.50] <=> J_perp / J_para in [2.00, +infinity)
  - Sub-band B1: J_perp / J_para in [0.95, 2.00] at n_max = 8 (pure diagonal V_trip!)
Prints exact diagnostics (lam0_hi, m0_hi, r_exc, u_L0, relTail, p0, q0, L_min, gap) for every chord.
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh, expm, svd

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")
s10 = importlib.import_module("10_phase1_exact_affine_ray")


def fast_itebd(J_perp, J_para, chi=24):
    """Exact tight iTEBD energy & slope (calls s4.run_itebd_tight, verified < 1e-6!)."""
    if J_para == 0.0:
        return -0.75 * J_perp, -0.75, 0.0
    return s4.run_itebd_tight(J_perp, J_para, chi=chi)


def check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1,
                            Z0_2, W0_2, Z1_2, W1_2, b2,
                            h, a1, n_max, tLo, tHi, side, n_min=4, eps_box=1e-7):
    """
    Exact Lean-matching 2-temperature (b1 <= b2) affine sub-chord checker!
    When b1 == b2, reduces identically to single-temperature!
    Uses exact temp_transfer (u(b1) - 1)^{b2 / b1} <= relTail!
    """
    sb1 = s10.build_affine_sector_bounds(Z0_1, W0_1, Z1_1, W1_1, h, a1, b1, n_min, n_max, tLo, tHi, side)
    r1 = {}
    for sec in range(4):
        cp = s10.affine_ray_cap(sb1[sec], n_max, +1, n_min=n_min, eps_box=eps_box)
        cn = s10.affine_ray_cap(sb1[sec], n_max, -1, n_min=n_min, eps_box=eps_box)
        if cp is None or cn is None:
            return None, f"b1 ray failed sec={sec}"
        r1[sec] = (cp, cn)
    m1_hi = [max(sb1[s][n_max][1], sb1[s][n_max][3]) + eps_box for s in range(4)]

    if abs(b2 - b1) < 1e-12:
        sb2, r2, m2_hi = sb1, r1, m1_hi
    else:
        sb2 = s10.build_affine_sector_bounds(Z0_2, W0_2, Z1_2, W1_2, h, a1, b2, n_min, n_max, tLo, tHi, side)
        r2 = {}
        for sec in range(4):
            cp = s10.affine_ray_cap(sb2[sec], n_max, +1, n_min=n_min, eps_box=eps_box)
            cn = s10.affine_ray_cap(sb2[sec], n_max, -1, n_min=n_min, eps_box=eps_box)
            if cp is None or cn is None:
                return None, f"b2 ray failed sec={sec}"
            r2[sec] = (cp, cn)
        m2_hi = [max(sb2[s][n_max][1], sb2[s][n_max][3]) + eps_box for s in range(4)]

    lam0_hi_1 = r1[0][0]
    best_fail = ""
    for k_mult in range(1, 7):
        n0 = k_mult * n_max
        if 2 * n0 > 128:
            break
        o1_2k = sum(s10.MULTS_4[s] * s10.capped_mass(max(0.0, m1_hi[s]), max(r1[s]) ** n_max, 2 * k_mult) for s in (1, 2, 3))
        o2_2k = sum(s10.MULTS_4[s] * s10.capped_mass(max(0.0, m2_hi[s]), max(r2[s]) ** n_max, 2 * k_mult) for s in (1, 2, 3))
        o2_k  = sum(s10.MULTS_4[s] * s10.capped_mass(max(0.0, m2_hi[s]), max(r2[s]) ** n_max, k_mult)     for s in (1, 2, 3))

        # Binary search highest lo < 1 passing dominant existence capped_mass(m0, lo^n_max, 2k) + o_{2k} < 1
        def best_lo(m0_val, o_val):
            lo_a, lo_b = 0.90, 0.9999995
            if s10.capped_mass(max(0.0, m0_val), lo_a ** n_max, 2 * k_mult) + o_val >= 0.999999:
                return None
            if s10.capped_mass(max(0.0, m0_val), lo_b ** n_max, 2 * k_mult) + o_val < 0.999999:
                return lo_b
            for _ in range(25):
                mid = 0.5 * (lo_a + lo_b)
                if s10.capped_mass(max(0.0, m0_val), mid ** n_max, 2 * k_mult) + o_val < 0.999999:
                    lo_a = mid
                else:
                    lo_b = mid
            return lo_a
        lo1 = best_lo(m1_hi[0], o1_2k)
        lo2 = best_lo(m2_hi[0], o2_2k)
        if lo1 is None or lo2 is None:
            best_fail = f"k={k_mult}: dom fail m1={m1_hi[0]:.4f} m2={m2_hi[0]:.4f} o1={o1_2k:.4f} o2={o2_2k:.4f}"
            continue
        if m1_hi[0] < lo1 ** n_max or m2_hi[0] < lo2 ** n_max:
            continue
        tail1_2n0 = ((m1_hi[0] - lo1 ** n_max) ** (2 * k_mult)) + o1_2k
        u1_2n0 = (lam0_hi_1 ** (2 * n0)) + tail1_2n0
        if u1_2n0 <= 1.0:
            u1_2n0 = 1.0 + 1e-9
        rel_tail = (u1_2n0 - 1.0) ** (b2 / b1)
        tail2_n0 = ((m2_hi[0] - lo2 ** n_max) ** k_mult) + o2_k
        p0 = 1.0 - 1.0 / ((1.0 + tail2_n0 / ((lo2 ** n_max) ** k_mult)) ** 2)
        q0 = 1.0 - 1.0 / ((1.0 + rel_tail) ** 2)
        ok_b, rnd, p_end, q_end = s10.check_lean_bootstrap_fQ(p0, q0, max_rounds=6)
        if ok_b:
            L_min = 2 * n0 * (2 ** rnd)
            b_fin = b2 * (2 ** rnd)
            gap_lo = math.log(20.0) / b_fin
            return {
                "n0": n0, "L0": 2 * n0, "rounds": rnd, "L_min": L_min, "gap": gap_lo,
                "p0": p0, "q0": q0, "u1": u1_2n0, "relTail": rel_tail,
                "lam0_hi_1": lam0_hi_1, "r_exc_2": max(max(r2[s]) for s in (1, 2, 3)),
            }, "ok"
        best_fail = (f"k={k_mult}(L0={2*n0}): lam0_1={lam0_hi_1:.5f} m1={m1_hi[0]:.5f} m2={m2_hi[0]:.5f} "
                     f"u1={u1_2n0:.4f} rT={rel_tail:.4f} p0={p0:.4f} q0={q0:.4f} r_exc2={max(max(r2[s]) for s in (1,2,3)):.4f}")
    return None, best_fail


def main():
    t0 = time.time()
    h_sz = s2.build_sz_basis_bond_op()
    all_blocks = {
        n: {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, s2.build_bloch_orbits(n))
            for sn, sp in s4.SEAMS_4}
        for n in range(4, 9)
    }
    print(f"Built n=4..8 Bloch blocks in {time.time()-t0:.1f}s", flush=True)

    eig_cache = {}
    def get_ZW(n_max, Jp, Jl, b, a_val, is_lam):
        key = (n_max, round(Jp, 8), round(Jl, 8))
        if key not in eig_cache:
            d_out = {}
            for n in range(4, n_max + 1):
                d_out[n] = {}
                for sn, _ in s4.SEAMS_4:
                    blist = []
                    for mult, H_leg, V_trip in all_blocks[n][sn]:
                        v_shift = V_trip - 0.75 * n
                        if Jl == 0.0:
                            blist.append((mult, Jp * v_shift, v_shift, np.zeros_like(v_shift)))
                        else:
                            ev, vec = eigh(Jl * H_leg + np.diag(Jp * v_shift))
                            v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                            l_exp = (ev - Jp * v_exp) / Jl
                            blist.append((mult, ev, v_exp, l_exp))
                    d_out[n][sn] = blist
            eig_cache[key] = d_out
        d_cur = eig_cache[key]
        Z_out = {}; W_out = {}
        for n in range(4, n_max + 1):
            Zs = np.zeros(4); Ws = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = 0.0; W = 0.0
                for mult, ev, v_exp, l_exp in d_cur[n][sn]:
                    w = np.exp(-b * (ev + n * a_val))
                    Z += mult * float(np.sum(w))
                    W += mult * float(np.sum(w * (l_exp if is_lam else v_exp)))
                Zs[si] = Z; Ws[si] = W
            Z_out[n] = Zs; W_out[n] = Ws
        return Z_out, W_out

    def run_chord_test(label, n_max, is_lam, p0, p1, b_pairs, mps_margin=3e-5):
        pm = 0.5 * (p0 + p1)
        Jp_m, Jl_m = (1.0, pm) if is_lam else (pm, 1.0)
        e_m, v_m, l_m = fast_itebd(Jp_m, Jl_m, chi=20)
        slope_m = l_m if is_lam else v_m
        a1 = -slope_m
        a0 = -(e_m - slope_m * pm + mps_margin)
        h = p1 - p0
        Jp0, Jl0 = (1.0, p0) if is_lam else (p0, 1.0)
        Jp1, Jl1 = (1.0, p1) if is_lam else (p1, 1.0)
        last_msg = ""
        for b1, b2 in b_pairs:
            Z0_1, W0_1 = get_ZW(n_max, Jp0, Jl0, b1, a0 + a1 * p0, is_lam)
            Z1_1, W1_1 = get_ZW(n_max, Jp1, Jl1, b1, a0 + a1 * p1, is_lam)
            Z0_2, W0_2 = (Z0_1, W0_1) if b1 == b2 else get_ZW(n_max, Jp0, Jl0, b2, a0 + a1 * p0, is_lam)
            Z1_2, W1_2 = (Z1_1, W1_1) if b1 == b2 else get_ZW(n_max, Jp1, Jl1, b2, a0 + a1 * p1, is_lam)
            rL, mL = check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1, Z0_2, W0_2, Z1_2, W1_2, b2, h, a1, n_max, 0.0, 0.5, 0)
            if rL is None:
                last_msg = f"b=({b1},{b2}) L: {mL}"
                continue
            rR, mR = check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1, Z0_2, W0_2, Z1_2, W1_2, b2, h, a1, n_max, 0.5, 1.0, 1)
            if rR is None:
                last_msg = f"b=({b1},{b2}) R: {mR}"
                continue
            n0_w = max(rL["n0"], rR["n0"])
            rnd_w = max(rL["rounds"], rR["rounds"])
            Lm = max(rL["L_min"], rR["L_min"])
            gap = min(rL["gap"], rR["gap"])
            print(f"  [PASS] {label:22s} n={n_max} h={h:.3f} b=({b1:4.1f},{b2:4.1f}): L0={2*n0_w:2d}, rnd={rnd_w}, L_min={Lm:4d}, gap>{gap:.4f}, p0={max(rL['p0'],rR['p0']):.4f}, q0={max(rL['q0'],rR['q0']):.4f}", flush=True)
            return True
        print(f"  [fail] {label:22s} n={n_max} h={h:.3f} | {last_msg}", flush=True)
        return False

    print("\n=== A. Strong-Rung Ray lambda in [0.00, 0.50] (J_perp in [2.00, +inf)) ===", flush=True)
    for lbl, nm, p0, p1, bp in [
        ("lam [0.00, 0.0625]", 6, 0.0000, 0.0625, [(5, 8), (6, 9), (6, 10)]),
        ("lam [0.00, 0.1000]", 6, 0.0000, 0.1000, [(5, 8), (6, 9), (5, 9)]),
        ("lam [0.00, 0.1250]", 6, 0.0000, 0.1250, [(4, 7), (5, 8), (5, 9)]),
        ("lam [0.25, 0.3125]", 6, 0.2500, 0.3125, [(6, 9), (7, 10)]),
        ("lam [0.25, 0.3500]", 6, 0.2500, 0.3500, [(6, 9), (7, 10)]),
        ("lam [0.4375, 0.50]", 6, 0.4375, 0.5000, [(7, 11), (8, 12)]),
        ("lam [0.40, 0.50]",   8, 0.4000, 0.5000, [(7, 11), (8, 12), (8, 13)]),
        ("lam [0.4375, 0.50]", 8, 0.4375, 0.5000, [(7, 11), (8, 12)]),
    ]:
        run_chord_test(lbl, nm, True, p0, p1, bp)

    print("\n=== B1. Main Band J_perp in [0.95, 2.00] at n_max=8 (PURE DIAGONAL V_trip!) ===", flush=True)
    for lbl, nm, p0, p1, bp in [
        ("Jp [1.80, 2.00]",   8, 1.80, 2.00, [(5, 8), (6, 9), (5, 9)]),
        ("Jp [1.60, 1.80]",   8, 1.60, 1.80, [(5, 9), (6, 10)]),
        ("Jp [1.45, 1.60]",   8, 1.45, 1.60, [(6, 10), (7, 11)]),
        ("Jp [1.30, 1.45]",   8, 1.30, 1.45, [(7, 11), (7, 12)]),
        ("Jp [1.20, 1.30]",   8, 1.20, 1.30, [(7, 12), (8, 13)]),
        ("Jp [1.10, 1.20]",   8, 1.10, 1.20, [(8, 13), (9, 14)]),
        ("Jp [1.05, 1.10]",   8, 1.05, 1.10, [(8, 14), (9, 15)]),
        ("Jp [1.00, 1.05]",   8, 1.00, 1.05, [(9, 15), (10, 16)]),
        ("Jp [0.975, 1.025]", 8, 0.975, 1.025, [(9, 15), (10, 16)]),
        ("Jp [0.95, 1.00]",   8, 0.95, 1.00, [(10, 16), (11, 17)]),
    ]:
        run_chord_test(lbl, nm, False, p0, p1, bp)

    print(f"\n[DONE] Total elapsed: {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
