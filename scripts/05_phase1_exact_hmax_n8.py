#!/usr/bin/env python3
"""
Phase 1E: Exact Chord-Width Calibration Across the Entire Semi-Infinite Ray
lambda = J_para / J_perp in [0.00, 1.00] (J_perp / J_para in [1.00, +inf))
at n_max = 8 (dim = 65,536, 4-seam O-group), PLUS Weak-Rung Limit Check at n_max = 8!

Uses fast 1-second finite-difference/cached eigenpairs and tests realistic chord widths
h in [0.02, 0.12] to find the MINIMUM anchor count covering ALL of lambda in [0, 1]!
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s3 = importlib.import_module("03_phase1_itebd_and_ray_band")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")


def main():
    t0 = time.time()
    h_sz = s2.build_sz_basis_bond_op()
    all_blocks = {}
    for n in range(4, 9):
        orbs = s2.build_bloch_orbits(n)
        all_blocks[n] = {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, orbs) for sn, sp in s4.SEAMS_4}
    print(f"Built n=4..8 all 4 seams in {time.time()-t0:.2f}s.", flush=True)

    eig_cache = {}
    def get_Z_Zp_4(Jp, Jl, b, a_val, is_lam, a1):
        key = (round(Jp, 6), round(Jl, 6))
        if key not in eig_cache:
            d_out = {}
            for n in range(4, 9):
                d_out[n] = {}
                for sn, _ in s4.SEAMS_4:
                    blist = []
                    for mult, H_leg, V_trip in all_blocks[n][sn]:
                        v_shift = V_trip - 0.75 * n
                        if Jl == 0.0:
                            ev = Jp * v_shift
                            v_exp = v_shift
                            l_exp = np.diag(H_leg).real
                            blist.append((mult, ev, v_exp, l_exp))
                        else:
                            H = Jl * H_leg + np.diag(Jp * v_shift)
                            ev, vec = eigh(H)
                            v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                            l_exp = (ev - Jp * v_exp) / Jl
                            blist.append((mult, ev, v_exp, l_exp))
                    d_out[n][sn] = blist
            eig_cache[key] = d_out
        d_cur = eig_cache[key]
        Zs_all, Zps_all = {}, {}
        for n in range(4, 9):
            Zs = np.zeros(4); Zps = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = 0.0; W = 0.0
                for mult, ev, v_exp, l_exp in d_cur[n][sn]:
                    w = np.exp(-b * (ev + n * a_val))
                    Z += mult * float(np.sum(w))
                    W += mult * float(np.sum(w * (l_exp if is_lam else v_exp)))
                Zs[si] = Z
                Zps[si] = -b * (W + n * a1 * Z)
            Zs_all[n] = Zs; Zps_all[n] = Zps
        return Zs_all, Zps_all

    # Test a concrete candidate partition covering ALL of lambda in [0, 1]!
    # Strong rung uses hotter b=6..7 (huge gap ~0.7..1.0 -> tiny curvature!),
    # intermediate uses b=8.0, near-isotropic uses b=8.5..9.0!
    print("\n=== Testing Candidate Chords Across ENTIRE Semi-Infinite Ray lambda in [0, 1] (n_max=8, 4-Seam O) ===")
    chords = [
        ("lam [0.00, 0.12]", True,  0.00, 0.12, 6.0),
        ("lam [0.12, 0.25]", True,  0.12, 0.25, 6.0),
        ("lam [0.25, 0.375]", True, 0.25, 0.375, 6.5),
        ("lam [0.375, 0.50]", True, 0.375, 0.50, 7.0),
        ("lam [0.50, 0.60]", True,  0.50, 0.60, 7.5),
        ("lam [0.60, 0.70]", True,  0.60, 0.70, 8.0),
        ("lam [0.70, 0.78]", True,  0.70, 0.78, 8.0),
        ("lam [0.78, 0.86]", True,  0.78, 0.86, 8.5),
        ("lam [0.86, 0.93]", True,  0.86, 0.93, 8.5),
        ("lam [0.93, 1.00]", True,  0.93, 1.00, 9.0),
        # Weak rung check at n_max=8!
        ("Jp  [0.95, 1.00]", False, 0.95, 1.00, 9.0),
        ("Jp  [0.90, 0.95]", False, 0.90, 0.95, 9.0),
        ("Jp  [0.85, 0.90]", False, 0.85, 0.90, 9.5),
    ]
    n_pass = 0
    for cname, is_lam, p0_c, p1_c, b_c in chords:
        tc = time.time()
        pm = 0.5 * (p0_c + p1_c)
        Jp_m, Jl_m = (1.0, pm) if is_lam else (pm, 1.0)
        e_m, v_m, l_m = s4.run_itebd_tight(Jp_m, Jl_m, chi=24)
        slope_m = l_m if is_lam else v_m
        a1 = -slope_m
        a0 = -(e_m - slope_m * pm + 3e-6)
        h = p1_c - p0_c

        Jp0, Jl0 = (1.0, p0_c) if is_lam else (p0_c, 1.0)
        Jp1, Jl1 = (1.0, p1_c) if is_lam else (p1_c, 1.0)
        Z0_all, Zp0_all = get_Z_Zp_4(Jp0, Jl0, b_c, a0 + a1 * p0_c, is_lam, a1)
        Z1_all, Zp1_all = get_Z_Zp_4(Jp1, Jl1, b_c, a0 + a1 * p1_c, is_lam, a1)

        # Quick midpoint check first (if midpoint passes, find minimal K!)
        best_K = None
        for K in (2, 4, 8, 16):
            all_ok = True
            wn0 = 0; wr = 0; mhw8 = 0.0
            for j in range(K):
                tl, tr = j / K, (j + 1) / K
                sec_sub = {s: {} for s in range(4)}
                eps_sub = {}
                for n in range(4, 9):
                    c_seams = np.zeros(4); hw_seams = np.zeros(4)
                    for si in range(4):
                        z0, zp0 = Z0_all[n][si], Zp0_all[n][si]
                        z1, zp1 = Z1_all[n][si], Zp1_all[n][si]
                        hi_v = max((1.0 - tl) * z0 + tl * z1, (1.0 - tr) * z0 + tr * z1)
                        lo_L0 = min(z0 + zp0 * h * tl, z0 + zp0 * h * tr)
                        lo_L1 = min(z1 - zp1 * h * (1.0 - tl), z1 - zp1 * h * (1.0 - tr))
                        lo_v = max(lo_L0, lo_L1)
                        c_seams[si] = 0.5 * (hi_v + lo_v)
                        hw_seams[si] = 0.5 * (hi_v - lo_v) + 1e-7
                    ms = s4.M_4_INV @ c_seams
                    for s in range(4):
                        sec_sub[s][n] = float(ms[s])
                    eps_sub[n] = float(np.max(hw_seams))
                    if n == 8:
                        mhw8 = max(mhw8, eps_sub[n])
                r_sub = s4.test_closure_4seam(sec_sub, 8, eps_sub, n_min=4)
                if r_sub is None:
                    all_ok = False
                    break
                wn0 = max(wn0, r_sub["n0"])
                wr = max(wr, r_sub["rounds"])
            if all_ok:
                best_K = (K, wn0, wr, mhw8)
                break
        if best_K:
            K, wn0, wr, mhw = best_K
            n_pass += 1
            print(f"  [PASS] {cname:18s} (h={h:.3f}, b={b_c:4.1f}): K={K:2d}, worst n0={wn0:2d}(L={2*wn0:2d}), rnd={wr}, max_hw8={mhw:.5f} ({time.time()-tc:.1f}s)", flush=True)
        else:
            hw_mid = max(0.5 * (0.5*(Z0_all[8][si]+Z1_all[8][si]) - max(Z0_all[8][si]+0.5*h*Zp0_all[8][si], Z1_all[8][si]-0.5*h*Zp1_all[8][si])) for si in range(4))
            print(f"  [fail] {cname:18s} (h={h:.3f}, b={b_c:4.1f}): mid_hw8={hw_mid:.5f} ({time.time()-tc:.1f}s)", flush=True)

    print(f"\nPassed {n_pass}/{len(chords)} chords in {time.time()-t0:.1f}s!")


if __name__ == "__main__":
    main()
