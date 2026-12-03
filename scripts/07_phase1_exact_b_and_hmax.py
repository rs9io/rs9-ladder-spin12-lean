#!/usr/bin/env python3
"""
Phase 1G: Optimal Temperature b*(J_perp) & Exact Direct-Convexity Chord Width h_max
at n_max = 8 (4-seam O-group, dim = 65,536!) Across:
  - Strong-to-isotropic ray: lambda in [0.00, 1.00] (J_perp in [1.00, +infinity))
  - Weak-rung extension:     J_perp in [0.70, 1.00] (at proper cold temperatures b = 12..20!)

Runs in ~45 seconds total on local CPU ($0.00).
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
    print(f"Built n=4..8 all 4 seams in {time.time()-t0:.2f}s.\n", flush=True)

    eig_cache = {}
    def get_eigs(Jp, Jl, need_deriv=False):
        key = (round(Jp, 6), round(Jl, 6))
        if key in eig_cache and (not need_deriv or eig_cache[key]["has_d"]):
            return eig_cache[key]["data"]
        d_out = {}
        for n in range(4, 9):
            d_out[n] = {}
            for sn, _ in s4.SEAMS_4:
                blist = []
                for mult, H_leg, V_trip in all_blocks[n][sn]:
                    v_shift = V_trip - 0.75 * n
                    if Jl == 0.0:
                        ev = Jp * v_shift
                        blist.append((mult, ev, v_shift, np.diag(H_leg).real))
                    elif not need_deriv:
                        ev = eigh(Jl * H_leg + np.diag(Jp * v_shift), eigvals_only=True)
                        blist.append((mult, ev, None, None))
                    else:
                        ev, vec = eigh(Jl * H_leg + np.diag(Jp * v_shift))
                        v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                        l_exp = (ev - Jp * v_exp) / Jl
                        blist.append((mult, ev, v_exp, l_exp))
                d_out[n][sn] = blist
        eig_cache[key] = {"has_d": need_deriv or (Jl == 0.0), "data": d_out}
        return d_out

    def eval_ZZp(Jp, Jl, b, a_val, is_lam, a1, need_deriv=False):
        d_cur = get_eigs(Jp, Jl, need_deriv=need_deriv)
        Zs_all, Zps_all = {}, {}
        for n in range(4, 9):
            Zs = np.zeros(4); Zps = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = 0.0; W = 0.0
                for mult, ev, v_exp, l_exp in d_cur[n][sn]:
                    w = np.exp(-b * (ev + n * a_val))
                    Z += mult * float(np.sum(w))
                    if need_deriv:
                        W += mult * float(np.sum(w * (l_exp if is_lam else v_exp)))
                Zs[si] = Z
                if need_deriv:
                    Zps[si] = -b * (W + n * a1 * Z)
            Zs_all[n] = Zs; Zps_all[n] = Zps
        return Zs_all, Zps_all

    # 1. Exact point temperature scan across strong -> isotropic -> weak rung at n_max = 8!
    print("=== 1. Optimal b*(Jp, Jl) Scan at n_max = 8 (4-seam O, dim = 65,536) ===", flush=True)
    scan_pts = [
        ("lam=0.00 (Jp=inf)",  1.0,  0.00, [7.5, 8.5, 9.5]),
        ("lam=0.25 (Jp=4.00)", 1.0,  0.25, [7.5, 8.5, 9.5]),
        ("lam=0.50 (Jp=2.00)", 1.0,  0.50, [8.5, 9.5, 10.5]),
        ("lam=0.75 (Jp=1.33)", 1.0,  0.75, [9.5, 10.5, 11.5]),
        ("lam=1.00 (Jp=1.00)", 1.0,  1.00, [10.0, 11.0, 12.0, 13.0]),
        ("Jp=0.90 (lam=1.11)", 0.90, 1.00, [11.0, 12.0, 13.0, 14.0]),
        ("Jp=0.80 (lam=1.25)", 0.80, 1.00, [12.0, 13.5, 15.0, 16.5]),
        ("Jp=0.70 (lam=1.43)", 0.70, 1.00, [14.0, 16.0, 18.0, 20.0]),
        ("Jp=0.60 (lam=1.67)", 0.60, 1.00, [16.0, 19.0, 22.0, 25.0]),
    ]
    eps_pt = {n: 1e-7 for n in range(4, 9)}
    for label, Jp, Jl, bs in scan_pts:
        e24, _, _ = s4.run_itebd_tight(Jp, Jl, chi=28)
        a_s = -(e24 + 3e-6)
        best = None
        for b in bs:
            Zs, _ = eval_ZZp(Jp, Jl, b, a_s, True, 0.0, need_deriv=False)
            moms = {s: {n: float((s4.M_4_INV @ Zs[n])[s]) for n in range(4, 9)} for s in range(4)}
            r = s4.test_closure_4seam(moms, 8, eps_pt, n_min=4)
            if r is not None:
                if best is None or (r["n0"], r["rounds"], r["q0"]) < (best[1]["n0"], best[1]["rounds"], best[1]["q0"]):
                    best = (b, r)
        if best:
            b, r = best
            # Also check maximum tolerable box width eps_max at this optimal b!
            lo_e, hi_e = 1e-7, 0.05
            Zs, _ = eval_ZZp(Jp, Jl, b, a_s, True, 0.0, need_deriv=False)
            moms = {s: {n: float((s4.M_4_INV @ Zs[n])[s]) for n in range(4, 9)} for s in range(4)}
            for _ in range(14):
                me = 0.5 * (lo_e + hi_e)
                if s4.test_closure_4seam(moms, 8, {n: me for n in range(4, 9)}, n_min=4) is not None:
                    lo_e = me
                else:
                    hi_e = me
            print(f"  [PASS] {label:19s} b*={b:4.1f} e0={e24:.6f} | n0={r['n0']:2d}(L={r['L_trial']:2d}) rnd={r['rounds']} "
                  f"u0={r['u0']:.5f} T1={r['T1']:.3f} p0={r['p0']:.4f} q0={r['q0']:.4f} | eps_max={lo_e:.5f}", flush=True)
        else:
            print(f"  [FAIL] {label:19s} e0={e24:.6f} (failed all b in {bs} at n_max=8)", flush=True)

    # 2. Exact Chord Test with Realistic Widths h = 0.04..0.08 at optimal b*!
    print("\n=== 2. Exact Direct-Convexity Chord Width Verification at n_max = 8 ===", flush=True)
    test_chords = [
        ("lam [0.00, 0.06]", True,  0.00, 0.06, 8.5),
        ("lam [0.00, 0.08]", True,  0.00, 0.08, 8.5),
        ("lam [0.46, 0.54]", True,  0.46, 0.54, 9.5),
        ("lam [0.95, 1.00]", True,  0.95, 1.00, 11.0),
        ("lam [0.96, 1.00]", True,  0.96, 1.00, 11.0),
        ("Jp  [0.95, 1.00]", False, 0.95, 1.00, 11.5),
        ("Jp  [0.90, 0.95]", False, 0.90, 0.95, 12.5),
        ("Jp  [0.85, 0.90]", False, 0.85, 0.90, 13.5),
        ("Jp  [0.80, 0.85]", False, 0.80, 0.85, 14.5),
    ]
    for cname, is_lam, p0_c, p1_c, b_c in test_chords:
        pm = 0.5 * (p0_c + p1_c)
        Jp_m, Jl_m = (1.0, pm) if is_lam else (pm, 1.0)
        e_m, v_m, l_m = s4.run_itebd_tight(Jp_m, Jl_m, chi=28)
        slope_m = l_m if is_lam else v_m
        a1 = -slope_m
        a0 = -(e_m - slope_m * pm + 3e-6)
        h = p1_c - p0_c
        Jp0, Jl0 = (1.0, p0_c) if is_lam else (p0_c, 1.0)
        Jp1, Jl1 = (1.0, p1_c) if is_lam else (p1_c, 1.0)
        Z0_all, Zp0_all = eval_ZZp(Jp0, Jl0, b_c, a0 + a1 * p0_c, is_lam, a1, need_deriv=True)
        Z1_all, Zp1_all = eval_ZZp(Jp1, Jl1, b_c, a0 + a1 * p1_c, is_lam, a1, need_deriv=True)

        best_K = None
        for K in (2, 4, 8, 16, 32):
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
            print(f"  [CHORD PASS] {cname:17s} (h={h:.3f}, b={b_c:4.1f}): K={K:2d}, worst n0={wn0:2d}(L={2*wn0:2d}), rnd={wr}, max_hw8={mhw:.5f}", flush=True)
        else:
            hw_mid = max(0.5 * (0.5*(Z0_all[8][si]+Z1_all[8][si]) - max(Z0_all[8][si]+0.5*h*Zp0_all[8][si], Z1_all[8][si]-0.5*h*Zp1_all[8][si])) for si in range(4))
            print(f"  [chord fail] {cname:17s} (h={h:.3f}, b={b_c:4.1f}): mid_hw8={hw_mid:.5f}", flush=True)

    print(f"\n[DONE] Total elapsed: {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
