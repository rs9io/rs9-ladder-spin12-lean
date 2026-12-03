#!/usr/bin/env python3
"""
Phase 1N: Find the EXACT lower limit of n_max = 8 (dim = 65,536, $0 CPU!)
using exact two-temperature (b1, b2) affine chords on J_perp in [0.75, 0.95]!
"""
import time, sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")
s11 = importlib.import_module("11_phase1_two_temp_full_ray")


def main():
    t0 = time.time()
    h_sz = s2.build_sz_basis_bond_op()
    all_blocks = {n: {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, s2.build_bloch_orbits(n))
                      for sn, sp in s4.SEAMS_4} for n in range(4, 9)}
    eig_cache = {}
    def get_ZW(Jp, b, a_val):
        key = round(Jp, 6)
        if key not in eig_cache:
            d_out = {}
            for n in range(4, 9):
                d_out[n] = {}
                for sn, _ in s4.SEAMS_4:
                    blist = []
                    for mult, H_leg, V_trip in all_blocks[n][sn]:
                        v_shift = V_trip - 0.75 * n
                        ev, vec = eigh(H_leg + np.diag(Jp * v_shift))
                        v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                        blist.append((mult, ev, v_exp))
                    d_out[n][sn] = blist
            eig_cache[key] = d_out
        d_cur = eig_cache[key]
        Z_out = {}; W_out = {}
        for n in range(4, 9):
            Zs = np.zeros(4); Ws = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = W = 0.0
                for mult, ev, v_exp in d_cur[n][sn]:
                    w = np.exp(-b * (ev + n * a_val))
                    Z += mult * float(np.sum(w))
                    W += mult * float(np.sum(w * v_exp))
                Zs[si] = Z; Ws[si] = W
            Z_out[n] = Zs; W_out[n] = Ws
        return Z_out, W_out

    for lbl, p0, p1, bp in [
        ("Jp [0.90, 0.95]",  0.90, 0.95, [(10, 17), (11, 18), (11, 19)]),
        ("Jp [0.85, 0.90]",  0.85, 0.90, [(11, 18), (12, 19), (12, 20)]),
        ("Jp [0.80, 0.85]",  0.80, 0.85, [(12, 20), (13, 21), (14, 22)]),
        ("Jp [0.825, 0.85]", 0.825, 0.85, [(12, 20), (13, 21), (14, 22)]),
        ("Jp [0.80, 0.825]", 0.80, 0.825, [(13, 21), (14, 22), (14, 23)]),
        ("Jp [0.775, 0.80]", 0.775, 0.80, [(14, 22), (15, 24), (16, 25)]),
    ]:
        pm = 0.5 * (p0 + p1)
        e_m, v_m, _ = s4.run_itebd_tight(pm, 1.0, chi=28)
        a1 = -v_m; a0 = -(e_m - v_m * pm + 3e-5); h = p1 - p0
        passed = False; last_msg = ""
        for b1, b2 in bp:
            Z0_1, W0_1 = get_ZW(p0, b1, a0 + a1 * p0)
            Z1_1, W1_1 = get_ZW(p1, b1, a0 + a1 * p1)
            Z0_2, W0_2 = get_ZW(p0, b2, a0 + a1 * p0)
            Z1_2, W1_2 = get_ZW(p1, b2, a0 + a1 * p1)
            rL, mL = s11.check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1, Z0_2, W0_2, Z1_2, W1_2, b2, h, a1, 8, 0.0, 0.5, 0)
            if rL is None:
                last_msg = f"b=({b1},{b2}) L: {mL}"; continue
            rR, mR = s11.check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1, Z0_2, W0_2, Z1_2, W1_2, b2, h, a1, 8, 0.5, 1.0, 1)
            if rR is None:
                last_msg = f"b=({b1},{b2}) R: {mR}"; continue
            print(f"  [PASS] {lbl:18s} n=8 h={h:.3f} b=({b1:2d},{b2:2d}): L0={max(rL['L0'],rR['L0']):2d}, rnd={max(rL['rounds'],rR['rounds'])}, L_min={max(rL['L_min'],rR['L_min']):4d}, gap>{min(rL['gap'],rR['gap']):.4f}, p0={max(rL['p0'],rR['p0']):.4f}, q0={max(rL['q0'],rR['q0']):.4f}", flush=True)
            passed = True; break
        if not passed:
            print(f"  [fail] {lbl:18s} n=8 h={h:.3f} | {last_msg}", flush=True)
    print(f"[DONE] {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
