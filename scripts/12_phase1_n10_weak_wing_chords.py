#!/usr/bin/env python3
"""
Phase 1L: Exact Two-Temperature (b1, b2) Affine-in-t 4-Seam O-Group Chord Calibration
at n_max = 10 (dim = 4^10 = 1,048,576) across the weak-rung & isotropic band J_perp in [0.75, 1.05]!

Uses dense n=4..8 + sparse (|M|<=3, k=28) Lanczos n=9,10 for $0 CPU chord-width planning
(Phase 2 production uses exact 128-bit integer CUDA/C++ Chebyshev traces across ALL M = -n..+n!).
"""
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import diags
from scipy.sparse.linalg import eigsh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")
s6 = importlib.import_module("06_phase1_n10_weak_rung_probe")
s10 = importlib.import_module("10_phase1_exact_affine_ray")
s11 = importlib.import_module("11_phase1_two_temp_full_ray")


def main():
    t0 = time.time()
    h_sz = s2.build_sz_basis_bond_op()
    dense_b = {n: {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, s2.build_bloch_orbits(n))
                   for sn, sp in s4.SEAMS_4} for n in range(4, 9)}
    sp9 = s6.build_sparse_bloch_blocks_M_cap(9, h_sz, M_max=3)
    sp10 = s6.build_sparse_bloch_blocks_M_cap(10, h_sz, M_max=3)
    print(f"Built n=4..8 dense + n=9,10 sparse in {time.time()-t0:.1f}s", flush=True)

    # Precompute spectrum cache per anchor Jp (for n=4..10!)
    spec_cache = {}
    def get_anchor_spec(Jp):
        key = round(Jp, 6)
        if key in spec_cache:
            return spec_cache[key]
        ts = time.time()
        out = {}
        for n in range(4, 9):
            out[n] = {}
            for sn, _ in s4.SEAMS_4:
                blist = []
                for mult, H_leg, V_trip in dense_b[n][sn]:
                    v_shift = V_trip - 0.75 * n
                    ev, vec = eigh(H_leg + np.diag(Jp * v_shift))
                    v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                    blist.append((mult, ev, v_exp))
                out[n][sn] = blist
        for n, spn in [(9, sp9), (10, sp10)]:
            out[n] = {}
            for sn, _ in s4.SEAMS_4:
                blist = []
                for mult, H_leg, V_trip in spn[sn]:
                    d = H_leg.shape[0]
                    v_shift = V_trip - 0.75 * n
                    if d <= 80:
                        ev, vec = eigh(H_leg.toarray() + np.diag(Jp * v_shift))
                    else:
                        H = H_leg + diags(Jp * v_shift, format="csr")
                        kk = min(24, d - 2)
                        ev, vec = eigsh(H, k=kk, which="SA", tol=1e-9, return_eigenvectors=True)
                    v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                    blist.append((mult, ev, v_exp))
                out[n][sn] = blist
        spec_cache[key] = out
        print(f"  [cache] Jp={Jp:.4f} spectra n=4..10 computed in {time.time()-ts:.1f}s", flush=True)
        return out

    def eval_ZW(Jp, b, a_val):
        sp = get_anchor_spec(Jp)
        Z_out = {}; W_out = {}
        for n in range(4, 11):
            Zs = np.zeros(4); Ws = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = W = 0.0
                for mult, ev, v_exp in sp[n][sn]:
                    w = np.exp(-b * (ev + n * a_val))
                    Z += mult * float(np.sum(w))
                    W += mult * float(np.sum(w * v_exp))
                Zs[si] = Z; Ws[si] = W
            Z_out[n] = Zs; W_out[n] = Ws
        return Z_out, W_out

    def test_n10_chord(label, p0, p1, b_pairs, mps_margin=3e-5):
        pm = 0.5 * (p0 + p1)
        e_m, v_m, _ = s4.run_itebd_tight(pm, 1.0, chi=28)
        a1 = -v_m
        a0 = -(e_m - v_m * pm + mps_margin)
        h = p1 - p0
        last_msg = ""
        for b1, b2 in b_pairs:
            Z0_1, W0_1 = eval_ZW(p0, b1, a0 + a1 * p0)
            Z1_1, W1_1 = eval_ZW(p1, b1, a0 + a1 * p1)
            Z0_2, W0_2 = eval_ZW(p0, b2, a0 + a1 * p0)
            Z1_2, W1_2 = eval_ZW(p1, b2, a0 + a1 * p1)
            rL, mL = s11.check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1, Z0_2, W0_2, Z1_2, W1_2, b2, h, a1, 10, 0.0, 0.5, 0)
            if rL is None:
                last_msg = f"b=({b1},{b2}) L: {mL}"
                continue
            rR, mR = s11.check_subchord_two_temp(Z0_1, W0_1, Z1_1, W1_1, b1, Z0_2, W0_2, Z1_2, W1_2, b2, h, a1, 10, 0.5, 1.0, 1)
            if rR is None:
                last_msg = f"b=({b1},{b2}) R: {mR}"
                continue
            n0_w = max(rL["n0"], rR["n0"])
            rnd_w = max(rL["rounds"], rR["rounds"])
            Lm = max(rL["L_min"], rR["L_min"])
            gap = min(rL["gap"], rR["gap"])
            print(f"  [PASS] {label:20s} n=10 h={h:.3f} b=({b1:4.1f},{b2:4.1f}): L0={2*n0_w:2d}, rnd={rnd_w}, L_min={Lm:4d}, gap>{gap:.4f}, p0={max(rL['p0'],rR['p0']):.4f}, q0={max(rL['q0'],rR['q0']):.4f}", flush=True)
            return True
        print(f"  [fail] {label:20s} n=10 h={h:.3f} | {last_msg}", flush=True)
        return False

    print("\n=== n_max = 10 Two-Temp Affine Chords across Weak-Rung & Isotropic [0.75, 1.05] ===", flush=True)
    for lbl, p0, p1, bp in [
        ("Jp [1.00, 1.05]",  1.00, 1.05, [(8, 13), (9, 14), (9, 15)]),
        ("Jp [0.95, 1.00]",  0.95, 1.00, [(9, 14), (9, 15), (10, 16)]),
        ("Jp [0.90, 0.95]",  0.90, 0.95, [(9, 15), (10, 16), (11, 17)]),
        ("Jp [0.85, 0.90]",  0.85, 0.90, [(10, 16), (11, 17), (12, 18)]),
        ("Jp [0.80, 0.85]",  0.80, 0.85, [(11, 18), (12, 19), (13, 20)]),
        ("Jp [0.75, 0.80]",  0.75, 0.80, [(12, 19), (13, 20), (14, 22)]),
        ("Jp [0.775, 0.80]", 0.775, 0.80, [(12, 19), (13, 20), (14, 22)]),
        ("Jp [0.75, 0.775]", 0.75, 0.775, [(13, 21), (14, 22), (15, 23)]),
    ]:
        test_n10_chord(lbl, p0, p1, bp)

    print(f"\n[DONE] Total elapsed: {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
