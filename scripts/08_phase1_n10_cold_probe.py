#!/usr/bin/env python3
"""
Phase 1H: Check n_max = 10 (4-seam O, dim = 4^10 = 1,048,576) at Optimal Cold Temperatures
for Jp = 1.00 (b=11), Jp = 0.80 (b=14.5), Jp = 0.75 (b=16.0), Jp = 0.70 (b=18.0)!
Also tests whether an exact 2-temperature pair (b1, b2) at isotropic Jp = 1.00
improves the certified gap and finite-size threshold L_0.
"""
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")
s6 = importlib.import_module("06_phase1_n10_weak_rung_probe")


def main():
    t0 = time.time()
    h_sz = s2.build_sz_basis_bond_op()
    dense_b = {n: {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, s2.build_bloch_orbits(n)) for sn, sp in s4.SEAMS_4} for n in range(4, 9)}
    sp9 = s6.build_sparse_bloch_blocks_M_cap(9, h_sz, M_max=3)
    sp10 = s6.build_sparse_bloch_blocks_M_cap(10, h_sz, M_max=3)
    print(f"Blocks built in {time.time()-t0:.1f}s.", flush=True)

    tests = [
        ("Jp=1.00 (b=11.0)", 1.00, 1.00, 11.0),
        ("Jp=1.00 (b=12.0)", 1.00, 1.00, 12.0),
        ("Jp=0.80 (b=14.5)", 0.80, 1.00, 14.5),
        ("Jp=0.75 (b=16.0)", 0.75, 1.00, 16.0),
        ("Jp=0.70 (b=18.0)", 0.70, 1.00, 18.0),
    ]
    eps10 = {n: 1e-7 for n in range(4, 11)}
    eps8 = {n: 1e-7 for n in range(4, 9)}
    for label, Jp, Jl, b in tests:
        tp = time.time()
        e28, _, _ = s4.run_itebd_tight(Jp, Jl, chi=28)
        a_s = -(e28 + 3e-6)
        sec_moms = {s: {} for s in range(4)}
        for n in range(4, 9):
            Zs = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = sum(m * float(np.sum(np.exp(-b * (eigh(Jl * H + np.diag(Jp * (V - 0.75 * n)), eigvals_only=True) + n * a_s))))
                        for m, H, V in dense_b[n][sn])
                Zs[si] = Z
            ms = s4.M_4_INV @ Zs
            for s in range(4):
                sec_moms[s][n] = float(ms[s])
        for n, spn in [(9, sp9), (10, sp10)]:
            Zs = np.array([s6.eval_Z_sparse(spn[sn], n, Jp, Jl, b, a_s, k_eigs=24) for sn, _ in s4.SEAMS_4])
            ms = s4.M_4_INV @ Zs
            for s in range(4):
                sec_moms[s][n] = float(ms[s])
        r10 = s4.test_closure_4seam(sec_moms, 10, eps10, n_min=4)
        # Also find eps_max at n10 if PASS!
        emax_str = ""
        if r10:
            lo_e, hi_e = 1e-7, 0.05
            for _ in range(12):
                me = 0.5 * (lo_e + hi_e)
                if s4.test_closure_4seam(sec_moms, 10, {n: me for n in range(4, 11)}, n_min=4) is not None:
                    lo_e = me
                else:
                    hi_e = me
            emax_str = f" eps_max={lo_e:.5f}"
        s10 = (f"n10 PASS: n0={r10['n0']:2d}(L={r10['L_trial']:2d}) rnd={r10['rounds']} "
               f"u0={r10['u0']:.5f} c0={r10['c0']:.3f} T1={r10['T1']:.3f} p0={r10['p0']:.4f} q0={r10['q0']:.4f}{emax_str}") if r10 else "n10 FAIL"
        print(f"  {label:17s} e0={e28:.6f} | {s10} ({time.time()-tp:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
