#!/usr/bin/env python3
"""
Phase 1F: Sparse (M, P_leg, k) Lanczos Feasibility Probe for n_max = 10
(dim = 4^10 = 1,048,576 — 4.5x smaller than spin-1 3^14 = 4,782,969!)
at J_perp / J_para in {1.00, 0.80, 0.70, 0.60, 0.50}!

Note: This is a $0 CPU Phase 1 feasibility probe (sparse Lanczos in |M|<=4 sectors
with exact n=4..8 dense); Phase 2 production certification uses exact 128-bit integer
Chebyshev traces (ZERO Lanczos truncation) + independent dense Bloch cross-checks!
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s3 = importlib.import_module("03_phase1_itebd_and_ray_band")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")


def build_sparse_bloch_blocks_M_cap(n, h_sz, M_max=3):
    """
    Build sparse CSR (M, par, k) blocks for |M| <= M_max across all 4 O-seams {I, Rz, R4, R3}.
    Returns dict: seam_name -> list of (mult_M, H_leg_csr, V_trip_diag).
    """
    dim = 4**n
    states = np.arange(dim, dtype=np.int64)
    sz_lut = np.array([0, 1, 0, -1], dtype=np.int8)
    tr_lut = np.array([0, 1, 1, 1], dtype=np.int8)
    M_arr = np.zeros(dim, dtype=np.int8)
    ntrip_arr = np.zeros(dim, dtype=np.int8)
    tmp = states.copy()
    for _ in range(n):
        d = tmp & 3
        M_arr += sz_lut[d]
        ntrip_arr += tr_lut[d]
        tmp >>= 2
    par_arr = (n - ntrip_arr) & 1

    mask = dim - 1
    shift_r = 2 * (n - 1)
    visited = np.zeros(dim, dtype=np.bool_)
    sectors = {}
    state_to_orbit = np.full(dim, -1, dtype=np.int32)
    state_to_shift = np.zeros(dim, dtype=np.int8)

    for M in range(0, min(M_max, n) + 1):
        for par in (0, 1):
            idxs = np.nonzero((M_arr == M) & (par_arr == par))[0]
            if len(idxs) == 0:
                continue
            orbs = []
            for s in idxs:
                s = int(s)
                if visited[s]:
                    continue
                oid = len(orbs)
                cur = s
                per = 0
                while not visited[cur]:
                    visited[cur] = True
                    state_to_orbit[cur] = oid
                    state_to_shift[cur] = per
                    cur = ((cur << 2) & mask) | (cur >> shift_r)
                    per += 1
                orbs.append((s, per, int(ntrip_arr[s])))
            sectors[(M, par)] = orbs

    # Build sparse transitions per seam
    out = {}
    for sn, (theta, _) in s4.SEAMS_4:
        hb = s2.make_peierls_bond(h_sz, n, theta, False)
        trans = {}
        for r in range(16):
            ra, rb = divmod(r, 4)
            for c in range(16):
                ca, cb = divmod(c, 4)
                if abs(hb[r, c]) > 1e-14:
                    trans.setdefault((ca, cb), []).append((ra, rb, hb[r, c]))

        blocks = []
        for (M, par), orbs in sectors.items():
            mult_M = 1 if M == 0 else 2
            # Precompute edges for this sector
            orb_edges = []
            for oid, (s, per, ntrip) in enumerate(orbs):
                edges = {}
                for j in range(n):
                    j_next = (j + 1) % n
                    sh_a = 2 * (n - 1 - j)
                    sh_b = 2 * (n - 1 - j_next)
                    ca = (s >> sh_a) & 3
                    cb = (s >> sh_b) & 3
                    tlist = trans.get((ca, cb))
                    if not tlist:
                        continue
                    base = s ^ (ca << sh_a) ^ (cb << sh_b)
                    for ra, rb, val in tlist:
                        s2_st = base | (ra << sh_a) | (rb << sh_b)
                        oid2 = int(state_to_orbit[s2_st])
                        sh2 = int(state_to_shift[s2_st])
                        key = (oid2, sh2)
                        edges[key] = edges.get(key, 0.0 + 0.0j) + val
                orb_edges.append(edges)

            for k in range(n):
                omega = np.exp(-2j * math.pi * k / n)
                valid = [oid for oid, (_, per, _) in enumerate(orbs) if (k * per) % n == 0]
                if not valid:
                    continue
                d = len(valid)
                pos = {oid: i for i, oid in enumerate(valid)}
                pows = [omega ** sh for sh in range(n)]
                rows = []; cols = []; vals = []
                V_trip = np.zeros(d, dtype=np.float64)
                for i_col, oid in enumerate(valid):
                    _, per_c, ntrip_c = orbs[oid]
                    V_trip[i_col] = float(ntrip_c)
                    for (oid2, sh2), val in orb_edges[oid].items():
                        i_row = pos.get(oid2)
                        if i_row is None:
                            continue
                        _, per_r, _ = orbs[oid2]
                        rows.append(i_row)
                        cols.append(i_col)
                        vals.append(val * math.sqrt(per_c / per_r) * pows[sh2])
                H_csr = csr_matrix((vals, (rows, cols)), shape=(d, d), dtype=np.complex128)
                blocks.append((mult_M, H_csr, V_trip))
        out[sn] = blocks
    return out


def eval_Z_sparse(blocks, n, Jp, Jl, b, a_val, k_eigs=24):
    """Evaluate thermal trace via Lanczos (dense for d <= 80, sparse eigsh for d > 80)."""
    Z = 0.0
    for mult, H_leg, V_trip in blocks:
        d = H_leg.shape[0]
        v_shift = Jp * (V_trip - 0.75 * n)
        if d <= 80:
            H = Jl * H_leg.toarray() + np.diag(v_shift)
            ev = eigh(H, eigvals_only=True)
        else:
            from scipy.sparse import diags
            H = Jl * H_leg + diags(v_shift, format="csr")
            kk = min(k_eigs, d - 2)
            ev = eigsh(H, k=kk, which="SA", tol=1e-9, return_eigenvectors=False)
        Z += mult * float(np.sum(np.exp(-b * (ev + n * a_val))))
    return Z


def main():
    t0 = time.time()
    h_sz = s2.build_sz_basis_bond_op()
    print("=== Building n=4..8 Dense + n=9,10 Sparse (|M|<=3) 4-Seam O-Group Blocks ===", flush=True)
    dense_blocks = {}
    for n in range(4, 9):
        orbs = s2.build_bloch_orbits(n)
        dense_blocks[n] = {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, orbs) for sn, sp in s4.SEAMS_4}
    print(f"  n=4..8 dense built in {time.time()-t0:.2f}s.", flush=True)
    t9 = time.time()
    sp9 = build_sparse_bloch_blocks_M_cap(9, h_sz, M_max=3)
    print(f"  n=9 sparse (|M|<=3) built in {time.time()-t9:.2f}s (max blk={max(b[1].shape[0] for b in sp9['I'])}).", flush=True)
    t10 = time.time()
    sp10 = build_sparse_bloch_blocks_M_cap(10, h_sz, M_max=3)
    print(f"  n=10 sparse (|M|<=3) built in {time.time()-t10:.2f}s (max blk={max(b[1].shape[0] for b in sp10['I'])}).", flush=True)

    tests = [
        ("Jp=1.00 (isotropic!)", 1.00, 1.00, 9.0),
        ("Jp=1.00 (b=10.0)",     1.00, 1.00, 10.0),
        ("Jp=0.80 (weak rung)",  0.80, 1.00, 11.0),
        ("Jp=0.70 (weak rung)",  0.70, 1.00, 12.0),
        ("Jp=0.60 (weak rung)",  0.60, 1.00, 13.0),
        ("Jp=0.50 (weak rung)",  0.50, 1.00, 15.0),
    ]
    eps10 = {n: 1e-7 for n in range(4, 11)}
    eps8 = {n: 1e-7 for n in range(4, 9)}
    for label, Jp, Jl, b in tests:
        tp = time.time()
        e24, v24, l24 = s4.run_itebd_tight(Jp, Jl, chi=28)
        a_s = -(e24 + 3e-6)
        sec_moms = {s: {} for s in range(4)}
        for n in range(4, 9):
            Zs = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = 0.0
                for mult, H_leg, V_trip in dense_blocks[n][sn]:
                    ev = eigh(Jl * H_leg + np.diag(Jp * (V_trip - 0.75 * n)), eigvals_only=True)
                    Z += mult * float(np.sum(np.exp(-b * (ev + n * a_s))))
                Zs[si] = Z
            ms = s4.M_4_INV @ Zs
            for s in range(4):
                sec_moms[s][n] = float(ms[s])
        for n, spn in [(9, sp9), (10, sp10)]:
            Zs = np.array([eval_Z_sparse(spn[sn], n, Jp, Jl, b, a_s, k_eigs=20) for sn, _ in s4.SEAMS_4])
            ms = s4.M_4_INV @ Zs
            for s in range(4):
                sec_moms[s][n] = float(ms[s])
        r8 = s4.test_closure_4seam({s: {n: sec_moms[s][n] for n in range(4, 9)} for s in range(4)}, 8, eps8, n_min=4)
        r10 = s4.test_closure_4seam(sec_moms, 10, eps10, n_min=4)
        s8_str = f"n8 PASS(n0={r8['n0']},L={r8['L_trial']},rnd={r8['rounds']},u0={r8['u0']:.5f})" if r8 else "n8 FAIL"
        s10_str = (f"n10 PASS: n0={r10['n0']:2d}(L={r10['L_trial']:2d}) rnd={r10['rounds']} "
                   f"u0={r10['u0']:.5f} c0={r10['c0']:.3f} T1={r10['T1']:.3f} p0={r10['p0']:.4f} q0={r10['q0']:.4f}") if r10 else "n10 FAIL"
        print(f"  {label:20s} b={b:4.1f} e0={e24:.6f} | {s10_str} | {s8_str} ({time.time()-tp:.1f}s)", flush=True)

    print(f"\n[DONE] in {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
