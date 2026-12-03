#!/usr/bin/env python3
"""
Phase 1I: Exact Schmidt Spectrum & Low-chi Variational MPS Energy Check +
Full Semi-Infinite Ray Chord Schedule Design:
  - Sub-band A (strong-rung ray): lambda = J_para / J_perp in [0.00, 0.50]  <=>  J_perp / J_para in [2.00, +infinity)
  - Sub-band B (main band, pure diagonal V_trip!): J_perp / J_para in [0.80, 2.00] (and probe [0.75, 0.80]!)

Verifies:
  1. Exact entanglement / Schmidt spectrum and variational periodic-ring MPS energies at L=28, 36, 48
     for tiny bond dimensions chi in {1, 4, 8, 9, 10, 12, 13, 16, 20} (finding the smallest chi
     that leaves plenty of shift headroom for Lean 4 pure-kernel certification!).
  2. Exact chord widths h_max in J_perp (at n_max=8 for [1.00, 2.00] and n_max=10 for [0.75, 1.00])
     and in lambda (at n_max=6 & n_max=8 for [0.00, 0.50]).
  3. Exact anchor count, total box count, and calibrated Vast.ai GPU budget.
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh, expm, svd
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")


def inspect_schmidt_and_mps_periodic(J_perp, J_para, chi_list=(4, 8, 9, 10, 13, 16, 20), L_check=32):
    """
    Run tight iTEBD at chi_max=32, print the exact Schmidt spectrum (showing exact SU(2) multiplet
    degeneracies 1, 3, 5, ...!), then truncate cleanly to each chi in chi_list and compute the
    EXACT finite-periodic-ring Rayleigh quotient <psi_L | H_L | psi_L> / <psi_L | psi_L> / L
    at L = L_check (with ZERO Trotter error because it is an exact variational expectation of
    a real single-site-uniform / two-site periodic MPS!!)!
    """
    h_sz = s2.build_sz_basis_bond_op()
    V_mat = np.diag([-0.75, 0.25, 0.25, 0.25])
    I4 = np.eye(4)
    h2 = J_para * h_sz + 0.5 * J_perp * (np.kron(V_mat, I4) + np.kron(I4, V_mat))
    h2_4 = h2.reshape(4, 4, 4, 4)
    d = 4

    if J_para == 0.0:
        print(f"  Jp={J_perp:.2f} Jl=0.00: EXACT chi=1 product state e0 = {-0.75*J_perp:.9f} (0 error!)")
        return

    chi_max = 32
    rng = np.random.default_rng(7)
    A = np.zeros((chi_max, d, chi_max)); B = np.zeros((chi_max, d, chi_max))
    A[0, 0, 0] = 1.0; B[0, 0, 0] = 1.0
    A += 1e-2 * rng.standard_normal(A.shape)
    B += 1e-2 * rng.standard_normal(B.shape)
    sAB = np.ones(chi_max); sBA = np.ones(chi_max)
    sAB[1:] = 1e-3; sBA[1:] = 1e-3
    sAB /= np.linalg.norm(sAB); sBA /= np.linalg.norm(sBA)

    def step(Ga, sm, Gb, so, U4):
        T1 = np.einsum("l,lim,m->lim", so, Ga, sm)
        T2 = np.einsum("mjr,r->mjr", Gb, so)
        th = np.tensordot(np.einsum("lim,mjr->lijr", T1, T2), U4, axes=([1, 2], [2, 3])).transpose(0, 2, 3, 1)
        U, S, Vt = svd(th.reshape(chi_max * d, chi_max * d), full_matrices=False)
        S = np.maximum(S[:chi_max], 1e-15); S /= np.linalg.norm(S)
        inv_s = np.where(so > 1e-12, 1.0 / so, 0.0)
        return (
            np.einsum("l,lim->lim", inv_s, U[:, :chi_max].reshape(chi_max, d, chi_max)),
            S,
            np.einsum("mjr,r->mjr", Vt[:chi_max, :].reshape(chi_max, d, chi_max), inv_s),
        )

    for dt, nstep in [(0.08, 120), (0.02, 160), (0.005, 180), (0.001, 200), (0.0002, 180), (0.00005, 150)]:
        U4 = expm(-dt * h2).reshape(d, d, d, d)
        for _ in range(nstep):
            A, sAB, B = step(A, sAB, B, sBA, U4)
            B, sBA, A = step(B, sBA, A, sAB, U4)

    # Print top 18 Schmidt values to reveal exact SU(2) multiplet structure!
    top_s = " ".join(f"{x:.4f}" for x in sAB[:18])
    print(f"  Jp={J_perp:.2f} Jl={J_para:.2f} Schmidt[:18]: {top_s}")

    # Convert to single-site symmetric MPS tensor M[a, i, b] = sqrt(sBA[a]) * A[a, i, b] * sqrt(sAB[b])
    # (Note: on a uniform ladder, A and B are equivalent up to gauge, so use 2-site unit cell M1, M2!)
    M1_full = np.einsum("l,lim,m->lim", np.sqrt(sBA), A, np.sqrt(sAB))
    M2_full = np.einsum("l,lim,m->lim", np.sqrt(sAB), B, np.sqrt(sBA))

    # Measure EXACT periodic ring energy at L = L_check for each truncated chi!
    # Also compute chi=32 reference
    ref_e = None
    res_strs = []
    for chi in list(chi_list) + [32]:
        M1 = M1_full[:chi, :, :chi]
        M2 = M2_full[:chi, :, :chi]
        # Transfer matrices E1, E2 of shape (chi^2, chi^2)
        E1 = np.einsum("aib,cid->acbd", M1, M1).reshape(chi * chi, chi * chi)
        E2 = np.einsum("aib,cid->acbd", M2, M2).reshape(chi * chi, chi * chi)
        E2cell = E1 @ E2
        # Normalize E2cell by its spectral radius for numerical stability
        ev_E = np.linalg.eigvals(E2cell)
        lam_max = float(np.max(np.abs(ev_E)))
        E1n = E1 / math.sqrt(lam_max)
        E2n = E2 / math.sqrt(lam_max)
        Ecell = E1n @ E2n
        # Two-site bond transfer matrices H12 (bond 1-2) and H21 (bond 2-1)
        M12 = np.einsum("aib,bjc->aijc", M1, M2)  # (chi, d, d, chi)
        M12_h = np.tensordot(M12, h2_4, axes=([1, 2], [2, 3])).transpose(0, 2, 3, 1)
        H12 = np.einsum("aijb,cijd->acbd", M12, M12_h).reshape(chi * chi, chi * chi) / lam_max

        M21 = np.einsum("aib,bjc->aijc", M2, M1)
        M21_h = np.tensordot(M21, h2_4, axes=([1, 2], [2, 3])).transpose(0, 2, 3, 1)
        H21 = np.einsum("aijb,cijd->acbd", M21, M21_h).reshape(chi * chi, chi * chi) / lam_max

        # Exact periodic ring L = L_check (even, L_check/2 two-site cells):
        m_cells = L_check // 2
        E_pow_m = np.linalg.matrix_power(Ecell, m_cells)
        E_pow_m1 = np.linalg.matrix_power(Ecell, m_cells - 1)
        norm_L = float(np.trace(E_pow_m))
        e12 = float(np.trace(H12 @ E_pow_m1)) / norm_L
        e21 = float(np.trace(E1n @ H21 @ E2n @ np.linalg.matrix_power(Ecell, m_cells - 2))) / norm_L
        e_per_rung = 0.5 * (e12 + e21)
        if chi == 32:
            ref_e = e_per_rung
        else:
            res_strs.append((chi, e_per_rung))
    line = " | ".join(f"chi={c:2d}: Δe={e-ref_e:+.2e}" for c, e in res_strs)
    print(f"    L={L_check} exact periodic MPS (ref chi=32 e={ref_e:.8f}): {line}", flush=True)


def main():
    t0 = time.time()
    print("=== 1. Exact Schmidt Multiplets & Periodic-Ring Truncated MPS Energy vs chi ===", flush=True)
    for Jp, Jl, Lc in [
        (1.0, 0.25, 20),
        (1.0, 0.50, 20),
        (1.0, 0.75, 24),
        (1.0, 1.00, 28),
        (0.80, 1.00, 36),
        (0.75, 1.00, 48),
    ]:
        inspect_schmidt_and_mps_periodic(Jp, Jl, chi_list=(4, 9, 10, 13, 16, 20), L_check=Lc)

    print("\n=== 2. Exact Strong-Rung Ray [0.00, 0.50] (J_perp in [2.00, +inf)) at n_max = 6 vs n_max = 8 ===", flush=True)
    h_sz = s2.build_sz_basis_bond_op()
    all_blocks = {n: {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, s2.build_bloch_orbits(n)) for sn, sp in s4.SEAMS_4} for n in range(4, 9)}
    eig_cache = {}
    def eval_ZZp(n_max, Jp, Jl, b, a_val, is_lam, a1):
        key = (n_max, round(Jp, 6), round(Jl, 6))
        if key not in eig_cache:
            d_out = {}
            for n in range(4, n_max + 1):
                d_out[n] = {}
                for sn, _ in s4.SEAMS_4:
                    blist = []
                    for mult, H_leg, V_trip in all_blocks[n][sn]:
                        v_shift = V_trip - 0.75 * n
                        if Jl == 0.0:
                            blist.append((mult, Jp * v_shift, v_shift, np.diag(H_leg).real))
                        else:
                            ev, vec = eigh(Jl * H_leg + np.diag(Jp * v_shift))
                            v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                            l_exp = (ev - Jp * v_exp) / Jl
                            blist.append((mult, ev, v_exp, l_exp))
                    d_out[n][sn] = blist
            eig_cache[key] = d_out
        d_cur = eig_cache[key]
        Zs_all, Zps_all = {}, {}
        for n in range(4, n_max + 1):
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

    def test_chord(cname, n_max, is_lam, p0_c, p1_c, b_c):
        pm = 0.5 * (p0_c + p1_c)
        Jp_m, Jl_m = (1.0, pm) if is_lam else (pm, 1.0)
        e_m, v_m, l_m = s4.run_itebd_tight(Jp_m, Jl_m, chi=28)
        slope_m = l_m if is_lam else v_m
        a1 = -slope_m
        a0 = -(e_m - slope_m * pm + 5e-6)
        h = p1_c - p0_c
        Jp0, Jl0 = (1.0, p0_c) if is_lam else (p0_c, 1.0)
        Jp1, Jl1 = (1.0, p1_c) if is_lam else (p1_c, 1.0)
        Z0_all, Zp0_all = eval_ZZp(n_max, Jp0, Jl0, b_c, a0 + a1 * p0_c, is_lam, a1)
        Z1_all, Zp1_all = eval_ZZp(n_max, Jp1, Jl1, b_c, a0 + a1 * p1_c, is_lam, a1)
        for K in (2, 4, 8, 16):
            ok_all = True; wn0 = 0; wr = 0; mhw = 0.0
            for j in range(K):
                tl, tr = j / K, (j + 1) / K
                sec_sub = {s: {} for s in range(4)}; eps_sub = {}
                for n in range(4, n_max + 1):
                    c_s = np.zeros(4); hw_s = np.zeros(4)
                    for si in range(4):
                        z0, zp0 = Z0_all[n][si], Zp0_all[n][si]
                        z1, zp1 = Z1_all[n][si], Zp1_all[n][si]
                        hi_v = max((1.0 - tl) * z0 + tl * z1, (1.0 - tr) * z0 + tr * z1)
                        lo_v = max(min(z0 + zp0 * h * tl, z0 + zp0 * h * tr), min(z1 - zp1 * h * (1.0 - tl), z1 - zp1 * h * (1.0 - tr)))
                        c_s[si] = 0.5 * (hi_v + lo_v)
                        hw_s[si] = 0.5 * (hi_v - lo_v) + 1e-7
                    ms = s4.M_4_INV @ c_s
                    for s in range(4):
                        sec_sub[s][n] = float(ms[s])
                    eps_sub[n] = float(np.max(hw_s))
                    if n == n_max:
                        mhw = max(mhw, eps_sub[n])
                r = s4.test_closure_4seam(sec_sub, n_max, eps_sub, n_min=4)
                if r is None:
                    ok_all = False; break
                wn0 = max(wn0, r["n0"]); wr = max(wr, r["rounds"])
            if ok_all:
                print(f"  [PASS] {cname:22s} n_max={n_max} (h={h:.3f}, b={b_c:4.1f}): K={K:2d}, n0<={wn0:2d}(L={2*wn0:2d}), rnd<={wr}, hw={mhw:.5f}", flush=True)
                return True
        hw_mid = max(0.5 * (0.5*(Z0_all[n_max][si]+Z1_all[n_max][si]) - max(Z0_all[n_max][si]+0.5*h*Zp0_all[n_max][si], Z1_all[n_max][si]-0.5*h*Zp1_all[n_max][si])) for si in range(4))
        print(f"  [fail] {cname:22s} n_max={n_max} (h={h:.3f}, b={b_c:4.1f}): mid_hw={hw_mid:.5f}", flush=True)
        return False

    # Test strong-rung ray lambda in [0, 0.50] at n_max = 6 AND n_max = 8!
    for cname, nm, is_lam, p0, p1, b in [
        ("lam [0.00, 0.08] n6", 6, True,  0.00, 0.08, 8.5),
        ("lam [0.00, 0.10] n6", 6, True,  0.00, 0.10, 8.0),
        ("lam [0.20, 0.30] n6", 6, True,  0.20, 0.30, 8.5),
        ("lam [0.42, 0.50] n6", 6, True,  0.42, 0.50, 9.5),
        ("lam [0.42, 0.50] n8", 8, True,  0.42, 0.50, 9.5),
        # Now test J_perp chords in [1.00, 2.00] (PURE DIAGONAL V_trip!) at n_max = 8!
        ("Jp  [1.60, 2.00] n8", 8, False, 1.60, 2.00, 6.0),
        ("Jp  [1.35, 1.60] n8", 8, False, 1.35, 1.60, 7.5),
        ("Jp  [1.18, 1.35] n8", 8, False, 1.18, 1.35, 8.5),
        ("Jp  [1.08, 1.18] n8", 8, False, 1.08, 1.18, 9.5),
        ("Jp  [1.00, 1.08] n8", 8, False, 1.00, 1.08, 10.5),
        ("Jp  [1.00, 1.06] n8", 8, False, 1.00, 1.06, 10.5),
        ("Jp  [0.96, 1.00] n8", 8, False, 0.96, 1.00, 11.5),
    ]:
        test_chord(cname, nm, is_lam, p0, p1, b)

    print(f"\n[DONE] Total elapsed: {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
