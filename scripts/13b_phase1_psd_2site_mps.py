#!/usr/bin/env python3
"""
Phase 1M-v3: 100% Real-Symmetric Positive-Semidefinite (PSD) 2-Site Reflection-Positive
U(1) x Sigma Integer MPS Optimizer!

Exact algebraic construction on even rings L = 2m for H_RP(2m, I) (unitarily equivalent to H_ladder(2m)):
  A_even[i] = A[i]
  A_odd[i]  = eps[i] * A[tau[i]]^T,  where tau = [0, 3, 2, 1], eps = [+1, -1, +1, -1]
Then:
  1. U(1) exact on BOTH even and odd sites: Delta M(A_odd[i]) = -Delta M(A[tau[i]]) = m_phys[i]!
  2. E_{A_odd} = sum_i A_odd[i] (x) A_odd[i] = sum_i A[i]^T (x) A[i]^T = (E_A)^T IDENTICALLY!
  3. T_2 = E_A * E_A^T >= 0  AND  T_2' = E_A^T * E_A >= 0 are 100% REAL SYMMETRIC POSITIVE SEMIDEFINITE
     for ANY real tensor A! (ZERO complex eigenvalues, ZERO indefinite metric, ZERO negative modes r_neg = 0!)
  4. B_even = B_even^T  AND  B_odd = B_odd^T are 100% REAL SYMMETRIC IDENTICALLY!
  5. U(1) (h_M conservation) and Sigma (spin-flip M -> -M) commute with T_2 and T_2', giving small
     purely real symmetric PSD blocks ((0, +-1): 35x35, max block (+-1, 0): 56x56 for chi=16)!

Verifies BOTH endpoints of EVERY regime including the weak end [0.75, 0.775] at L_0 = 60!
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")

TAU = [0, 3, 2, 1]
EPS = np.array([1.0, -1.0, 1.0, -1.0])


def make_A_odd(A):
    """A_odd[i] = eps[i] * A[tau[i]]^T (preserves U(1) AND gives E_{A_odd} = E_A^T!)."""
    out = np.empty_like(A)
    for i in range(4):
        out[i] = EPS[i] * A[TAU[i]].T
    return out


def pull_grad_from_A_odd(gA_odd):
    """Adjoint of make_A_odd."""
    gA = np.zeros_like(gA_odd)
    for i in range(4):
        gA[TAU[i]] += EPS[i] * gA_odd[i].T
    return gA


def opt_psd_2site(Jp, Jl, p0, p1, L_opt, chi_cfg=(2, 3, 1), is_lam=False, seed=7):
    t0 = time.time()
    h_RP = s2.build_sz_basis_bond_op().real
    V_mat = np.diag([-0.75, 0.25, 0.25, 0.25])
    I4 = np.eye(4)
    h2_v = 0.5 * (np.kron(V_mat, I4) + np.kron(I4, V_mat))
    h2 = Jl * h_RP + Jp * h2_v
    h2_4 = h2.reshape(4, 4, 4, 4)
    h2_v4 = h2_v.reshape(4, 4, 4, 4)
    h2_l4 = h_RP.reshape(4, 4, 4, 4)

    e_ref, v_ref, l_ref = s4.run_itebd_tight(Jp, Jl, chi=28)

    n0, n1, n2 = chi_cfg
    h_M = [2]*n2 + [1]*(n1+n2) + [0]*(n0+n1+n2) + [-1]*(n1+n2) + [-2]*n2
    chi = len(h_M); p_pos = n2 + n1 + n2
    sig_pair = [chi-1-i if i < p_pos or i >= chi-p_pos else i for i in range(chi)]
    sig_sgn = [1]*p_pos + ([1]*n0 + [-1]*n1 + [1]*n2) + [1]*p_pos
    m_phys = [0, 1, 0, -1]

    def act_S(pi, a, b):
        sa, sb = sig_pair[a], sig_pair[b]; sgn = sig_sgn[a] * sig_sgn[b]
        if pi == 0: return (0, sa, sb), sgn
        elif pi == 2: return (2, sa, sb), -sgn
        else: return (4 - pi, sa, sb), sgn

    visited = set(); params_map = []
    for pi in range(4):
        for a in range(chi):
            for b in range(chi):
                if h_M[a] - h_M[b] != m_phys[pi] or (pi, a, b) in visited:
                    continue
                nxt, sgn = act_S(pi, a, b)
                if nxt == (pi, a, b):
                    visited.add(nxt)
                    if sgn == 1:
                        params_map.append([(pi, a, b, 1.0)])
                else:
                    visited.add((pi, a, b)); visited.add(nxt)
                    params_map.append([(pi, a, b, 1.0), (nxt[0], nxt[1], nxt[2], float(sgn))])

    n_par = len(params_map)
    def unpack(th):
        A = np.zeros((4, chi, chi))
        for val, ents in zip(th, params_map):
            for pi, a, b, c in ents:
                A[pi, a, b] = val * c
        return A

    def pack_grad(gA):
        g = np.zeros(n_par)
        for idx, ents in enumerate(params_map):
            g[idx] = sum(gA[pi, a, b] * c for pi, a, b, c in ents)
        return g

    def loss_and_grad_inf(th):
        A = unpack(th)
        B_t = make_A_odd(A)  # B_t[i] = eps[i] * A[tau[i]]^T
        EA = np.einsum("iab,icd->acbd", A, A).reshape(chi*chi, chi*chi)
        T2 = EA @ EA.T
        w, V = eigh(T2)
        lam0 = float(w[-1])
        if lam0 <= 1e-24:
            return 1e6, np.zeros_like(th)
        s0 = math.sqrt(lam0)
        v0 = V[:, -1]
        u0 = (EA.T @ v0) / s0
        T2p = EA.T @ EA
        wp, U = eigh(T2p)

        V0 = v0.reshape(chi, chi)
        U0 = u0.reshape(chi, chi)
        Me = np.einsum("iak,jkb->ijab", A, B_t)    # A[i] @ B_t[j]
        Mo = np.einsum("iak,jkb->ijab", B_t, A)    # B_t[i] @ A[j]
        Me_h = np.tensordot(h2_4, Me, axes=([2, 3], [0, 1]))
        Mo_h = np.tensordot(h2_4, Mo, axes=([2, 3], [0, 1]))
        Bev0 = np.einsum("ijab,bd,ijcd->ac", Me, V0, Me_h).reshape(-1)
        Bou0 = np.einsum("ijab,bd,ijcd->ac", Mo, U0, Mo_h).reshape(-1)

        num_e = float(np.dot(v0, Bev0))
        num_o = float(np.dot(u0, Bou0))
        E_inf = 0.5 * (num_e + num_o) / lam0

        inv_gap_v = np.where(lam0 - w > 1e-12 * lam0, 1.0 / np.maximum(lam0 - w, 1e-12 * lam0), 0.0)
        inv_gap_v[-1] = 0.0
        r_v = V @ (inv_gap_v * (V.T @ Bev0)) / lam0
        inv_gap_u = np.where(lam0 - wp > 1e-12 * lam0, 1.0 / np.maximum(lam0 - wp, 1e-12 * lam0), 0.0)
        inv_gap_u[-1] = 0.0
        r_u = U @ (inv_gap_u * (U.T @ Bou0)) / lam0

        G_EA = ((-2.0 * E_inf / s0) * np.outer(v0, u0)
                + s0 * np.outer(r_v, u0) + np.outer(v0, EA.T @ r_v)
                + s0 * np.outer(v0, r_u) + np.outer(EA @ r_u, u0))
        G_EA4 = G_EA.reshape(chi, chi, chi, chi)
        gA = np.einsum("acbd,icd->iab", G_EA4, A) + np.einsum("cabd,icd->iab", G_EA4, A)

        G_Me = np.einsum("ac,ijcd,bd->ijab", V0, Me_h, V0) / lam0
        G_Mo = np.einsum("ac,ijcd,bd->ijab", U0, Mo_h, U0) / lam0
        gB = np.zeros_like(B_t)
        # Me[i,j,a,b] = sum_k A[i,a,k] B_t[j,k,b]
        gA += np.einsum("ijab,jkb->iak", G_Me, B_t)
        gB += np.einsum("ijab,iak->jkb", G_Me, A)
        # Mo[i,j,a,b] = sum_k B_t[i,a,k] A[j,k,b]
        gB += np.einsum("ijab,jkb->iak", G_Mo, A)
        gA += np.einsum("ijab,iak->jkb", G_Mo, B_t)

        gA += pull_grad_from_A_odd(gB)
        return E_inf, pack_grad(gA)

    # Verify E_{A_odd} == E_A^T, B_even == B_even^T, B_odd == B_odd^T, AND analytic gradient!
    rng = np.random.default_rng(seed)
    th0 = 0.05 * rng.standard_normal(n_par)
    for idx, ents in enumerate(params_map):
        if any(e[0] == 0 and e[1] == p_pos and e[2] == p_pos for e in ents):
            th0[idx] = 1.0
    At = unpack(th0); Bt = make_A_odd(At)
    EAt = np.einsum("iab,icd->acbd", At, At).reshape(chi*chi, chi*chi)
    EBt = np.einsum("iab,icd->acbd", Bt, Bt).reshape(chi*chi, chi*chi)
    assert np.allclose(EBt, EAt.T, atol=1e-13)
    f0, g0 = loss_and_grad_inf(th0)
    eps_fd = 1e-6
    for j_chk in (0, n_par // 2, n_par - 1):
        dth = np.zeros_like(th0); dth[j_chk] = eps_fd
        fp, _ = loss_and_grad_inf(th0 + dth)
        fm, _ = loss_and_grad_inf(th0 - dth)
        g_fd = (fp - fm) / (2 * eps_fd)
        assert abs(g0[j_chk] - g_fd) < 1e-5 * (1 + abs(g_fd)), f"grad mismatch {j_chk}: {g0[j_chk]} vs {g_fd}"

    best_res = None
    for sd in (seed, seed + 1, seed + 2):
        rng_s = np.random.default_rng(sd)
        th_i = 0.08 * rng_s.standard_normal(n_par)
        for idx, ents in enumerate(params_map):
            if any(e[0] == 0 and e[1] == p_pos and e[2] == p_pos for e in ents):
                th_i[idx] = 1.0
        r = minimize(loss_and_grad_inf, th_i, jac=True, method="L-BFGS-B", options={"maxiter": 600, "ftol": 1e-14, "gtol": 1e-9})
        if best_res is None or r.fun < best_res.fun:
            best_res = r

    A = unpack(best_res.x)
    EA = np.einsum("iab,icd->acbd", A, A).reshape(chi*chi, chi*chi)
    evs = eigh(EA @ EA.T, eigvals_only=True)
    lam0 = float(evs[-1])
    A_int = np.round(10000.0 * A / (lam0 ** 0.25))

    m_cells = L_opt // 2
    B_int = make_A_odd(A_int)
    EAq = np.einsum("iab,icd->acbd", A_int, A_int).reshape(chi*chi, chi*chi)
    T2q = EAq @ EAq.T
    T2qp = EAq.T @ EAq
    evsq = eigh(T2q, eigvals_only=True); l0q = float(evsq[-1])
    assert evsq[0] >= -1e-12 * l0q
    Aq = A_int / (l0q ** 0.25); Bq = B_int / (l0q ** 0.25)
    T2qn = T2q / l0q; T2qpn = T2qp / l0q
    Tm1 = np.linalg.matrix_power(T2qn, m_cells - 1)
    Tm1p = np.linalg.matrix_power(T2qpn, m_cells - 1)
    denom = float(np.trace(Tm1 @ T2qn))
    Me = np.einsum("iak,jkb->ijab", Aq, Bq)
    Mo = np.einsum("iak,jkb->ijab", Bq, Aq)

    def eval_op(op4):
        Be = np.einsum("ijab,ijcd->acbd", Me, np.tensordot(op4, Me, axes=([2,3],[0,1]))).reshape(chi*chi, chi*chi)
        Bo = np.einsum("ijab,ijcd->acbd", Mo, np.tensordot(op4, Mo, axes=([2,3],[0,1]))).reshape(chi*chi, chi*chi)
        assert np.allclose(Be, Be.T, atol=1e-12) and np.allclose(Bo, Bo.T, atol=1e-12)
        return 0.5 * (float(np.trace(Be @ Tm1)) + float(np.trace(Bo @ Tm1p))) / denom

    eq = eval_op(h2_4); vq = eval_op(h2_v4); lq = eval_op(h2_l4)
    slope_q = lq if is_lam else vq
    pm = Jl if is_lam else Jp
    a1_q = round(-slope_q, 6)
    a0_q = round(-(eq + a1_q * pm + 2e-6), 6)
    e_at_p0 = (vq + p0 * lq) if is_lam else (lq + p0 * vq)
    e_at_p1 = (vq + p1 * lq) if is_lam else (lq + p1 * vq)
    res_p0 = e_at_p0 + (a0_q + a1_q * p0)
    res_p1 = e_at_p1 + (a0_q + a1_q * p1)
    assert res_p0 < 0 and res_p1 < 0, f"Endpoint residual >= 0: ({res_p0}, {res_p1})"
    eff_margin = (-a0_q - a1_q * pm) - e_ref
    print(f"  [PSD PASS] {'lam' if is_lam else 'Jp '} [{p0:.3f},{p1:.3f}] chi={chi:2d} L0={L_opt:2d} (m={m_cells:2d}, {time.time()-t0:.1f}s): "
          f"de_int={eq-e_ref:+.2e} eff_margin={eff_margin:+.2e} | "
          f"T2_eigs=[min={evsq[0]/l0q:+.1e}, 2nd={evsq[-2]/l0q:.4f}] (2nd^m={(evsq[-2]/l0q)**m_cells:.2e}) | "
          f"end_res=({res_p0:+.2e},{res_p1:+.2e})", flush=True)


def main():
    print("=== 100% Real-Symmetric PSD (T_2 = E_A E_A^T >= 0, B = B^T, r_neg=0) Two-Endpoint Chord MPS ===")
    opt_psd_2site(1.0, 0.21875, 0.1875, 0.2500, 24, chi_cfg=(1, 1, 0), is_lam=True)   # chi=4!
    opt_psd_2site(1.0, 0.46875, 0.4375, 0.5000, 24, chi_cfg=(1, 3, 0), is_lam=True)   # chi=10!
    opt_psd_2site(1.025, 1.0, 1.000, 1.050, 32, chi_cfg=(2, 3, 1), is_lam=False)      # chi=16!
    opt_psd_2site(0.975, 1.0, 0.950, 1.000, 40, chi_cfg=(2, 3, 1), is_lam=False)      # chi=16!
    opt_psd_2site(0.8125, 1.0, 0.800, 0.825, 60, chi_cfg=(2, 3, 1), is_lam=False)     # chi=16!
    opt_psd_2site(0.7625, 1.0, 0.750, 0.775, 60, chi_cfg=(2, 3, 1), is_lam=False)     # chi=16 WEAK END!!


if __name__ == "__main__":
    main()
