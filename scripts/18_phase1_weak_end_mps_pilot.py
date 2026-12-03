#!/usr/bin/env python3
"""
Phase 1R: Exact-Rational PSD Block LDL^T Spectral-Envelope
Certificate for the Weak-End [0.75, 0.775] chi=16 2-Site Reflection-Positive Integer MPS!

Demonstrates the EXACT pure-kernel Lean 4 MPS verification architecture on the single hardest
chord in the entire semi-infinite ray (Jp in [3/4, 31/40], chi = 16, L_0 = 60, m_0 = 30):
  1. Optimizes & quantizes A_int (S_Q = 10000) with U(1) x Sigma symmetry and A_odd[i] = eps[i] A[tau[i]]^T.
  2. Saves frozen integer tensor + rational certificate parameters to data/phase1_weak_end_mps_pilot.json.
  3. Decomposes T_2 = E_A E_A^T into exact integer (dM, sigma) blocks (max block size <= 38 x 38!).
  4. Runs 100% EXACT RATIONAL / INTEGER Bareiss LDL^T (ZERO float trust!) proving:
       - lambda_1(T_2) = lambda_1(T_2') >= mu > 0  (exact Rayleigh lower bound on integer v_0)
       - lambda_2(T_2) = lambda_2(T_2') <= lam2_hi < mu  (exact blockwise PSD proof of lam2_hi*I + (C/n0)*v0*v0^T - T_2 >= 0)
       - exact Davis-Kahan overlap sin^2(theta) <= eta^2 on BOTH T_2 (v_0) and T_2' (u_0)
       - exact Tr(B_even(p) T_2^{m-1}) + Tr(B_odd(p) (T_2')^{m-1}) < 0 for ALL m >= 30 (ALL even L >= 60!)
         at BOTH chord endpoints p = 3/4 and p = 31/40!
"""
import json
import math
import time
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")
s13b = importlib.import_module("13b_phase1_psd_2site_mps")


def exact_frac_ldlt_pd(M_frac) -> bool:
    """Exact ZERO-FLOAT Sylvester/LDL^T positive-definiteness proof for a symmetric Fraction matrix."""
    n = len(M_frac)
    if n == 0:
        return True
    A = [[M_frac[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        inv_p = Fraction(1, 1) / piv
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik == 0:
                continue
            fac = aik * inv_p
            row_i = A[i]
            row_k = A[k]
            for j in range(i, n):
                row_i[j] -= fac * row_k[j]
    return True


def exact_int_bareiss_pd(M_int) -> bool:
    """Exact ZERO-FLOAT integer Bareiss fraction-free PD proof (fast for integer matrices!)."""
    n = len(M_int)
    if n == 0:
        return True
    A = [[int(M_int[i][j]) for j in range(n)] for i in range(n)]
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
                val = pk * row_i[j] - aik * row_k[j]
                assert val % prev_p == 0
                val //= prev_p
                row_i[j] = val
                A[j][i] = val
        prev_p = pk
    return True


def build_u1_sigma_blocks(chi_cfg):
    """Build exact orthogonal integer (scaled by 1 or sqrt(2)) basis of (dM, sigma) blocks on chi^2."""
    n0, n1, n2 = chi_cfg
    h_M = [2]*n2 + [1]*(n1+n2) + [0]*(n0+n1+n2) + [-1]*(n1+n2) + [-2]*n2
    chi = len(h_M)
    p_pos = n2 + n1 + n2
    sig_pair = [chi - 1 - i if i < p_pos or i >= chi - p_pos else i for i in range(chi)]
    sig_sgn = [1]*p_pos + ([1]*n0 + [-1]*n1 + [1]*n2) + [1]*p_pos

    # On pair index (a, c) -> idx = a*chi + c:
    # dM(a, c) = h_M[a] - h_M[c], Sigma(a, c) = (sig_pair[a], sig_pair[c]) with sign sig_sgn[a]*sig_sgn[c].
    # Note Sigma maps dM -> -dM! So:
    #   - For dM = 0: Sigma is an involution on the dM=0 subspace, splitting into (0, +) and (0, -)!
    #   - For dM > 0: paired with -dM via Sigma, so T_2 has identical blocks on +dM and -dM!
    blocks = {}
    # 1. dM == 0 split by Sigma = +1, -1 (using exact integer column vectors of squared norm 1 or 2!)
    visited = set()
    plus_vecs = []
    minus_vecs = []
    for a in range(chi):
        for c in range(chi):
            if h_M[a] != h_M[c]:
                continue
            idx = a * chi + c
            if idx in visited:
                continue
            sa, sc = sig_pair[a], sig_pair[c]
            sidx = sa * chi + sc
            sgn = sig_sgn[a] * sig_sgn[c]
            if sidx == idx:
                visited.add(idx)
                if sgn == 1:
                    plus_vecs.append([(idx, 1)])
                else:
                    minus_vecs.append([(idx, 1)])
            else:
                visited.add(idx)
                visited.add(sidx)
                plus_vecs.append([(idx, 1), (sidx, sgn)])
                minus_vecs.append([(idx, 1), (sidx, -sgn)])
    blocks[(0, +1)] = plus_vecs
    blocks[(0, -1)] = minus_vecs

    # 2. dM != 0 (each dM > 0 has an identical twin at -dM by Sigma symmetry; include all dM != 0 directly!)
    for dM in sorted({h_M[a] - h_M[c] for a in range(chi) for c in range(chi) if h_M[a] != h_M[c]}):
        vecs = []
        for a in range(chi):
            for c in range(chi):
                if h_M[a] - h_M[c] == dM:
                    vecs.append([(a * chi + c, 1)])
        blocks[(dM, 0)] = vecs

    # Sanity check: total basis dimension == chi^2!
    assert sum(len(v) for v in blocks.values()) == chi * chi
    return h_M, sig_pair, sig_sgn, blocks


def main():
    t0 = time.time()
    Jp_mid, Jl = 0.7625, 1.0
    p0_q, p1_q = Fraction(3, 4), Fraction(31, 40)
    chi_cfg = (2, 3, 1)
    L0 = 60
    m0 = L0 // 2

    # 1. Optimize weak-end [0.75, 0.775] chi=16 PSD 2-site MPS (reusing exact logic of 13b)
    print("=== 1. Optimizing weak-end [0.75, 0.775] chi=16 PSD 2-site integer MPS ===", flush=True)
    h_RP = s2.build_sz_basis_bond_op().real
    h2_leg_int = np.round(2.0 * h_RP).astype(np.int64)  # exact integer 2*h_RP!
    assert np.allclose(h2_leg_int, 2.0 * h_RP, atol=1e-13)
    # 4 * V_mat = diag(-3, +1, +1, +1) -> 8 * h2_v = diag(4*(V_i + V_j)) exact integer!
    v4 = [-3, 1, 1, 1]
    h8_v_int = np.diag([v4[i] + v4[j] for i in range(4) for j in range(4)]).astype(np.int64)

    V_mat = np.diag([-0.75, 0.25, 0.25, 0.25])
    I4 = np.eye(4)
    h2_v = 0.5 * (np.kron(V_mat, I4) + np.kron(I4, V_mat))
    h2 = Jl * h_RP + Jp_mid * h2_v
    h2_4 = h2.reshape(4, 4, 4, 4)

    n0, n1, n2 = chi_cfg
    h_M, sig_pair, sig_sgn, blocks = build_u1_sigma_blocks(chi_cfg)
    chi = len(h_M)
    p_pos = n2 + n1 + n2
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
        A = unpack(th); B_t = s13b.make_A_odd(A)
        EA = np.einsum("iab,icd->acbd", A, A).reshape(chi*chi, chi*chi)
        T2 = EA @ EA.T
        w, V = eigh(T2); lam0 = float(w[-1])
        if lam0 <= 1e-24: return 1e6, np.zeros_like(th)
        s0 = math.sqrt(lam0); v0 = V[:, -1]; u0 = (EA.T @ v0) / s0
        wp, U = eigh(EA.T @ EA)
        V0 = v0.reshape(chi, chi); U0 = u0.reshape(chi, chi)
        Me = np.einsum("iak,jkb->ijab", A, B_t); Mo = np.einsum("iak,jkb->ijab", B_t, A)
        Me_h = np.tensordot(h2_4, Me, axes=([2, 3], [0, 1]))
        Mo_h = np.tensordot(h2_4, Mo, axes=([2, 3], [0, 1]))
        Bev0 = np.einsum("ijab,bd,ijcd->ac", Me, V0, Me_h).reshape(-1)
        Bou0 = np.einsum("ijab,bd,ijcd->ac", Mo, U0, Mo_h).reshape(-1)
        E_inf = 0.5 * (float(np.dot(v0, Bev0)) + float(np.dot(u0, Bou0))) / lam0
        igv = np.where(lam0 - w > 1e-12 * lam0, 1.0 / np.maximum(lam0 - w, 1e-12 * lam0), 0.0); igv[-1] = 0.0
        r_v = V @ (igv * (V.T @ Bev0)) / lam0
        igu = np.where(lam0 - wp > 1e-12 * lam0, 1.0 / np.maximum(lam0 - wp, 1e-12 * lam0), 0.0); igu[-1] = 0.0
        r_u = U @ (igu * (U.T @ Bou0)) / lam0
        G_EA = ((-2.0 * E_inf / s0) * np.outer(v0, u0)
                + s0 * np.outer(r_v, u0) + np.outer(v0, EA.T @ r_v)
                + s0 * np.outer(v0, r_u) + np.outer(EA @ r_u, u0))
        G_EA4 = G_EA.reshape(chi, chi, chi, chi)
        gA = np.einsum("acbd,icd->iab", G_EA4, A) + np.einsum("cabd,icd->iab", G_EA4, A)
        G_Me = np.einsum("ac,ijcd,bd->ijab", V0, Me_h, V0) / lam0
        G_Mo = np.einsum("ac,ijcd,bd->ijab", U0, Mo_h, U0) / lam0
        gB = np.zeros_like(B_t)
        gA += np.einsum("ijab,jkb->iak", G_Me, B_t); gB += np.einsum("ijab,iak->jkb", G_Me, A)
        gB += np.einsum("ijab,jkb->iak", G_Mo, A); gA += np.einsum("ijab,iak->jkb", G_Mo, B_t)
        gA += s13b.pull_grad_from_A_odd(gB)
        return E_inf, pack_grad(gA)

    best_res = None
    for sd in (7, 8, 9):
        rng_s = np.random.default_rng(sd)
        th_i = 0.08 * rng_s.standard_normal(n_par)
        for idx, ents in enumerate(params_map):
            if any(e[0] == 0 and e[1] == p_pos and e[2] == p_pos for e in ents):
                th_i[idx] = 1.0
        r = minimize(loss_and_grad_inf, th_i, jac=True, method="L-BFGS-B", options={"maxiter": 600, "ftol": 1e-14, "gtol": 1e-9})
        if best_res is None or r.fun < best_res.fun:
            best_res = r

    A = unpack(best_res.x)
    EA_f = np.einsum("iab,icd->acbd", A, A).reshape(chi*chi, chi*chi)
    lam0_f = float(eigh(EA_f @ EA_f.T, eigvals_only=True)[-1])
    A_int = np.round(10000.0 * A / (lam0_f ** 0.25)).astype(np.int64)
    # Build EXACT integer A_odd_int, E_A (exact Python big-int!), T_2 = E_A E_A^T, T_2' = E_A^T E_A
    tau = [0, 3, 2, 1]; eps_i = [1, -1, 1, -1]
    B_int = np.empty_like(A_int)
    for i in range(4):
        B_int[i] = eps_i[i] * A_int[tau[i]].T

    N = chi * chi
    EA_obj = np.zeros((N, N), dtype=object)
    for i in range(4):
        Ai = A_int[i].astype(object)
        EA_obj += np.kron(Ai, Ai)
    T2_obj = EA_obj @ EA_obj.T
    T2p_obj = EA_obj.T @ EA_obj

    # Verify symmetry & block-diagonality of T_2 in exact integer arithmetic!
    assert np.array_equal(T2_obj, T2_obj.T) and np.array_equal(T2p_obj, T2p_obj.T)
    blk_sizes = {str(k): len(v) for k, v in blocks.items()}
    max_blk = max(len(v) for v in blocks.values())
    print(f"  Exact integer A_int built (chi={chi}, N={N}, max (dM,sigma) block = {max_blk}x{max_blk}, {time.time()-t0:.1f}s)", flush=True)
    print(f"  Block sizes: {blk_sizes}", flush=True)

    # Check exact integer block-diagonality of T_2 across ALL (dM, sigma) blocks!
    # Represent each block basis as exact integer matrix Q_blk (N x d_blk) with diagonal Gram D_blk = Q^T Q (entries in {1, 2})!
    Q_mats = {}
    D_diags = {}
    for bk, vecs in blocks.items():
        d = len(vecs)
        Q = np.zeros((N, d), dtype=object)
        D_d = []
        for j, terms in enumerate(vecs):
            for idx, coeff in terms:
                Q[idx, j] = coeff
            D_d.append(sum(c * c for _, c in terms))
        Q_mats[bk] = Q
        D_diags[bk] = D_d

    # Verify cross-block orthogonality Q_a^T T_2 Q_b == 0 for ALL a != b!
    bkeys = list(blocks.keys())
    for i_k in range(len(bkeys)):
        Qa = Q_mats[bkeys[i_k]]
        TQa = T2_obj @ Qa
        for j_k in range(i_k + 1, len(bkeys)):
            Qb = Q_mats[bkeys[j_k]]
            cross = Qb.T @ TQa
            assert np.all(cross == 0), f"Non-zero cross-block ({bkeys[i_k]}, {bkeys[j_k]})!"
    print("  [EXACT-Z PASS] Zero cross-block leakage across ALL (dM, sigma) blocks of T_2!", flush=True)

    # 2. Extract integer trial top eigenvectors v_0 (for T_2) and u_0 (for T_2') strictly inside the (0, +1) block!
    Q0 = Q_mats[(0, +1)]
    D0 = D_diags[(0, +1)]
    d0 = len(D0)
    # Float preview in orthonormal (0,+1) basis D0^{-1/2} Q0^T T2 Q0 D0^{-1/2}
    inv_sqD0 = np.diag([1.0 / math.sqrt(x) for x in D0])
    T0_int = Q0.T @ T2_obj @ Q0
    T0_f = inv_sqD0 @ T0_int.astype(np.float64) @ inv_sqD0
    w0, V0 = eigh(T0_f)
    v0_orth = V0[:, -1]
    v0_full_f = Q0.astype(np.float64) @ (inv_sqD0 @ v0_orth)
    # Quantize v0 in the (0, +1) coordinate basis (c_k = round(10^7 * v0_orth[k] / sqrt(D0[k])))!
    c0_int = [int(round(1e7 * v0_orth[k] / math.sqrt(D0[k]))) for k in range(d0)]
    v0_int = Q0 @ np.array(c0_int, dtype=object)  # exact integer vector in (0, +1)!
    # u_0 for T_2': E_A^T v_0 scaled down cleanly so it stays small integer!
    u0_raw = EA_obj.T @ v0_int
    scale_u = int(round(math.sqrt(float(w0[-1]))))
    # Project u0_raw onto Q0 coordinates (it already lies in (0, +1)!)
    u0_coords = [int(round(int(np.dot(Q0[:, k], u0_raw)) / (D0[k] * scale_u))) for k in range(d0)]
    u0_int = Q0 @ np.array(u0_coords, dtype=object)

    # Exact rational Rayleigh lower bounds & residuals!
    n0_v = int(np.dot(v0_int, v0_int))
    vTv = int(np.dot(v0_int, T2_obj @ v0_int))
    mu_v = Fraction(vTv, n0_v)

    m0_u = int(np.dot(u0_int, u0_int))
    uTu = int(np.dot(u0_int, T2p_obj @ u0_int))
    mu_u = Fraction(uTu, m0_u)

    # Exact residual norms ||T2 v0 - mu_v v0||^2 and ||T2' u0 - mu_u u0||^2
    Tv0 = T2_obj @ v0_int
    rv_sq = sum((Fraction(int(Tv0[i]), 1) - mu_v * int(v0_int[i])) ** 2 for i in range(N))
    Tu0 = T2p_obj @ u0_int
    ru_sq = sum((Fraction(int(Tu0[i]), 1) - mu_u * int(u0_int[i])) ** 2 for i in range(N))

    # Pick clean rational spectral cap lam2_hi and top shift C!
    # Check actual float 2nd eigenvalue across all blocks first:
    max_sub_ratio = 0.0
    for bk in bkeys:
        Qb = Q_mats[bk]; Db = D_diags[bk]
        isq = np.diag([1.0 / math.sqrt(x) for x in Db])
        Tb_f = isq @ (Qb.T @ T2_obj @ Qb).astype(np.float64) @ isq
        wb = eigh(Tb_f, eigvals_only=True)
        sub = float(wb[-2]) if bk == (0, +1) else float(wb[-1])
        max_sub_ratio = max(max_sub_ratio, sub / float(w0[-1]))

    q_cap = Fraction(math.ceil((max_sub_ratio + 0.002) * 1000), 1000)  # e.g. 522/1000!
    lam2_hi = q_cap * mu_v
    C_shift = (Fraction(1, 1) - q_cap + Fraction(1, 100)) * mu_v  # slightly above mu_v - lam2_hi!

    # 3. EXACT ZERO-FLOAT BLOCKWISE LDL^T PROOF OF: lam2_hi * I + (C_shift / n0_v) * v0 v0^T - T_2 > 0!
    # In each basis Q_b with Gram D_b = Q_b^T Q_b, a symmetric operator M is PD on span(Q_b) iff Q_b^T M Q_b is PD!
    #   Q_b^T (lam2_hi I - T_2) Q_b = lam2_hi * diag(D_b) - Q_b^T T_2 Q_b (for bk != (0,+1))
    #   Q_0^T (lam2_hi I + (C/n0) v0 v0^T - T_2) Q_0 = lam2_hi * diag(D_0) + (C/n0) (D_0 c0)(D_0 c0)^T - Q_0^T T_2 Q_0!
    t_ldlt = time.time()
    # Notice for bk != (0,+1) we can clear denominators to pure integer and use ultra-fast exact Bareiss!
    # Even better: clear denominators on ALL blocks!
    for bk in bkeys:
        Qb = Q_mats[bk]; Db = D_diags[bk]; db = len(Db)
        Tb_int = Qb.T @ T2_obj @ Qb
        if bk != (0, +1):
            # Check lam2_hi.num * diag(Db) - lam2_hi.den * Tb_int > 0 via exact integer Bareiss!
            num_l, den_l = lam2_hi.numerator, lam2_hi.denominator
            M_int = [[-den_l * int(Tb_int[i, j]) + (num_l * Db[i] if i == j else 0) for j in range(db)] for i in range(db)]
            ok = exact_int_bareiss_pd(M_int)
        else:
            # Q0^T v0 = D0 * c0
            w_vec = [Db[i] * c0_int[i] for i in range(db)]
            # Clear common denominator den = lcm(lam2_hi.den, C_shift.den * n0_v)
            c_over_n0 = C_shift / n0_v
            den = math.lcm(lam2_hi.denominator, c_over_n0.denominator)
            a_l = lam2_hi.numerator * (den // lam2_hi.denominator)
            a_c = c_over_n0.numerator * (den // c_over_n0.denominator)
            M_int = [[(a_l * Db[i] if i == j else 0) + a_c * w_vec[i] * w_vec[j] - den * int(Tb_int[i, j])
                      for j in range(db)] for i in range(db)]
            ok = exact_int_bareiss_pd(M_int)
        assert ok, f"EXACT BAREISS LDL^T FAILED on block {bk}!"
    print(f"  [EXACT-Z PASS] ALL {len(bkeys)} (dM,sigma) blocks certified PD by exact integer Bareiss "
          f"(max_sub={max_sub_ratio:.4f} < q_cap={float(q_cap):.4f}, {time.time()-t_ldlt:.2f}s)!", flush=True)

    # 4. Exact rational Davis-Kahan overlap eta_v, eta_u and exact Tr(T_2) - mu_v!
    # Assert strict spectral separation lam2_hi < min(mu_v, mu_u) BEFORE squaring denominators!
    assert lam2_hi < mu_v and lam2_hi < mu_u, f"Spectral separation failed: lam2_hi={lam2_hi}, mu_v={mu_v}, mu_u={mu_u}"
    eta_v_sq = rv_sq / (n0_v * (mu_v - lam2_hi) ** 2)
    eta_u_sq = ru_sq / (m0_u * (mu_u - lam2_hi) ** 2)
    # Rational upper bounds eta_v_hi >= sqrt(eta_v_sq), eta_u_hi >= sqrt(eta_u_sq):
    def rat_sqrt_hi(x: Fraction) -> Fraction:
        if x == 0: return Fraction(0)
        # Rational upper bound to 12 digits using isqrt
        f_hi = math.sqrt(float(x)) * (1.0 + 1e-9)
        q = Fraction(int(math.ceil(f_hi * 10**15)), 10**15)
        while q * q < x:
            q += Fraction(1, 10**15)
        return q

    eta_v_hi = rat_sqrt_hi(eta_v_sq)
    eta_u_hi = rat_sqrt_hi(eta_u_sq)
    tr_T2 = sum(int(T2_obj[i, i]) for i in range(N))
    tr_tail = Fraction(tr_T2, 1) - mu_v
    assert tr_tail > 0

    # 5. Build EXACT integer bond operators B_even_leg, B_even_v, B_odd_leg, B_odd_v!
    # 2*h_leg = h2_leg_int (exact int), 8*h_v = h8_v_int (exact int)
    Me_obj = np.zeros((16, chi, chi), dtype=object)
    Mo_obj = np.zeros((16, chi, chi), dtype=object)
    for i in range(4):
        Ai = A_int[i].astype(object); Bi = B_int[i].astype(object)
        for j in range(4):
            Me_obj[4 * i + j] = Ai @ B_int[j].astype(object)
            Mo_obj[4 * i + j] = Bi @ A_int[j].astype(object)

    def build_exact_B(M_obj, h_int):
        # B[(a,c),(b,d)] = sum_{p,q} h_int[p,q] M[p,a,b] M[q,c,d]
        B_mat = np.zeros((N, N), dtype=object)
        nz = np.argwhere(h_int != 0)
        for p, q in nz:
            v = int(h_int[p, q])
            B_mat += v * np.kron(M_obj[p], M_obj[q])
        assert np.array_equal(B_mat, B_mat.T)
        return B_mat

    Be_2leg = build_exact_B(Me_obj, h2_leg_int)
    Bo_2leg = build_exact_B(Mo_obj, h2_leg_int)
    Be_8v   = build_exact_B(Me_obj, h8_v_int)
    Bo_8v   = build_exact_B(Mo_obj, h8_v_int)
    # Note for identity bond operator I_16: sum_p M[p] (x) M[p] == T_2 (for Me) and T_2' (for Mo)!
    assert np.array_equal(build_exact_B(Me_obj, np.eye(16, dtype=np.int64)), T2_obj)
    assert np.array_equal(build_exact_B(Mo_obj, np.eye(16, dtype=np.int64)), T2p_obj)

    # Extract exact rational chord shift (a0_q, a1_q) from Rayleigh expectation on v0, u0!
    e_leg = (Fraction(int(np.dot(v0_int, Be_2leg @ v0_int)), 2 * n0_v * mu_v)
             + Fraction(int(np.dot(u0_int, Bo_2leg @ u0_int)), 2 * m0_u * mu_u)) / 2
    e_v   = (Fraction(int(np.dot(v0_int, Be_8v @ v0_int)), 8 * n0_v * mu_v)
             + Fraction(int(np.dot(u0_int, Bo_8v @ u0_int)), 8 * m0_u * mu_u)) / 2
    a1_q = Fraction(int(round(-float(e_v) * 10**6)), 10**6)
    e_mid = e_leg + Fraction(305, 400) * e_v
    a0_q = Fraction(int(round(-(float(e_mid) + float(a1_q) * 0.7625 + 2e-6) * 10**6)), 10**6)

    # Check BOTH endpoints p in {3/4, 31/40} in 100% EXACT RATIONAL ARITHMETIC!
    # B_shift(p) = (1/2) B_2leg + (p/8) B_8v + (a0_q + a1_q * p) * T_2  (or T_2' for odd)
    # Wait: Tr(B_shift(p) T^{m-1}) <= 0 iff Tr(B_e(p) T_2^{m-1}) + Tr(B_o(p) (T_2')^{m-1}) <= 0!
    q_pow = q_cap ** (m0 - 2)
    end_certs = {}
    for name, p_q in [("p0=3/4", p0_q), ("p1=31/40", p1_q)]:
        shift_q = a0_q + a1_q * p_q
        # Build exact rational symmetric matrices Be_p, Bo_p scaled by common denominator D_p so Gershgorin is exact int!
        den_p = math.lcm(8 * p_q.denominator, shift_q.denominator)
        c_leg = den_p // 2
        c_v = (p_q * den_p) // 8
        c_sh = shift_q * den_p
        assert c_v.denominator == 1 and c_sh.denominator == 1
        c_v, c_sh = int(c_v), int(c_sh)

        Be_int = c_leg * Be_2leg + c_v * Be_8v + c_sh * T2_obj
        Bo_int = c_leg * Bo_2leg + c_v * Bo_8v + c_sh * T2p_obj

        # Exact Gershgorin operator-norm upper bound ||B||_op <= max_r sum_c |B[r, c]|!
        Me_op = Fraction(max(sum(abs(int(Be_int[r, c])) for c in range(N)) for r in range(N)), den_p)
        Mo_op = Fraction(max(sum(abs(int(Bo_int[r, c])) for c in range(N)) for r in range(N)), den_p)

        # Exact Rayleigh top-mode expectations v0^T Be v0 / n0_v and u0^T Bo u0 / m0_u:
        top_e = Fraction(int(np.dot(v0_int, Be_int @ v0_int)), den_p * n0_v)
        top_o = Fraction(int(np.dot(u0_int, Bo_int @ u0_int)), den_p * m0_u)

        # Rigorous upper bound on (Tr(Be T_2^{m-1}) + Tr(Bo (T_2')^{m-1})) / lambda_1^{m-1} for ALL m >= m0!
        # Using sum_{j>=2} (lam_j/lam_1)^{m-1} |w_j^T B w_j| <= q_cap^{m0-2} * ((Tr(T_2) - mu_v) / mu_v) * ||B||_op:
        dk_e = 2 * eta_v_hi * Me_op
        dk_o = 2 * eta_u_hi * Mo_op
        tail_e = q_pow * (tr_tail / mu_v) * Me_op
        tail_o = q_pow * (tr_tail / mu_v) * Mo_op
        cert_sum = (top_e + dk_e + tail_e) + (top_o + dk_o + tail_o)
        # Note: cert_sum / (2*mu_v) upper-bounds the normalized numerator
        #   (Tr(B_e T_2^{m-1}) + Tr(B_o (T_2')^{m-1})) / (2 * lambda_1^{m-1} * mu_v);
        # since Tr(T_2^m) >= lambda_1^m >= mu_v^m > 0, cert_sum < 0 strictly implies <Psi|H_shift|Psi> < 0!
        cert_norm_num = cert_sum / (2 * mu_v)
        assert cert_sum < 0, f"EXACT-Q MPS ENDPOINT FAIL at {name}: cert_norm_num={float(cert_norm_num):.3e}"
        end_certs[name] = {
            "p": str(p_q),
            "top_norm_num": float((top_e + top_o) / (2 * mu_v)),
            "dk_err_norm_num": float((dk_e + dk_o) / (2 * mu_v)),
            "tail_err_norm_num": float((tail_e + tail_o) / (2 * mu_v)),
            "cert_upper_norm_num": float(cert_norm_num),
        }
        print(f"  [EXACT-Q PASS] {name:8s} (ALL even L >= {L0}): top={end_certs[name]['top_norm_num']:+.3e} "
              f"+ dk={end_certs[name]['dk_err_norm_num']:.2e} + tail={end_certs[name]['tail_err_norm_num']:.2e} "
              f"= {end_certs[name]['cert_upper_norm_num']:+.3e} < 0!!", flush=True)

    out_path = Path(__file__).resolve().parent.parent / "data" / "phase1_weak_end_mps_pilot.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "chord": "B2_1",
        "Jp_interval": ["3/4", "31/40"],
        "chi_cfg": list(chi_cfg),
        "chi": chi,
        "L0_even": L0,
        "m0": m0,
        "S_Q": 10000,
        "max_block_dim": max_blk,
        "block_sizes": blk_sizes,
        "a0_q": str(a0_q),
        "a1_q": str(a1_q),
        "q_cap": str(q_cap),
        "mu_v": str(mu_v),
        "eta_v_hi": float(eta_v_hi),
        "eta_u_hi": float(eta_u_hi),
        "tr_tail_over_mu": float(tr_tail / mu_v),
        "endpoint_certificates": end_certs,
        "v0_block0_coords": c0_int,
        "u0_block0_coords": u0_coords,
        "A_int": A_int.tolist(),
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"\n[SAVED EXACT-Q WEAK-END PSD MPS PILOT TO {out_path} in {time.time()-t0:.1f}s]")


if __name__ == "__main__":
    main()
