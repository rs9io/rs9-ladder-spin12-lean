#!/usr/bin/env python3
"""
Generate & Exact-Integer-Certify Compact PSD 2-Site Reflection-Positive Integer MPS Witnesses
for ALL 24 Production Chords of the 2-Leg Spin-1/2 Heisenberg Ladder Semi-Infinite Ray!

Matches the exact pure-kernel Lean 4 verifier (`LadderSpin12.LadderPSDMPS`):
  - Symmetry-constrained integer tensor A (4 x chi x chi) with U(1) x Sigma symmetry
  - Reflection-conjugate odd tensor B[i] = eps[i] * A[tau[i]]^T so E_B = E_A^T and
    T_2 = E_A E_A^T >= 0, T_2' = E_A^T E_A >= 0 (zero negative eigenvalues!)
  - Exact integer (dM, Sigma) orbit-block Cholesky + Gershgorin certificate (`checkCholFn`)
    on dM = 0 (+), dM = 0 (-), and dM > 0 ONLY (since Sigma maps dM -> -dM identically!)
  - O(chi^3) Frobenius operator-norm bound ||B_even(h)||_op, ||B_odd(h)||_op <= H_F_hi * F_e
    (ZERO chi^2 x chi^2 dense B matrix allocation!)
  - Exact Davis-Kahan + PSD trace-tail certificate proving <Psi|H_RP_sz_shifted(2*m)|Psi> < 0
    for ALL m >= m0 = L_trial / 2 at BOTH chord endpoints p0 and p1!
"""
import importlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.linalg import cholesky, eigh
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s13b = importlib.import_module("13b_phase1_psd_2site_mps")

TAU_LAD = [0, 3, 2, 1]
EPS_LAD = [1, -1, 1, -1]
M_PHYS = [0, 1, 0, -1]
SIG_PHYS = [0, 3, 2, 1]
SIG_PHYS_SGN = [1, 1, -1, 1]


def round_div(a: int, b: int) -> int:
    """Exact match to Lean `roundDiv a b := (2 * a + b) / (2 * b)` (Euclidean/floor div for b > 0)."""
    assert b > 0
    return (2 * a + b) // (2 * b)


def check_chol_fn_exact(d: int, a_mat: list[list[int]], L_rows: list[list[int]], margin: int) -> bool:
    """Exact bit-for-bit Python mirror of Lean `checkCholFn`."""
    if len(L_rows) != d:
        return False
    for i in range(d):
        if len(L_rows[i]) != i + 1:
            return False
    for i in range(d):
        row_i = L_rows[i]
        diag = a_mat[i][i] - sum(x * x for x in row_i)
        off = 0
        for j in range(d):
            if j == i:
                continue
            row_j = L_rows[j]
            m = min(len(row_i), len(row_j))
            dot = sum(row_i[k] * row_j[k] for k in range(m))
            off += abs(a_mat[i][j] - dot)
        if off + margin > diag:
            return False
    return True


def build_symmetry_geometry(chi_cfg: tuple[int, int, int]):
    """Build exact U(1) x Sigma geometry and orbit bases for dM >= 0."""
    n0, n1, n2 = chi_cfg
    h_M = [2] * n2 + [1] * (n1 + n2) + [0] * (n0 + n1 + n2) + [-1] * (n1 + n2) + [-2] * n2
    chi = len(h_M)
    p_pos = n2 + n1 + n2
    sig_pair = [chi - 1 - i if i < p_pos or i >= chi - p_pos else i for i in range(chi)]
    sig_sgn = [1] * p_pos + ([1] * n0 + [-1] * n1 + [1] * n2) + [1] * p_pos

    # Sanity verify involution axioms
    for a in range(chi):
        assert sig_pair[sig_pair[a]] == a
        assert sig_sgn[a] in (-1, 1)
        assert sig_sgn[sig_pair[a]] == sig_sgn[a]
        assert h_M[sig_pair[a]] == -h_M[a]

    # Build dM = 0 orbits under Sigma(a, c) = (sig_pair[a], sig_pair[c]), sgn = sig_sgn[a] * sig_sgn[c]
    # Each orbit represented by (a, c, w) where w=1 if fixed point, w=2 if pair with (a*chi+c) < (sa*chi+sc).
    plus_orbits = []
    minus_orbits = []
    visited = set()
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
                    plus_orbits.append((a, c, 1))
                else:
                    minus_orbits.append((a, c, 1))
            else:
                visited.add(idx)
                visited.add(sidx)
                # Ensure canonical order idx < sidx
                if idx < sidx:
                    plus_orbits.append((a, c, 2))
                    minus_orbits.append((a, c, 2))
                else:
                    plus_orbits.append((sa, sc, 2))
                    minus_orbits.append((sa, sc, 2))

    # Build dM > 0 buckets (each is just a list of (a, c) pairs!)
    pos_buckets = {}
    for dM in sorted({h_M[a] - h_M[c] for a in range(chi) for c in range(chi) if h_M[a] - h_M[c] > 0}):
        pos_buckets[dM] = [(a, c) for a in range(chi) for c in range(chi) if h_M[a] - h_M[c] == dM]

    return h_M, sig_pair, sig_sgn, p_pos, plus_orbits, minus_orbits, pos_buckets


def build_params_map(h_M, sig_pair, sig_sgn):
    chi = len(h_M)
    def act_S(pi, a, b):
        sa, sb = sig_pair[a], sig_pair[b]
        sgn = sig_sgn[a] * sig_sgn[b] * SIG_PHYS_SGN[pi]
        return (SIG_PHYS[pi], sa, sb), sgn

    visited = set()
    params_map = []
    for pi in range(4):
        for a in range(chi):
            for b in range(chi):
                if h_M[a] - h_M[b] != M_PHYS[pi] or (pi, a, b) in visited:
                    continue
                nxt, sgn = act_S(pi, a, b)
                if nxt == (pi, a, b):
                    visited.add(nxt)
                    if sgn == 1:
                        params_map.append([(pi, a, b, 1.0)])
                else:
                    visited.add((pi, a, b))
                    visited.add(nxt)
                    params_map.append([(pi, a, b, 1.0), (nxt[0], nxt[1], nxt[2], float(sgn))])
    return params_map


def optimize_mps(Jp_mid: float, Jl_mid: float, chi_cfg: tuple[int, int, int], h_RP_f: np.ndarray,
                 seeds=(7, 8, 9), init_A=None):
    h_M, sig_pair, sig_sgn, p_pos, _, _, _ = build_symmetry_geometry(chi_cfg)
    chi = len(h_M)
    params_map = build_params_map(h_M, sig_pair, sig_sgn)
    n_par = len(params_map)

    V_mat = np.diag([-0.75, 0.25, 0.25, 0.25])
    I4 = np.eye(4)
    h2_v = 0.5 * (np.kron(V_mat, I4) + np.kron(I4, V_mat))
    h2 = Jl_mid * h_RP_f + Jp_mid * h2_v
    h2_4 = h2.reshape(4, 4, 4, 4)

    def unpack(th):
        A = np.zeros((4, chi, chi))
        for val, ents in zip(th, params_map):
            for pi, a, b, c in ents:
                A[pi, a, b] = val * c
        return A

    def pack(A):
        th = np.zeros(n_par)
        for idx, ents in enumerate(params_map):
            pi, a, b, c = ents[0]
            th[idx] = A[pi, a, b] / c
        return th

    def pack_grad(gA):
        g = np.zeros(n_par)
        for idx, ents in enumerate(params_map):
            g[idx] = sum(gA[pi, a, b] * c for pi, a, b, c in ents)
        return g

    def loss_and_grad_inf(th):
        A = unpack(th)
        B_t = s13b.make_A_odd(A)
        EA = np.einsum("iab,icd->acbd", A, A).reshape(chi * chi, chi * chi)
        T2 = EA @ EA.T
        w, V = eigh(T2)
        lam0 = float(w[-1])
        if lam0 <= 1e-24:
            return 1e6, np.zeros_like(th)
        s0 = math.sqrt(lam0)
        v0 = V[:, -1]
        u0 = (EA.T @ v0) / s0
        wp, U = eigh(EA.T @ EA)
        V0 = v0.reshape(chi, chi)
        U0 = u0.reshape(chi, chi)
        Me = np.einsum("iak,jkb->ijab", A, B_t)
        Mo = np.einsum("iak,jkb->ijab", B_t, A)
        Me_h = np.tensordot(h2_4, Me, axes=([2, 3], [0, 1]))
        Mo_h = np.tensordot(h2_4, Mo, axes=([2, 3], [0, 1]))
        Bev0 = np.einsum("ijab,bd,ijcd->ac", Me, V0, Me_h).reshape(-1)
        Bou0 = np.einsum("ijab,bd,ijcd->ac", Mo, U0, Mo_h).reshape(-1)
        E_inf = 0.5 * (float(np.dot(v0, Bev0)) + float(np.dot(u0, Bou0))) / lam0
        igv = np.where(lam0 - w > 1e-12 * lam0, 1.0 / np.maximum(lam0 - w, 1e-12 * lam0), 0.0)
        igv[-1] = 0.0
        r_v = V @ (igv * (V.T @ Bev0)) / lam0
        igu = np.where(lam0 - wp > 1e-12 * lam0, 1.0 / np.maximum(lam0 - wp, 1e-12 * lam0), 0.0)
        igu[-1] = 0.0
        r_u = U @ (igu * (U.T @ Bou0)) / lam0
        G_EA = (
            (-2.0 * E_inf / s0) * np.outer(v0, u0)
            + s0 * np.outer(r_v, u0) + np.outer(v0, EA.T @ r_v)
            + s0 * np.outer(v0, r_u) + np.outer(EA @ r_u, u0)
        )
        G_EA4 = G_EA.reshape(chi, chi, chi, chi)
        gA = np.einsum("acbd,icd->iab", G_EA4, A) + np.einsum("cabd,icd->iab", G_EA4, A)
        G_Me = np.einsum("ac,ijcd,bd->ijab", V0, Me_h, V0) / lam0
        G_Mo = np.einsum("ac,ijcd,bd->ijab", U0, Mo_h, U0) / lam0
        gB = np.zeros_like(B_t)
        gA += np.einsum("ijab,jkb->iak", G_Me, B_t)
        gB += np.einsum("ijab,iak->jkb", G_Me, A)
        gB += np.einsum("ijab,jkb->iak", G_Mo, A)
        gA += np.einsum("ijab,iak->jkb", G_Mo, B_t)
        gA += s13b.pull_grad_from_A_odd(gB)
        return E_inf, pack_grad(gA)

    starts = []
    if init_A is not None:
        starts.append(pack(init_A))
    for sd in seeds:
        rng_s = np.random.default_rng(sd)
        th_i = 0.08 * rng_s.standard_normal(n_par)
        for idx, ents in enumerate(params_map):
            if any(e[0] == 0 and e[1] == p_pos and e[2] == p_pos for e in ents):
                th_i[idx] = 1.0
        starts.append(th_i)

    best_res = None
    for idx_s, th_i in enumerate(starts):
        r = minimize(loss_and_grad_inf, th_i, jac=True, method="L-BFGS-B",
                     options={"maxiter": 600, "ftol": 1e-14, "gtol": 1e-9})
        if best_res is None or r.fun < best_res.fun:
            best_res = r
        # If warm-start converged cleanly on chi>=12, skip extra random starts unless needed
        if init_A is not None and idx_s == 0 and chi >= 12 and r.success:
            break
    return unpack(best_res.x), float(best_res.fun)


def rat_sqrt_hi(x: Fraction, digits: int = 12) -> Fraction:
    """Exact rational upper bound q >= sqrt(x) with clean denominator."""
    if x <= 0:
        return Fraction(0)
    scale = 10 ** digits
    f_hi = math.sqrt(float(x)) * (1.0 + 1e-9)
    num = int(math.ceil(f_hi * scale))
    q = Fraction(num, scale)
    while q * q < x:
        num += 1
        q = Fraction(num, scale)
    return q


def build_chol_witness_for_block(M_frac: list[list[Fraction]], scale_num: int, scale_den: int):
    """Build scaled integer lower-triangular Cholesky factor L passing exact `checkCholFn`."""
    d = len(M_frac)
    if d == 0:
        return [], True
    scale = Fraction(scale_num, scale_den)
    # Build rounded integer matrix a_mat[i][j] = roundDiv((M_frac[i][j] * scale).num, den)
    a_mat = [[0] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            val = M_frac[i][j] * scale
            r = round_div(val.numerator, val.denominator)
            a_mat[i][j] = r
            a_mat[j][i] = r

    # Float Cholesky of (a_mat - 2*d * I) so the residual diagonal automatically stays strictly >= margin + off!
    A_f = np.array(a_mat, dtype=np.float64)
    w_min = float(eigh(A_f, eigvals_only=True)[0])
    if w_min <= 0:
        return None, False
    # Shrink slightly toward the interior so rounding errors of L L^T leave positive diagonal slack
    for shrink in (0.9999, 0.999, 0.995, 0.99, 0.98, 0.95):
        shift = (1.0 - shrink) * w_min
        A_try = A_f - shift * np.eye(d)
        try:
            L_f = cholesky(A_try, lower=True)
        except np.linalg.LinAlgError:
            continue
        L_rows = [[int(round(L_f[i, k])) for k in range(i + 1)] for i in range(d)]
        if check_chol_fn_exact(d, a_mat, L_rows, margin=d):
            return L_rows, True
    return None, False


def certify_chord_mps(chord: dict, A_float: np.ndarray, chi_cfg: tuple[int, int, int],
                      h2_leg_int: np.ndarray, h8_v_int: np.ndarray, S_Q: int = 5000,
                      L_trial_override: int | None = None):
    """Certify a chord with exact integer/rational data matching `LadderPSDMPS.lean`."""
    subband = chord["subband"]
    p0_q = Fraction(chord["p0"])
    p1_q = Fraction(chord["p1"])
    a0_q = Fraction(chord["a0"])
    a1_q = Fraction(chord["a1"])
    L_trial = int(L_trial_override if L_trial_override is not None else chord["L_trial"])
    assert L_trial % 2 == 0
    m0 = L_trial // 2

    h_M, sig_pair, sig_sgn, _, plus_orbits, minus_orbits, pos_buckets = build_symmetry_geometry(chi_cfg)
    chi = len(h_M)
    N = chi * chi

    # Normalize & quantize A_int preserving exact U(1) x Sigma!
    EA_f = np.einsum("iab,icd->acbd", A_float, A_float).reshape(N, N)
    lam0_f = float(eigh(EA_f @ EA_f.T, eigvals_only=True)[-1])
    if lam0_f <= 1e-24:
        return None
    A_scaled = S_Q * A_float / (lam0_f ** 0.25)
    # Symmetrize integer rounding explicitly via params_map so U(1) x Sigma holds BIT-EXACTLY!
    params_map = build_params_map(h_M, sig_pair, sig_sgn)
    A_int = np.zeros((4, chi, chi), dtype=np.int64)
    for ents in params_map:
        pi0, a0, b0, c0 = ents[0]
        v = int(round(A_scaled[pi0, a0, b0] / c0))
        for pi, a, b, c in ents:
            A_int[pi, a, b] = int(round(v * c))

    # Verify U(1) x Sigma bit-exactness on A_int
    for pi in range(4):
        for a in range(chi):
            for b in range(chi):
                if h_M[a] - h_M[b] != M_PHYS[pi]:
                    assert A_int[pi, a, b] == 0
                sa, sb = sig_pair[a], sig_pair[b]
                assert A_int[SIG_PHYS[pi], sa, sb] == SIG_PHYS_SGN[pi] * sig_sgn[a] * sig_sgn[b] * A_int[pi, a, b]

    # Build exact integer B_int[i] = eps[i] * A_int[tau[i]]^T
    B_int = np.empty_like(A_int)
    for i in range(4):
        B_int[i] = EPS_LAD[i] * A_int[TAU_LAD[i]].T

    # Build exact big-int E_A, T_2 = E_A E_A^T, T_2' = E_A^T E_A
    A_obj = [A_int[i].astype(object) for i in range(4)]
    B_obj = [B_int[i].astype(object) for i in range(4)]
    EA_obj = np.zeros((N, N), dtype=object)
    for i in range(4):
        EA_obj += np.kron(A_obj[i], A_obj[i])
    T2_obj = EA_obj @ EA_obj.T
    T2p_obj = EA_obj.T @ EA_obj

    # Helper to build exact integer Q_0+, Q_0-, and Q_{dM} matrices
    def orbit_matrix(orbits, sign_mult: int):
        d = len(orbits)
        Q = np.zeros((N, d), dtype=object)
        W = []
        for j, (a, c, w) in enumerate(orbits):
            idx = a * chi + c
            Q[idx, j] = 1
            if w == 2:
                sa, sc = sig_pair[a], sig_pair[c]
                sidx = sa * chi + sc
                sgn = sig_sgn[a] * sig_sgn[c]
                Q[sidx, j] = sign_mult * sgn
            W.append(w)
        return Q, W

    Q_plus, W_plus = orbit_matrix(plus_orbits, +1)
    Q_minus, W_minus = orbit_matrix(minus_orbits, -1)
    d_plus = len(W_plus)
    d_minus = len(W_minus)

    # Extract quantized v_0 and u_0 in the (0, +1) orbit basis!
    T0p_int = Q_plus.T @ T2_obj @ Q_plus
    inv_sqW = np.diag([1.0 / math.sqrt(w) for w in W_plus])
    T0p_f = inv_sqW @ T0p_int.astype(np.float64) @ inv_sqW
    w0, V0 = eigh(T0p_f)
    lam1_f = float(w0[-1])
    if lam1_f <= 0:
        return None
    v0_orth = V0[:, -1]
    V_SCALE = 10 ** 8
    c0_int = [int(round(V_SCALE * v0_orth[k] / math.sqrt(W_plus[k]))) for k in range(d_plus)]
    v0_int = Q_plus @ np.array(c0_int, dtype=object)

    # u_0 = normalized E_A^T v_0 in (0, +1) orbit basis
    u0_raw = EA_obj.T @ v0_int
    scale_u = math.sqrt(lam1_f)
    u0_coords = [int(round(int(np.dot(Q_plus[:, k], u0_raw)) / (W_plus[k] * scale_u))) for k in range(d_plus)]
    u0_int = Q_plus @ np.array(u0_coords, dtype=object)

    # Exact rational Rayleigh lower bounds & residuals!
    n0_v = int(np.dot(v0_int, v0_int))
    m0_u = int(np.dot(u0_int, u0_int))
    if n0_v <= 0 or m0_u <= 0:
        return None
    Tv0 = T2_obj @ v0_int
    Tu0 = T2p_obj @ u0_int
    vTv = int(np.dot(v0_int, Tv0))
    uTu = int(np.dot(u0_int, Tu0))
    if vTv <= 0 or uTu <= 0:
        return None
    mu_v = Fraction(vTv, n0_v)
    mu_u = Fraction(uTu, m0_u)
    mu_min = min(mu_v, mu_u)

    rv_sq = sum((Fraction(int(Tv0[i]), 1) - mu_v * int(v0_int[i])) ** 2 for i in range(N))
    ru_sq = sum((Fraction(int(Tu0[i]), 1) - mu_u * int(u0_int[i])) ** 2 for i in range(N))

    # Find exact max subleading eigenvalue ratio across all dM >= 0 blocks
    max_sub_ratio = float(w0[-2]) / lam1_f if d_plus >= 2 else 0.0
    if d_minus >= 1:
        T0m_int = Q_minus.T @ T2_obj @ Q_minus
        isqm = np.diag([1.0 / math.sqrt(w) for w in W_minus])
        wm = eigh(isqm @ T0m_int.astype(np.float64) @ isqm, eigvals_only=True)
        max_sub_ratio = max(max_sub_ratio, float(wm[-1]) / lam1_f)
    pos_T_int = {}
    for dM, pairs in pos_buckets.items():
        idxs = [a * chi + c for a, c in pairs]
        Tb = T2_obj[np.ix_(idxs, idxs)]
        pos_T_int[dM] = Tb
        wb = eigh(Tb.astype(np.float64), eigvals_only=True)
        max_sub_ratio = max(max_sub_ratio, float(wb[-1]) / lam1_f)

    if max_sub_ratio >= 0.98:
        return None

    # Pick q_cap strictly above max_sub_ratio with comfortable slack for Cholesky + Gershgorin!
    q_cap_num = min(995, int(math.ceil((max_sub_ratio + 0.003) * 1000)))
    q_cap = Fraction(q_cap_num, 1000)
    lam2_hi = q_cap * mu_min
    C_shift = (Fraction(1, 1) - q_cap + Fraction(1, 20)) * mu_min

    # Exact Frobenius norm sum F_e = sum_{p in 0..15} ||M_even[p]||_F^2
    Me_obj = []
    Mo_obj = []
    for i in range(4):
        for j in range(4):
            Me_obj.append(A_obj[i] @ B_obj[j])
            Mo_obj.append(B_obj[i] @ A_obj[j])
    F_e = sum(int(np.sum(M * M)) for M in Me_obj)
    F_o = sum(int(np.sum(M * M)) for M in Mo_obj)

    # Exact O(chi^3) contractions v0^T B_even(h) v0 and u0^T B_odd(h) u0!
    V0_mat = v0_int.reshape(chi, chi)
    U0_mat = u0_int.reshape(chi, chi)
    Pe = [Me_obj[p] @ V0_mat for p in range(16)]
    Qe = [V0_mat @ Me_obj[p] for p in range(16)]
    Po = [Mo_obj[p] @ U0_mat for p in range(16)]
    Qo = [U0_mat @ Mo_obj[p] for p in range(16)]

    def contract_B(P_list, Q_list, h_int):
        tot = 0
        nz = np.argwhere(h_int != 0)
        for p, q in nz:
            v = int(h_int[p, q])
            tot += v * int(np.sum(P_list[p] * Q_list[q]))
        return tot

    ve_2leg = contract_B(Pe, Qe, h2_leg_int)
    ve_8v = contract_B(Pe, Qe, h8_v_int)
    uo_2leg = contract_B(Po, Qo, h2_leg_int)
    uo_8v = contract_B(Po, Qo, h8_v_int)

    # Sanity check: contract with I_16 MUST equal vTv and uTu!
    assert contract_B(Pe, Qe, np.eye(16, dtype=np.int64)) == vTv
    assert contract_B(Po, Qo, np.eye(16, dtype=np.int64)) == uTu

    # Davis-Kahan rational bounds eta_v, eta_u
    assert lam2_hi < mu_v and lam2_hi < mu_u
    eta_v_sq = rv_sq / (n0_v * (mu_v - lam2_hi) ** 2)
    eta_u_sq = ru_sq / (m0_u * (mu_u - lam2_hi) ** 2)
    eta_v = rat_sqrt_hi(eta_v_sq, digits=12)
    eta_u = rat_sqrt_hi(eta_u_sq, digits=12)

    tr_T2 = sum(int(T2_obj[i, i]) for i in range(N))
    tr_tail = Fraction(tr_T2, 1) - mu_min
    assert tr_tail >= 0
    q_pow = q_cap ** (m0 - 2)

    # Check BOTH endpoints (p0, p1) with exact O(chi^3) Frobenius operator-norm bound!
    endpoints_data = []
    for p_q in (p0_q, p1_q):
        if subband == "A":
            Jp_q, Jl_q = Fraction(1, 1), p_q
        else:
            Jp_q, Jl_q = p_q, Fraction(1, 1)
        a_q = a0_q + a1_q * p_q

        # Build exact rational 16x16 matrix h_tot = Jl*h_leg + Jp*h_v + a*I_16
        # Note: ||h_tot||_F^2 = sum_{p,q} (Jl*(h2_leg[p,q]/2) + Jp*(h8_v[p,q]/8) + a*delta_{p,q})^2
        h_F_sq = Fraction(0)
        for p in range(16):
            for q in range(16):
                entry = Jl_q * Fraction(int(h2_leg_int[p, q]), 2) + Jp_q * Fraction(int(h8_v_int[p, q]), 8)
                if p == q:
                    entry += a_q
                h_F_sq += entry * entry
        h_F_hi = rat_sqrt_hi(h_F_sq, digits=6)
        M_B_e = h_F_hi * F_e  # Exact upper bound on ||B_even(h_tot)||_op
        M_B_o = h_F_hi * F_o  # Exact upper bound on ||B_odd(h_tot)||_op

        # Exact top-mode expectations (v0^T B_even v0 / n0_v and u0^T B_odd u0 / m0_u):
        top_e = (Jl_q * Fraction(ve_2leg, 2) + Jp_q * Fraction(ve_8v, 8) + a_q * vTv) / n0_v
        top_o = (Jl_q * Fraction(uo_2leg, 2) + Jp_q * Fraction(uo_8v, 8) + a_q * uTu) / m0_u

        dk_e = 2 * (eta_v + eta_v * eta_v) * M_B_e
        dk_o = 2 * (eta_u + eta_u * eta_u) * M_B_o
        tail_e = q_pow * (tr_tail / mu_min) * M_B_e
        tail_o = q_pow * (tr_tail / mu_min) * M_B_o

        cert_sum = (top_e + dk_e + tail_e) + (top_o + dk_o + tail_o)
        if cert_sum >= 0:
            return None
        endpoints_data.append({
            "p": str(p_q),
            "Jp": str(Jp_q),
            "Jl": str(Jl_q),
            "a": str(a_q),
            "h_F_hi": str(h_F_hi),
            "top_norm": float((top_e + top_o) / (2 * mu_min)),
            "dk_norm": float((dk_e + dk_o) / (2 * mu_min)),
            "tail_norm": float((tail_e + tail_o) / (2 * mu_min)),
            "cert_upper_norm": float(cert_sum / (2 * mu_min)),
        })

    # Now build & exact-verify the integer Cholesky + Gershgorin witness for ALL dM >= 0 blocks!
    # Scale factor: scale_num / scale_den chosen so entries are ~10^14 (L entries ~10^7, 500x Gershgorin slack!)
    scale_den = max(1, int(mu_min))
    chol_blocks = None
    chosen_scale_num = None
    for scale_num in (10 ** 14, 10 ** 15, 10 ** 16):
        all_ok = True
        blocks_out = {}

        # Block (0, +1): lam2_hi * diag(W_plus) + (C_shift / n0_v) * (W_plus * c0)(W_plus * c0)^T - T0p_int
        wc = [W_plus[j] * c0_int[j] for j in range(d_plus)]
        c_over_n0 = C_shift / n0_v
        M_0p = [[
            (lam2_hi * W_plus[i] if i == j else Fraction(0))
            + c_over_n0 * (wc[i] * wc[j])
            - Fraction(int(T0p_int[i, j]), 1)
            for j in range(d_plus)] for i in range(d_plus)]
        L_0p, ok = build_chol_witness_for_block(M_0p, scale_num, scale_den)
        if not ok:
            all_ok = False
        else:
            blocks_out["0_plus"] = L_0p

        # Block (0, -1): lam2_hi * diag(W_minus) - T0m_int
        if all_ok and d_minus > 0:
            T0m_int = Q_minus.T @ T2_obj @ Q_minus
            M_0m = [[
                (lam2_hi * W_minus[i] if i == j else Fraction(0))
                - Fraction(int(T0m_int[i, j]), 1)
                for j in range(d_minus)] for i in range(d_minus)]
            L_0m, ok = build_chol_witness_for_block(M_0m, scale_num, scale_den)
            if not ok:
                all_ok = False
            else:
                blocks_out["0_minus"] = L_0m
        elif all_ok:
            blocks_out["0_minus"] = []

        # Positive dM > 0 blocks: lam2_hi * I - T_b
        if all_ok:
            pos_L = {}
            for dM, Tb in pos_T_int.items():
                db = Tb.shape[0]
                M_b = [[
                    (lam2_hi if i == j else Fraction(0))
                    - Fraction(int(Tb[i, j]), 1)
                    for j in range(db)] for i in range(db)]
                L_b, ok = build_chol_witness_for_block(M_b, scale_num, scale_den)
                if not ok:
                    all_ok = False
                    break
                pos_L[str(dM)] = L_b
            blocks_out["pos"] = pos_L

        if all_ok:
            chol_blocks = blocks_out
            chosen_scale_num = scale_num
            break

    if chol_blocks is None:
        return None

    return {
        "id": chord["id"],
        "subband": subband,
        "p0": str(p0_q),
        "p1": str(p1_q),
        "a0": str(a0_q),
        "a1": str(a1_q),
        "L_trial": L_trial,
        "m0": m0,
        "chi_cfg": list(chi_cfg),
        "chi": chi,
        "S_Q": S_Q,
        "hM": h_M,
        "sigPair": sig_pair,
        "sigSgn": sig_sgn,
        "plus_orbits": [[a, c, w] for a, c, w in plus_orbits],
        "minus_orbits": [[a, c, w] for a, c, w in minus_orbits],
        "pos_buckets": {str(k): [[a, c] for a, c in v] for k, v in pos_buckets.items()},
        "A_int": A_int.tolist(),
        "v0_coords": c0_int,
        "u0_coords": u0_coords,
        "q_cap": str(q_cap),
        "C_shift_frac_of_mu": str((Fraction(1, 1) - q_cap + Fraction(1, 20))),
        "eta_v": str(eta_v),
        "eta_u": str(eta_u),
        "scale_num": chosen_scale_num,
        "scale_den": scale_den,
        "chol_blocks": chol_blocks,
        "diagnostics": {
            "max_sub_ratio": max_sub_ratio,
            "mu_v": float(mu_v),
            "mu_u": float(mu_u),
            "F_e": F_e,
            "F_o": F_o,
            "tr_T2": tr_T2,
            "max_block_dim": max([d_plus, d_minus] + [len(v) for v in pos_buckets.values()]),
            "endpoints": endpoints_data,
        },
    }


def main():
    t_all = time.time()
    manifest = json.loads((ROOT / "data" / "production_24chord_manifest.json").read_text())
    chords = manifest["chords"]

    h_RP_f = s2.build_sz_basis_bond_op().real
    h2_leg_int = np.round(2.0 * h_RP_f).astype(np.int64)
    assert np.allclose(h2_leg_int, 2.0 * h_RP_f, atol=1e-13)
    v4 = [-3, 1, 1, 1]
    h8_v_int = np.diag([v4[i] + v4[j] for i in range(4) for j in range(4)]).astype(np.int64)

    # Compact escalating bond dimensions
    CFG_LADDER = [(1, 1, 0), (2, 1, 0), (2, 2, 0), (1, 2, 1), (2, 3, 1)]
    certs = []
    prev_A_by_cfg = {}

    for idx, ch in enumerate(chords):
        t0 = time.time()
        sub = ch["subband"]
        p0, p1 = float(Fraction(ch["p0"])), float(Fraction(ch["p1"]))
        p_mid = 0.5 * (p0 + p1)
        Jp_mid, Jl_mid = (1.0, p_mid) if sub == "A" else (p_mid, 1.0)

        # Start from smaller chi_cfg on easy chords, skip tiny chi on weak-end B2
        if sub == "A":
            cfgs = CFG_LADDER
        elif sub == "B1":
            cfgs = [(2, 2, 0), (1, 2, 1), (2, 3, 1)]
        else:
            # B2_1..B2_3 near weak end need chi=12..16; B2_4..B2_8 can try chi=8..16
            cfgs = [(1, 2, 1), (2, 3, 1)] if p0 < 0.82 else [(2, 2, 0), (1, 2, 1), (2, 3, 1)]

        cert = None
        L_orig = int(ch["L_trial"])
        n_max = int(ch["n_max"])
        # Try manifest L_trial first, then allow kMult + 1 (and + 2 if needed) so tail decays!
        opt_cache = {}
        for L_try in (L_orig, L_orig + 2 * n_max, L_orig + 4 * n_max):
            for cfg in cfgs:
                if cfg not in opt_cache:
                    init_A = prev_A_by_cfg.get(cfg)
                    A_opt, E_inf = optimize_mps(Jp_mid, Jl_mid, cfg, h_RP_f, seeds=(7, 8, 9), init_A=init_A)
                    prev_A_by_cfg[cfg] = A_opt
                    opt_cache[cfg] = A_opt
                A_opt = opt_cache[cfg]
                for sq in (5000, 10000):
                    cert = certify_chord_mps(ch, A_opt, cfg, h2_leg_int, h8_v_int, S_Q=sq, L_trial_override=L_try)
                    if cert is not None:
                        break
                if cert is not None:
                    break
            if cert is not None:
                break

        assert cert is not None, f"FAILED to certify PSD MPS for chord {ch['id']}!"
        certs.append(cert)
        ep0, ep1 = cert["diagnostics"]["endpoints"]
        l_tag = f"L={cert['L_trial']}" + ("*" if cert["L_trial"] != L_orig else " ")
        print(
            f"[{idx+1:2d}/24] {ch['id']:5s} [{ch['p0']:>5s}, {ch['p1']:<5s}] {l_tag} chi={cert['chi']:2d} "
            f"maxd={cert['diagnostics']['max_block_dim']:2d} q={cert['q_cap']:<7s} "
            f"p0={ep0['cert_upper_norm']:+.2e} p1={ep1['cert_upper_norm']:+.2e} "
            f"(dk={ep0['dk_norm']:.1e}, tail={ep0['tail_norm']:.1e}) {time.time()-t0:.1f}s",
            flush=True,
        )

    out_path = ROOT / "data" / "production_24_mps_certs.json"
    out_path.write_text(json.dumps({"chords": certs}, indent=2) + "\n")
    print(f"\nALL 24/24 CHORDS EXACT-INTEGER PSD MPS CERTIFIED -> {out_path} in {time.time()-t_all:.1f}s!")


if __name__ == "__main__":
    main()
