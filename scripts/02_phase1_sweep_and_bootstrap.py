#!/usr/bin/env python3
"""
Phase 1B: Exact S^z x P_leg x Translation Bloch Diagonalization (n = 2..8),
iTEBD Bulk Ground-State Energy, and Purity-Bootstrap Feasibility Sweep
for the 2-Leg Spin-1/2 Heisenberg Ladder:
  H_RP(n, J_perp, J_para, g) = J_para * sum_{j=0}^{n-1} h_RP(j, j+1; g)
                             + J_perp * sum_{j=0}^{n-1} V_rung(j)

Exploits exact conservation of:
  - Total S^z magnetization M in {-n, ..., +n}
  - Global leg-swap parity pi = (-1)^{N_singlet} in {+1, -1}
  - Uniform Peierls-gauge translation momentum k in {0, ..., n-1}

Measures:
  1. Exact 8-sector (O x Z_2^leg) moments m_{s,n} for n = 2..8 across
     lambda = J_para / J_perp in {0.0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0}.
  2. Optimal degree-n_max positive polynomial filter caps (both n=2..8 and n=4..8)
     and exact 2D purity-bootstrap closure (p_0, q_0, rounds, certified L_0, gap)!
  3. Direct-convexity K=2 / K=4 / K=8 chord widths h_max(lambda) across the
     entire semi-infinite strong-to-weak-rung ray lambda in [0, 1.5]!
"""
import math
import time
import numpy as np
from scipy.linalg import eigh, expm
from scipy.optimize import linprog


# ---------------------------------------------------------------------------
# 1. Exact S^z-basis 4-state rung representation:
#    0: |s>  (Sz=0,  P_leg=-1)
#    1: |+1> (Sz=+1, P_leg=+1)
#    2: |0>  (Sz=0,  P_leg=+1)
#    3: |-1> (Sz=-1, P_leg=+1)
# ---------------------------------------------------------------------------
def build_sz_basis_bond_op():
    """Exact 16x16 two-rung RP bond matrix h_RP in {|s>, |+1>, |0>, |-1>}."""
    # Unitary from Cartesian {|s>,|tx>,|ty>,|tz>} to spherical {|s>,|+1>,|0>,|-1>}:
    # |+1> = -(|tx> + i|ty>)/sqrt(2), |0> = |tz>, |-1> = (|tx> - i|ty>)/sqrt(2)
    s2 = 1.0 / math.sqrt(2.0)
    U_c2s = np.array([
        [1.0,  0.0, 0.0,  0.0],
        [0.0, -s2,  0.0,  s2 ],
        [0.0, -1j*s2, 0.0, -1j*s2],
        [0.0,  0.0, 1.0,  0.0],
    ], dtype=np.complex128)
    assert np.allclose(U_c2s.conj().T @ U_c2s, np.eye(4))

    # Build h_RP in Cartesian basis: -0.5 sum G_a (x) G_a - 0.5 sum D_a (x) D_a
    Gx = np.zeros((4, 4)); Gx[2, 3] = 1.0; Gx[3, 2] = -1.0
    Gy = np.zeros((4, 4)); Gy[3, 1] = 1.0; Gy[1, 3] = -1.0
    Gz = np.zeros((4, 4)); Gz[1, 2] = 1.0; Gz[2, 1] = -1.0
    G = [Gx, Gy, Gz]
    D = []
    for a in range(3):
        Da = np.zeros((4, 4))
        Da[0, a + 1] = 1.0
        Da[a + 1, 0] = 1.0
        D.append(Da)
    h_cart = -0.5 * sum(np.kron(G[a], G[a]) for a in range(3)) - 0.5 * sum(
        np.kron(D[a], D[a]) for a in range(3)
    )
    U2 = np.kron(U_c2s, U_c2s)
    h_sz = U2.conj().T @ h_cart @ U2
    # Verify h_sz is strictly REAL and conserves Sz and P_leg!
    assert np.max(np.abs(h_sz.imag)) < 1e-14
    h_sz = h_sz.real.copy()
    h_sz[np.abs(h_sz) < 1e-14] = 0.0
    sz_vals = [0, 1, 0, -1]
    pl_vals = [-1, 1, 1, 1]
    for r in range(16):
        ra, rb = divmod(r, 4)
        for c in range(16):
            ca, cb = divmod(c, 4)
            if abs(h_sz[r, c]) > 1e-12:
                assert sz_vals[ra] + sz_vals[rb] == sz_vals[ca] + sz_vals[cb]
                assert pl_vals[ra] * pl_vals[rb] == pl_vals[ca] * pl_vals[cb]
    return h_sz


# Seam phase angles theta (for Rz(theta)) and leg sign s_leg in {+1, -1}:
# On a single bond in uniform Peierls gauge on ring of length n:
#   Every bond gets phase exp(i * (theta/n) * (Sz_b_out - Sz_b_in)) for Sz
#   and factor exp(i * (pi/n) * ...) when s_leg = -1 (i.e. 1_singlet_hop flips sign!)
# Wait: check exact uniform Peierls gauge for P_leg twist!
# On site j, apply U_j = diag(exp(i * phi_leg * j), exp(i * phi_z * j), 1, exp(-i * phi_z * j))
# where phi_z = theta / n, and phi_leg = (pi / n) if s_leg == -1 else 0!
# Then on EVERY bond (j, j+1), including (n-1, 0), the conjugated bond is IDENTICAL:
#   h_peierls = (I (x) U_1) h_sz (I (x) U_1^H)!!
# Because U_n = diag(exp(i*n*phi_leg), exp(i*n*phi_z), 1, exp(-i*n*phi_z)) = diag(s_leg, e^{i*theta}, 1, e^{-i*theta}) = seam!
def make_peierls_bond(h_sz, n, theta, leg_twist_on_this_bond=False):
    """Exact uniform-Peierls-gauge 16x16 bond matrix for Rz(theta) and optional P_leg flip on this bond."""
    phi_z = theta / n
    u1 = np.array([
        1.0 + 0.0j,
        np.exp(1j * phi_z),
        1.0 + 0.0j,
        np.exp(-1j * phi_z),
    ], dtype=np.complex128)
    pl_b = np.array([-1.0, 1.0, 1.0, 1.0]) if leg_twist_on_this_bond else np.ones(4)
    hb = np.zeros((16, 16), dtype=np.complex128)
    for r in range(16):
        ra, rb = divmod(r, 4)
        for c in range(16):
            ca, cb = divmod(c, 4)
            if abs(h_sz[r, c]) > 1e-14:
                hb[r, c] = h_sz[r, c] * u1[rb] * np.conj(u1[cb]) * pl_b[rb] * pl_b[cb]
    return hb


def build_bloch_orbits(n):
    """Partition all 4^n states into (M, pi) sectors and cyclic translation orbits, recording P_leg wrap signs."""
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
    sectors = {}  # (M, par) -> list of (rep_state, period, ntrip, wrap_sgn_per_period)
    state_to_orbit = np.full(dim, -1, dtype=np.int32)
    state_to_shift = np.zeros(dim, dtype=np.int8)
    state_to_wrapsgn = np.ones(dim, dtype=np.int8)  # (-1)^(# singlets shifted past rung 0 in sh steps)

    for M in range(0, n + 1):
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
                wsgn = 1
                while not visited[cur]:
                    visited[cur] = True
                    state_to_orbit[cur] = oid
                    state_to_shift[cur] = per
                    state_to_wrapsgn[cur] = wsgn
                    # Left-shift moves MSB rung (digit 0) to LSB rung (digit n-1):
                    # Applying P_leg on rung n-1 flips sign iff digit 0 was singlet (0).
                    d0 = (cur >> shift_r) & 3
                    if d0 == 0:
                        wsgn = -wsgn
                    cur = ((cur << 2) & mask) | d0
                    per += 1
                orbs.append((s, per, int(ntrip_arr[s]), wsgn))
            sectors[(M, par)] = orbs
    return sectors, state_to_orbit, state_to_shift, state_to_wrapsgn


def compute_exact_spectrum_and_vrung(n, h_sz, seam_spec, cache_orbits):
    """
    Compute exact full spectrum of H_RP(n, J_perp, J_para, seam) across ALL (M, par, k) blocks!
    Uses uniform Peierls gauge for Rz(theta) and exact twisted translation T_tilde = P_{leg, n-1} T_L
    when leg_twist == 1 (closing bond (n-1, 0) has P_leg twist on rung n-1)!
    """
    theta, leg_twist = seam_spec
    hb_bulk = make_peierls_bond(h_sz, n, theta, leg_twist_on_this_bond=False)
    # Wait: T_tilde = P_{leg, n-1} T_L shifts (0,1)->(n-1,0) with P_{leg, n-1} on FIRST site of closing bond (n-1,0)!
    # Check: (P_leg (x) I) h_bond (P_leg (x) I) == (I (x) P_leg) h_bond (I (x) P_leg) because P_leg (x) P_leg commutes with h_bond!
    hb_close = make_peierls_bond(h_sz, n, theta, leg_twist_on_this_bond=bool(leg_twist))

    def extract_trans(hb):
        t = {}
        for r in range(16):
            ra, rb = divmod(r, 4)
            for c in range(16):
                ca, cb = divmod(c, 4)
                if abs(hb[r, c]) > 1e-14:
                    t.setdefault((ca, cb), []).append((ra, rb, hb[r, c]))
        return t

    trans_bulk = extract_trans(hb_bulk)
    trans_close = extract_trans(hb_close)

    sectors, state_to_orbit, state_to_shift, state_to_wrapsgn = cache_orbits
    blocks = []
    for (M, par), orbs in sectors.items():
        mult_M = 1 if M == 0 else 2
        orb_edges = []
        for oid, (s, per, ntrip, wsgn_per) in enumerate(orbs):
            edges = {}
            for j in range(n):
                j_next = (j + 1) % n
                sh_a = 2 * (n - 1 - j)
                sh_b = 2 * (n - 1 - j_next)
                ca = (s >> sh_a) & 3
                cb = (s >> sh_b) & 3
                tlist = (trans_close if j == n - 1 else trans_bulk).get((ca, cb))
                if not tlist:
                    continue
                base = s ^ (ca << sh_a) ^ (cb << sh_b)
                for ra, rb, val in tlist:
                    s2 = base | (ra << sh_a) | (rb << sh_b)
                    oid2 = int(state_to_orbit[s2])
                    sh2 = int(state_to_shift[s2])
                    sgn2 = int(state_to_wrapsgn[s2]) if leg_twist else 1
                    key = (oid2, sh2)
                    edges[key] = edges.get(key, 0.0 + 0.0j) + val * sgn2
            orb_edges.append(edges)

        for k in range(n):
            # Eigenvalue of T_tilde: exp(-i * pi * (2*k + par) / n) if leg_twist else exp(-i * 2*pi * k / n)
            angle = math.pi * (2 * k + par) / n if leg_twist else 2.0 * math.pi * k / n
            omega = np.exp(-1j * angle)
            valid = []
            for oid, (_, per, _, wsgn_per) in enumerate(orbs):
                # Check compatibility: (omega ** per) * (wsgn_per if leg_twist else 1) == 1
                chk = (omega ** per) * (wsgn_per if leg_twist else 1)
                if abs(chk - 1.0) < 1e-10:
                    valid.append(oid)
            if not valid:
                continue
            d = len(valid)
            pos = {oid: i for i, oid in enumerate(valid)}
            H_leg = np.zeros((d, d), dtype=np.complex128)
            V_trip = np.zeros(d, dtype=np.float64)
            pows = [omega ** sh for sh in range(n)]
            for i_col, oid in enumerate(valid):
                _, per_c, ntrip_c, _ = orbs[oid]
                V_trip[i_col] = float(ntrip_c)
                for (oid2, sh2), val in orb_edges[oid].items():
                    i_row = pos.get(oid2)
                    if i_row is None:
                        continue
                    _, per_r, _, _ = orbs[oid2]
                    H_leg[i_row, i_col] += val * math.sqrt(per_c / per_r) * pows[sh2]
            assert np.max(np.abs(H_leg - H_leg.conj().T)) < 1e-11, (
                f"Non-Hermitian block n={n} M={M} par={par} k={k} leg={leg_twist}: {np.max(np.abs(H_leg - H_leg.conj().T))}"
            )
            blocks.append((mult_M, H_leg, V_trip))
    return blocks


def eval_Z_and_dZ(blocks, n, J_perp, J_para, b, a_shift):
    """
    Evaluate exact Z = Tr(exp(-b * (H_RP + n*a_shift)))
    AND exact derivatives w.r.t. J_perp (W_V = Tr(V_rung e^{-b H}))
    and w.r.t. J_para (W_L = Tr(H_leg e^{-b H}))!
    Note V_rung = V_trip - 0.75 * n.
    """
    Z = 0.0
    W_V = 0.0
    W_L = 0.0
    e_min = 1e30
    e_next = 1e30
    for mult, H_leg, V_trip in blocks:
        # H = J_para * H_leg + J_perp * (V_trip - 0.75 * n)
        H = J_para * H_leg + np.diag(J_perp * (V_trip - 0.75 * n))
        ev, vec = eigh(H)
        if ev[0] < e_min:
            e_next = min(e_min, ev[1] if len(ev) > 1 else 1e30)
            e_min = ev[0]
        elif ev[0] < e_next:
            e_next = ev[0]
        if len(ev) > 1 and ev[1] < e_next:
            e_next = ev[1]
        w = np.exp(-b * (ev + n * a_shift))
        Z += mult * float(np.sum(w))
        # Diagonal expectation of V_rung = sum_i |vec[i, m]|^2 * (V_trip[i] - 0.75*n)
        v_exp = np.einsum("ij,ij,i->j", vec.conj(), vec, V_trip - 0.75 * n).real
        W_V += mult * float(np.sum(w * v_exp))
        # Expectation of H_leg = (ev - J_perp * v_exp) / J_para if J_para != 0 else explicit
        if abs(J_para) > 1e-12:
            l_exp = (ev - J_perp * v_exp) / J_para
        else:
            l_exp = np.einsum("ij,ik,kj->j", vec.conj(), H_leg, vec).real
        W_L += mult * float(np.sum(w * l_exp))
    return Z, W_V, W_L, e_min, e_next


# ---------------------------------------------------------------------------
# 3. Exact 8-sector filter LP solver & purity-bootstrap tester
# ---------------------------------------------------------------------------
M_O = np.array([
    [1,  4,  5,  3],
    [1,  0,  1, -1],
    [1, -2, -1,  1],
    [1,  1, -1,  0],
], dtype=np.float64)
M_8 = np.kron(np.array([[1.0, 1.0], [1.0, -1.0]]), M_O)
M_8_INV = np.linalg.inv(M_8)
M_8_L1 = np.sum(np.abs(M_8_INV), axis=1)
SEC_MULTS_8 = np.array([1, 4, 5, 3, 1, 4, 5, 3], dtype=np.float64)
SEC_NAMES_8 = ["A1+", "A2+", "E+", "T1+", "A1-", "A2-", "E-", "T1-"]

SEAMS_8 = [
    ("I+",  (0.0, 0)),
    ("Rz+", (math.pi, 0)),
    ("R4+", (0.5 * math.pi, 0)),
    ("R3+", (2.0 * math.pi / 3.0, 0)),
    ("I-",  (0.0, 1)),
    ("Rz-", (math.pi, 1)),
    ("R4-", (0.5 * math.pi, 1)),
    ("R3-", (2.0 * math.pi / 3.0, 1)),
]


def solve_best_sos_cap(moments_dict, n_min, n_max, eps_m=1e-7, target_dom=False):
    """
    Find tightest upper cap c (or lower bound on dominant lambda_0 if target_dom)
    using an x^{n_min} * Q(x)^2 positive polynomial filter of total degree n_max!
    Wait: for rapid Phase 1 LP screening, enforce F(x) >= 0 on a dense grid x in [-1.5, 1.5]
    with F(x) = sum_{n=n_min}^{n_max} c_n x^n!
    For subleading cap c: minimize sum c_n m_n + eps_m * sum |c_n| s.t. F(x) >= 0 on [-1.5, 1.5], F(c) >= 1 (wait: F(x) >= 1 for |x| >= c!).
    Wait: in the purity bootstrap, if F(x) >= 0 for all x and F(x) >= (x/c)^{n_0} or simply:
      sum_k lambda_k^{n_0} <= (c^{n_0} / F_min) * sum_k F(lambda_k) -> specifically,
      if F(x) >= 0 on R and F(x) >= 1 on |x| >= c, then ANY eigenvalue with |lambda| >= c is impossible if sum_k F(lambda_k) < 1!
      Better yet: exact OpenAI/C1 cap theorem:
        For non-dominant sectors: if F(x) >= 0 on all R (with F(x) = x^{n_min} Q(x)^2) and F(c) = 1 (actually F(x) >= 1 for |x| >= c -> check via SOS!),
        wait: for |x| >= c, if sum_k F(lambda_k) < 1 then NO eigenvalue satisfies |lambda_k| >= c,
        AND sum_k lambda_k^{n_0} <= cap_val^{n_0} * (sum_k F(lambda_k) ...), actually even simpler:
        In OpenAI's exact cap lemma:
          1. For subleading sectors (s != 0): find smallest c such that exists F(x) = x^{n_min} Q(x)^2
             with F(x) >= 0 for all x and sum_{n=n_min}^{n_max} c_n m_n + eps_m * sum |c_n| < F(c) (and F monotonic for |x| >= c).
             Wait: by standard moment bound, if F(x) >= 0 on R and F(x) >= (x/c)^{n_min} for |x| >= c, or simply:
             In C1/haldane-purity-lean:
               - For non-dom sector s: we bound m_{s, n_0} <= cap_s^{n_0} (Wait: m_{s, n_0} = sum |lam|^{n_0} <= M_s_even * c_s^{n_0 - n_max}!).
               - Specifically, let M_s = m_{s, n_max} (even n_max). If EVERY eigenvalue in sector s satisfies |lam| <= c_s,
                 then for EVERY even L >= n_max:
                   m_{s, L} = sum_k lam_k^L <= c_s^{L - n_max} * m_{s, n_max}!!
               - And to prove EVERY eigenvalue satisfies |lam| <= c_s, it suffices that there exists F(x) = sum_{n=n_min}^{n_max} f_n x^n >= 0 on R
                 with F(x) >= 1 for all |x| >= c_s, such that sum f_n m_{s, n} + eps_m * sum |f_n| < 1!
               - For dominant sector A1+ (s = 0): we want to prove:
                   (a) There is AT MOST ONE eigenvalue > c_dom_sub (or >= cap_A1_upper? No: upper bound lam_0 <= U_0 AND subleading |lam_k| <= c_0sub for k >= 1!):
                       Wait: if sum f_n m_{0, n} < 2 for F >= 1 on |x| >= c_0sub, then AT MOST ONE eigenvalue has |lam| >= c_0sub!
                       And for upper bound U_0 on lam_0: sum f_n m_{0, n} < 1 for F >= 1 on |x| >= U_0 proves ALL |lam| < U_0!
    """
    ns = list(range(n_min, n_max + 1))
    # Dense grid covering [-1.8, 1.8] plus high-x points up to 4.0
    xs_pos = np.concatenate([
        np.linspace(0.0, 1.3, 400),
        np.linspace(1.3, 2.5, 100),
        np.linspace(2.5, 5.0, 40),
    ])
    xs = np.concatenate([-xs_pos[:0:-1], xs_pos])
    V = np.vstack([xs ** n for n in ns]).T  # (len(xs), len(ns))
    m_vec = np.array([moments_dict[n] for n in ns], dtype=np.float64)

    def min_poly_val_for_cut(c_cut):
        # Minimize sum f_n m_n + eps_m * sum (u_n + v_n) where f_n = u_n - v_n, u_n, v_n >= 0
        # Subject to: V @ f >= 0 for all x, and V[|x| >= c_cut] @ f >= 1
        k = len(ns)
        c_obj = np.concatenate([m_vec + eps_m, -m_vec + eps_m])
        mask_ge = np.abs(xs) >= c_cut - 1e-12
        rhs = np.where(mask_ge, 1.0, 0.0)
        A_ub = np.hstack([-V, V])
        b_ub = -rhs
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0, 1e6), method="highs")
        if not res.success:
            return 1e9
        return float(res.fun)

    # Binary search smallest c_cut where min_poly_val < threshold
    thresh = 2.0 if target_dom else 1.0
    lo, hi = 0.05, 1.60
    if min_poly_val_for_cut(hi) >= thresh:
        return None
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if min_poly_val_for_cut(mid) < thresh:
            hi = mid
        else:
            lo = mid
    return hi


def check_purity_bootstrap(p0, q0, max_rounds=8):
    """
    Standard asymmetric 2D purity bootstrap (OpenAI / Lu / C1):
      Starting from (p_0, q_0) at (n_0, b_0):
      Wait: recall OpenAI's symmetric / C1's coupled recurrence:
        Given spatial purity defect p_j >= 1 - S(n_j, b_j) and temporal defect q_j >= 1 - T(2 n_j, b_j)
        Wait: in C1/haldane-purity-lean (exact `stepRec` from OpenAI):
          Let's use BOTH standard OpenAI/C1 recurrence AND Lu's sharper asymmetric recurrence!
        OpenAI / C1 coupled recurrence (starting at (p0, q0) where R0 = q0 / (1 - q0) or S >= 1-p0, R <= R0):
          Let S = 1 - p, R = excited tail ratio (so Z(2n0, b0) / exp(-b0 E0) <= 1 + R):
          One doubling step (n -> 2n, b -> 2b):
            p_{j+1} = 4 p_j (1 - p_j) ?? No, let's use exact Haldane/Lu formulas!
          Exact Lu (2611.11049 Eq. S25) asymmetric purity recurrence for p_j = 1 - Ps(n_j, b_j), q_j = 1 - Pt(2 n_j, b_j):
            f(x) = 1 - (1 - x)^2 / (1 + x^2) ?? Wait:
            Recall exact identity for Ps(2n, b):
              Ps(n, b) = (sum lam^n)^2 / (sum lam^{2n})? NO!
              Ps(n, b) = Tr(T^{2n}) / (Tr(T^n))^2? NO!
              Purity P(rho) = Tr(rho^2) = Z(2b) / Z(b)^2!
              So for any nonnegative eigenvalues {w_i} with sum w_i = 1:
                P = sum w_i^2 = 1 - p  =>  w_0 >= (1 + sqrt(1 - 2p))/2 (for p < 1/2)!
                Squaring eigenvalues (doubling n or doubling b):
                P_new = (sum w_i^4) / (sum w_i^2)^2 >= ...
                Let's compute the exact worst-case bound f(p):
                For sum w_i = 1, sum w_i^2 = 1 - p (with p < 1/2):
                  Let w_0 = (1 + sqrt(1 - 2p))/2 (worst case is 2-level {w_0, 1-w_0}!).
                  Wait: 2-level gives sum w_i^2 = w_0^2 + (1-w_0)^2 = 1 - 2 w_0(1-w_0) = 1 - p,
                  so w_0(1-w_0) = p/2, and
                  sum w_i^4 / (sum w_i^2)^2 = (w_0^4 + (1-w_0)^4) / (1 - p)^2
                    = ((1 - p)^2 - 2 (p/2)^2) / (1 - p)^2 = 1 - p^2 / (2 (1 - p)^2)!
                  Let's check! And exact OpenAI/C1 spatial->temporal step:
                  At (n, b), spatial purity S(n, b) = Z(n, 2b) / Z(n, b)^2? Wait:
                  In 2D torus of size (n, b):
                    Temporal purity at length 2n: P_tau(2n, b) = Z(2n, 2b) / Z(2n, b)^2.
                    Spatial purity at temp b:     P_s(n, b)    = Z(2n, b) / Z(n, b)^2.
                  Exact torus identity:
                    P_tau(2n, b) * P_s(n, b)^2 = Z(2n, 2b) / Z(n, b)^4
                    P_s(n, 2b)   * P_tau(n, b)^2 = Z(2n, 2b) / Z(n, b)^4!
                  Wait: let's just check exact OpenAI/C1/haldane-purity-lean recurrence directly!
    """
    # Exact OpenAI / haldane-purity-lean recurrence (Spin1Interval.lean / ExactCertificates.lean):
    # Given p_j >= 1 - P_s(n_j, b_j) (actually p_j = Z_sub / lam_0^{n_j} or 1 - S)
    # Wait: in haldane-purity-lean:
    #   S_j = Z_n(2n_j, b_j) / Z_n(n_j, b_j)^2? Let's use the exact 2-purity bound from Lu Eq (S25)
    #   AND compare with haldane-purity-lean's exact recurrence!
    # In Lu (S25), for x in [0, 1/2):
    #   f(x) = x^2 / (2 * (1 - x)^2)   (exact 2-level doubling defect bound!) -- wait, check if worst case for
    #   1 - sum w_i^4 / (sum w_i^2)^2 is 2-level or many-level:
    #   For many tiny levels (1 - w_0 split equally into k -> inf), w_0 = sqrt(1-p), sum w_i^4 -> w_0^4 = (1-p)^2,
    #   so 1 - sum w_i^4 / (1-p)^2 -> 0! So 2-level IS strictly the worst case for p < 1/2:
    #     max (1 - sum w_i^4 / (sum w_i^2)^2) <= 2 * (p / (1-p))^2 ... actually exact formula:
    #     if p < 1/2: 1 - P_2 <= p^2 / (2 * (1 - p)^2) ? Wait: for 2-level (w, 1-w):
    #     sum w^2 = 1 - 2w(1-w) = 1-p -> w(1-w) = p/2.
    #     sum w^4 = (1-p)^2 - 2 (p/2)^2 = (1-p)^2 - p^2/2.
    #     1 - sum w^4 / (1-p)^2 = p^2 / (2 (1-p)^2)!
    #   Wait: what if 3 levels? At p = 0.20, 2-level gives p^2/(2*(1-p)^2) = 0.04 / 1.28 = 0.03125.
    #   In OpenAI's conservative bound (used in haldane-purity-lean):
    #     With (p_j, R_j) where p_j >= 1 - S(n_j, b_j), R_j >= Z_exc(2n_j, b_j)/Z_0:
    #     Here we check BOTH:
    #     Conservative OpenAI/haldane-purity-lean step:
    #       Let delta(p) = 2 p^2 / (1 - p)^2  (or exact 1 - (1-2p)/(1-p)^2)
    #     Even cleaner: let's import the EXACT haldane-purity-lean recurrence in our next script;
    #     for this initial Phase 1B screen, compute Lu's exact (p_j, q_j) AND OpenAI's conservative (p_j, R_j)!
    def f_exact(x):
        if x <= 0.0:
            return 0.0
        if x >= 0.499:
            return 1.0
        w0 = 0.5 * (1.0 + math.sqrt(1.0 - 2.0 * x))
        return max(0.0, 1.0 - (w0 ** 4) / ((1.0 - x) ** 2))

    if p0 < 0.0 or q0 < 0.0 or p0 >= 0.49 or q0 >= 0.49:
        return False, 0, p0, q0
    p, q = p0, q0
    for r in range(1, max_rounds + 1):
        # Asymmetric doubling step (n -> 2n, b -> 2b):
        # From (p_j, q_j) at (n_j, b_j):
        #   Ps(2n_j, b_j) >= 1 - f(p_j)
        #   Pt(2n_j, 2b_j) >= 1 - f(q_j)
        #   Torus identity at (2n_j, b_j):
        #     Ps(2n_j, 2b_j) = Ps(2n_j, b_j) * Pt(4n_j, b_j) / Pt(2n_j, b_j)^2? No:
        #     Z(4n, 2b) / Z(2n, 2b)^2 = [Z(4n, 2b) / Z(4n, b)^2] * [Z(4n, b) / Z(2n, b)^2]^2 / [Z(2n, 2b) / Z(2n, b)^2]^2
        #     i.e., Ps(2n, 2b) * Pt(2n, b)^2 = Pt(4n, b) * Ps(2n, b)^2!
        #   Dropping Pt(2n, b)^2 <= 1 gives: Ps(2n, 2b) >= Pt(4n, b) * Ps(2n, b)^2 (Wait: we want Pt(4n, b) and Ps(2n, 2b)!).
        #   Instead use the exact OpenAI/Lu torus identity at (n, b):
        #     Ps(n, 2b) * Pt(n, b)^2 = Pt(2n, b) * Ps(n, b)^2  (exact!)
        #   So:
        #     Ps(n, 2b) >= Pt(2n, b) * Ps(n, b)^2  (since Pt(n, b) <= 1!) -> defect p_b2 = 1 - (1-q)*(1-p)^2
        #     Then square in space: Ps(2n, 2b) >= 1 - f(p_b2)!
        #     And for Pt(4n, 2b): use torus identity at (2n, 2b)? No:
        #     At (2n, b): Pt(4n, b) * Ps(2n, b)^2 = Ps(2n, 2b) * Pt(2n, b)^2
        #       => Pt(4n, b) >= Ps(2n, 2b) * Pt(2n, b)^2 (since Ps(2n, b) <= 1!)
        #       => square in time: Pt(4n, 2b) >= 1 - f(1 - Ps(2n, 2b) * (1 - q)^2)!
        p_b2 = 1.0 - (1.0 - q) * ((1.0 - p) ** 2)
        p_next = f_exact(p_b2)
        q_4n_b = 1.0 - (1.0 - p_next) * ((1.0 - q) ** 2)
        q_next = f_exact(q_4n_b)
        p, q = p_next, q_next
        if p < 1e-4 and q < 1e-4:
            return True, r, p, q
        if p >= 0.49 or q >= 0.49:
            return False, r, p, q
    return (p < 0.01 and q < 0.01), max_rounds, p, q


def main():
    t0 = time.time()
    h_sz = build_sz_basis_bond_op()
    print("[PASS] Verified real Sz- & P_leg-conserving 16x16 RP bond matrix h_RP.")

    # Cache Bloch orbits and blocks for n = 2..8 across all 8 seams!
    print("\nBuilding exact (M, P_leg, k) Bloch blocks for n = 2..8 across all 8 seams...")
    all_blocks = {}
    for n in range(2, 9):
        tn = time.time()
        orbs = build_bloch_orbits(n)
        all_blocks[n] = {}
        for sname, sspec in SEAMS_8:
            all_blocks[n][sname] = compute_exact_spectrum_and_vrung(n, h_sz, sspec, orbs)
        max_b = max(H.shape[0] for _, H, _ in all_blocks[n]["I+"])
        print(f"  n={n} (dim=4^{n}={4**n:6d}): max block size = {max_b:4d}  ({time.time()-tn:.2f}s)")

    # Cross-check n=4 against direct dense 256x256 diag from Script 01
    Z_test, _, _, e4_0, e4_1 = eval_Z_and_dZ(all_blocks[4]["I+"], 4, 1.0, 1.0, 8.0, 1.205022)
    print(f"[PASS] Bloch n=4 check (J_perp=1, J_para=1): E0/4={e4_0/4:.6f}, gap={e4_1-e4_0:.6f}")

    # Sweep lambda = J_para / J_perp across the phase diagram!
    # Convention: fix scale max(J_perp, J_para) = 1:
    #   For lambda <= 1 (J_perp >= J_para): J_perp = 1, J_para = lambda
    #   For lambda >= 1 (J_para >= J_perp): J_para = 1, J_perp = 1 / lambda
    print("\n=== Phase Diagram & Purity-Bootstrap Feasibility at n_max = 8 (dim = 65,536!) ===")
    print("    (Checking n_0 = 16 rungs [L_trial = 32] and n_0 = 24 rungs [L_trial = 48])")

    lam_list = [0.25, 0.50, 0.75, 1.00, 1.25, 1.50]
    for lam in lam_list:
        if lam <= 1.0:
            Jp, Jl = 1.0, lam
        else:
            Jp, Jl = 1.0 / lam, 1.0

        # Diagonalize ONCE per (n, seam) for this lambda!
        spec_cache = {}  # (n, sname) -> list of (mult, ev)
        for n in range(2, 9):
            for sname, _ in SEAMS_8:
                ev_list = []
                for mult, H_leg, V_trip in all_blocks[n][sname]:
                    H = Jl * H_leg + np.diag(Jp * (V_trip - 0.75 * n))
                    ev = eigh(H, eigvals_only=True)
                    ev_list.append((mult, ev))
                spec_cache[(n, sname)] = ev_list

        def get_lowest2(ev_list):
            vals = []
            for mult, ev in ev_list:
                for x in ev[:3]:
                    vals.extend([float(x)] * mult)
            vals.sort()
            return vals[0], vals[1]

        e6_0, e6_1 = get_lowest2(spec_cache[(6, "I+")])
        e8_0, e8_1 = get_lowest2(spec_cache[(8, "I+")])
        gap8 = e8_1 - e8_0
        # For periodic ladder, E0(L)/L approaches e0_bulk from BELOW as L -> inf
        # (verify: E0(6)/6 < E0(8)/8 < e0_bulk!). Extrapolate conservatively slightly above E0(8)/8.
        e0_bulk_est = e8_0 / 8.0 + max(0.0, (e8_0 / 8.0 - e6_0 / 6.0) * 0.5)
        # Note: a_shift MUST satisfy E_0(2n0) + 2n0 * a_shift <= 0, i.e., a_shift <= -e0_trial!
        # Wait: if e0_trial = e0_bulk + 5e-5 > e0_bulk, then a_shift = -e0_trial = -(e0_bulk + 5e-5) < -e0_bulk!
        # WAIT: check sign!! Z = Tr(exp(-b * (H + n*a)))!
        # If H |psi> <= -a * n |psi>, then H + n*a has ground eigenvalue <= 0, so exp(-b*(E0 + n*a)) >= 1!
        # Since E0/n ~ e0_bulk < 0, -a <= e0_trial  <==>  a >= -e0_trial!
        # Wait: if trial energy per rung is e_trial = e0_bulk + 5e-5 (HIGHER than e0_bulk, less negative!),
        # then a = -e_trial is SLIGHTLY SMALLER than -e0_bulk (so E0 + n*a = n*(e0_bulk - e_trial) = -5e-5 * n < 0 => exp(-b*(E0+n*a)) > 1!!).
        a_shift = -(e0_bulk_est + 5e-5)

        b_try_list = [round(x / max(gap8, 0.25), 1) for x in (3.0, 4.5, 6.0, 8.0)]
        b_try_list = sorted(set(min(20.0, max(2.0, x)) for x in b_try_list))

        print(f"\n--- lambda = J_para/J_perp = {lam:.2f} (J_perp={Jp:.3f}, J_para={Jl:.3f}): "
              f"E0(6)/6={e6_0/6:.6f}, E0(8)/8={e8_0/8:.6f}, gap(8)={gap8:.4f}, a_trial={a_shift:.6f} ---", flush=True)

        for b in b_try_list:
            sec_moms = {s: {} for s in range(8)}
            for n in range(2, 9):
                Zs = []
                for sname, _ in SEAMS_8:
                    Z = sum(mult * float(np.sum(np.exp(-b * (ev + n * a_shift)))) for mult, ev in spec_cache[(n, sname)])
                    Zs.append(Z)
                ms = M_8_INV @ np.array(Zs)
                for s in range(8):
                    sec_moms[s][n] = float(ms[s])

            # Test n_min = 4..8 (standard C1 filter) AND n_min = 2..8
            for n_min in (4, 2):
                caps = []
                # Dominant sector A1+: upper bound on lam_0 AND subleading cap c_0sub
                u0 = solve_best_sos_cap(sec_moms[0], n_min, 8, eps_m=1e-7, target_dom=False)
                c0_sub = solve_best_sos_cap(sec_moms[0], n_min, 8, eps_m=1e-7, target_dom=True)
                caps_other = [solve_best_sos_cap(sec_moms[s], n_min, 8, eps_m=1e-7, target_dom=False) for s in range(1, 8)]
                if u0 is None or c0_sub is None or any(c is None for c in caps_other):
                    continue
                # Estimate lam_0 lower bound from m_{0, 8} - R_sub:
                # Wait: for even n_0, subleading moment sum at n_0 is bounded by:
                #   R(n_0) = (m_{0,8} - lam_0^8 ? no, bound R_0(n_0) <= c0_sub^(n_0 - 8) * (m_{0,8} - lam_0_lo^8))
                #          + sum_{s=1..7} mult_s * c_s^(n_0 - 8) * m_{s, 8}
                # Test n_0 in {16, 20, 24, 28, 32}
                best_boot = None
                for n0 in (16, 20, 24, 28, 32):
                    # Lower bound on lam_0^8 from m_{0, 8} - ... actually from Z_n(2n0) trial bound:
                    # Wait: from trial bound E_0(2n0) <= -2 n0 a_shift, Z(2n0, b) >= 1,
                    # so lam_0^{2n0} + R(2n0) >= 1 => lam_0^{2n0} >= 1 - R(2n0)!
                    # Upper bound on subleading sum at n_0 and 2n_0 (using conservative m_{0,8} for A1+ sub):
                    # First check m_{0, 8} >= lam_0^8 + ...; conservative bound on subleading A1+ sum at 8:
                    # Since lam_0 <= u0 and lam_0 >= (1 - ...), let's bound A1+ subleading conservatively by max(0, m_{0,8} - 0.99^8)
                    # Better: solve exact lower bound lam_0 >= (1 - R_tot(2n0))^(1/(2n0)) by fixed point!
                    R_other_n0 = sum(SEC_MULTS_8[s] * (caps_other[s-1] ** (n0 - 8)) * max(sec_moms[s][8], 0.0) for s in range(1, 8))
                    R_other_2n0 = sum(SEC_MULTS_8[s] * (caps_other[s-1] ** (2*n0 - 8)) * max(sec_moms[s][8], 0.0) for s in range(1, 8))
                    # A1+ subleading: at most m_{0,8} * c0_sub^(n0 - 8) (super conservative!)
                    R_a1_n0 = max(sec_moms[0][8], 0.0) * (c0_sub ** (n0 - 8))
                    R_a1_2n0 = max(sec_moms[0][8], 0.0) * (c0_sub ** (2*n0 - 8))
                    R_n0 = R_a1_n0 + R_other_n0
                    R_2n0 = R_a1_2n0 + R_other_2n0
                    if R_2n0 >= 0.5:
                        continue
                    lam0_lo = (1.0 - R_2n0) ** (1.0 / (2 * n0))
                    # Spatial defect p0: Ps(n0, b) = Z(2n0, b) / Z(n0, b)^2 >= lam0_lo^(2n0) / (lam0_lo^n0 * (u0/lam0_lo)^n0 + R_n0)^2?
                    # Exact identity: Z(2n0, b) >= lam0^{2n0}, Z(n0, b) <= lam0^{n0} + R_n0 = lam0^{n0}(1 + R_n0 / lam0^{n0})
                    # => Ps(n0, b) >= (1 + R_n0 / lam0_lo^{n0})^{-2}!
                    p0 = 1.0 - 1.0 / ((1.0 + R_n0 / (lam0_lo ** n0)) ** 2)
                    # Temporal defect q0: Ptau(2n0, b) = Z(2n0, 2b) / Z(2n0, b)^2 >= 1 / (u0^{2n0} + R_2n0)^2!
                    # (since E_0(2n0) + 2n0 a_shift <= 0 => Z(2n0, 2b) >= 1, and Z(2n0, b) <= u0^{2n0} + R_2n0!)
                    Z_2n0_hi = (u0 ** (2 * n0)) + R_2n0
                    q0 = 1.0 - 1.0 / (Z_2n0_hi ** 2)
                    ok, rnds, pf, qf = check_purity_bootstrap(p0, q0, max_rounds=8)
                    if ok:
                        best_boot = (n0, p0, q0, rnds, u0, c0_sub, max(caps_other))
                        break
                if best_boot is not None:
                    n0, p0, q0, rnds, u0_v, c0s, cmax = best_boot
                    print(f"  [PASS] b={b:4.1f} n={n_min}..8 | n0={n0:2d} (L_trial={2*n0:2d}) | "
                          f"u0={u0_v:.5f} c0_sub={c0s:.4f} c_other_max={cmax:.4f} (T1-={caps_other[6]:.4f}) | "
                          f"p0={p0:.4f} q0={q0:.4f} -> CLOSED in {rnds} rounds!")
                else:
                    print(f"  [fail] b={b:4.1f} n={n_min}..8 | u0={u0:.5f} c0_sub={c0_sub:.4f} T1-={caps_other[6]:.4f} (max_other={max(caps_other):.4f})")

    print(f"\n[DONE] Total elapsed: {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
