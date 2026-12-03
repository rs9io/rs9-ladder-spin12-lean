#!/usr/bin/env python3
"""
Phase 1M (Fixed W = G_S + Sigma): Exact U(1) x K4 (G_S, Sigma) Symmetric Variational Ladder MPS
Prototype for chi = 4, 10, 16 in the exact S^z singlet-triplet basis {|s>, |t+>, |t0>, |t->}!

Exact symmetries (matching Spin1MPS.lean + MPSBlockCheckers.lean 100%):
  1. U(1):  A[i]_{a,b} != 0 only if h_M[a] - h_M[b] == m_phys[i]  (m_phys = [0, +1, 0, -1])
  2. G_S (diagonal +/-1, preserves M!):
       A[0] * G = G * A[0]^T,   A[2] * G = G * A[2]^T,   A[1] * G = -G * A[3]^T
     => T_mps * (G x G) = (G x G) * T_mps^T   AND   B_shifted * (G x G) = (G x G) * B_shifted^T!
  3. Sigma (spin-flip M -> -M, commutes with G_S!):
       Sigma * A[0] * Sigma = A[0],  Sigma * A[2] * Sigma = -A[2],  Sigma * A[1] * Sigma = A[3]
     => (Sigma x Sigma) commutes with T_mps and B_shifted!
  Note: On h_RP (RP-gauged basis: h_RP = (1/2)(S.S - D.D)), use G_S = diag(+1 on S=0,2; +1 on S=1),
        whereas on h_phys (physical basis: h_phys = (1/2)(S.S + D.D)), G_S = diag(+1 on S=0,2; -1 on S=1)!
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")


def optimize_u1_k4_mps(J_perp, J_para, chi_config, L_opt, ref_e, use_rp=False, seed=42):
    h_RP = s2.build_sz_basis_bond_op().real
    Pleg = np.diag([-1.0, 1.0, 1.0, 1.0])
    h_phys = np.kron(np.eye(4), Pleg) @ h_RP @ np.kron(np.eye(4), Pleg)
    h_use = h_RP if use_rp else h_phys
    V_mat = np.diag([-0.75, 0.25, 0.25, 0.25])
    I4 = np.eye(4)
    h2 = J_para * h_use + 0.5 * J_perp * (np.kron(V_mat, I4) + np.kron(I4, V_mat))
    h2_4 = h2.reshape(4, 4, 4, 4)

    n0, n1, n2 = chi_config
    # Build virtual states with exact (M, S_parity_G, Sigma_partner, Sigma_sgn):
    # Multiplet S=0: M=0 (G=+1, sig=+1)
    # Multiplet S=1: M=+1, 0, -1 (G=-1 for h_phys / +1 for h_RP; sig: |+1><->|-1| w/ +1, |0> w/ -1)
    # Multiplet S=2: M=+2, +1, 0, -1, -2 (G=+1; sig: |+m><->|-m| w/ +1, |0> w/ +1)
    g_trip = 1 if use_rp else -1
    # Order states symmetrically: M=+2 (n2), M=+1 (n1, n2), M=0 (n0, n1, n2), M=-1 (n2, n1), M=-2 (n2)
    h_M = ([2]*n2 + [1]*n1 + [1]*n2 +
           [0]*n0 + [0]*n1 + [0]*n2 +
           [-1]*n2 + [-1]*n1 + [-2]*n2)
    g_sgn = ([1]*n2 + [g_trip]*n1 + [1]*n2 +
             [1]*n0 + [g_trip]*n1 + [1]*n2 +
             [1]*n2 + [g_trip]*n1 + [1]*n2)
    chi = len(h_M)
    p_pos = n2 + n1 + n2
    sig_pair = [0] * chi
    sig_sgn = [1] * chi
    for i in range(p_pos):
        sig_pair[i] = chi - 1 - i
        sig_pair[chi - 1 - i] = i
    m0_sig = [1]*n0 + [-1]*n1 + [1]*n2
    for k_i, sg in enumerate(m0_sig):
        a = p_pos + k_i
        sig_pair[a] = a
        sig_sgn[a] = sg

    G = np.diag(np.array(g_sgn, dtype=float))
    Sig = np.zeros((chi, chi))
    for a in range(chi):
        Sig[a, sig_pair[a]] = sig_sgn[a]
    assert np.allclose(G @ G, np.eye(chi)) and np.allclose(Sig @ Sig, np.eye(chi))
    assert np.allclose(G @ Sig, Sig @ G)

    # Enumerate orbits of (phys_i, a, b) under the group <G_refl, Sigma> of size 4!
    # Action 1 (G_refl): (0, a, b) -> (0, b, a) * g[a]*g[b]
    #                    (2, a, b) -> (2, b, a) * g[a]*g[b]
    #                    (1, a, b) -> (3, b, a) * (-g[a]*g[b])
    #                    (3, a, b) -> (1, b, a) * (-g[a]*g[b])
    # Action 2 (Sigma):  (0, a, b) -> (0, sp[a], sp[b]) * ss[a]*ss[b]
    #                    (2, a, b) -> (2, sp[a], sp[b]) * (-ss[a]*ss[b])
    #                    (1, a, b) -> (3, sp[a], sp[b]) * ss[a]*ss[b]
    #                    (3, a, b) -> (1, sp[a], sp[b]) * ss[a]*ss[b]
    m_phys = [0, 1, 0, -1]
    def act_G(pi, a, b):
        if pi in (0, 2):
            return (pi, b, a), g_sgn[a] * g_sgn[b]
        else:
            return (4 - pi, b, a), -g_sgn[a] * g_sgn[b]
    def act_S(pi, a, b):
        sa, sb = sig_pair[a], sig_pair[b]
        sgn = sig_sgn[a] * sig_sgn[b]
        if pi == 0:
            return (0, sa, sb), sgn
        elif pi == 2:
            return (2, sa, sb), -sgn
        else:
            return (4 - pi, sa, sb), sgn

    visited = set()
    params_map = []
    for pi in range(4):
        for a in range(chi):
            for b in range(chi):
                if h_M[a] - h_M[b] != m_phys[pi]:
                    continue
                if (pi, a, b) in visited:
                    continue
                # BFS orbit under G and S
                orbit = {(pi, a, b): 1}
                queue = [(pi, a, b)]
                consistent = True
                while queue:
                    cur = queue.pop()
                    c_val = orbit[cur]
                    for fn in (act_G, act_S):
                        nxt, sgn = fn(*cur)
                        n_val = c_val * sgn
                        if nxt in orbit:
                            if orbit[nxt] != n_val:
                                consistent = False
                        else:
                            orbit[nxt] = n_val
                            queue.append(nxt)
                for k in orbit:
                    visited.add(k)
                if consistent:
                    params_map.append([(k[0], k[1], k[2], float(v)) for k, v in orbit.items()])

    n_params = len(params_map)
    def unpack_A(theta):
        A = np.zeros((4, chi, chi))
        for val, entries in zip(theta, params_map):
            for pi, a, b, c in entries:
                A[pi, a, b] = val * c
        return A

    # Verify exact G and Sigma relations!
    rng = np.random.default_rng(seed)
    th0 = 0.04 * rng.standard_normal(n_params)
    for idx, entries in enumerate(params_map):
        if any(e[0] == 0 and e[1] == p_pos and e[2] == p_pos for e in entries):
            th0[idx] = 1.0
    At = unpack_A(th0)
    assert np.allclose(At[0] @ G, G @ At[0].T)
    assert np.allclose(At[2] @ G, G @ At[2].T)
    assert np.allclose(At[1] @ G, -G @ At[3].T)
    assert np.allclose(Sig @ At[0] @ Sig, At[0])
    assert np.allclose(Sig @ At[2] @ Sig, -At[2])
    assert np.allclose(Sig @ At[1] @ Sig, At[3])
    T_t = np.einsum("iab,icd->acbd", At, At).reshape(chi*chi, chi*chi)
    G2 = np.kron(G, G); S2 = np.kron(Sig, Sig)
    assert np.allclose(T_t @ G2, G2 @ T_t.T, atol=1e-12)
    assert np.allclose(S2 @ T_t @ S2, T_t, atol=1e-12)
    AA_t = np.einsum("iab,jbc->ijac", At, At)
    AA_h = np.tensordot(h2_4, AA_t, axes=([2, 3], [0, 1]))
    B_t = np.einsum("ijab,ijcd->acbd", AA_t, AA_h).reshape(chi*chi, chi*chi)
    assert np.allclose(B_t @ G2, G2 @ B_t.T, atol=1e-12)
    assert np.allclose(S2 @ B_t @ S2, B_t, atol=1e-12)

    # Exact infinite-chain variational energy via dominant right/left eigenvector (fast!)
    # AND finite-L_opt periodic refinement!
    def loss_periodic(theta):
        A = unpack_A(theta)
        T = np.einsum("iab,icd->acbd", A, A).reshape(chi*chi, chi*chi)
        nrm2 = float(np.sum(T * T))
        if nrm2 <= 1e-30:
            return 1e6
        sc = nrm2 ** 0.25
        An = A / sc; Tn = T / (sc * sc)
        # Scale by spectral radius estimate via 4 squarings
        T2 = Tn @ Tn
        r2 = math.sqrt(max(float(np.sum(T2 * T2)), 1e-30))
        rad = math.sqrt(r2)
        Tn /= rad; An /= math.sqrt(rad)
        T_Lm2 = np.linalg.matrix_power(Tn, L_opt - 2)
        T_L = T_Lm2 @ Tn @ Tn
        denom = float(np.trace(T_L))
        if denom <= 1e-30:
            return 1e6
        AA = np.einsum("iab,jbc->ijac", An, An)
        AA_h = np.tensordot(h2_4, AA, axes=([2, 3], [0, 1]))
        B = np.einsum("ijab,ijcd->acbd", AA, AA_h).reshape(chi*chi, chi*chi)
        return float(np.trace(B @ T_Lm2)) / denom

    res = minimize(loss_periodic, th0, method="BFGS", options={"maxiter": 180, "gtol": 1e-7})
    A_opt = unpack_A(res.x)
    T_opt = np.einsum("iab,icd->acbd", A_opt, A_opt).reshape(chi*chi, chi*chi)
    evs = np.linalg.eigvals(T_opt)
    lam0 = float(evs[np.argmax(np.abs(evs))].real)
    A_opt /= math.sqrt(abs(lam0))
    T_opt = np.einsum("iab,icd->acbd", A_opt, A_opt).reshape(chi*chi, chi*chi)
    evs_r = np.sort(np.linalg.eigvals(T_opt).real)
    lam_min = float(evs_r[0]); lam_2p = float(evs_r[-2])
    max_sub = max(abs(lam_min), abs(lam_2p))

    A_int = np.round(10000.0 * A_opt)
    T_q = np.einsum("iab,icd->acbd", A_int, A_int).reshape(chi*chi, chi*chi)
    ev_q = float(np.max(np.abs(np.linalg.eigvals(T_q))))
    A_qn = A_int / math.sqrt(ev_q); T_qn = T_q / ev_q
    AA_q = np.einsum("iab,jbc->ijac", A_qn, A_qn)
    AA_qh = np.tensordot(h2_4, AA_q, axes=([2, 3], [0, 1]))
    B_q = np.einsum("ijab,ijcd->acbd", AA_q, AA_qh).reshape(chi*chi, chi*chi)
    e_q = float(np.trace(B_q @ np.linalg.matrix_power(T_qn, L_opt - 2))) / float(np.trace(np.linalg.matrix_power(T_qn, L_opt)))

    print(f"  Jp={J_perp:.2f} Jl={J_para:.2f} chi={chi:2d}{chi_config} (n_par={n_params:2d}) L={L_opt:2d}: "
          f"e_opt-ref={res.fun-ref_e:+.2e}, e_int-ref={e_q-ref_e:+.2e} | "
          f"T_sub=[min={lam_min:+.4f}, 2nd+={lam_2p:+.4f}] (|sub|={max_sub:.4f})", flush=True)


def main():
    t0 = time.time()
    print("=== Exact U(1) x K4 (G_S, Sigma) Variational Integer MPS Benchmarks ===", flush=True)
    for Jp, Jl, cfg, L_opt in [
        (1.00, 0.25, (1, 1, 0), 24),   # chi = 4
        (1.00, 0.50, (1, 3, 0), 24),   # chi = 10
        (1.00, 1.00, (2, 3, 1), 32),   # chi = 16 (ISOTROPIC!)
        (0.80, 1.00, (2, 3, 1), 40),   # chi = 16 (weak-rung 0.80!)
        (0.75, 1.00, (2, 3, 1), 40),   # chi = 16 (weak-rung 0.75!)
    ]:
        e_ref, _, _ = s4.run_itebd_tight(Jp, Jl, chi=28)
        optimize_u1_k4_mps(Jp, Jl, cfg, L_opt, e_ref, use_rp=False)
    print(f"\n[DONE] Total elapsed: {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
