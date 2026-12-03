#!/usr/bin/env python3
"""
Phase 1J: Exact Affine-in-t 4-Seam O-Group Direct-Convexity Chord Design
for the FULL unbroken semi-infinite ray J_perp / J_para in [J_lo, +infinity):
  - Sub-band A (strong-rung ray): lambda = J_para / J_perp in [0.00, 0.50] <=> J_perp / J_para in [2.00, +infinity)
  - Sub-band B (main band):       J_perp / J_para in [0.80, 2.00] (plus probe [0.75, 0.80])

Uses the EXACT affine-in-t sandwich + one-sided affine polynomial filter
(matching the Lean 4 Direct-Convexity kernel formulation: ZERO axis-aligned
bounding-box blowup, ZERO Real.log/Real.exp in the filter!).
Tests both single-temperature b and two-temperature (b1, b2) where helpful.
"""
import math
import time
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigh

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s4 = importlib.import_module("04_phase1_n10_and_macro_ray")

# Exact 4-seam O-group character matrix (matching OctahedralTransfer.lean lines 802-806 & 930-942!):
#   Z_I  = m0 + 4*m1 + 5*m2 + 3*m3
#   Z_Rz = m0 + 0*m1 + 1*m2 - 1*m3
#   Z_R4 = m0 - 2*m1 - 1*m2 + 1*m3
#   Z_R3 = m0 + 1*m1 - 1*m2 + 0*m3
M4 = np.array([
    [1.0,  4.0,  5.0,  3.0],
    [1.0,  0.0,  1.0, -1.0],
    [1.0, -2.0, -1.0,  1.0],
    [1.0,  1.0, -1.0,  0.0],
])
W4 = np.array([
    [1.0,  9.0,  6.0,  8.0],
    [1.0, -3.0, -6.0,  8.0],
    [2.0,  6.0,  0.0, -8.0],
    [3.0, -9.0,  6.0,  0.0],
]) / 24.0
assert np.allclose(M4 @ W4, np.eye(4), atol=1e-15)
MULTS_4 = np.array([1.0, 4.0, 5.0, 3.0])


def capped_mass(m, h, r):
    """Exact cappedMassQ(m, h, r) from ExactCertificates.lean!"""
    if m <= 0.0 or h <= 0.0:
        return 0.0
    q = math.floor(m / h)
    rem = max(0.0, m - q * h)
    return q * (h ** r) + (rem ** r)


def check_lean_bootstrap_fQ(p0, q0, max_rounds=6):
    """Exact rational recurrence from PurityBootstrap/ExactCertificates.lean: fQ(u) = u^2 / (2*(1-u)^2)."""
    def fQ(u):
        if u <= 0.0:
            return 0.0
        if u >= 0.99:
            return 1.0
        return (u * u) / (2.0 * (1.0 - u) * (1.0 - u))
    if p0 < 0 or q0 < 0 or p0 >= 0.45 or q0 >= 0.45:
        return False, 0, p0, q0
    p, q = p0, q0
    for r in range(1, max_rounds + 1):
        p = fQ(1.0 - ((1.0 - p) ** 2) * (1.0 - q))
        if p >= 0.49:
            return False, r, p, q
        q = fQ(1.0 - ((1.0 - q) ** 2) * (1.0 - p))
        if q >= 0.49:
            return False, r, p, q
        if p < 0.01 and q < 0.01:
            return True, r, p, q
    return (p < 0.01 and q < 0.01), max_rounds, p, q


def build_affine_sector_bounds(Z0, W0, Z1, W1, h, a1, b, n_min, n_max, tLo, tHi, side):
    """
    Exact affine-in-s bounds ((MLo0, MHi0), (MLo1, MHi1)) at endpoints tLo and tHi
    for each sector s in 0..3 and degree n in n_min..n_max.
    Here Z0[n][g] = Z_g(p0), W0[n][g] = Tr(O_pert * exp(-b H(p0)))
    (so Z'(p0) = -b * (W0 + a1 * n * Z0)).
    """
    sec_bounds = {sec: {} for sec in range(4)}
    for n in range(n_min, n_max + 1):
        # Seam affine bounds at tLo and tHi
        l0_g = np.zeros(4); u0_g = np.zeros(4)
        l1_g = np.zeros(4); u1_g = np.zeros(4)
        for g in range(4):
            z0 = Z0[n][g]; z1 = Z1[n][g]
            w0 = W0[n][g]; w1 = W1[n][g]
            u0_g[g] = (1.0 - tLo) * z0 + tLo * z1
            u1_g[g] = (1.0 - tHi) * z0 + tHi * z1
            if side == 0:
                zp0 = -b * (w0 + a1 * n * z0)
                l0_g[g] = z0 + tLo * h * zp0
                l1_g[g] = z0 + tHi * h * zp0
            elif side == 1:
                zp1 = -b * (w1 + a1 * n * z1)
                l0_g[g] = z1 - (1.0 - tLo) * h * zp1
                l1_g[g] = z1 - (1.0 - tHi) * h * zp1
            else:
                l0_g[g] = 0.0; l1_g[g] = 0.0
        for sec in range(4):
            ml0 = mh0 = ml1 = mh1 = 0.0
            for g in range(4):
                w = W4[sec, g]
                if w >= 0.0:
                    ml0 += w * l0_g[g]; mh0 += w * u0_g[g]
                    ml1 += w * l1_g[g]; mh1 += w * u1_g[g]
                else:
                    ml0 += w * u0_g[g]; mh0 += w * l0_g[g]
                    ml1 += w * u1_g[g]; mh1 += w * l1_g[g]
            sec_bounds[sec][n] = (ml0, mh0, ml1, mh1)
    return sec_bounds


def affine_ray_cap(sec_b, n_max, sign, n_min=4, eps_box=1e-7):
    """
    Rigorous affine-in-t rank-1 Hankel SOS filter F(x) = x^4 Q(x)^2:
    Finds the tightest cap c > 0 such that BOTH endpoint upper bounds B(tLo) and B(tHi)
    satisfy max(B(tLo), B(tHi)) < F(sign * c) AND all Taylor derivatives of
    F(sign * (c + y)) at y = 0 are >= 0 (so F(x) > max(B0, B1) for ALL sign*x >= c!).
    """
    k = (n_max - n_min) // 2  # q has degree k (length k+1)
    # Use midpoint moments for building the Hankel matrix, then evaluate EXACT affine B0, B1!
    def build_q(c_val):
        H = np.zeros((k + 1, k + 1))
        for i in range(k + 1):
            for j in range(k + 1):
                d = n_min + i + j
                ml0, mh0, ml1, mh1 = sec_b[d]
                mid_m = 0.25 * (ml0 + mh0 + ml1 + mh1)
                hw_m = 0.5 * max(mh0 - ml0, mh1 - ml1) + eps_box
                # Regularize slightly by endpoint spread so q stays tame against affine error!
                H[i, j] = mid_m
        # Add small positive definite regularization proportional to worst affine half-width
        max_hw = max(0.5 * max(sec_b[d][1] - sec_b[d][0], sec_b[d][3] - sec_b[d][2]) + eps_box
                     for d in range(n_min, n_max + 1))
        # Try several regularization levels to minimize exact affine cap!
        best_q = None
        best_ratio = 1e30
        v = np.array([(sign * c_val) ** i for i in range(k + 1)], dtype=float)
        for reg_scale in (0.0, 0.25, 1.0, 4.0, 16.0, 64.0):
            H_reg = H + (1e-12 + reg_scale * max_hw) * np.eye(k + 1)
            try:
                q = np.linalg.solve(H_reg, v)
            except np.linalg.LinAlgError:
                continue
            q /= (np.linalg.norm(q) + 1e-30)
            coeffs = np.convolve(q, q)  # degree 2k, shifted by n_min
            # Exact affine upper bounds B0, B1
            B0 = 0.0; B1 = 0.0
            for idx, c_d in enumerate(coeffs):
                d = n_min + idx
                ml0, mh0, ml1, mh1 = sec_b[d]
                if c_d >= 0.0:
                    B0 += c_d * (mh0 + eps_box)
                    B1 += c_d * (mh1 + eps_box)
                else:
                    B0 += c_d * (ml0 - eps_box)
                    B1 += c_d * (ml1 - eps_box)
            Bmax = max(B0, B1)
            # Check F(sign * (c_val + y)) Taylor coefficients
            F_at_c = ((sign * c_val) ** n_min) * (float(np.dot(q, v)) ** 2)
            if F_at_c <= 0:
                continue
            ratio = Bmax / F_at_c
            if ratio < best_ratio:
                # Verify all Taylor derivatives >= 0 at sign * c_val
                poly = np.zeros(n_max + 1)
                poly[n_min:] = coeffs
                # Shift x = sign * (c_val + y): P(y) = sum_d poly[d] * sign^d * (c_val + y)^d
                # Compute derivatives at y = 0 via binomial expansion
                ok_mono = True
                for m_der in range(1, n_max + 1):
                    # coeff of y^m_der
                    val = 0.0
                    for d in range(m_der, n_max + 1):
                        val += poly[d] * (sign ** d) * math.comb(d, m_der) * (c_val ** (d - m_der))
                    if val < -1e-12 * abs(F_at_c):
                        ok_mono = False
                        break
                if ok_mono:
                    best_ratio = ratio
                    best_q = q
        return best_ratio

    # Binary search for tightest cap c where best_ratio < 1.0
    lo, hi = 0.01, 1.50
    if build_q(hi) >= 1.0:
        return None
    for _ in range(28):
        mid = 0.5 * (lo + hi)
        if build_q(mid) < 1.0:
            hi = mid
        else:
            lo = mid
    return hi


def check_subchord_affine(Z0, W0, Z1, W1, h, a1, b, n_max, tLo, tHi, side, n_min=4, eps_box=1e-7):
    """
    Verify ONE affine sub-chord [tLo, tHi] using exact affine bounds + 4-sector O-group
    + exact rank-1 Hankel SOS filters + exact l_p dominant-sector subleading bound
    + exact single-temperature bootstrap (and reports p0, q0, n0, rounds, L_min, gap).
    """
    sec_b = build_affine_sector_bounds(Z0, W0, Z1, W1, h, a1, b, n_min, n_max, tLo, tHi, side)
    # 1. Bound spectral radius of excited sectors (sec = 1, 2, 3) and negative tail of A1 (sec = 0)
    r_sec = {}
    for sec in range(4):
        c_pos = affine_ray_cap(sec_b[sec], n_max, +1, n_min=n_min, eps_box=eps_box)
        c_neg = affine_ray_cap(sec_b[sec], n_max, -1, n_min=n_min, eps_box=eps_box)
        if c_pos is None or c_neg is None:
            return None
        r_sec[sec] = (c_pos, c_neg)

    lam0_hi = r_sec[0][0]
    # Dominant A1 lower bound: m0(n_max) >= lo_min^n_max? Wait: on the physical ring with a(p) >= -e0(p),
    # we have E_0(L) + L*a(p) <= 0 => largest eigenvalue of T in A1 satisfies lam0 >= 1!
    # So we use lam0_lo = 1.0 (proven rigorously by variational MPS with E_MPS + L*a <= 0!).
    lam0_lo = 1.0
    # Upper bound on m_s(n_max) across [tLo, tHi]:
    m_hi = [max(sec_b[s][n_max][1], sec_b[s][n_max][3]) + eps_box for s in range(4)]

    # Excited sector tail sum at even L = n0:
    # For sec in {1, 2, 3}, sum |lam|^{n0} <= c_s^{n0 - n_max} * m_hi[s]
    # For sec = 0 (subleading in A1): sum_{i >= 1} lam_i^{n_max} <= m_hi[0] - lam0_lo^{n_max}
    sub0_nmax = max(0.0, m_hi[0] - lam0_lo ** n_max)
    # Notice: for sec = 0 subleading, we have TWO valid bounds:
    # (a) sub0_nmax^{(n0)/n_max} (pure l_p bound, requires NO separate gap inside A1!),
    #     OR if sub0_nmax < 1, sub0_cap = sub0_nmax^{1/n_max}!
    sub0_cap = sub0_nmax ** (1.0 / n_max) if sub0_nmax > 0 else 0.0
    r_exc_max = max(max(r_sec[s][0], r_sec[s][1]) for s in (1, 2, 3))

    # Try exact multiples n0 = k * n_max (matching Lean cappedMassQ with integer power k = 1..6!)
    # PLUS check dominant-existence inequality cappedMass(m0, lo^{n_max}, 2k) + o_{2k} < 1!
    for k_mult in range(1, 7):
        n0 = k_mult * n_max
        if 2 * n0 > 128:
            break
        # Find highest lo < 1 such that dominant existence passes (typically lo = 0.999999)
        o_2k = 0.0
        for s in (1, 2, 3):
            cs = max(r_sec[s][0], r_sec[s][1])
            o_2k += MULTS_4[s] * capped_mass(max(0.0, m_hi[s]), cs ** n_max, 2 * k_mult)
        # Check lo_dom: capped_mass(m_hi[0], lo^n_max, 2*k_mult) + o_2k < 1
        lo_dom = None
        for lo_cand in (0.999999, 0.99999, 0.9999, 0.999, 0.995, 0.99):
            if capped_mass(max(0.0, m_hi[0]), lo_cand ** n_max, 2 * k_mult) + o_2k < 0.999999:
                lo_dom = lo_cand
                break
        if lo_dom is None:
            continue
        lo_nmax = lo_dom ** n_max
        if m_hi[0] < lo_nmax:
            continue
        sub0 = max(0.0, m_hi[0] - lo_nmax)
        o_k = 0.0
        for s in (1, 2, 3):
            cs = max(r_sec[s][0], r_sec[s][1])
            o_k += MULTS_4[s] * capped_mass(max(0.0, m_hi[s]), cs ** n_max, k_mult)
        tail_n0 = (sub0 ** k_mult) + o_k
        tail_2n0 = (sub0 ** (2 * k_mult)) + o_2k
        u_2n0 = (lam0_hi ** (2 * n0)) + tail_2n0
        p_sp = 1.0 - 1.0 / ((1.0 + tail_n0 / (lo_nmax ** k_mult)) ** 2)
        q_tm = 1.0 - 1.0 / (u_2n0 ** 2)
        ok_b, rnd, p_end, q_end = check_lean_bootstrap_fQ(p_sp, q_tm, max_rounds=6)
        if ok_b:
            return {
                "n0": n0, "L0": 2 * n0, "rounds": rnd,
                "p0": p_sp, "q0": q_tm, "u_2n0": u_2n0,
                "lam0_hi": lam0_hi, "lo_dom": lo_dom, "r_exc": r_exc_max,
                "m0_hi": m_hi[0], "m3_hi": m_hi[3],
            }
    return None


def main():
    t0 = time.time()
    print("=== Building exact Bloch blocks for n = 4..8 ===", flush=True)
    h_sz = s2.build_sz_basis_bond_op()
    all_blocks = {
        n: {sn: s2.compute_exact_spectrum_and_vrung(n, h_sz, sp, s2.build_bloch_orbits(n))
            for sn, sp in s4.SEAMS_4}
        for n in range(4, 9)
    }
    print(f"  Built n=4..8 blocks in {time.time()-t0:.1f}s", flush=True)

    eig_cache = {}
    def get_ZW(n_max, Jp, Jl, b, a_val, is_lam):
        key = (n_max, round(Jp, 8), round(Jl, 8))
        if key not in eig_cache:
            d_out = {}
            for n in range(4, n_max + 1):
                d_out[n] = {}
                for sn, _ in s4.SEAMS_4:
                    blist = []
                    for mult, H_leg, V_trip in all_blocks[n][sn]:
                        v_shift = V_trip - 0.75 * n
                        if Jl == 0.0:
                            # At Jl=0: V_rung is diagonal, and diag(H_leg) == 0 identically!
                            blist.append((mult, Jp * v_shift, v_shift, np.zeros_like(v_shift)))
                        else:
                            ev, vec = eigh(Jl * H_leg + np.diag(Jp * v_shift))
                            v_exp = np.sum((vec.conj() * vec).real * v_shift[:, None], axis=0)
                            l_exp = (ev - Jp * v_exp) / Jl
                            blist.append((mult, ev, v_exp, l_exp))
                    d_out[n][sn] = blist
            eig_cache[key] = d_out
        d_cur = eig_cache[key]
        Z_out = {}; W_out = {}
        for n in range(4, n_max + 1):
            Zs = np.zeros(4); Ws = np.zeros(4)
            for si, (sn, _) in enumerate(s4.SEAMS_4):
                Z = 0.0; W = 0.0
                for mult, ev, v_exp, l_exp in d_cur[n][sn]:
                    w = np.exp(-b * (ev + n * a_val))
                    Z += mult * float(np.sum(w))
                    W += mult * float(np.sum(w * (l_exp if is_lam else v_exp)))
                Zs[si] = Z; Ws[si] = W
            Z_out[n] = Zs; W_out[n] = Ws
        return Z_out, W_out

    def test_exact_affine_chord(label, n_max, is_lam, p0, p1, b_list, mps_margin=3e-5):
        pm = 0.5 * (p0 + p1)
        Jp_m, Jl_m = (1.0, pm) if is_lam else (pm, 1.0)
        if Jl_m == 0.0:
            e_m, v_m, l_m = -0.75 * Jp_m, -0.75, 0.0
        else:
            e_m, v_m, l_m = s4.run_itebd_tight(Jp_m, Jl_m, chi=28)
        slope_m = l_m if is_lam else v_m
        # Tangent line at pm, shifted UP by mps_margin (so E_MPS(p) + L*a(p) <= 0 on [p0, p1]!)
        # Wait: CHECK endpoint energy excess! Since e0(p) is CONCAVE, e_m + slope_m*(p - pm) >= e0(p)
        # everywhere, and at the endpoints the excess is ~ 0.5*|e''|*(h/2)^2.
        # For ONE fixed trial MPS psi_mid at pm:
        #   <psi_mid| H(p) |psi_mid>/L = e_MPS(pm) + slope_MPS*(p - pm)
        #   EXACTLY AFFINE IN p!! So with a(p) = -(e_MPS(pm) + mps_margin) - slope_MPS*(p - pm),
        #   E_0(p) <= <psi_mid| H(p) |psi_mid>/L <= -a(p) AUTOMATICALLY FOR EVERY p in [p0, p1]!!
        a1 = -slope_m
        a0 = -(e_m - slope_m * pm + mps_margin)
        h = p1 - p0
        Jp0, Jl0 = (1.0, p0) if is_lam else (p0, 1.0)
        Jp1, Jl1 = (1.0, p1) if is_lam else (p1, 1.0)
        for b in b_list:
            Z0, W0 = get_ZW(n_max, Jp0, Jl0, b, a0 + a1 * p0, is_lam)
            Z1, W1 = get_ZW(n_max, Jp1, Jl1, b, a0 + a1 * p1, is_lam)
            rL = check_subchord_affine(Z0, W0, Z1, W1, h, a1, b, n_max, 0.0, 0.5, side=0)
            rR = check_subchord_affine(Z0, W0, Z1, W1, h, a1, b, n_max, 0.5, 1.0, side=1)
            if rL is not None and rR is not None:
                n0_w = max(rL["n0"], rR["n0"])
                rnd_w = max(rL["rounds"], rR["rounds"])
                p0_w = max(rL["p0"], rR["p0"])
                q0_w = max(rL["q0"], rR["q0"])
                print(f"  [PASS] {label:24s} n_max={n_max} h={h:.3f} b={b:4.1f}: K=2, n0<={n0_w:2d}(L0={2*n0_w:2d}), rnd<={rnd_w}, p0={p0_w:.4f}, q0={q0_w:.4f}, r_exc={max(rL['r_exc'],rR['r_exc']):.4f}", flush=True)
                return True
        print(f"  [fail] {label:24s} n_max={n_max} h={h:.3f} (tried b={b_list})", flush=True)
        return False

    print("\n=== A. Strong-Rung Ray lambda in [0.00, 0.50] (J_perp in [2.00, +inf)) ===", flush=True)
    for lbl, nm, p0, p1, bl in [
        ("lam [0.00, 0.125]", 6, 0.000, 0.125, [5.5, 6.5, 7.5, 8.5]),
        ("lam [0.00, 0.100]", 6, 0.000, 0.100, [5.5, 6.5, 7.5, 8.5]),
        ("lam [0.125, 0.25]", 6, 0.125, 0.250, [6.0, 7.0, 8.0, 9.0]),
        ("lam [0.25, 0.375]", 6, 0.250, 0.375, [6.5, 7.5, 8.5, 9.5]),
        ("lam [0.375, 0.50]", 6, 0.375, 0.500, [7.5, 8.5, 9.5, 10.5]),
        ("lam [0.375, 0.50]", 8, 0.375, 0.500, [7.5, 8.5, 9.5, 10.5]),
        ("lam [0.40, 0.50]",  8, 0.400, 0.500, [7.5, 8.5, 9.5, 10.5]),
        ("lam [0.45, 0.50]",  8, 0.450, 0.500, [8.5, 9.5, 10.5]),
    ]:
        test_exact_affine_chord(lbl, nm, True, p0, p1, bl)

    print("\n=== B. Main Band J_perp in [0.95, 2.00] (J_para=1, PURE DIAGONAL V_trip!) at n_max=8 ===", flush=True)
    for lbl, nm, p0, p1, bl in [
        ("Jp [1.75, 2.00]", 8, 1.75, 2.00, [5.5, 6.5, 7.5]),
        ("Jp [1.50, 1.75]", 8, 1.50, 1.75, [6.5, 7.5, 8.5]),
        ("Jp [1.35, 1.50]", 8, 1.35, 1.50, [7.5, 8.5, 9.5]),
        ("Jp [1.20, 1.35]", 8, 1.20, 1.35, [8.0, 9.0, 10.0]),
        ("Jp [1.10, 1.20]", 8, 1.10, 1.20, [9.0, 10.0, 11.0]),
        ("Jp [1.05, 1.10]", 8, 1.05, 1.10, [9.5, 10.5, 11.5]),
        ("Jp [1.00, 1.05]", 8, 1.00, 1.05, [10.0, 11.0, 12.0]),
        ("Jp [0.975, 1.00]", 8, 0.975, 1.00, [10.5, 11.5, 12.5]),
        ("Jp [0.975, 1.025]", 8, 0.975, 1.025, [10.5, 11.5, 12.5]),
    ]:
        test_exact_affine_chord(lbl, nm, False, p0, p1, bl)

    print(f"\n[DONE] Total elapsed: {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
