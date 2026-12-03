#!/usr/bin/env python3
"""
Phase 1O-v4: Complete Exhaustive All-188-Window Arithmetic, Overflow, Error-Propagation,
and Calibrated GPU Cost Audit for the 4-State Ladder I128 + U256/S256 Chebyshev Engine!

Upgrades over v3:
  1. Verifies exact max off-diagonal hops = 3 per bond (3*n on all-singlet row!) and max row L1-norm = 3
     directly from the 16x16 integer 2*h_RP bond matrix.
  2. Sweeps ALL scheduled `(sub-band, anchor, n, b1, b2)` windows across the ENTIRE 24-chord manifest
     (Sub-band A: n=4..6, B1: n=4..8, B2: n=4..10; 188 total `(anchor, b1, b2, n)` windows!) with exact
     certified Bareiss open-chain [E_lo_int, E_hi_int] spectral bounds!
  3. Proves exact I128, U256, AND separate S256 (pos and neg accumulators!) bit budgets on EVERY window,
     using the elementary proven Eisenstein inequality:
       5a^2 - 8ab + 5b^2 <= 6(a^2 - ab + b^2)  [diff = (a+b)^2 >= 0],
       a^2 + b^2 <= 2(a^2 - ab + b^2)          [diff = (a-b)^2 >= 0],
       => sum_r (|2ya - yb||hya| + |2yb - ya||hyb|) <= sqrt(6)*||y|| * sqrt(2)*(3n)*||y||
          = 6*sqrt(3)*n*||y||^2 < 12*n*||y||^2  (for EACH of pos and neg separately!).
  4. Computes 100% outward-rounded `flint.arb` Cauchy-Schwarz trace & insertion error bounds across ALL
     188 windows at the ACTUAL manifest shifts and Z_hi values!
  5. Reports the exact 12 unique Sub-band B2 two-temperature GPU jobs + explicit hard stop deadline and
     transfer/storage cutoff well under the $15.00 USD hard cap.
"""
import json
import math
import time
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np
import flint

sys.path.insert(0, str(Path(__file__).resolve().parent))
import importlib
s2 = importlib.import_module("02_phase1_sweep_and_bootstrap")
s17 = importlib.import_module("17_phase1_preflight_arb_and_bloch")


def count_orbits_4state(n):
    dim = 4 ** n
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
    sh = 2 * (n - 1)
    visited = np.zeros(dim, dtype=np.bool_)
    n_orbs_ge0 = 0; max_sec_dim = 0; work_state_steps = 0
    for M in range(0, n + 1):
        for par in (0, 1):
            idxs = np.nonzero((M_arr == M) & (par_arr == par))[0]
            d_sec = len(idxs)
            if d_sec == 0:
                continue
            max_sec_dim = max(max_sec_dim, d_sec)
            o_cnt = 0
            for s in idxs:
                s = int(s)
                if visited[s]:
                    continue
                o_cnt += 1
                cur = s
                while not visited[cur]:
                    visited[cur] = True
                    cur = ((cur << 2) & mask) | (cur >> sh)
            n_orbs_ge0 += o_cnt
            work_state_steps += o_cnt * d_sec
    return dim, n_orbs_ge0, max_sec_dim, work_state_steps


def verify_bond_row_norms():
    h2 = np.round(2.0 * s2.build_sz_basis_bond_op().real).astype(np.int64)
    assert np.allclose(h2, 2.0 * s2.build_sz_basis_bond_op().real, atol=1e-13)
    max_off = max(sum(abs(int(h2[r, c])) for c in range(16) if c != r) for r in range(16))
    max_l1 = max(sum(abs(int(h2[r, c])) for c in range(16)) for r in range(16))
    assert max_off == 3 and max_l1 == 3
    return max_off, max_l1


def regime_params(param: str, p_q: Fraction):
    """Exact integer Hamiltonian scaling (S_H, S_leg, c_v, is_lam, Jp_q) matching production."""
    if param == "lambda":
        # H_RP = V_rung + lam * H_leg, S_H = 32, lam = p/16 => S_leg = p, c_v = 32
        p_num = p_q * 16
        assert p_num.denominator == 1
        return 32, int(p_num), 32, True, Fraction(1)
    else:
        # H_RP = H_leg + Jp * V_rung
        if p_q >= 1 and (p_q * 20).denominator == 1:
            return 40, 20, int(p_q * 40), False, p_q
        else:
            p40 = p_q * 40
            assert p40.denominator == 1
            return 80, 40, int(p40 * 2), False, p_q


def main():
    t0 = time.time()
    flint.ctx.dps = 80
    max_off, max_l1 = verify_bond_row_norms()
    print(f"=== 1. Verified Exact 2*h_RP Bond Row Norms: max_off_hops={max_off} (3*n on all-singlet!), max_row_L1={max_l1} ===")

    print("\n=== 2. Exact 4-State Ladder (M >= 0, P_leg) Orbit & Work Table (n = 4..10) ===")
    tot_work = 0
    for n in range(4, 11):
        dim, norb, maxd, work = count_orbits_4state(n)
        tot_work += work
        print(f"  n={n:2d}: dim={dim:9d} | M>=0 orbits={norb:6d} | max_(M,par)_dim={maxd:7d} | orbit*sec_dim={work:12d}")

    mpath = Path(__file__).resolve().parent.parent / "data" / "phase1_24chord_manifest.json"
    manifest = json.loads(mpath.read_text())

    # Collect ALL unique scheduled (param, p_q, b1, b2, n, a_q, z_hi) windows across all 24 chords (excluding lam=0 exact closed-form)!
    bareiss_cache = {}
    def get_open_bounds(m_open, S_leg, c_v):
        k = (m_open, S_leg, c_v)
        if k not in bareiss_cache:
            bareiss_cache[k] = s17.certify_open_chain_bounds(m_open, S_leg, c_v)
        return bareiss_cache[k]

    # Track worst-case across ALL windows in each sub-band!
    Q_bits = 88
    inv_Q = flint.arb(1) / flint.arb(1 << Q_bits)
    inv_63 = flint.arb(1) / flint.arb(1 << 63)

    # Deduplicate by (chord_id, endpoint, n, b_idx) -> actually sweep EVERY unique (param, p_q, b1, b2, n)
    # and evaluate outward-Arb radii at EVERY chord's actual shift a_q!
    unique_jobs = {}
    for ch in manifest["chords"]:
        param = ch["param"]; nm = ch["n_max"]; b1 = ch["b1"]; b2 = ch["b2"]
        a0 = Fraction(ch["a0"]); a1 = Fraction(ch["a1"])
        for side_tag, p_s, bk1, bk2 in [("p0", ch["p0"], "boxes_p0_b1", "boxes_p0_b2"),
                                         ("p1", ch["p1"], "boxes_p1_b1", "boxes_p1_b2")]:
            p_q = Fraction(p_s)
            if param == "lambda" and p_q == 0:
                continue  # lambda=0 is exact closed form in Lean (no Chebyshev run!)
            a_q = a0 + a1 * p_q
            for n in range(4, nm + 1):
                z1 = max(Fraction(box[1]) for box in ch[bk1][str(n)])
                z2 = max(Fraction(box[1]) for box in ch[bk2][str(n)])
                key = (param, p_q, b1, b2, n)
                unique_jobs.setdefault(key, []).append((ch["id"], a_q, z1, z2))

    print(f"\n=== 3. Exhaustive Audit Across ALL {len(unique_jobs)} Scheduled (anchor, (b1,b2), n) Production Windows ===", flush=True)
    stats = {}
    for (param, p_q, b1, b2, n), uses in sorted(unique_jobs.items(), key=lambda x: (x[0][0], x[0][1], x[0][2], x[0][4])):
        S_H, S_leg, c_v, is_lam, Jp_q = regime_params(param, p_q)
        m_open = 4 if n == 4 else 5
        L_op, U_op = get_open_bounds(m_open, S_leg, c_v)
        E_lo, E_hi, c_int, r_half = s17.ring_bounds_from_open(n, m_open, L_op, U_op)
        K, _, _, t1_arb, t2_arb = s17.build_cheb_coeffs_arb(b1, b2, S_H, c_int, r_half)

        # Verify CUDA host-side window & I128 guards pass on every single scheduled job!
        diag_lo_min = 0 if c_v >= S_leg else n * (c_v - S_leg)
        assert E_lo <= diag_lo_min and E_hi >= n * (c_v + S_leg)
        peak_mult = 2 * r_half + 6 * n * S_leg
        assert peak_mult <= (1 << (124 - Q_bits))
        i128_bits = Q_bits + math.log2(1.16 * peak_mult)
        w_z_bits = 1 + 2 * n + 2 * Q_bits + 0.01
        w_v_bits = w_z_bits + math.log2(n)
        # Exact proven Eisenstein S256 separate pos/neg bound (< 12*n * ||y||^2 -> doubled < 12*n * dim * 2^{2Q}):
        # Proof: 5a^2-8ab+5b^2 <= 6(a^2-ab+b^2) and a^2+b^2 <= 2(a^2-ab+b^2) => sum <= 6*sqrt(3)*n*||y||^2 < 12*n*||y||^2.
        s256_pos_bits = math.log2(12 * n) + 2 * n + 2 * Q_bits + 0.01
        assert i128_bits < 120.0 and w_z_bits < 240.0 and w_v_bits < 240.0 and s256_pos_bits < 240.0

        dim_a = flint.arb(4 ** n); sq_a = dim_a.sqrt()
        d_col_1 = flint.arb(2 * K * K) * sq_a * inv_Q + flint.arb(2 * (K + 1)) * inv_63 + flint.arb(2 * (K + 1)) * sq_a * inv_Q + t1_arb
        d_col_2 = flint.arb(2 * K * K) * sq_a * inv_Q + flint.arb(2 * (K + 1)) * inv_63 + flint.arb(2 * (K + 1)) * sq_a * inv_Q + t2_arb

        max_rad_Z = 0.0; max_rad_W = 0.0; worst_cid = ""
        for cid, a_q, z1, z2 in uses:
            Jp_eff = Fraction(1) if is_lam else Jp_q
            dE_q = Fraction(E_lo, S_H) - Fraction(3, 4) * Jp_eff * n + n * a_q
            dE_a = flint.arb(dE_q.numerator) / flint.arb(dE_q.denominator)
            for b, d_col_a, z_q in [(b1, d_col_1, z1), (b2, d_col_2, z2)]:
                pref = (-flint.arb(b) * dE_a).exp()
                z_a = flint.arb(z_q.numerator) / flint.arb(z_q.denominator)
                rz = float((flint.arb(2) * d_col_a * (pref * dim_a * z_a).sqrt() + pref * dim_a * d_col_a * d_col_a).upper())
                rw = (1.5 * n if is_lam else n) * rz
                if rz > max_rad_Z:
                    max_rad_Z = rz; max_rad_W = rw; worst_cid = f"{cid}(b={b})"
        assert max_rad_Z < 1e-8 and max_rad_W < 1e-7, f"Radius too wide at {(param, p_q, b1, b2, n)}: {max_rad_Z}/{max_rad_W}"

        reg = f"S_H={S_H:2d} ({'A' if is_lam else ('B1' if S_H==40 else 'B2')})"
        st = stats.setdefault(reg, {"cnt": 0, "max_K": 0, "max_i128": 0.0, "max_wz": 0.0, "max_wv": 0.0,
                                    "max_s256": 0.0, "max_rZ": 0.0, "max_rW": 0.0, "worst": ""})
        st["cnt"] += 1
        st["max_K"] = max(st["max_K"], K)
        st["max_i128"] = max(st["max_i128"], i128_bits)
        st["max_wz"] = max(st["max_wz"], w_z_bits)
        st["max_wv"] = max(st["max_wv"], w_v_bits)
        st["max_s256"] = max(st["max_s256"], s256_pos_bits)
        if max_rad_Z > st["max_rZ"]:
            st["max_rZ"] = max_rad_Z; st["max_rW"] = max_rad_W
            st["worst"] = f"p={p_q} n={n} {worst_cid}"

    for reg, st in sorted(stats.items()):
        print(f"  [{reg}] {st['cnt']:3d} windows PASS | max_K={st['max_K']:3d} | "
              f"I128<={st['max_i128']:5.1f}/127 ({127-st['max_i128']:4.1f}b free) | "
              f"U256(Z/V)<=({st['max_wz']:5.1f}/{st['max_wv']:5.1f})/255 S256_pos<={st['max_s256']:5.1f}/255 | "
              f"worst rad_Z={st['max_rZ']:.2e} rad_W={st['max_rW']:.2e} ({st['worst']})")

    print("\n=== 4. Calibrated 4x RTX 4090 Cost Table & Hard Stop-Deadline Cutoff ===")
    n_jobs = manifest["unique_b2_gpu_jobs_count"]
    n_at = manifest["unique_b2_anchor_temps_count"]
    spin1_work = 1.12e11 * 360.0
    ladder_K = 205.0
    speedup = spin1_work / (tot_work * ladder_K)
    est_s = 1242.38 / speedup
    total_sec = n_jobs * 2.0 * est_s + 360.0
    compute_cost = (total_sec / 3600.0) * 1.60
    print(f"  Manifest Sub-band B2 exact GPU schedule: {n_at} distinct (anchor, temp) pairs => {n_jobs} unique 2-temp GPU jobs!")
    print(f"  Work ratio (ladder n=10 K=205 vs spin-1 n=14 K=360): {speedup:.1f}x LESS work => ~{est_s:.1f}s/job (2x safety: ~{2*est_s:.1f}s/job)")
    print(f"  Projected 4x RTX 4090 total time ({n_jobs} jobs + 6m compile/parity/download): ~{total_sec/60:.1f} min")
    print(f"  Projected all-in Vast.ai spend (@ $1.60/hr + <= $0.01 storage/transfer on <= 0.15 GB): ~${compute_cost + 0.01:.2f} USD")
    print(f"  HARD STOP CUTOFFS (before rental): dph <= $2.50/hr, disk <= 30 GB, bw <= $0.05/GB, transfer <= 0.20 GB,")
    print(f"    first-job n=10 timeout <= 180s, hard wall-clock stop <= 45 min (max <= $1.95 << $5.00 tripwire << $15.00 cap!),")
    print(f"    immediate destroy on any parity/runtime/timeout failure via EXIT trap!")
    print(f"\n[DONE ALL {len(unique_jobs)} WINDOWS CERTIFIED in {time.time()-t0:.1f}s]")


if __name__ == "__main__":
    main()
