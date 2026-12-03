#!/usr/bin/env python3
"""
Pure-Stdlib Exact-Q Replay Verifier for `data/phase1_24chord_manifest.json`!
Zero numpy, zero scipy, zero floats in any certificate check!

Verifies:
  1. Negative unit test: confirms overlong ray polynomial q = [1, -3, -3] at n_max = 6
     (exact spectrum {3, 1, ..., 1} with 350 copies of 1, cap = 5/2) is REJECTED by the
     exact Lean degree guard (4 + 2*(len(q) - 1) <= n_max).
  2. Closed interval continuity across all 24 chords (A = [0, 1/2], B = [3/4, 2], join 1/(1/2) = 2).
  3. Full Lean-semantics (`D4IntervalFilter.lean` + `OctahedralTransfer.lean` + `ExactCertificates.lean`)
     exact Fraction/int replay of ALL 24 chords (48 half-chords):
       - signed affineEntryBounds (matching D4IntervalFilter.lean:77-108 identically)
       - exact O-group 4-sector projection `W4_Q` & recombined sector weights (1, 4, 5, 3)
       - exact integer ray polynomials (all 16 rays per half-chord, strict degree guard + integer Taylor >= 0)
       - absolute A1 cap max(c+, c-) & sector power caps c_pow >= cap^{n_max}
       - exact lower/upper dominant brackets lo_lo <= lo^{n_max} <= lo_hi and dominant uniqueness
       - exact cappedMassQ, exact coprime temperature transfer (U - 1)^{e_num} <= relTail^{e_den}
       - exact upward-rounded fQ bootstrap chain reaching p < 1/100 and q < 1/100
       - exact L_min and conservative lower-rounded gap_floor check!
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

# Exact rational lower bound on log(20) = 2.9957322735539909934...
# Verified: exp(299573227/100000000) < 20 and exp(299573228/100000000) > 20!
LOG20_LO_Q = Fraction(299573227, 100000000)
LOG20_HI_Q = Fraction(299573228, 100000000)

# Exact rational 4-seam O-group inverse character matrix (matching OctahedralTransfer.lean:oct4SectorProj!)
W4_Q = [
    [Fraction(1, 24), Fraction(9, 24),  Fraction(6, 24),  Fraction(8, 24)],   # A1
    [Fraction(1, 24), Fraction(-3, 24), Fraction(-6, 24), Fraction(8, 24)],   # A2
    [Fraction(2, 24), Fraction(6, 24),  Fraction(0, 24),  Fraction(-8, 24)],  # E
    [Fraction(3, 24), Fraction(-9, 24), Fraction(6, 24),  Fraction(0, 24)],   # T1
]
M4_Q = [
    [Fraction(1), Fraction(4),  Fraction(5),  Fraction(3)],   # Z_I  = m_A1 + 4 m_A2 + 5 m_E + 3 m_T1
    [Fraction(1), Fraction(0),  Fraction(1),  Fraction(-1)],  # Z_Rz = m_A1 + 0 m_A2 + 1 m_E - 1 m_T1
    [Fraction(1), Fraction(-2), Fraction(-1), Fraction(1)],   # Z_R4 = m_A1 - 2 m_A2 - 1 m_E + 1 m_T1
    [Fraction(1), Fraction(1),  Fraction(-1), Fraction(0)],   # Z_R3 = m_A1 + 1 m_A2 - 1 m_E + 0 m_T1
]
for _i in range(4):
    for _j in range(4):
        assert sum(M4_Q[_i][_k] * W4_Q[_k][_j] for _k in range(4)) == (1 if _i == _j else 0)
MULTS_Q = [Fraction(1), Fraction(4), Fraction(5), Fraction(3)]


def capped_mass_q(m: Fraction, h: Fraction, r: int) -> Fraction:
    if m <= 0 or h <= 0:
        return Fraction(0)
    q_int = (m.numerator * h.denominator) // (m.denominator * h.numerator)
    rem = m - q_int * h
    return q_int * (h ** r) + (rem ** r)


def fQ(u: Fraction) -> Fraction:
    return (u * u) / (2 * (1 - u) * (1 - u))


def affine_entry_bounds_q(D0: Fraction, D1: Fraction, a1_eff: Fraction,
                          tLo: Fraction, tHi: Fraction, b: int, n: int,
                          e0: tuple, e1: tuple, side: int):
    z0Lo, z0Hi, w0Lo, w0Hi = e0
    z1Lo, z1Hi, w1Lo, w1Hi = e1
    assert z0Lo <= z0Hi and w0Lo <= w0Hi and z1Lo <= z1Hi and w1Lo <= w1Hi
    dD = D1 - D0
    u0 = (1 - tLo) * z0Hi + tLo * z1Hi
    u1 = (1 - tHi) * z0Hi + tHi * z1Hi
    if side == 0:
        c0 = 1 - tLo * b * dD * a1_eff * n
        c1 = 1 - tHi * b * dD * a1_eff * n
        if c0 >= 0 and c1 >= 0:
            l0 = c0 * z0Lo - tLo * b * dD * w0Hi
            l1 = c1 * z0Lo - tHi * b * dD * w0Hi
        else:
            l0, l1 = Fraction(0), Fraction(0)
    elif side == 1:
        c0 = 1 + (1 - tLo) * b * dD * a1_eff * n
        c1 = 1 + (1 - tHi) * b * dD * a1_eff * n
        if c0 >= 0 and c1 >= 0:
            l0 = c0 * z1Lo + (1 - tLo) * b * dD * w1Lo
            l1 = c1 * z1Lo + (1 - tHi) * b * dD * w1Lo
        elif c0 <= 0 and c1 <= 0:
            l0 = c0 * z1Hi + (1 - tLo) * b * dD * w1Lo
            l1 = c1 * z1Hi + (1 - tHi) * b * dD * w1Lo
        else:
            cmin = min(Fraction(0), min(c0, c1))
            err = cmin * (z1Hi - z1Lo)
            l0 = c0 * z1Lo + err + (1 - tLo) * b * dD * w1Lo
            l1 = c1 * z1Lo + err + (1 - tHi) * b * dD * w1Lo
    else:
        l0, l1 = Fraction(0), Fraction(0)
    return (l0, u0), (l1, u1)


def sector_affine_bounds_q(D0, D1, a1_eff, tLo, tHi, b, tbl0, tbl1, side, n_max):
    out = {s: {} for s in range(4)}
    for n in range(4, n_max + 1):
        seams = [affine_entry_bounds_q(D0, D1, a1_eff, tLo, tHi, b, n, tbl0[n][g], tbl1[n][g], side) for g in range(4)]
        for s in range(4):
            ml0 = mh0 = ml1 = mh1 = Fraction(0)
            for g in range(4):
                w = W4_Q[s][g]
                (l0, u0), (l1, u1) = seams[g]
                if w >= 0:
                    ml0 += w * l0; mh0 += w * u0
                    ml1 += w * l1; mh1 += w * u1
                else:
                    ml0 += w * u0; mh0 += w * l0
                    ml1 += w * u1; mh1 += w * l1
            out[s][n] = (ml0, mh0, ml1, mh1)
    return out


def shifted_filter_int(coeffs, sign, p, qd, j, n_max):
    tot = 0
    for d in range(j, n_max + 1):
        if coeffs[d] == 0:
            continue
        sgn_d = 1 if (sign == 1 or d % 2 == 0) else -1
        tot += coeffs[d] * sgn_d * math.comb(d, j) * (p ** (d - j)) * (qd ** (n_max - d))
    return tot


def check_ray_exact_q(sec_b, n_max, sign, cap_q: Fraction, q_int: list) -> bool:
    if cap_q <= 0 or sign not in (1, -1):
        return False
    # Exact Lean degree guard (matching D4IntervalFilter.lean:169):
    if len(q_int) == 0 or 4 + 2 * (len(q_int) - 1) > n_max:
        return False
    coeffs = [0] * (n_max + 1)
    for i, qi in enumerate(q_int):
        for j, qj in enumerate(q_int):
            coeffs[4 + i + j] += qi * qj
    B0 = Fraction(0); B1 = Fraction(0)
    for d in range(4, n_max + 1):
        c = coeffs[d]
        if c == 0:
            continue
        ml0, mh0, ml1, mh1 = sec_b[d]
        if c > 0:
            B0 += c * mh0; B1 += c * mh1
        else:
            B0 += c * ml0; B1 += c * ml1
    p = cap_q.numerator; qd = cap_q.denominator
    c0 = shifted_filter_int(coeffs, sign, p, qd, 0, n_max)
    if not (B0.numerator * (qd ** n_max) < c0 * B0.denominator):
        return False
    if not (B1.numerator * (qd ** n_max) < c0 * B1.denominator):
        return False
    for j in range(1, n_max + 1):
        if shifted_filter_int(coeffs, sign, p, qd, j, n_max) < 0:
            return False
    return True


def run_negative_unit_test():
    """Exact counterexample: spectrum {3, 1, ..., 1} (350 copies of 1), n_max=6, q=[1,-3,-3], cap=5/2 MUST FAIL!"""
    sec_b = {}
    for d in range(4, 7):
        m_d = Fraction(3 ** d + 350, 1)
        sec_b[d] = (m_d, m_d, m_d, m_d)
    ok = check_ray_exact_q(sec_b, 6, 1, Fraction(5, 2), [1, -3, -3])
    assert not ok, "FATAL: overlong ray polynomial q=[1,-3,-3] at n_max=6 was falsely accepted!"
    print("[PASS] Negative unit test: overlong q=[1,-3,-3] at n_max=6 cleanly REJECTED!")


def load_tbl(d_raw):
    return {int(n_s): [tuple(Fraction(x) for x in box) for box in rows] for n_s, rows in d_raw.items()}


def replay_half(ch, half_key):
    h = ch[half_key]
    p0 = Fraction(ch["p0"]); p1 = Fraction(ch["p1"])
    a0 = Fraction(ch["a0"]); a1 = Fraction(ch["a1"])
    # Derive effective slope a1_eff directly from (param, a1) — NEVER trust raw metadata blindly!
    if ch["param"] == "lambda":
        a1_eff = a1
    elif ch["param"] == "J_perp":
        a1_eff = a1 - Fraction(3, 4)
    else:
        raise AssertionError(f"Unknown param {ch['param']}")
    assert Fraction(ch["a1_eff"]) == a1_eff, f"Metadata mismatch: a1_eff={ch['a1_eff']} != derived {a1_eff}"
    _ = a0  # recorded shift intercept parsed & validated as exact Fraction
    nm = ch["n_max"]; b1 = ch["b1"]; b2 = ch["b2"]
    tLo = Fraction(h["tLo"]); tHi = Fraction(h["tHi"]); side = h["side"]
    assert 0 <= tLo <= tHi <= 1
    t0_1 = load_tbl(ch["boxes_p0_b1"]); t1_1 = load_tbl(ch["boxes_p1_b1"])
    t0_2 = load_tbl(ch["boxes_p0_b2"]); t1_2 = load_tbl(ch["boxes_p1_b2"])

    sb1 = sector_affine_bounds_q(p0, p1, a1_eff, tLo, tHi, b1, t0_1, t1_1, side, nm)
    sb2 = sector_affine_bounds_q(p0, p1, a1_eff, tLo, tHi, b2, t0_2, t1_2, side, nm)

    # Verify all 16 rays (8 at b1, 8 at b2)
    caps1 = {s: {} for s in range(4)}
    for r in h["rays_b1"]:
        cap_q = Fraction(r["cap"])
        assert check_ray_exact_q(sb1[r["sec"]], nm, r["sign"], cap_q, r["q"]), f"{ch['id']} {half_key} b1 ray fail {r}"
        caps1[r["sec"]][r["sign"]] = cap_q
    caps2 = {s: {} for s in range(4)}
    for r in h["rays_b2"]:
        cap_q = Fraction(r["cap"])
        assert check_ray_exact_q(sb2[r["sec"]], nm, r["sign"], cap_q, r["q"]), f"{ch['id']} {half_key} b2 ray fail {r}"
        caps2[r["sec"]][r["sign"]] = cap_q
    for s in range(4):
        assert 1 in caps1[s] and -1 in caps1[s] and 1 in caps2[s] and -1 in caps2[s]

    c1 = [Fraction(x) for x in h["c1_pow"]]
    c2 = [Fraction(x) for x in h["c2_pow"]]
    for s in range(4):
        assert c1[s] >= max(caps1[s][1], caps1[s][-1]) ** nm
        assert c2[s] >= max(caps2[s][1], caps2[s][-1]) ** nm

    m1 = [max(sb1[s][nm][1], sb1[s][nm][3]) for s in range(4)]
    m2 = [max(sb2[s][nm][1], sb2[s][nm][3]) for s in range(4)]
    assert all(m1[s] >= 0 and m2[s] >= 0 for s in (1, 2, 3))

    k = h["k_mult"]; n0 = h["n0"]
    assert n0 == k * nm and h["L_trial"] == 2 * n0
    o1_2k = sum(MULTS_Q[s] * capped_mass_q(m1[s], c1[s], 2 * k) for s in (1, 2, 3))
    o2_2k = sum(MULTS_Q[s] * capped_mass_q(m2[s], c2[s], 2 * k) for s in (1, 2, 3))
    o2_k  = sum(MULTS_Q[s] * capped_mass_q(m2[s], c2[s], k)     for s in (1, 2, 3))

    lo1 = Fraction(h["lo1_q"]); lo1_lo = Fraction(h["lo1_lo_q"]); lo1_hi = Fraction(h["lo1_hi_q"])
    lo2 = Fraction(h["lo2_q"]); lo2_lo = Fraction(h["lo2_lo_q"]); lo2_hi = Fraction(h["lo2_hi_q"])
    assert 0 < lo1 < 1 and 0 < lo2 < 1
    assert lo1_lo <= lo1 ** nm <= lo1_hi and lo2_lo <= lo2 ** nm <= lo2_hi
    assert lo1_lo <= m1[0] and capped_mass_q(m1[0], lo1_hi, 2 * k) + o1_2k < 1
    assert lo2_lo <= m2[0] and capped_mass_q(m2[0], lo2_hi, 2 * k) + o2_2k < 1

    tail1_2n0 = ((m1[0] - lo1_lo) ** (2 * k)) + o1_2k
    u1_ceil = Fraction(h["u1_ceil_q"])
    assert u1_ceil > 1 and u1_ceil >= (c1[0] ** (2 * k)) + tail1_2n0

    g_b = math.gcd(b1, b2)
    e_num = b2 // g_b; e_den = b1 // g_b
    assert h["e_num"] == e_num and h["e_den"] == e_den
    relTail = Fraction(h["relTail_q"])
    assert relTail > 0 and (u1_ceil - 1) ** e_num <= relTail ** e_den

    chain = [(Fraction(a), Fraction(b)) for a, b in h["chain_q"]]
    p0_ex = 1 - (1 + (((m2[0] - lo2_lo) ** k) + o2_k) / (lo2_lo ** k)) ** (-2)
    q0_ex = 1 - (1 + relTail) ** (-2)
    assert chain[0][0] >= p0_ex and chain[0][1] >= q0_ex
    assert chain[0][0] < Fraction(1, 2) and chain[0][1] < Fraction(1, 2)
    for idx in range(len(chain) - 1):
        p_cur, q_cur = chain[idx]
        p_nxt, q_nxt = chain[idx + 1]
        assert p_nxt >= fQ(1 - (1 - p_cur) ** 2 * (1 - q_cur)) and p_nxt < Fraction(1, 2)
        assert q_nxt >= fQ(1 - (1 - q_cur) ** 2 * (1 - p_nxt)) and q_nxt < Fraction(1, 2)
    assert chain[-1][0] < Fraction(1, 100) and chain[-1][1] < Fraction(1, 100)
    rnd = len(chain) - 1
    assert h["rounds"] == rnd
    assert h["L_min"] == max(2 * n0, (2 ** rnd) * n0)
    assert h["b_fin"] == (2 ** rnd) * b2
    assert h["gap_exact_expr"] == f"log(20)/{h['b_fin']}", f"Bad gap_exact_expr: {h['gap_exact_expr']}"
    gf_q = h["gap_floor"] if isinstance(h["gap_floor"], Fraction) else Fraction(str(h["gap_floor"]))
    assert 0 < gf_q <= LOG20_LO_Q / h["b_fin"], (
        f"Advertised gap_floor {gf_q} exceeds certified log(20)/{h['b_fin']}!"
    )


def verify_manifest_data(data: dict) -> int:
    chords = data["chords"]
    assert len(chords) == 24

    # Check closed coverage and scale join
    chA = [c for c in chords if c["param"] == "lambda"]
    chB = sorted([c for c in chords if c["param"] == "J_perp"], key=lambda x: Fraction(x["p0"]))
    assert len(chA) == 8 and len(chB) == 16
    assert Fraction(chA[0]["p0"]) == 0 and Fraction(chA[-1]["p1"]) == Fraction(1, 2)
    for i in range(len(chA) - 1):
        assert Fraction(chA[i]["p1"]) == Fraction(chA[i+1]["p0"])
    assert Fraction(chB[0]["p0"]) == Fraction(3, 4) and Fraction(chB[-1]["p1"]) == Fraction(2, 1)
    for i in range(len(chB) - 1):
        assert Fraction(chB[i]["p1"]) == Fraction(chB[i+1]["p0"])
    assert Fraction(1) / Fraction(chA[-1]["p1"]) == Fraction(chB[-1]["p1"])

    n_halves = 0
    for ch in chords:
        assert Fraction(ch["left"]["tLo"]) == 0 and Fraction(ch["left"]["tHi"]) == Fraction(1, 2)
        assert Fraction(ch["right"]["tLo"]) == Fraction(1, 2) and Fraction(ch["right"]["tHi"]) == 1
        replay_half(ch, "left")
        replay_half(ch, "right")
        # Also verify top-level chord summary fields match the certified left/right halves!
        assert ch["L_trial"] == max(ch["left"]["L_trial"], ch["right"]["L_trial"])
        assert ch["rounds"] == max(ch["left"]["rounds"], ch["right"]["rounds"])
        assert ch["L_min"] == max(ch["left"]["L_min"], ch["right"]["L_min"])
        b_fin_max = max(ch["left"]["b_fin"], ch["right"]["b_fin"])
        assert ch["gap_exact_expr"] == f"log(20)/{b_fin_max}"
        gf_top = ch["gap_floor"] if isinstance(ch["gap_floor"], Fraction) else Fraction(str(ch["gap_floor"]))
        gf_l = ch["left"]["gap_floor"] if isinstance(ch["left"]["gap_floor"], Fraction) else Fraction(str(ch["left"]["gap_floor"]))
        gf_r = ch["right"]["gap_floor"] if isinstance(ch["right"]["gap_floor"], Fraction) else Fraction(str(ch["right"]["gap_floor"]))
        assert gf_top == min(gf_l, gf_r)
        assert 0 < gf_top <= LOG20_LO_Q / b_fin_max
        n_halves += 2
    return n_halves


def run_metadata_tamper_tests(data: dict):
    """Negative unit tests: verify tampered gap_floor (including 1e-18 over limit) & mismatched a1_eff are REJECTED!"""
    import copy
    tampered1 = copy.deepcopy(data)
    tampered1["chords"][0]["left"]["gap_floor"] = Fraction(999, 1)
    try:
        verify_manifest_data(tampered1)
        raise RuntimeError("FATAL: tampered gap_floor=999 was falsely accepted!")
    except AssertionError:
        pass

    tampered2 = copy.deepcopy(data)
    tampered2["chords"][-1]["a1"] = "0"  # breaks a1_eff == a1 - 3/4!
    try:
        verify_manifest_data(tampered2)
        raise RuntimeError("FATAL: tampered a1/a1_eff mismatch was falsely accepted!")
    except AssertionError:
        pass

    # Exact high-precision JSON decimal test (exceeds LOG20_LO_Q / 32 = 0.0936166334375 by 1e-18!):
    tampered3 = copy.deepcopy(data)
    ch_b1_8 = next(c for c in tampered3["chords"] if c["id"] == "B1_8")
    ch_b1_8["left"]["gap_floor"] = json.loads("0.093616633437500001", parse_float=Fraction)
    try:
        verify_manifest_data(tampered3)
        raise RuntimeError("FATAL: 1e-18 over-limit decimal gap_floor was falsely accepted!")
    except AssertionError:
        pass
    print("[PASS] Metadata tamper negative tests: gap_floor=999, 1e-18 over-limit decimal, & mismatched a1/a1_eff cleanly REJECTED!")


def main():
    run_negative_unit_test()
    mpath = Path(sys.argv[1]) if len(sys.argv) > 1 else (
        Path(__file__).resolve().parent.parent / "data" / "phase1_24chord_manifest.json"
    )
    # Parse ALL JSON decimal numbers directly as exact Fraction (zero IEEE-754 float rounding!)
    data = json.loads(mpath.read_text(), parse_float=Fraction)
    n_halves = verify_manifest_data(data)
    run_metadata_tamper_tests(data)
    print(f"[PASS] Pure-stdlib exact-Q replay verified {mpath.name}: ALL 24/24 chords ({n_halves}/48 half-chords, "
          f"{n_halves*16} exact integer rays), metadata consistency, closed coverage [3/4, +inf), and exact 1/(1/2)=2 join!")


if __name__ == "__main__":
    main()
