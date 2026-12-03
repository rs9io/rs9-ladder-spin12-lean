#!/usr/bin/env python3
"""Pure-stdlib end-to-end provenance & data-to-manifest binding verifier.

Runs under standard `python3` with zero third-party packages and works under read-only
`TMPDIR`. Verifies:
  1. Exact SHA-256 digests and file inventories of all 752 raw CPU+GPU enclosure JSONs
     (416 CPU in `results/raw_cpu/{A,B1}` + 336 GPU in `results/raw_gpu/B2`).
  2. Live 20/20 CPU vs. GPU bit-exact parity at Jp=1, b=(9,15), n=4..8 across all 4 seams
     and all 10 integer/window fields (`S_leg, c_v, c_int, r_half, Q_bits, K, W1, W2, WV1, WV2`).
  3. Exact binding of all 1,920 manifest entries (24 chords x 2 endpoints x 2 temperatures x
     n in 4..nMax x 4 seams) in `data/production_24chord_manifest.json` directly against the
     752 raw integer traces and each chord's exact `(a0, a1)` shift polynomial (using 80-digit
     `decimal.Decimal` arithmetic — catching any tamper to `a0`, `a1`, raw traces, or boxes),
     plus an in-memory negative tamper test confirming `+100` to `a0` is rejected.
  4. Exact 24/24 alignment of `(id, subband, p0, p1, a0, a1)` between
     `data/production_24chord_manifest.json` and `data/production_24_mps_certs.json`.

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 3 December 2026
"""

from __future__ import annotations

import copy
import decimal
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RAW_CPU_MANIFEST = ROOT / "results" / "raw_cpu" / "sha256_manifest.json"
RAW_GPU_MANIFEST = ROOT / "results" / "raw_gpu" / "sha256_manifest.json"
PROD_MANIFEST = ROOT / "data" / "production_24chord_manifest.json"
PROD_MPS = ROOT / "data" / "production_24_mps_certs.json"

decimal.getcontext().prec = 80


def job_tag(is_lam: bool, p_q: Fraction, b1: int, b2: int, subband: str) -> str:
    if is_lam:
        p16 = int(p_q * 16)
        assert p_q == Fraction(p16, 16)
        return f"lam_{p16:02d}o16_b{b1:02d}_{b2:02d}"
    if subband == "B1":
        p20 = int(p_q * 20)
        assert p_q == Fraction(p20, 20)
        return f"Jp_{p20:02d}o20_b{b1:02d}_{b2:02d}"
    p40 = int(p_q * 40)
    assert p_q == Fraction(p40, 40)
    return f"Jp_{p40:02d}o40_b{b1:02d}_{b2:02d}"


def frac_to_dec(q: Fraction) -> decimal.Decimal:
    return decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)


def verify_sha256_and_load_raw() -> dict[tuple[str, str], dict]:
    sha_cpu = json.loads(RAW_CPU_MANIFEST.read_text())
    sha_gpu = json.loads(RAW_GPU_MANIFEST.read_text())
    assert len(sha_cpu) == 416, f"Expected 416 CPU SHA entries, got {len(sha_cpu)}"
    assert len(sha_gpu) == 336, f"Expected 336 GPU SHA entries, got {len(sha_gpu)}"
    expected = {}
    expected.update(sha_cpu)
    expected.update(sha_gpu)
    assert len(expected) == 752

    actual_paths = (
        sorted((ROOT / "results" / "raw_cpu" / "A").glob("*.json"))
        + sorted((ROOT / "results" / "raw_cpu" / "B1").glob("*.json"))
        + sorted((ROOT / "results" / "raw_gpu" / "B2").glob("*.json"))
    )
    assert len(actual_paths) == 752, f"Expected 752 raw JSON files, found {len(actual_paths)}"

    all_raw: dict[tuple[str, str], dict] = {}
    seen_rel: set[str] = set()
    for fp in actual_paths:
        rel = fp.relative_to(ROOT).as_posix()
        assert rel in expected, f"Unexpected raw JSON not in SHA-256 inventory: {rel}"
        raw_bytes = fp.read_bytes()
        digest = hashlib.sha256(raw_bytes).hexdigest()
        assert digest == expected[rel], f"SHA-256 mismatch on {rel}"
        seen_rel.add(rel)

        data = json.loads(raw_bytes.decode("utf-8"))
        if "overflow" in data:
            assert data["overflow"] == 0, f"Nonzero overflow field in {rel}"
        assert data["Q_bits"] <= 92, f"Q_bits > 92 in {rel}"
        assert data["dim"] == 4 ** data["n"], f"dim != 4^n in {rel}"
        assert data["compressed"] is True, f"compressed != True in {rel}"

        band = fp.parent.name
        all_raw[(band, fp.name)] = data

    assert seen_rel == set(expected.keys()), "Missing raw JSON files from SHA-256 inventory"
    return all_raw


def verify_cpu_gpu_parity(all_raw: dict[tuple[str, str], dict]) -> int:
    checked = 0
    for n in range(4, 9):
        for s in range(4):
            dc = all_raw[("B1", f"Jp_20o20_b09_15_n{n:02d}_s{s}.json")]
            dg = all_raw[("B2", f"Jp_40o40_b09_15_n{n:02d}_s{s}.json")]
            assert dc["meta"]["S_H"] == dg["meta"]["S_H"] == 40
            for k in ("S_leg", "c_v", "c_int", "r_half", "Q_bits", "K", "W1", "W2", "WV1", "WV2"):
                assert str(dc[k]) == str(dg[k]), f"CPU vs GPU diff at n={n} s={s} key={k}"
            checked += 1
    assert checked == 20
    return checked


def dec_floor_q(x: decimal.Decimal, den: int = 10**9) -> Fraction:
    y = x * decimal.Decimal(den)
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = decimal.ROUND_FLOOR
        v = int(y.to_integral_value())
    return Fraction(v, den)


def dec_ceil_q(x: decimal.Decimal, den: int = 10**9) -> Fraction:
    y = x * decimal.Decimal(den)
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = decimal.ROUND_CEILING
        v = int(y.to_integral_value())
    return Fraction(v, den)


def cheb_tail_dec(b_val: int, r_half: int, S_H: int, K: int) -> decimal.Decimal:
    """Exact 80-digit Decimal Bessel tail 2*exp(-alpha)*I_K(alpha)/(1 - alpha/(K+1))."""
    alpha = decimal.Decimal(b_val * r_half) / decimal.Decimal(S_H)
    r = alpha / decimal.Decimal(K + 1)
    assert r < decimal.Decimal("0.8"), f"Chebyshev tail ratio too large: {r}"
    # I_K(alpha) = sum_{m>=0} (alpha/2)^(K + 2m) / (m! * (K + m)!)
    half_a = alpha / decimal.Decimal(2)
    half_a2 = half_a * half_a
    # Compute leading term (half_a)^K / K! carefully without overflow
    term = decimal.Decimal(1)
    for j in range(1, K + 1):
        term = term * half_a / decimal.Decimal(j)
    s = term
    m = 0
    while True:
        m += 1
        term = term * half_a2 / decimal.Decimal(m * (K + m))
        s_next = s + term
        if s_next == s:
            break
        s = s_next
    cK = decimal.Decimal(2) * (-alpha).exp() * s
    return cK / (decimal.Decimal(1) - r)


def verify_manifest_bindings(manifest: dict, all_raw: dict[tuple[str, str], dict]) -> int:
    """Reconstruct all 1,920 manifest entries from the 752 raw JSONs + chord (a0, a1) shifts."""
    chords = manifest["chords"]
    assert len(chords) == 24
    total_entries = 0
    tail_cache: dict[tuple[int, int, int, int], decimal.Decimal] = {}

    for ch in chords:
        sub = ch["subband"]
        is_lam = sub == "A"
        n_max = int(ch["n_max"])
        b1, b2 = int(ch["b1"]), int(ch["b2"])
        a0_q = Fraction(ch["a0"])
        a1_q = Fraction(ch["a1"])

        for side_p, p_str in [("p0", ch["p0"]), ("p1", ch["p1"])]:
            p_q = Fraction(p_str)
            a_q = a0_q + a1_q * p_q

            for b_key, b_val, wk, wvk, wlk in [
                ("b1", b1, "W1", "WV1", "WL1"),
                ("b2", b2, "W2", "WV2", "WL2"),
            ]:
                tbl = ch[f"boxes_{side_p}_{b_key}"]
                assert set(tbl.keys()) == {str(n) for n in range(4, n_max + 1)}

                if is_lam and p_q == 0:
                    # Exact decoupled closed-form: Z = (exp(-b*(a-3/4)) + 3*exp(-b*(a+1/4)))^n, W = 0
                    a_d = frac_to_dec(a_q)
                    b_d = decimal.Decimal(b_val)
                    z1_d = (-b_d * (a_d - decimal.Decimal("0.75"))).exp() + decimal.Decimal(3) * (
                        -b_d * (a_d + decimal.Decimal("0.25"))
                    ).exp()
                    for n in range(4, n_max + 1):
                        zn_d = z1_d ** n
                        exp_zLo = max(Fraction(0), dec_floor_q(zn_d, 10**9))
                        exp_zHi = dec_ceil_q(zn_d, 10**9)
                        for s in range(4):
                            zLo, zHi, wLo, wHi = [Fraction(x) for x in tbl[str(n)][s]]
                            assert (zLo, zHi, wLo, wHi) == (exp_zLo, exp_zHi, Fraction(0), Fraction(0)), (
                                f"Exact lam=0 endpoint mismatch at {ch['id']} b={b_val} n={n} s={s}: "
                                f"got {(zLo, zHi, wLo, wHi)} vs expected {(exp_zLo, exp_zHi, 0, 0)}"
                            )
                            total_entries += 1
                    continue

                tag = job_tag(is_lam, p_q, b1, b2, sub)
                for n in range(4, n_max + 1):
                    for s in range(4):
                        fn = f"{tag}_n{n:02d}_s{s}.json"
                        raw = all_raw[(sub, fn)]
                        S_H = int(raw["meta"]["S_H"])
                        if is_lam:
                            assert raw["S_leg"] * 2 == p_q * S_H and raw["c_v"] == S_H
                        else:
                            assert raw["S_leg"] * 2 == S_H and raw["c_v"] == p_q * S_H

                        c_int = int(raw["c_int"])
                        r_half = int(raw["r_half"])
                        Q_bits = int(raw["Q_bits"])
                        K = int(raw["K"])
                        dim = int(raw["dim"])
                        E_lo_int = c_int - 2 * r_half

                        tkey = (b_val, r_half, S_H, K)
                        if tkey not in tail_cache:
                            tail_cache[tkey] = cheb_tail_dec(b_val, r_half, S_H, K)
                        tail_d = tail_cache[tkey]

                        Jp_eff = Fraction(1) if is_lam else p_q
                        delta_E_q = Fraction(E_lo_int, S_H) - Fraction(3, 4) * Jp_eff * n + n * a_q
                        pref = (-decimal.Decimal(b_val) * frac_to_dec(delta_E_q)).exp()
                        Q2 = decimal.Decimal(1 << (2 * Q_bits))
                        S_hat = decimal.Decimal(int(raw[wk])) / Q2
                        Z_mid = S_hat * pref

                        if is_lam:
                            W_mid = (decimal.Decimal(int(raw[wlk])) / (decimal.Decimal(2) * Q2)) * pref
                            op_mult = decimal.Decimal(3 * n) / decimal.Decimal(2)
                        else:
                            W_mid = (decimal.Decimal(int(raw[wvk])) / Q2) * pref
                            op_mult = decimal.Decimal(n)

                        sqrt_dim = decimal.Decimal(dim).sqrt()
                        inv_Q = decimal.Decimal(1) / decimal.Decimal(1 << Q_bits)
                        inv_63 = decimal.Decimal(1) / decimal.Decimal(1 << 63)
                        d_col = (
                            decimal.Decimal(2 * K * K) * sqrt_dim * inv_Q
                            + decimal.Decimal(2 * (K + 1)) * inv_63
                            + decimal.Decimal(2 * (K + 1)) * sqrt_dim * inv_Q
                            + tail_d
                        )
                        rad_Z = pref * (
                            decimal.Decimal(2) * d_col * (decimal.Decimal(dim) * S_hat).sqrt()
                            + decimal.Decimal(dim) * d_col * d_col
                        )
                        rad_W = op_mult * rad_Z

                        exp_zLo = max(Fraction(0), dec_floor_q(Z_mid - rad_Z, 10**9))
                        exp_zHi = dec_ceil_q(Z_mid + rad_Z, 10**9)
                        exp_wLo = dec_floor_q(W_mid - rad_W, 10**9)
                        if not is_lam:
                            exp_wLo = max(Fraction(0), exp_wLo)
                        exp_wHi = dec_ceil_q(W_mid + rad_W, 10**9)

                        zLo, zHi, wLo, wHi = [Fraction(x) for x in tbl[str(n)][s]]
                        assert (zLo, zHi, wLo, wHi) == (exp_zLo, exp_zHi, exp_wLo, exp_wHi), (
                            f"Exact 1e-9 endpoint mismatch in {ch['id']} {side_p} {b_key} n={n} s={s}: "
                            f"manifest={(zLo, zHi, wLo, wHi)} vs raw={(exp_zLo, exp_zHi, exp_wLo, exp_wHi)}"
                        )
                        total_entries += 1

    assert total_entries == 1920, f"Expected 1920 manifest entries, verified {total_entries}"
    return total_entries


def verify_mps_alignment(manifest: dict, mps: dict) -> None:
    assert len(manifest["chords"]) == len(mps["chords"]) == 24
    for cm, cmp in zip(manifest["chords"], mps["chords"]):
        assert cm["id"] == cmp["id"]
        assert cm["subband"] == cmp["subband"]
        assert Fraction(cm["p0"]) == Fraction(cmp["p0"])
        assert Fraction(cm["p1"]) == Fraction(cmp["p1"])
        assert Fraction(cm["a0"]) == Fraction(cmp["a0"])
        assert Fraction(cm["a1"]) == Fraction(cmp["a1"])


def run_tamper_tests(manifest: dict, all_raw: dict[tuple[str, str], dict]) -> None:
    # Negative test 1: shifting a0 by +100 on chord A1 while keeping old boxes MUST fail!
    bad1 = copy.deepcopy(manifest)
    bad1["chords"][0]["a0"] = str(Fraction(bad1["chords"][0]["a0"]) + 100)
    try:
        verify_manifest_bindings(bad1, all_raw)
        raise RuntimeError("FAIL: +100 tamper to a0 on chord A1 was NOT rejected!")
    except AssertionError:
        pass

    # Negative test 2: shifting a0 by +1e-6 on chord B2_8 (isotropic) MUST fail!
    bad2 = copy.deepcopy(manifest)
    bad2["chords"][23]["a0"] = str(Fraction(bad2["chords"][23]["a0"]) + Fraction(1, 10**6))
    try:
        verify_manifest_bindings(bad2, all_raw)
        raise RuntimeError("FAIL: +1e-6 tamper to a0 on chord B2_8 was NOT rejected!")
    except AssertionError:
        pass


def main() -> None:
    all_raw = verify_sha256_and_load_raw()
    n_par = verify_cpu_gpu_parity(all_raw)
    manifest = json.loads(PROD_MANIFEST.read_text())
    mps = json.loads(PROD_MPS.read_text())
    n_ent = verify_manifest_bindings(manifest, all_raw)
    verify_mps_alignment(manifest, mps)
    run_tamper_tests(manifest, all_raw)
    print(
        f"[PASS] Pure-stdlib provenance & binding verifier: 752/752 SHA-256 digests, "
        f"{n_par}/20 bit-exact CPU=GPU parity, {n_ent}/1920 raw-to-manifest box reconstructions "
        f"(incl. exact a0/a1 shifts), 24/24 MPS alignment, and 2/2 a0-tamper rejections!"
    )


if __name__ == "__main__":
    main()
