#!/usr/bin/env python3
"""Emit the complete pure-kernel Lean 4 2-leg spin-1/2 Heisenberg ladder ray certificate.

Reads:
  - data/production_24chord_manifest.json
  - data/production_24_mps_certs.json

Writes:
  - lean/LadderSpin12/LadderAnchorData.lean
      (96 deduplicated AnchorTable defs, structure LadderRayEnclosures with ONLY the
       94 positive-coupling AnchorEnclosed fields, plus unconditional in-kernel Lean
       proofs lam0_A1_b7_enclosed and lam0_A1_b11_enclosed at the decoupled limit)
  - lean/LadderSpin12/MPSCerts/Chord_00.lean .. Chord_23.lean
      (24 parallel-compiling pure-kernel PSD 2-site RP MPS certificates checked by
       `decide +kernel` and exporting `mpsCert_XX_var`)
  - lean/LadderSpin12/Chords/Chord_00.lean .. Chord_23.lean
      (24 parallel-compiling pure-kernel sub-chord certificate pairs checked by
       `decide +kernel` and stitched across each chord `[p0, p1]`)
  - lean/LadderSpin12/LadderRayCertificate.lean
      (master theorem exports on both H_RP_ladder and concrete textbook H_ladder_phys:
       isotropic point Jp=Jl=1, semi-infinite ray Jp/Jl in [3/4, +infty), and
       unconditional decoupled limit Jl=0, Jp>0)
  - lean/LadderSpin12.lean
      (root library barrel importing all modules)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 3 December 2026
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = ROOT / "data" / "production_24chord_manifest.json"
MPS_PATH = ROOT / "data" / "production_24_mps_certs.json"
LEAN_DIR = ROOT / "lean" / "LadderSpin12"

CHECK_MODE = False
CHECKED_FILES: list[Path] = []


def write_if_changed(path: Path, text: str) -> None:
    if CHECK_MODE:
        if not path.exists():
            raise AssertionError(f"Missing expected emitted Lean file: {path}")
        actual = path.read_text()
        if actual != text:
            raise AssertionError(f"Transcription drift detected in {path} (expected {len(text)} B, found {len(actual)} B)")
        CHECKED_FILES.append(path)
        return
    if path.exists() and path.read_text() == text:
        return
    path.write_text(text)


def q_str(val: str | Fraction) -> str:
    f = val if isinstance(val, Fraction) else Fraction(val)
    n, d = f.numerator, f.denominator
    if d == 1:
        return f"({n} : ℚ)" if n < 0 else f"{n}"
    if n < 0:
        return f"(-({-n}) / {d})"
    return f"({n} / {d})"


def q_bare(val: str | Fraction) -> str:
    """Format a Fraction cleanly inside a tuple/field where type is known to be ℚ."""
    f = val if isinstance(val, Fraction) else Fraction(val)
    n, d = f.numerator, f.denominator
    if d == 1:
        return f"({n})" if n < 0 else f"{n}"
    return f"({n} / {d})"


def i_str(n: int) -> str:
    return f"({n})" if n < 0 else f"{n}"


def fmt_int_arr(xs: list[int]) -> str:
    return "#[" + ", ".join(str(x) for x in xs) + "]"


def fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_int_mat_arr(rows: list[list[int]], indent: str = "    ") -> str:
    inner = (",\n" + indent + "  ").join(fmt_int_arr(r) for r in rows)
    return f"#[\n{indent}  {inner}\n{indent}]"


def compute_lam0_brackets() -> dict[int, dict]:
    """Compute exact 12-digit outward rational Taylor brackets for lam=0 at b in {7, 11}."""
    a = Fraction(93699, 125000)

    def exp_bracket(x: Fraction, n: int) -> tuple[Fraction, Fraction]:
        assert abs(x) <= 1
        s = sum(x**m / math.factorial(m) for m in range(n))
        err = abs(x) ** n * Fraction(n + 1, math.factorial(n) * n)
        return s - err, s + err

    out = {}
    D = 10**12
    for b in (7, 11):
        x1 = -b * (a - Fraction(3, 4))
        x2 = -b * (a + Fraction(1, 4))
        y = x2 / 16
        assert abs(x1) <= 1 and abs(y) <= 1
        e1_lo, e1_hi = exp_bracket(x1, 6)
        ey_lo, ey_hi = exp_bracket(y, 12)
        assert ey_lo > 0
        e1_lo_s = Fraction(math.floor(e1_lo * D), D)
        e1_hi_s = Fraction(math.ceil(e1_hi * D), D)
        ey_lo_s = Fraction(math.floor(ey_lo * D), D)
        ey_hi_s = Fraction(math.ceil(ey_hi * D), D)
        z1_lo = e1_lo_s + 3 * (ey_lo_s**16)
        z1_hi = e1_hi_s + 3 * (ey_hi_s**16)
        z1_lo_s = Fraction(math.floor(z1_lo * D), D)
        z1_hi_s = Fraction(math.ceil(z1_hi * D), D)
        assert e1_lo_s <= e1_lo and e1_hi <= e1_hi_s
        assert ey_lo_s <= ey_lo and ey_hi <= ey_hi_s
        assert z1_lo_s <= z1_lo and z1_hi <= z1_hi_s
        out[b] = {
            "x1": x1,
            "y": y,
            "e1_lo": e1_lo_s,
            "e1_hi": e1_hi_s,
            "ey_lo": ey_lo_s,
            "ey_hi": ey_hi_s,
            "z1_lo": z1_lo_s,
            "z1_hi": z1_hi_s,
        }
    return out


def emit_anchor_data(chords: list[dict]) -> tuple[dict, dict]:
    """Deduplicate all 96 anchor tables and emit LadderAnchorData.lean."""
    anchors_ordered: list[tuple] = []
    anchor_meta: dict[tuple, dict] = {}

    for c in chords:
        is_lam = c["subband"] == "A"
        n_max = int(c["n_max"])
        a0 = Fraction(c["a0"])
        a1 = Fraction(c["a1"])
        for side_p, p_str in [("p0", c["p0"]), ("p1", c["p1"])]:
            p = Fraction(p_str)
            a = a0 + a1 * p
            for b_key, b_val in [("b1", int(c["b1"])), ("b2", int(c["b2"]))]:
                boxes = c[f"boxes_{side_p}_{b_key}"]
                key = (is_lam, n_max, p, a, b_val)
                if key in anchor_meta:
                    assert anchor_meta[key]["boxes"] == boxes, f"Anchor box mismatch at {key}"
                else:
                    idx = len(anchors_ordered)
                    name = f"anchorTbl_{idx:02d}"
                    field = f"enc_{idx:02d}"
                    anchors_ordered.append(key)
                    anchor_meta[key] = {
                        "idx": idx,
                        "name": name,
                        "field": field,
                        "is_lam": is_lam,
                        "n_max": n_max,
                        "p": p,
                        "a": a,
                        "b": b_val,
                        "boxes": boxes,
                        "is_lam0": is_lam and p == 0,
                    }

    assert len(anchors_ordered) == 96, f"Expected 96 anchors, got {len(anchors_ordered)}"
    lam0_keys = [k for k in anchors_ordered if anchor_meta[k]["is_lam0"]]
    assert len(lam0_keys) == 2, f"Expected 2 lam=0 anchors, got {len(lam0_keys)}"
    pos_keys = [k for k in anchors_ordered if not anchor_meta[k]["is_lam0"]]
    assert len(pos_keys) == 94, f"Expected 94 positive-coupling anchors, got {len(pos_keys)}"

    lam0_br = compute_lam0_brackets()

    lines: list[str] = []
    lines.append("import Mathlib.Tactic")
    lines.append("import LadderSpin12.LadderHamiltonian")
    lines.append("import LadderSpin12.LadderIntervalFilter")
    lines.append("")
    lines.append("/-!")
    lines.append("# Deduplicated Anchor Tables & Positive-Coupling Enclosure Hypothesis Structure")
    lines.append("")
    lines.append("Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)")
    lines.append("Date: 3 December 2026")
    lines.append("")
    lines.append("Contains:")
    lines.append("1. All 96 deduplicated exact-rational `AnchorTable` definitions across the 24-chord")
    lines.append("   cover of `[3/4, +∞)` (48 sub-chords across Sub-bands A, B1, B2).")
    lines.append("2. `structure LadderRayEnclosures : Prop`, holding ONLY the 94 positive-coupling")
    lines.append("   `AnchorEnclosed` boxes (externally certified by the 128-bit integer C++/CUDA")
    lines.append("   thermal trace engines and independently cross-checked against 60-digit Arb and")
    lines.append("   dense Bloch references).")
    lines.append("3. Unconditional in-kernel proofs `lam0_A1_b7_enclosed` and `lam0_A1_b11_enclosed`")
    lines.append("   for the 2 decoupled-limit (`λ = 0`) anchor tables via `Z_ladder_Jl_zero`,")
    lines.append("   `Z_H_leg_Jl_zero`, `Real.exp_bound`, and `Real.exp_nat_mul`.")
    lines.append("-/")
    lines.append("")
    lines.append("namespace LadderSpin12.LadderAnchorData")
    lines.append("")
    lines.append("open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter")
    lines.append("")
    lines.append("/-! ## Section 1: 96 Deduplicated Anchor Tables -/")
    lines.append("")

    for key in anchors_ordered:
        meta = anchor_meta[key]
        is_lam_s = "true" if meta["is_lam"] else "false"
        lines.append(
            f"/-- Anchor `{meta['idx']:02d}`: `isLam={is_lam_s}`, `nMax={meta['n_max']}`, "
            f"`p={meta['p']}`, `a={meta['a']}`, `b={meta['b']}`. -/"
        )
        lines.append(f"def {meta['name']} : AnchorTable := [")
        for n in range(4, meta["n_max"] + 1):
            row = meta["boxes"][str(n)]
            assert len(row) == 4
            entries = []
            for z_lo, z_hi, w_lo, w_hi in row:
                entries.append(
                    f"⟨{q_bare(z_lo)}, {q_bare(z_hi)}, {q_bare(w_lo)}, {q_bare(w_hi)}⟩"
                )
            comma = "," if n < meta["n_max"] else ""
            lines.append("  [ " + ", ".join(entries) + " ]" + comma)
        lines.append("]")
        lines.append("")

    lines.append("/-! ## Section 2: 94 Positive-Coupling Enclosure Hypotheses -/")
    lines.append("")
    lines.append("/-- Explicit conditional enclosure hypothesis bundling the 94 positive-coupling")
    lines.append("finite-ring (`n ∈ {4..nMax}`) thermal trace and insertion boxes. The 2 decoupled")
    lines.append("(`λ = 0`) anchor tables are NOT assumed here; they are proved unconditionally")
    lines.append("in Section 3 below. -/")
    lines.append("structure LadderRayEnclosures : Prop where")
    for key in pos_keys:
        meta = anchor_meta[key]
        is_lam_s = "true" if meta["is_lam"] else "false"
        lines.append(
            f"  {meta['field']} : AnchorEnclosed {is_lam_s} {meta['n_max']} "
            f"{q_bare(meta['p'])} {q_bare(meta['a'])} {meta['b']} {meta['name']}"
        )
    lines.append("")

    lines.append("/-! ## Section 3: Unconditional In-Kernel Proofs at `λ = 0` (`A1`, `b = 7, 11`) -/")
    lines.append("")
    lines.append("private def taylorExpQ (x : ℚ) (n : ℕ) : ℚ :=")
    lines.append("  (List.range n).foldl (fun acc m => acc + x ^ m / (m.factorial : ℚ)) 0")
    lines.append("")
    lines.append("private lemma taylorExpQ_eq_sum (x : ℚ) (n : ℕ) :")
    lines.append("    (taylorExpQ x n : ℝ) = ∑ m ∈ Finset.range n, (x : ℝ) ^ m / (m.factorial : ℝ) := by")
    lines.append("  unfold taylorExpQ")
    lines.append("  suffices ∀ init : ℚ,")
    lines.append("      (((List.range n).foldl (fun acc m => acc + x ^ m / (m.factorial : ℚ)) init : ℚ) : ℝ) =")
    lines.append("        (init : ℝ) + ∑ m ∈ Finset.range n, (x : ℝ) ^ m / (m.factorial : ℝ) by")
    lines.append("    simpa using this 0")
    lines.append("  induction n with")
    lines.append("  | zero => intro init; simp")
    lines.append("  | succ k ih =>")
    lines.append("    intro init")
    lines.append("    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]")
    lines.append("    push_cast; rw [ih]; ring")
    lines.append("")
    lines.append("private lemma exp_bounds_of_taylorQ (x lo hi : ℚ) (n : ℕ)")
    lines.append("    (hx : decide (|x| ≤ 1) = true) (hn : 0 < n)")
    lines.append("    (hlo : decide (lo ≤ taylorExpQ x n - |x| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ)))) = true)")
    lines.append("    (hhi : decide (taylorExpQ x n + |x| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ))) ≤ hi) = true) :")
    lines.append("    (lo : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (hi : ℝ) := by")
    lines.append("  have hxR : |(x : ℝ)| ≤ 1 := by")
    lines.append("    have hq : |x| ≤ 1 := of_decide_eq_true hx")
    lines.append("    exact_mod_cast hq")
    lines.append("  have hb := Real.exp_bound hxR hn")
    lines.append("  rw [← taylorExpQ_eq_sum] at hb")
    lines.append("  have hloR : (lo : ℝ) ≤ (taylorExpQ x n : ℝ) -")
    lines.append("      |(x : ℝ)| ^ n * (((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by")
    lines.append("    have hq := of_decide_eq_true hlo")
    lines.append("    have hR : (lo : ℝ) ≤ ((taylorExpQ x n - |x| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ))) : ℚ) : ℝ) := by")
    lines.append("      exact_mod_cast hq")
    lines.append("    simpa [Nat.succ_eq_add_one] using hR")
    lines.append("  have hhiR : (taylorExpQ x n : ℝ) +")
    lines.append("      |(x : ℝ)| ^ n * (((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ (hi : ℝ) := by")
    lines.append("    have hq := of_decide_eq_true hhi")
    lines.append("    have hR : ((taylorExpQ x n + |x| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ))) : ℚ) : ℝ) ≤ (hi : ℝ) := by")
    lines.append("      exact_mod_cast hq")
    lines.append("    simpa [Nat.succ_eq_add_one] using hR")
    lines.append("  rw [abs_le] at hb")
    lines.append("  exact ⟨by linarith, by linarith⟩")
    lines.append("")
    lines.append("private lemma lam0_anchor_of_z1_bounds (a : ℚ) (b : ℕ) (tbl : AnchorTable)")
    lines.append("    (x1 y e1Lo e1Hi eyLo eyHi z1Lo z1Hi : ℚ)")
    lines.append("    (hx1_eq : (x1 : ℝ) = -(b : ℝ) * ((a : ℝ) - (3 / 4 : ℝ) * 1))")
    lines.append("    (hy_eq : (16 : ℝ) * (y : ℝ) = -(b : ℝ) * ((a : ℝ) + (1 / 4 : ℝ) * 1))")
    lines.append("    (he1 : (e1Lo : ℝ) ≤ Real.exp (x1 : ℝ) ∧ Real.exp (x1 : ℝ) ≤ (e1Hi : ℝ))")
    lines.append("    (hey : (eyLo : ℝ) ≤ Real.exp (y : ℝ) ∧ Real.exp (y : ℝ) ≤ (eyHi : ℝ))")
    lines.append("    (hey_nn : decide ((0 : ℚ) ≤ eyLo) = true)")
    lines.append("    (hz1_nn : decide ((0 : ℚ) ≤ z1Lo) = true)")
    lines.append("    (hz1_lo : decide (z1Lo ≤ e1Lo + 3 * eyLo ^ 16) = true)")
    lines.append("    (hz1_hi : decide (e1Hi + 3 * eyHi ^ 16 ≤ z1Hi) = true)")
    lines.append("    (hchk : decide (∀ n : Fin 3, ∀ g : Fin 4,")
    lines.append("      let e := getEntry tbl (n.1 + 4) g")
    lines.append("      e.zLo ≤ z1Lo ^ (n.1 + 4) ∧ z1Hi ^ (n.1 + 4) ≤ e.zHi ∧ e.wLo ≤ 0 ∧ 0 ≤ e.wHi) = true) :")
    lines.append("    AnchorEnclosed true 6 0 a b tbl := by")
    lines.append("  have hpow16_lo : ((eyLo ^ 16 : ℚ) : ℝ) ≤ Real.exp (-(b : ℝ) * ((a : ℝ) + (1 / 4 : ℝ) * 1)) := by")
    lines.append("    rw [← hy_eq, show (16 : ℝ) * (y : ℝ) = ((16 : ℕ) : ℝ) * (y : ℝ) by norm_num, Real.exp_nat_mul]")
    lines.append("    push_cast")
    lines.append("    exact pow_le_pow_left₀ (by exact_mod_cast (of_decide_eq_true hey_nn)) hey.1 16")
    lines.append("  have hpow16_hi : Real.exp (-(b : ℝ) * ((a : ℝ) + (1 / 4 : ℝ) * 1)) ≤ ((eyHi ^ 16 : ℚ) : ℝ) := by")
    lines.append("    rw [← hy_eq, show (16 : ℝ) * (y : ℝ) = ((16 : ℕ) : ℝ) * (y : ℝ) by norm_num, Real.exp_nat_mul]")
    lines.append("    push_cast")
    lines.append("    exact pow_le_pow_left₀ (Real.exp_pos _).le hey.2 16")
    lines.append("  set z1 : ℝ := Real.exp (-(b : ℝ) * ((a : ℝ) - (3 / 4 : ℝ) * 1)) +")
    lines.append("      3 * Real.exp (-(b : ℝ) * ((a : ℝ) + (1 / 4 : ℝ) * 1))")
    lines.append("  have hz1_ge : (z1Lo : ℝ) ≤ z1 := by")
    lines.append("    have hq : (z1Lo : ℝ) ≤ ((e1Lo + 3 * eyLo ^ 16 : ℚ) : ℝ) := by exact_mod_cast (of_decide_eq_true hz1_lo)")
    lines.append("    push_cast at hq hpow16_lo")
    lines.append("    have he1' : (e1Lo : ℝ) ≤ Real.exp (-(b : ℝ) * ((a : ℝ) - (3 / 4 : ℝ) * 1)) := by")
    lines.append("      rw [← hx1_eq]; exact he1.1")
    lines.append("    dsimp [z1]; linarith")
    lines.append("  have hz1_le : z1 ≤ (z1Hi : ℝ) := by")
    lines.append("    have hq : ((e1Hi + 3 * eyHi ^ 16 : ℚ) : ℝ) ≤ (z1Hi : ℝ) := by exact_mod_cast (of_decide_eq_true hz1_hi)")
    lines.append("    push_cast at hq hpow16_hi")
    lines.append("    have he1' : Real.exp (-(b : ℝ) * ((a : ℝ) - (3 / 4 : ℝ) * 1)) ≤ (e1Hi : ℝ) := by")
    lines.append("      rw [← hx1_eq]; exact he1.2")
    lines.append("    dsimp [z1]; linarith")
    lines.append("  have hz1Lo_nn : (0 : ℝ) ≤ (z1Lo : ℝ) := by exact_mod_cast (of_decide_eq_true hz1_nn)")
    lines.append("  have hz1_nn : 0 ≤ z1 := le_trans hz1Lo_nn hz1_ge")
    lines.append("  intro n hn4 hn6 g")
    lines.append("  have hk := of_decide_eq_true hchk ⟨n - 4, by omega⟩ g")
    lines.append("  have hn_eq : n - 4 + 4 = n := by omega")
    lines.append("  dsimp only at hk; rw [hn_eq] at hk")
    lines.append("  rcases hk with ⟨hlo_q, hhi_q, hwlo_q, hwhi_q⟩")
    lines.append("  simp only [↓reduceIte, Rat.cast_zero]")
    lines.append("  rw [Z_ladder_Jl_zero n (by omega) 1 (a : ℝ) (seamMatOct g) (b : ℝ),")
    lines.append("      Z_H_leg_Jl_zero n (by omega) 1 (a : ℝ) (seamMatOct g) (b : ℝ)]")
    lines.append("  refine ⟨?_, ?_, by exact_mod_cast hwlo_q, by exact_mod_cast hwhi_q⟩")
    lines.append("  · have hqR : ((getEntry tbl n g).zLo : ℝ) ≤ ((z1Lo ^ n : ℚ) : ℝ) := by exact_mod_cast hlo_q")
    lines.append("    push_cast at hqR")
    lines.append("    exact hqR.trans (pow_le_pow_left₀ hz1Lo_nn hz1_ge n)")
    lines.append("  · have hqR : ((z1Hi ^ n : ℚ) : ℝ) ≤ ((getEntry tbl n g).zHi : ℝ) := by exact_mod_cast hhi_q")
    lines.append("    push_cast at hqR")
    lines.append("    exact (pow_le_pow_left₀ hz1_nn hz1_le n).trans hqR")
    lines.append("")

    lam0_thm_names: dict[tuple, str] = {}
    for key in lam0_keys:
        meta = anchor_meta[key]
        b = meta["b"]
        br = lam0_br[b]
        thm_name = f"lam0_A1_b{b}_enclosed"
        lam0_thm_names[key] = thm_name
        lines.append(f"/-- Unconditional in-kernel proof of `AnchorEnclosed` at `λ = 0`, `b = {b}`. -/")
        lines.append(
            f"theorem {thm_name} : AnchorEnclosed true 6 0 {q_bare(meta['a'])} {b} {meta['name']} := by"
        )
        lines.append(
            f"  refine lam0_anchor_of_z1_bounds {q_bare(meta['a'])} {b} {meta['name']}"
        )
        lines.append(
            f"    {q_bare(br['x1'])} {q_bare(br['y'])} {q_bare(br['e1_lo'])} {q_bare(br['e1_hi'])}"
        )
        lines.append(
            f"    {q_bare(br['ey_lo'])} {q_bare(br['ey_hi'])} {q_bare(br['z1_lo'])} {q_bare(br['z1_hi'])}"
        )
        lines.append("    (by push_cast; norm_num) (by push_cast; norm_num)")
        lines.append(
            f"    (exp_bounds_of_taylorQ {q_bare(br['x1'])} {q_bare(br['e1_lo'])} {q_bare(br['e1_hi'])} 6 "
            "(by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel))"
        )
        lines.append(
            f"    (exp_bounds_of_taylorQ {q_bare(br['y'])} {q_bare(br['ey_lo'])} {q_bare(br['ey_hi'])} 12 "
            "(by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel))"
        )
        lines.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        lines.append("")

    lines.append("end LadderSpin12.LadderAnchorData")
    write_if_changed(LEAN_DIR / "LadderAnchorData.lean", "\n".join(lines) + "\n")
    return anchor_meta, lam0_thm_names


def emit_mps_certs(mps_chords: list[dict]) -> None:
    mps_dir = LEAN_DIR / "MPSCerts"
    mps_dir.mkdir(parents=True, exist_ok=True)
    for idx, mc in enumerate(mps_chords):
        is_lam = mc["subband"] == "A"
        is_lam_s = "true" if is_lam else "false"
        cid = mc["id"]
        pos_keys = sorted(mc["pos_buckets"].keys(), key=lambda s: int(s))
        pos_blocks_parts = []
        for dk in pos_keys:
            dm = int(dk)
            pairs = mc["pos_buckets"][dk]
            lblk = mc["chol_blocks"]["pos"][dk]
            pairs_s = "#[" + ", ".join(f"({a}, {b})" for a, b in pairs) + "]"
            lblk_s = fmt_int_mat_arr(lblk, indent="      ")
            pos_blocks_parts.append(f"    ({dm}, {pairs_s}, {lblk_s})")
        pos_blocks_s = "#[\n" + ",\n".join(pos_blocks_parts) + "\n  ]" if pos_blocks_parts else "#[]"

        a_parts = [fmt_int_mat_arr(mat, indent="    ") for mat in mc["A_int"]]
        a_rows_s = "#[\n    " + ",\n    ".join(a_parts) + "\n  ]"

        plus_orb_s = "#[" + ", ".join(f"({a}, {c}, {w})" for a, c, w in mc["plus_orbits"]) + "]"
        minus_orb_s = "#[" + ", ".join(f"({a}, {c}, {w})" for a, c, w in mc["minus_orbits"]) + "]"

        ep0 = mc["diagnostics"]["endpoints"][0]
        ep1 = mc["diagnostics"]["endpoints"][1]
        assert Fraction(ep0["p"]) == Fraction(mc["p0"])
        assert Fraction(ep1["p"]) == Fraction(mc["p1"])

        lines = [
            "import LadderSpin12.LadderPSDMPSCheck",
            "",
            f"/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `{cid}` (`#{idx:02d}`). -/",
            "",
            "set_option maxRecDepth 32768",
            "",
            f"namespace LadderSpin12.MPSCerts.Chord_{idx:02d}",
            "",
            "open PurityBootstrap.Spin1Hamiltonian",
            "open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck",
            "",
            "set_option maxHeartbeats 4000000 in",
            f"private def aRows_{idx:02d} : Array (Array (Array ℤ)) := {a_rows_s}",
            "",
            "set_option maxHeartbeats 4000000 in",
            f"private def chol0Plus_{idx:02d} : Array (Array ℤ) := {fmt_int_mat_arr(mc['chol_blocks']['0_plus'], indent='  ')}",
            "",
            "set_option maxHeartbeats 4000000 in",
            f"private def chol0Minus_{idx:02d} : Array (Array ℤ) := {fmt_int_mat_arr(mc['chol_blocks']['0_minus'], indent='  ')}",
            "",
        ]
        pb_names = []
        for pb_i, dk in enumerate(pos_keys):
            dm = int(dk)
            pairs = mc["pos_buckets"][dk]
            lblk = mc["chol_blocks"]["pos"][dk]
            pairs_s = "#[" + ", ".join(f"({a}, {b})" for a, b in pairs) + "]"
            lblk_s = fmt_int_mat_arr(lblk, indent="  ")
            pb_name = f"posBlock_{idx:02d}_{pb_i}"
            pb_names.append(pb_name)
            lines += [
                "set_option maxHeartbeats 4000000 in",
                f"private def {pb_name} : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := ({dm}, {pairs_s}, {lblk_s})",
                "",
            ]
        pb_arr_s = "#[" + ", ".join(pb_names) + "]"
        lines += [
            "set_option maxHeartbeats 4000000 in",
            f"def mpsCert_{idx:02d} : PSDMPSChordCert where",
            f"  isLam := {is_lam_s}",
            f"  p0 := {q_bare(mc['p0'])}",
            f"  p1 := {q_bare(mc['p1'])}",
            f"  a0 := {q_bare(mc['a0'])}",
            f"  a1 := {q_bare(mc['a1'])}",
            f"  m0 := {mc['m0']}",
            f"  chi := {mc['chi']}",
            f"  hM := {fmt_int_arr(mc['hM'])}",
            f"  sigPair := {fmt_int_arr(mc['sigPair'])}",
            f"  sigSgn := {fmt_int_arr(mc['sigSgn'])}",
            f"  plusOrbits := {plus_orb_s}",
            f"  minusOrbits := {minus_orb_s}",
            f"  posBlocks := {pb_arr_s}",
            f"  ARows := aRows_{idx:02d}",
            f"  v0Coords := {fmt_int_arr(mc['v0_coords'])}",
            f"  u0Coords := {fmt_int_arr(mc['u0_coords'])}",
            f"  qCap := {q_bare(mc['q_cap'])}",
            f"  cShiftFrac := {q_bare(mc['C_shift_frac_of_mu'])}",
            f"  etaV := {q_bare(mc['eta_v'])}",
            f"  etaU := {q_bare(mc['eta_u'])}",
            f"  hFHi0 := {q_bare(ep0['h_F_hi'])}",
            f"  hFHi1 := {q_bare(ep1['h_F_hi'])}",
            f"  scaleNum := {mc['scale_num']}",
            f"  scaleDen := {mc['scale_den']}",
            f"  chol0Plus := chol0Plus_{idx:02d}",
            f"  chol0Minus := chol0Minus_{idx:02d}",
            "",
            "set_option maxHeartbeats 4000000 in",
            f"theorem mpsCert_{idx:02d}_ok : checkPSDMPSChordCert mpsCert_{idx:02d} = true := by",
            "  decide +kernel",
            "",
            f"theorem mpsCert_{idx:02d}_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)",
            f"    (hp0 : (({q_bare(mc['p0'])} : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (({q_bare(mc['p1'])} : ℚ) : ℝ)) :",
            "    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧",
            "      dotProduct φ ((H_RP_ladder n_t (by omega)",
            f"        (if {is_lam_s} then 1 else p') (if {is_lam_s} then p' else 1) rotI).mulVec φ) +",
            f"        (((({q_bare(mc['a0'])} : ℚ) : ℝ) + (({q_bare(mc['a1'])} : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by",
            f"  have h := psd_mps_chord_var mpsCert_{idx:02d} mpsCert_{idx:02d}_ok n_t hn4 heven p'",
            f"  have hL : mpsCert_{idx:02d}.isLam = {is_lam_s} := rfl",
            f"  have hP0 : mpsCert_{idx:02d}.p0 = {q_bare(mc['p0'])} := rfl",
            f"  have hP1 : mpsCert_{idx:02d}.p1 = {q_bare(mc['p1'])} := rfl",
            f"  have hA0 : mpsCert_{idx:02d}.a0 = {q_bare(mc['a0'])} := rfl",
            f"  have hA1 : mpsCert_{idx:02d}.a1 = {q_bare(mc['a1'])} := rfl",
            "  rw [hL, hP0, hP1, hA0, hA1] at h",
            "  exact h hp0 hp1",
            "",
            f"end LadderSpin12.MPSCerts.Chord_{idx:02d}",
        ]
        write_if_changed(mps_dir / f"Chord_{idx:02d}.lean", "\n".join(lines) + "\n")


def fmt_rays(rays: list[dict]) -> str:
    # Ensure strict canonical order: (sec=0,+1), (sec=0,-1), ..., (sec=3,-1)
    ordered = sorted(rays, key=lambda r: (int(r["sec"]), 0 if int(r["sign"]) == 1 else 1))
    assert len(ordered) == 8
    for idx, r in enumerate(ordered):
        assert int(r["sec"]) == idx // 2
        assert int(r["sign"]) == (1 if idx % 2 == 0 else -1)
    parts = [
        f"({r['sign']}, {q_bare(r['cap'])}, {fmt_int_list(r['q'])})"
        for r in ordered
    ]
    return "[\n    " + ",\n    ".join(parts) + "\n  ]"


def fmt_chain(chain_q: list[list[str]]) -> str:
    parts = [f"({q_bare(p)}, {q_bare(q)})" for p, q in chain_q]
    return "[" + ", ".join(parts) + "]"


def emit_subchord_def(name: str, c: dict, sub: dict) -> list[str]:
    is_lam_s = "true" if c["subband"] == "A" else "false"
    c1 = sub["c1_pow"]
    c2 = sub["c2_pow"]
    assert len(c1) == 4 and len(c2) == 4
    return [
        f"def {name} : LadderSubChordCert where",
        f"  isLam := {is_lam_s}",
        f"  nMax := {c['n_max']}",
        f"  b1 := {c['b1']}",
        f"  b2 := {c['b2']}",
        f"  eNum := {sub['e_num']}",
        f"  eDen := {sub['e_den']}",
        f"  kMult := {sub['k_mult']}",
        f"  p0 := {q_bare(c['p0'])}",
        f"  p1 := {q_bare(c['p1'])}",
        f"  a0 := {q_bare(c['a0'])}",
        f"  a1 := {q_bare(c['a1'])}",
        f"  tLo := {q_bare(sub['tLo'])}",
        f"  tHi := {q_bare(sub['tHi'])}",
        f"  side := {sub['side']}",
        f"  rays1 := {fmt_rays(sub['rays_b1'])}",
        f"  rays2 := {fmt_rays(sub['rays_b2'])}",
        f"  lo1 := {q_bare(sub['lo1_q'])}",
        f"  lo1_lo := {q_bare(sub['lo1_lo_q'])}",
        f"  lo1_hi := {q_bare(sub['lo1_hi_q'])}",
        f"  cap1_0 := {q_bare(c1[0])}",
        f"  cap1_1 := {q_bare(c1[1])}",
        f"  cap1_2 := {q_bare(c1[2])}",
        f"  cap1_3 := {q_bare(c1[3])}",
        f"  u1_ceil := {q_bare(sub['u1_ceil_q'])}",
        f"  relTail := {q_bare(sub['relTail_q'])}",
        f"  lo2 := {q_bare(sub['lo2_q'])}",
        f"  lo2_lo := {q_bare(sub['lo2_lo_q'])}",
        f"  lo2_hi := {q_bare(sub['lo2_hi_q'])}",
        f"  cap2_0 := {q_bare(c2[0])}",
        f"  cap2_1 := {q_bare(c2[1])}",
        f"  cap2_2 := {q_bare(c2[2])}",
        f"  cap2_3 := {q_bare(c2[3])}",
        f"  chain := {fmt_chain(sub['chain_q'])}",
    ]


def emit_chords(chords: list[dict], anchor_meta: dict, lam0_thm_names: dict) -> list[dict]:
    chords_dir = LEAN_DIR / "Chords"
    chords_dir.mkdir(parents=True, exist_ok=True)
    summary = []
    for idx, c in enumerate(chords):
        is_lam = c["subband"] == "A"
        is_lam_s = "true" if is_lam else "false"
        n_max = int(c["n_max"])
        p0, p1 = Fraction(c["p0"]), Fraction(c["p1"])
        a0, a1 = Fraction(c["a0"]), Fraction(c["a1"])
        a_p0 = a0 + a1 * p0
        a_p1 = a0 + a1 * p1
        b1, b2 = int(c["b1"]), int(c["b2"])
        assert Fraction(c["left"]["tLo"]) == 0 and Fraction(c["left"]["tHi"]) == Fraction(1, 2)
        assert Fraction(c["right"]["tLo"]) == Fraction(1, 2) and Fraction(c["right"]["tHi"]) == 1
        p_mid = (p0 + p1) / 2

        k0_1 = (is_lam, n_max, p0, a_p0, b1)
        k1_1 = (is_lam, n_max, p1, a_p1, b1)
        k0_2 = (is_lam, n_max, p0, a_p0, b2)
        k1_2 = (is_lam, n_max, p1, a_p1, b2)

        m0_1 = anchor_meta[k0_1]
        m1_1 = anchor_meta[k1_1]
        m0_2 = anchor_meta[k0_2]
        m1_2 = anchor_meta[k1_2]

        def enc_expr(k, m):
            if m["is_lam0"]:
                return lam0_thm_names[k]
            return f"enc.{m['field']}"

        lmin_L = int(c["left"]["L_min"])
        lmin_R = int(c["right"]["L_min"])
        bfin_L = int(c["left"]["b_fin"])
        bfin_R = int(c["right"]["b_fin"])
        lmin = max(lmin_L, lmin_R)
        bfin = max(bfin_L, bfin_R)
        n0_L = int(c["left"]["n0"])
        n0_R = int(c["right"]["n0"])

        summary.append(
            {
                "idx": idx,
                "id": c["id"],
                "subband": c["subband"],
                "is_lam": is_lam,
                "p0": p0,
                "p1": p1,
                "L_min": lmin,
                "b_fin": bfin,
            }
        )

        jp_p = "1" if is_lam else "p"
        jl_p = "p" if is_lam else "1"

        lines = [
            "import LadderSpin12.LadderIntervalFilter",
            "import LadderSpin12.LadderAnchorData",
            f"import LadderSpin12.MPSCerts.Chord_{idx:02d}",
            "",
            f"/-! Pure-kernel stitched chord certificate `{c['id']}` (`#{idx:02d}`, `[{p0}, {p1}]`, "
            f"`L_min = {lmin}`, `b_fin = {bfin}`). -/",
            "",
            f"namespace LadderSpin12.Chords.Chord_{idx:02d}",
            "",
            "open PurityBootstrap.Spin1Hamiltonian",
            "open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter",
            "open LadderSpin12.LadderAnchorData",
            f"open LadderSpin12.MPSCerts.Chord_{idx:02d}",
            "",
        ]
        lines += emit_subchord_def(f"subL_{idx:02d}", c, c["left"])
        lines.append("")
        lines += emit_subchord_def(f"subR_{idx:02d}", c, c["right"])
        lines.append("")
        lines.append(
            f"theorem subL_{idx:02d}_ok : checkLadderSubChord "
            f"{m0_1['name']} {m1_1['name']} {m0_2['name']} {m1_2['name']} subL_{idx:02d} = true := by"
        )
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(
            f"theorem subR_{idx:02d}_ok : checkLadderSubChord "
            f"{m0_1['name']} {m1_1['name']} {m0_2['name']} {m1_2['name']} subR_{idx:02d} = true := by"
        )
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(
            f"theorem chord_{idx:02d}_gap (enc : LadderRayEnclosures) :"
        )
        lines.append(
            f"    ∀ p : ℝ, ({q_bare(p0)} : ℝ) ≤ p → p ≤ ({q_bare(p1)} : ℝ) →"
        )
        lines.append(f"      ∀ L : ℕ, Even L → ∀ hL : {lmin} ≤ L,")
        lines.append("        ∃ k₀ : LadderCfg L,")
        lines.append(
            f"          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) {jp_p} {jl_p} rotI).eigenvalues k₀ ≤"
        )
        lines.append(
            f"            (H_RP_ladder_isHermitian L (by omega) {jp_p} {jl_p} rotI).eigenvalues k) ∧"
        )
        lines.append("          (∀ k : LadderCfg L, k ≠ k₀ →")
        lines.append(f"            Real.log 20 / ({bfin} : ℝ) <")
        lines.append(
            f"              (H_RP_ladder_isHermitian L (by omega) {jp_p} {jl_p} rotI).eigenvalues k -"
        )
        lines.append(
            f"              (H_RP_ladder_isHermitian L (by omega) {jp_p} {jl_p} rotI).eigenvalues k₀) := by"
        )
        lines.append("  intro p hp0 hp1 L hLeven hL")
        lines.append(
            f"  have ha0_eq : subL_{idx:02d}.a0 + subL_{idx:02d}.a1 * subL_{idx:02d}.p0 = {q_bare(a_p0)} := by"
        )
        lines.append(f"    dsimp [subL_{idx:02d}]; norm_num")
        lines.append(
            f"  have ha1_eq : subL_{idx:02d}.a0 + subL_{idx:02d}.a1 * subL_{idx:02d}.p1 = {q_bare(a_p1)} := by"
        )
        lines.append(f"    dsimp [subL_{idx:02d}]; norm_num")
        lines.append(
            f"  have hE0_1 : AnchorEnclosed subL_{idx:02d}.isLam subL_{idx:02d}.nMax subL_{idx:02d}.p0 "
            f"(subL_{idx:02d}.a0 + subL_{idx:02d}.a1 * subL_{idx:02d}.p0) subL_{idx:02d}.b1 {m0_1['name']} := by"
        )
        lines.append(f"    rw [ha0_eq]; exact {enc_expr(k0_1, m0_1)}")
        lines.append(
            f"  have hE1_1 : AnchorEnclosed subL_{idx:02d}.isLam subL_{idx:02d}.nMax subL_{idx:02d}.p1 "
            f"(subL_{idx:02d}.a0 + subL_{idx:02d}.a1 * subL_{idx:02d}.p1) subL_{idx:02d}.b1 {m1_1['name']} := by"
        )
        lines.append(f"    rw [ha1_eq]; exact {enc_expr(k1_1, m1_1)}")
        lines.append(
            f"  have hE0_2 : AnchorEnclosed subL_{idx:02d}.isLam subL_{idx:02d}.nMax subL_{idx:02d}.p0 "
            f"(subL_{idx:02d}.a0 + subL_{idx:02d}.a1 * subL_{idx:02d}.p0) subL_{idx:02d}.b2 {m0_2['name']} := by"
        )
        lines.append(f"    rw [ha0_eq]; exact {enc_expr(k0_2, m0_2)}")
        lines.append(
            f"  have hE1_2 : AnchorEnclosed subL_{idx:02d}.isLam subL_{idx:02d}.nMax subL_{idx:02d}.p1 "
            f"(subL_{idx:02d}.a0 + subL_{idx:02d}.a1 * subL_{idx:02d}.p1) subL_{idx:02d}.b2 {m1_2['name']} := by"
        )
        lines.append(f"    rw [ha1_eq]; exact {enc_expr(k1_2, m1_2)}")
        lines.append(f"  by_cases hmid : p ≤ ({q_bare(p_mid)} : ℝ)")
        lines.append(
            f"  · have hLlo : ((subL_{idx:02d}.p0 + subL_{idx:02d}.tLo * (subL_{idx:02d}.p1 - subL_{idx:02d}.p0) : ℚ) : ℝ) = ({q_bare(p0)} : ℝ) := by"
        )
        lines.append(f"      dsimp [subL_{idx:02d}]; push_cast; norm_num")
        lines.append(
            f"    have hLhi : ((subL_{idx:02d}.p0 + subL_{idx:02d}.tHi * (subL_{idx:02d}.p1 - subL_{idx:02d}.p0) : ℚ) : ℝ) = ({q_bare(p_mid)} : ℝ) := by"
        )
        lines.append(f"      dsimp [subL_{idx:02d}]; push_cast; norm_num")
        lines.append(
            f"    have hres := ladder_subchord_gap_of_var {m0_1['name']} {m1_1['name']} {m0_2['name']} {m1_2['name']} "
            f"subL_{idx:02d} subL_{idx:02d}_ok hE0_1 hE1_1 hE0_2 hE1_2"
        )
        lines.append("      (fun n_t hnt p' hp0' hp1' => by")
        lines.append(f"        have hn_eq : n_t = {2 * n0_L} := by simpa [subL_{idx:02d}, LadderSubChordCert.n0] using hnt")
        lines.append(
            f"        exact mpsCert_{idx:02d}_var n_t (by omega) ⟨{n0_L}, by omega⟩ p' hp0' hp1')"
        )
        lines.append(
            f"      p (by linarith) (by linarith) L hLeven (by dsimp [subL_{idx:02d}, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)"
        )
        lines.append("    rcases hres with ⟨k₀, hmin, hgap⟩")
        lines.append("    refine ⟨k₀, fun k => by simpa [subL_{0:02d}] using hmin k, fun k hne => ?_⟩".format(idx))
        lines.append(f"    have hg := hgap k hne")
        lines.append(f"    have hbf : (subL_{idx:02d}.b_fin : ℝ) = ({bfin_L} : ℝ) := by")
        lines.append(f"      have hnat : subL_{idx:02d}.b_fin = {bfin_L} := rfl")
        lines.append("      rw [hnat]; norm_num")
        lines.append("    rw [hbf] at hg")
        lines.append(f"    have hmon : Real.log 20 / ({bfin} : ℝ) ≤ Real.log 20 / ({bfin_L} : ℝ) :=")
        lines.append(f"      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)")
        lines.append(f"    simpa [subL_{idx:02d}] using lt_of_le_of_lt hmon hg")
        lines.append(
            f"  · have hRlo : ((subR_{idx:02d}.p0 + subR_{idx:02d}.tLo * (subR_{idx:02d}.p1 - subR_{idx:02d}.p0) : ℚ) : ℝ) = ({q_bare(p_mid)} : ℝ) := by"
        )
        lines.append(f"      dsimp [subR_{idx:02d}]; push_cast; norm_num")
        lines.append(
            f"    have hRhi : ((subR_{idx:02d}.p0 + subR_{idx:02d}.tHi * (subR_{idx:02d}.p1 - subR_{idx:02d}.p0) : ℚ) : ℝ) = ({q_bare(p1)} : ℝ) := by"
        )
        lines.append(f"      dsimp [subR_{idx:02d}]; push_cast; norm_num")
        lines.append(
            f"    have hres := ladder_subchord_gap_of_var {m0_1['name']} {m1_1['name']} {m0_2['name']} {m1_2['name']} "
            f"subR_{idx:02d} subR_{idx:02d}_ok hE0_1 hE1_1 hE0_2 hE1_2"
        )
        lines.append("      (fun n_t hnt p' hp0' hp1' => by")
        lines.append(f"        have hn_eq : n_t = {2 * n0_R} := by simpa [subR_{idx:02d}, LadderSubChordCert.n0] using hnt")
        lines.append(
            f"        exact mpsCert_{idx:02d}_var n_t (by omega) ⟨{n0_R}, by omega⟩ p' hp0' hp1')"
        )
        lines.append(
            f"      p (by linarith) (by linarith) L hLeven (by dsimp [subR_{idx:02d}, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)"
        )
        lines.append("    rcases hres with ⟨k₀, hmin, hgap⟩")
        lines.append("    refine ⟨k₀, fun k => by simpa [subR_{0:02d}] using hmin k, fun k hne => ?_⟩".format(idx))
        lines.append(f"    have hg := hgap k hne")
        lines.append(f"    have hbf : (subR_{idx:02d}.b_fin : ℝ) = ({bfin_R} : ℝ) := by")
        lines.append(f"      have hnat : subR_{idx:02d}.b_fin = {bfin_R} := rfl")
        lines.append("      rw [hnat]; norm_num")
        lines.append("    rw [hbf] at hg")
        lines.append(f"    have hmon : Real.log 20 / ({bfin} : ℝ) ≤ Real.log 20 / ({bfin_R} : ℝ) :=")
        lines.append(f"      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)")
        lines.append(f"    simpa [subR_{idx:02d}] using lt_of_le_of_lt hmon hg")
        lines.append("")
        lines.append(f"end LadderSpin12.Chords.Chord_{idx:02d}")
        write_if_changed(chords_dir / f"Chord_{idx:02d}.lean", "\n".join(lines) + "\n")
    return summary


def emit_ray_certificate(summary: list[dict]) -> None:
    lines: list[str] = []
    lines.append("import Mathlib.Tactic")
    lines.append("import LadderSpin12.LadderHamiltonian")
    lines.append("import LadderSpin12.LadderConvexEnv")
    lines.append("import LadderSpin12.LadderAnchorData")
    for s in summary:
        lines.append(f"import LadderSpin12.Chords.Chord_{s['idx']:02d}")
    lines.append("")
    lines.append("/-!")
    lines.append("# Master 2-Leg Spin-1/2 Heisenberg Ladder Uniform Spectral Gap Certificate")
    lines.append("")
    lines.append("Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)")
    lines.append("Date: 3 December 2026")
    lines.append("")
    lines.append("Exports the headline pure-kernel (`0 sorry`, `0 native_decide`, standard Lean axioms")
    lines.append("only) uniform spectral gap theorems for BOTH the real RP-gauged 4-state Hamiltonian")
    lines.append("`H_RP_ladder` and the concrete textbook `2^(2L) × 2^(2L)` complex Pauli spin-1/2")
    lines.append("ladder `H_ladder_phys`:")
    lines.append("")
    lines.append("1. **Isotropic Dagotto–Rice point (`Jp = Jl = 1`)**:")
    lines.append("   `isotropic_ladder_spectral_gap` & `isotropic_ladder_phys_spectral_gap`")
    lines.append("   (unique ground state, uniform gap `> Real.log 20 / 60 > 0.0499`, all even `L ≥ 80`).")
    lines.append("2. **Entire unbroken semi-infinite ray (`Jl > 0, Jp ≥ (3/4) * Jl`)**:")
    lines.append("   `ladder_semi_infinite_ray_spectral_gap` & `ladder_semi_infinite_ray_phys_spectral_gap`")
    lines.append("   (unique ground state, uniform gap `> (Real.log 20 / 336) * Jl`, all even `L ≥ 480`).")
    lines.append("3. **Unconditional decoupled rung-singlet limit (`Jl = 0, Jp > 0`)**:")
    lines.append("   `decoupled_ladder_phys_exact_gap`")
    lines.append("   (NO `LadderRayEnclosures` assumption: unique ground state, exact gap `≥ Jp`, all even `L ≥ 4`).")
    lines.append("-/")
    lines.append("")
    lines.append("namespace LadderSpin12.LadderRayCertificate")
    lines.append("")
    lines.append("open scoped BigOperators Matrix")
    lines.append("open Matrix PurityBootstrap.Spin1Hamiltonian")
    lines.append("open LadderSpin12.LadderHamiltonian LadderSpin12.LadderConvexEnv LadderSpin12.LadderAnchorData")
    for s in summary:
        lines.append(f"open LadderSpin12.Chords.Chord_{s['idx']:02d}")
    lines.append("")
    lines.append("/-! ## Section 1: Exact Spectral Transport to Textbook Complex Pauli Ladder `H_ladder_phys` -/")
    lines.append("")
    lines.append("/-- Hermiticity of the concrete textbook `2^(2L) × 2^(2L)` complex Pauli ladder on even rings. -/")
    lines.append("theorem H_ladder_phys_isHermitian_even {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (Jp Jl : ℝ) :")
    lines.append("    (H_ladder_phys L hL Jp Jl).IsHermitian := by")
    lines.append("  have hU := H_ladder_phys_even_unitary_RP hL hLeven Jp Jl")
    lines.append("  have hP_eq : H_ladder_phys L hL Jp Jl =")
    lines.append("      U_full L * ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal) * (U_full L)ᴴ := by")
    lines.append("    calc H_ladder_phys L hL Jp Jl")
    lines.append("        = (U_full L * (U_full L)ᴴ) * H_ladder_phys L hL Jp Jl * (U_full L * (U_full L)ᴴ) := by")
    lines.append("            rw [U_full_unitary_right, Matrix.one_mul, Matrix.mul_one]")
    lines.append("      _ = U_full L * ((U_full L)ᴴ * H_ladder_phys L hL Jp Jl * U_full L) * (U_full L)ᴴ := by")
    lines.append("            simp [Matrix.mul_assoc]")
    lines.append("      _ = U_full L * ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal) * (U_full L)ᴴ := by rw [hU]")
    lines.append("  have hR_herm : ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal)ᴴ =")
    lines.append("      (H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal := by")
    lines.append("    have hR := H_RP_ladder_isHermitian L hL Jp Jl rotI")
    lines.append("    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hR")
    lines.append("    ext a b")
    lines.append("    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]")
    lines.append("    exact congrArg Complex.ofReal (congrFun (congrFun hR a) b)")
    lines.append("  rw [Matrix.IsHermitian, hP_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,")
    lines.append("      Matrix.conjTranspose_conjTranspose, hR_herm, Matrix.mul_assoc]")
    lines.append("")
    lines.append("private lemma complex_hermitian_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]")
    lines.append("    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :")
    lines.append("    M.charpoly.roots = Finset.univ.val.map (fun k => (hM.eigenvalues k : ℂ)) := by")
    lines.append("  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary.1")
    lines.append("  have hUl : Uᴴ * U = 1 := by")
    lines.append("    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary")
    lines.append("  have hspec : M = U * Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) * Uᴴ := by")
    lines.append("    have h := hM.spectral_theorem")
    lines.append("    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using h")
    lines.append("  have hcp : M.charpoly = (Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ))).charpoly := by")
    lines.append("    conv_lhs => rw [hspec]")
    lines.append("    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]")
    lines.append("  rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]")
    lines.append("  · simp only [Polynomial.roots_X_sub_C]")
    lines.append("    induction (Finset.univ : Finset ι).val using Multiset.induction_on with")
    lines.append("    | empty => simp")
    lines.append("    | cons a s _ => simp")
    lines.append("  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _")
    lines.append("")
    lines.append("private lemma real_symm_map_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]")
    lines.append("    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :")
    lines.append("    (M.map Complex.ofReal).charpoly.roots = Finset.univ.val.map (fun k => (hM.eigenvalues k : ℂ)) := by")
    lines.append("  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary.1")
    lines.append("  have hUl : Uᵀ * U = 1 := by")
    lines.append("    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using")
    lines.append("      Unitary.coe_star_mul_self hM.eigenvectorUnitary")
    lines.append("  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by")
    lines.append("    have h := hM.spectral_theorem")
    lines.append("    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,")
    lines.append("      Unitary.conjStarAlgAut_apply] using h")
    lines.append("  have hmap_mul : ∀ A B : Matrix ι ι ℝ, (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by")
    lines.append("    intro A B; ext i j; simp [Matrix.mul_apply]")
    lines.append("  have hUlC : (Uᵀ).map Complex.ofReal * U.map Complex.ofReal = 1 := by")
    lines.append("    rw [← hmap_mul, hUl]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]")
    lines.append("  have hdiagC : (Matrix.diagonal hM.eigenvalues).map Complex.ofReal =")
    lines.append("      Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) := by")
    lines.append("    ext i j; by_cases hij : i = j <;> simp [hij]")
    lines.append("  have hspecC : M.map Complex.ofReal =")
    lines.append("      U.map Complex.ofReal * Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) * (Uᵀ).map Complex.ofReal := by")
    lines.append("    conv_lhs => rw [hspec]")
    lines.append("    rw [hmap_mul, hmap_mul, hdiagC]")
    lines.append("  have hcp : (M.map Complex.ofReal).charpoly =")
    lines.append("      (Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ))).charpoly := by")
    lines.append("    conv_lhs => rw [hspecC]")
    lines.append("    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUlC, Matrix.one_mul]")
    lines.append("  rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]")
    lines.append("  · simp only [Polynomial.roots_X_sub_C]")
    lines.append("    induction (Finset.univ : Finset ι).val using Multiset.induction_on with")
    lines.append("    | empty => simp")
    lines.append("    | cons a s _ => simp")
    lines.append("  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _")
    lines.append("")
    lines.append("private lemma phys_eigenvalues_multiset_eq {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (Jp Jl : ℝ) :")
    lines.append("    Finset.univ.val.map (H_ladder_phys_isHermitian_even hL hLeven Jp Jl).eigenvalues =")
    lines.append("      Finset.univ.val.map (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues := by")
    lines.append("  have hC : Finset.univ.val.map (fun k => ((H_ladder_phys_isHermitian_even hL hLeven Jp Jl).eigenvalues k : ℂ)) =")
    lines.append("      Finset.univ.val.map (fun k => ((H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k : ℂ)) := by")
    lines.append("    rw [← complex_hermitian_charpoly_roots _ (H_ladder_phys_isHermitian_even hL hLeven Jp Jl),")
    lines.append("        ← real_symm_map_charpoly_roots _ (H_RP_ladder_isHermitian L hL Jp Jl rotI),")
    lines.append("        H_ladder_phys_charpoly_eq_RP hL hLeven Jp Jl]")
    lines.append("  have hre := congrArg (Multiset.map Complex.re) hC")
    lines.append("  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre")
    lines.append("")
    lines.append("private lemma transport_gap_lt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]")
    lines.append("    (f : α → ℝ) (g : β → ℝ) (hmult : Finset.univ.val.map f = Finset.univ.val.map g)")
    lines.append("    {γ : ℝ} (hγ : 0 ≤ γ)")
    lines.append("    (hgap : ∃ k₀ : β, (∀ k, g k₀ ≤ g k) ∧ (∀ k, k ≠ k₀ → γ < g k - g k₀)) :")
    lines.append("    ∃ j₀ : α, (∀ j, f j₀ ≤ f j) ∧ (∀ j, j ≠ j₀ → γ < f j - f j₀) := by")
    lines.append("  rcases hgap with ⟨k₀, hmin, hsep⟩")
    lines.append("  let e0 : ℝ := g k₀")
    lines.append("  have hmem0 : e0 ∈ Finset.univ.val.map f := by")
    lines.append("    rw [hmult]; exact Multiset.mem_map_of_mem g (Finset.mem_univ k₀)")
    lines.append("  rcases Multiset.mem_map.mp hmem0 with ⟨j₀, _, hj₀⟩")
    lines.append("  refine ⟨j₀, ?_, ?_⟩")
    lines.append("  · intro j")
    lines.append("    have hm : f j ∈ Finset.univ.val.map g := by")
    lines.append("      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)")
    lines.append("    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩")
    lines.append("    rw [hj₀, ← hk]; exact hmin k")
    lines.append("  · intro j hne")
    lines.append("    have hcount_g : Multiset.count e0 (Finset.univ.val.map g) = 1 := by")
    lines.append("      have hf : (Finset.univ.filter fun k : β => e0 = g k) = {k₀} := by")
    lines.append("        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]")
    lines.append("        constructor")
    lines.append("        · intro h; by_contra hk; have := hsep k hk; dsimp [e0] at h; linarith")
    lines.append("        · intro h; rw [h]")
    lines.append("      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]")
    lines.append("      change (Finset.univ.filter fun k : β => e0 = g k).card = 1; rw [hf]; simp")
    lines.append("    have hjne : f j ≠ e0 := by")
    lines.append("      intro heq")
    lines.append("      have hpair : {j₀, j} ⊆ Finset.univ.filter (fun x : α => e0 = f x) := by")
    lines.append("        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx")
    lines.append("        simp only [Finset.mem_filter, Finset.mem_univ, true_and]")
    lines.append("        rcases hx with rfl | rfl <;> [exact hj₀.symm; exact heq.symm]")
    lines.append("      have h2 : 2 ≤ (Finset.univ.filter (fun x : α => e0 = f x)).card :=")
    lines.append("        (Finset.card_pair hne.symm).symm.le.trans (Finset.card_le_card hpair)")
    lines.append("      have h1 : (Finset.univ.filter (fun x : α => e0 = f x)).card = 1 := by")
    lines.append("        have hm : (Finset.univ.filter (fun x : α => e0 = f x)).card =")
    lines.append("            Multiset.count e0 (Finset.univ.val.map f) := by")
    lines.append("          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl")
    lines.append("        rw [hm, hmult, hcount_g]")
    lines.append("      omega")
    lines.append("    have hm : f j ∈ Finset.univ.val.map g := by")
    lines.append("      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)")
    lines.append("    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩")
    lines.append("    have hkne : k ≠ k₀ := fun h => hjne (by rw [← hk, h])")
    lines.append("    rw [hj₀, ← hk]; exact hsep k hkne")
    lines.append("")
    lines.append("private lemma transport_gap_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]")
    lines.append("    (f : α → ℝ) (g : β → ℝ) (hmult : Finset.univ.val.map f = Finset.univ.val.map g)")
    lines.append("    {γ : ℝ} (hγ : 0 < γ)")
    lines.append("    (hgap : ∃ k₀ : β, (∀ k, g k₀ ≤ g k) ∧ (∀ k, k ≠ k₀ → γ ≤ g k - g k₀)) :")
    lines.append("    ∃ j₀ : α, (∀ j, f j₀ ≤ f j) ∧ (∀ j, j ≠ j₀ → γ ≤ f j - f j₀) := by")
    lines.append("  rcases hgap with ⟨k₀, hmin, hsep⟩")
    lines.append("  let e0 : ℝ := g k₀")
    lines.append("  have hmem0 : e0 ∈ Finset.univ.val.map f := by")
    lines.append("    rw [hmult]; exact Multiset.mem_map_of_mem g (Finset.mem_univ k₀)")
    lines.append("  rcases Multiset.mem_map.mp hmem0 with ⟨j₀, _, hj₀⟩")
    lines.append("  refine ⟨j₀, ?_, ?_⟩")
    lines.append("  · intro j")
    lines.append("    have hm : f j ∈ Finset.univ.val.map g := by")
    lines.append("      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)")
    lines.append("    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩")
    lines.append("    rw [hj₀, ← hk]; exact hmin k")
    lines.append("  · intro j hne")
    lines.append("    have hcount_g : Multiset.count e0 (Finset.univ.val.map g) = 1 := by")
    lines.append("      have hf : (Finset.univ.filter fun k : β => e0 = g k) = {k₀} := by")
    lines.append("        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]")
    lines.append("        constructor")
    lines.append("        · intro h; by_contra hk; have := hsep k hk; dsimp [e0] at h; linarith")
    lines.append("        · intro h; rw [h]")
    lines.append("      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]")
    lines.append("      change (Finset.univ.filter fun k : β => e0 = g k).card = 1; rw [hf]; simp")
    lines.append("    have hjne : f j ≠ e0 := by")
    lines.append("      intro heq")
    lines.append("      have hpair : {j₀, j} ⊆ Finset.univ.filter (fun x : α => e0 = f x) := by")
    lines.append("        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx")
    lines.append("        simp only [Finset.mem_filter, Finset.mem_univ, true_and]")
    lines.append("        rcases hx with rfl | rfl <;> [exact hj₀.symm; exact heq.symm]")
    lines.append("      have h2 : 2 ≤ (Finset.univ.filter (fun x : α => e0 = f x)).card :=")
    lines.append("        (Finset.card_pair hne.symm).symm.le.trans (Finset.card_le_card hpair)")
    lines.append("      have h1 : (Finset.univ.filter (fun x : α => e0 = f x)).card = 1 := by")
    lines.append("        have hm : (Finset.univ.filter (fun x : α => e0 = f x)).card =")
    lines.append("            Multiset.count e0 (Finset.univ.val.map f) := by")
    lines.append("          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl")
    lines.append("        rw [hm, hmult, hcount_g]")
    lines.append("      omega")
    lines.append("    have hm : f j ∈ Finset.univ.val.map g := by")
    lines.append("      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)")
    lines.append("    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩")
    lines.append("    have hkne : k ≠ k₀ := fun h => hjne (by rw [← hk, h])")
    lines.append("    rw [hj₀, ← hk]; exact hsep k hkne")
    lines.append("")

    # Helper to stitch a contiguous list of chords!
    lines.append("/-! ## Section 2: Sub-Band Stitches (`A`, `B1`, `B2`) -/")
    lines.append("")

    # Sub-band A: chords 0..7, lambda in [0, 1/2], L >= 96, b_fin = 88
    lines.append("private theorem subband_A_gap (enc : LadderRayEnclosures)")
    lines.append("    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ (1 / 2 : ℝ))")
    lines.append("    (L : ℕ) (hLeven : Even L) (hL : 96 ≤ L) :")
    lines.append("    ∃ k₀ : LadderCfg L,")
    lines.append("      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k₀ ≤")
    lines.append("        (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderCfg L, k ≠ k₀ →")
    lines.append("        Real.log 20 / (88 : ℝ) <")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k -")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k₀) := by")
    a_chords = [s for s in summary if s["subband"] == "A"]
    assert a_chords[0]["p0"] == 0 and a_chords[-1]["p1"] == Fraction(1, 2)
    for k_idx, s in enumerate(a_chords):
        idx = s["idx"]
        bf = s["b_fin"]
        if k_idx < len(a_chords) - 1:
            lines.append(f"  by_cases hc{k_idx} : lam ≤ ({q_bare(s['p1'])} : ℝ)")
            lines.append(
                f"  · rcases chord_{idx:02d}_gap enc lam (by linarith) hc{k_idx} L hLeven (by omega) with ⟨k₀, hmin, hgap⟩"
            )
            lines.append("    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩")
            lines.append(
                f"    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)"
            )
        else:
            lines.append(
                f"  · rcases chord_{idx:02d}_gap enc lam (by linarith) (by linarith) L hLeven (by omega) with ⟨k₀, hmin, hgap⟩"
            )
            lines.append("    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩")
            lines.append(
                f"    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)"
            )
    lines.append("")

    # Sub-band B: B2 (16..23) [3/4, 1] + B1 (8..15) [1, 2], Jp in [3/4, 2], L >= 480, b_fin = 336
    b_chords = [s for s in summary if s["subband"] == "B2"] + [s for s in summary if s["subband"] == "B1"]
    assert b_chords[0]["p0"] == Fraction(3, 4) and b_chords[-1]["p1"] == 2
    for prev, nxt in zip(b_chords, b_chords[1:]):
        assert prev["p1"] == nxt["p0"], (prev, nxt)
    lines.append("private theorem subband_B_gap (enc : LadderRayEnclosures)")
    lines.append("    (Jp : ℝ) (h0 : (3 / 4 : ℝ) ≤ Jp) (h1 : Jp ≤ 2)")
    lines.append("    (L : ℕ) (hLeven : Even L) (hL : 480 ≤ L) :")
    lines.append("    ∃ k₀ : LadderCfg L,")
    lines.append("      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k₀ ≤")
    lines.append("        (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderCfg L, k ≠ k₀ →")
    lines.append("        Real.log 20 / (336 : ℝ) <")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k -")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k₀) := by")
    for k_idx, s in enumerate(b_chords):
        idx = s["idx"]
        if k_idx < len(b_chords) - 1:
            lines.append(f"  by_cases hc{k_idx} : Jp ≤ ({q_bare(s['p1'])} : ℝ)")
            lines.append(
                f"  · rcases chord_{idx:02d}_gap enc Jp (by linarith) hc{k_idx} L hLeven (by omega) with ⟨k₀, hmin, hgap⟩"
            )
            lines.append("    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩")
            lines.append(
                "    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)"
            )
        else:
            lines.append(
                f"  · rcases chord_{idx:02d}_gap enc Jp (by linarith) (by linarith) L hLeven (by omega) with ⟨k₀, hmin, hgap⟩"
            )
            lines.append("    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩")
            lines.append(
                "    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)"
            )
    lines.append("")

    # Helper for positive rescaling of H_RP_ladder
    lines.append("private lemma H_RP_ladder_gap_smul {L : ℕ} (hL : 3 ≤ L) {c Jp Jl γ : ℝ}")
    lines.append("    (hc : 0 < c) (hγ : 0 ≤ γ)")
    lines.append("    (hgap : ∃ k₀ : LadderCfg L,")
    lines.append("      (∀ k, (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k₀ ≤")
    lines.append("        (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k) ∧")
    lines.append("      (∀ k, k ≠ k₀ → γ < (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k -")
    lines.append("        (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k₀)) :")
    lines.append("    ∃ k₀ : LadderCfg L,")
    lines.append("      (∀ k, (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k₀ ≤")
    lines.append("        (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k) ∧")
    lines.append("      (∀ k, k ≠ k₀ → c * γ < (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k -")
    lines.append("        (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k₀) := by")
    lines.append("  have hsm := hermitian_gap_smul_pos (H_RP_ladder_isHermitian L hL Jp Jl rotI) hc hγ hgap")
    lines.append("  have heq : H_RP_ladder L hL (c * Jp) (c * Jl) rotI = c • H_RP_ladder L hL Jp Jl rotI :=")
    lines.append("    H_RP_ladder_smul L hL c Jp Jl rotI")
    lines.append("  have hmult : Finset.univ.val.map (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues =")
    lines.append("      Finset.univ.val.map (by")
    lines.append("        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]")
    lines.append("        exact congrArg (c • ·) (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H_RP_ladder_isHermitian L hL Jp Jl rotI) : (c • H_RP_ladder L hL Jp Jl rotI).IsHermitian).eigenvalues := by")
    lines.append("    have h1 := PurityBootstrap.Spin1PhysicalGap.charpoly_roots_eq_eigenvalues _ (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI)")
    lines.append("    have h2 := PurityBootstrap.Spin1PhysicalGap.charpoly_roots_eq_eigenvalues _ (by")
    lines.append("      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]")
    lines.append("      exact congrArg (c • ·) (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H_RP_ladder_isHermitian L hL Jp Jl rotI) : (c • H_RP_ladder L hL Jp Jl rotI).IsHermitian)")
    lines.append("    rw [← h1, ← h2, heq]")
    lines.append("  exact transport_gap_lt _ _ hmult (mul_nonneg hc.le hγ) hsm")
    lines.append("")

    # Section 3: Master Headline Theorems!
    lines.append("/-! ## Section 3: Master Headline Theorems -/")
    lines.append("")
    lines.append("/-- **Headline Theorem 1A (Isotropic Dagotto–Rice Point, RP-gauged 4-state ladder)**:")
    lines.append("At `Jp = Jl = 1`, for every even ring `L ≥ 80`, `H_RP_ladder L _ 1 1 rotI` has a unique")
    lines.append("ground state and uniform spectral gap `> Real.log 20 / 60 > 0.0499`. -/")
    lines.append("theorem isotropic_ladder_spectral_gap (enc : LadderRayEnclosures)")
    lines.append("    {L : ℕ} (hLeven : Even L) (hL : 80 ≤ L) :")
    lines.append("    ∃ k₀ : LadderCfg L,")
    lines.append("      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k₀ ≤")
    lines.append("        (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderCfg L, k ≠ k₀ →")
    lines.append("        Real.log 20 / (60 : ℝ) <")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k -")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k₀) :=")
    lines.append("  chord_23_gap enc 1 (by norm_num) (by norm_num) L hLeven hL")
    lines.append("")
    lines.append("/-- **Headline Theorem 1B (Isotropic Dagotto–Rice Point, Concrete Textbook Pauli Spin-1/2 Ladder)**:")
    lines.append("At `Jp = Jl = 1`, for every even ring `L ≥ 80`, the concrete `2^(2L) × 2^(2L)` complex")
    lines.append("Pauli spin-1/2 Heisenberg ladder `H_ladder_phys L _ 1 1` has a unique ground state and")
    lines.append("uniform spectral gap `> Real.log 20 / 60 > 0.0499`. -/")
    lines.append("theorem isotropic_ladder_phys_spectral_gap (enc : LadderRayEnclosures)")
    lines.append("    {L : ℕ} (hLeven : Even L) (hL : 80 ≤ L) :")
    lines.append("    ∃ k₀ : LadderPhysCfg L,")
    lines.append("      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k₀ ≤")
    lines.append("        (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderPhysCfg L, k ≠ k₀ →")
    lines.append("        Real.log 20 / (60 : ℝ) <")
    lines.append("          (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k -")
    lines.append("          (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k₀) :=")
    lines.append("  transport_gap_lt _ _ (phys_eigenvalues_multiset_eq (by omega) hLeven 1 1)")
    lines.append("    (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))")
    lines.append("    (isotropic_ladder_spectral_gap enc hLeven hL)")
    lines.append("")
    lines.append("/-- **Headline Theorem 2A (Unbroken Semi-Infinite Ray `Jp/Jl ∈ [3/4, +∞)`, RP-gauged ladder)**:")
    lines.append("For ALL real `Jl > 0` and `Jp ≥ (3/4) * Jl`, and EVERY even ring `L ≥ 480`,")
    lines.append("`H_RP_ladder L _ Jp Jl rotI` has a unique ground state and uniform spectral gap")
    lines.append("`> (Real.log 20 / 336) * Jl > 0.0089 * Jl`. -/")
    lines.append("theorem ladder_semi_infinite_ray_spectral_gap (enc : LadderRayEnclosures)")
    lines.append("    {Jp Jl : ℝ} (hJl : 0 < Jl) (hray : (3 / 4 : ℝ) * Jl ≤ Jp)")
    lines.append("    {L : ℕ} (hLeven : Even L) (hL : 480 ≤ L) :")
    lines.append("    ∃ k₀ : LadderCfg L,")
    lines.append("      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀ ≤")
    lines.append("        (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderCfg L, k ≠ k₀ →")
    lines.append("        (Real.log 20 / (336 : ℝ)) * Jl <")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k -")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀) := by")
    lines.append("  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num)")
    lines.append("  by_cases hsplit : Jp ≤ 2 * Jl")
    lines.append("  · set r : ℝ := Jp / Jl")
    lines.append("    have hr0 : (3 / 4 : ℝ) ≤ r := (le_div_iff₀ hJl).mpr hray")
    lines.append("    have hr1 : r ≤ 2 := (div_le_iff₀ hJl).mpr hsplit")
    lines.append("    have hbase := subband_B_gap enc r hr0 hr1 L hLeven hL")
    lines.append("    have hsc := H_RP_ladder_gap_smul (by omega) hJl (div_nonneg hlog.le (by norm_num)) hbase")
    lines.append("    have hJp : Jl * r = Jp := mul_div_cancel₀ Jp hJl.ne'")
    lines.append("    have hJl1 : Jl * 1 = Jl := mul_one Jl")
    lines.append("    have hgam : Jl * (Real.log 20 / (336 : ℝ)) = (Real.log 20 / (336 : ℝ)) * Jl := by ring")
    lines.append("    simpa only [hJp, hJl1, hgam] using hsc")
    lines.append("  · have hJp_pos : 0 < Jp := by linarith")
    lines.append("    set lam : ℝ := Jl / Jp")
    lines.append("    have hlam0 : 0 ≤ lam := div_nonneg hJl.le hJp_pos.le")
    lines.append("    have hlam1 : lam ≤ (1 / 2 : ℝ) := (div_le_iff₀ hJp_pos).mpr (by linarith)")
    lines.append("    have hbase := subband_A_gap enc lam hlam0 hlam1 L hLeven (by omega)")
    lines.append("    have hsc := H_RP_ladder_gap_smul (by omega) hJp_pos (div_nonneg hlog.le (by norm_num)) hbase")
    lines.append("    have hJp1 : Jp * 1 = Jp := mul_one Jp")
    lines.append("    have hJl_eq : Jp * lam = Jl := mul_div_cancel₀ Jl hJp_pos.ne'")
    lines.append("    have hsc' : ∃ k₀ : LadderCfg L,")
    lines.append("        (∀ k, (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀ ≤")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k) ∧")
    lines.append("        (∀ k, k ≠ k₀ → Jp * (Real.log 20 / (88 : ℝ)) <")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k -")
    lines.append("          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀) := by")
    lines.append("      simpa only [hJp1, hJl_eq] using hsc")
    lines.append("    rcases hsc' with ⟨k₀, hmin, hgap⟩")
    lines.append("    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩")
    lines.append("    nlinarith")
    lines.append("")
    lines.append("/-- **Headline Theorem 2B (Unbroken Semi-Infinite Ray `Jp/Jl ∈ [3/4, +∞)`, Concrete Textbook Pauli Ladder)**:")
    lines.append("For ALL real `Jl > 0` and `Jp ≥ (3/4) * Jl`, and EVERY even ring `L ≥ 480`,")
    lines.append("the concrete `2^(2L) × 2^(2L)` complex Pauli spin-1/2 Heisenberg ladder")
    lines.append("`H_ladder_phys L _ Jp Jl` has a unique ground state and uniform spectral gap")
    lines.append("`> (Real.log 20 / 336) * Jl > 0.0089 * Jl`. -/")
    lines.append("theorem ladder_semi_infinite_ray_phys_spectral_gap (enc : LadderRayEnclosures)")
    lines.append("    {Jp Jl : ℝ} (hJl : 0 < Jl) (hray : (3 / 4 : ℝ) * Jl ≤ Jp)")
    lines.append("    {L : ℕ} (hLeven : Even L) (hL : 480 ≤ L) :")
    lines.append("    ∃ k₀ : LadderPhysCfg L,")
    lines.append("      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k₀ ≤")
    lines.append("        (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderPhysCfg L, k ≠ k₀ →")
    lines.append("        (Real.log 20 / (336 : ℝ)) * Jl <")
    lines.append("          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k -")
    lines.append("          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k₀) :=")
    lines.append("  transport_gap_lt _ _ (phys_eigenvalues_multiset_eq (by omega) hLeven Jp Jl)")
    lines.append("    (mul_nonneg (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num)) hJl.le)")
    lines.append("    (ladder_semi_infinite_ray_spectral_gap enc hJl hray hLeven hL)")
    lines.append("")
    lines.append("/-- **Headline Theorem 3 (UNCONDITIONAL Decoupled Rung-Singlet Limit, Concrete Textbook Pauli Ladder)**:")
    lines.append("Takes NO `LadderRayEnclosures` hypothesis! For ALL `Jp > 0` (`Jl = 0`) and ALL even rings")
    lines.append("`L ≥ 4`, the concrete `2^(2L) × 2^(2L)` complex Pauli spin-1/2 ladder `H_ladder_phys L _ Jp 0`")
    lines.append("has a unique ground state and exact uniform spectral gap `≥ Jp`. -/")
    lines.append("theorem decoupled_ladder_phys_exact_gap {Jp : ℝ} (hJp : 0 < Jp)")
    lines.append("    {L : ℕ} (hLeven : Even L) (hL : 4 ≤ L) :")
    lines.append("    ∃ k₀ : LadderPhysCfg L,")
    lines.append("      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k₀ ≤")
    lines.append("        (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k) ∧")
    lines.append("      (∀ k : LadderPhysCfg L, k ≠ k₀ →")
    lines.append("        Jp ≤ (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k -")
    lines.append("          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k₀) :=")
    lines.append("  transport_gap_le _ _ (phys_eigenvalues_multiset_eq (by omega) hLeven Jp 0) hJp")
    lines.append("    (decoupled_ladder_exact_gap (by omega) hJp)")
    lines.append("")
    lines.append("end LadderSpin12.LadderRayCertificate")
    write_if_changed(LEAN_DIR / "LadderRayCertificate.lean", "\n".join(lines) + "\n")

    # Root barrel file lean/LadderSpin12.lean
    root_lines = [
        "import LadderSpin12.LadderHamiltonian",
        "import LadderSpin12.LadderConvexEnv",
        "import LadderSpin12.LadderOctahedralTransfer",
        "import LadderSpin12.LadderIntervalFilter",
        "import LadderSpin12.LadderPSDMPS",
        "import LadderSpin12.LadderPSDMPSCheck",
        "import LadderSpin12.LadderAnchorData",
        "import LadderSpin12.LadderRayCertificate",
    ]
    write_if_changed(ROOT / "lean" / "LadderSpin12.lean", "\n".join(root_lines) + "\n")


def main() -> None:
    import sys

    global CHECK_MODE
    CHECK_MODE = "--check" in sys.argv[1:]
    CHECKED_FILES.clear()

    manifest = json.loads(MANIFEST_PATH.read_text())
    mps = json.loads(MPS_PATH.read_text())
    chords = manifest["chords"]
    mps_chords = mps["chords"]
    assert len(chords) == 24 and len(mps_chords) == 24
    for cm, cmp in zip(chords, mps_chords):
        assert cm["id"] == cmp["id"]
        assert Fraction(cm["p0"]) == Fraction(cmp["p0"])
        assert Fraction(cm["p1"]) == Fraction(cmp["p1"])
        assert Fraction(cm["a0"]) == Fraction(cmp["a0"])
        assert Fraction(cm["a1"]) == Fraction(cmp["a1"])

    anchor_meta, lam0_thm_names = emit_anchor_data(chords)
    emit_mps_certs(mps_chords)
    summary = emit_chords(chords, anchor_meta, lam0_thm_names)
    emit_ray_certificate(summary)
    if CHECK_MODE:
        assert len(CHECKED_FILES) == 51, f"Expected 51 checked Lean files, got {len(CHECKED_FILES)}"
        print(
            f"[PASS] Zero-transcription-drift check verified {len(CHECKED_FILES)}/51 emitted Lean files "
            f"byte-for-byte against production_24chord_manifest.json and production_24_mps_certs.json!"
        )
    else:
        print(
            f"Emitted LadderAnchorData.lean (96 tables, 94 positive hypotheses, 2 unconditional lam=0 proofs), "
            f"24 MPSCerts/Chord_XX.lean, 24 Chords/Chord_XX.lean, LadderRayCertificate.lean, and LadderSpin12.lean!"
        )


if __name__ == "__main__":
    main()
