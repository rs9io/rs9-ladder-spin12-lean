import Mathlib.Tactic
import PurityBootstrap.Spin1PhysicalGap
import PurityBootstrap.CandidateA.Certificate
import LadderSpin12.LadderHamiltonian
import LadderSpin12.LadderConvexEnv
import LadderSpin12.LadderOctahedralTransfer

/-!
# Pure-Kernel Affine-in-`t` Octahedral Interval Filter & Uniform 2-Leg Ladder Gap Engine

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 3 December 2026

Zero-transcendental (`ZERO Real.log`, `ZERO Real.exp` in the Boolean verifier!), pure-kernel
(`decide +kernel`, zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
continuous-interval certification engine for the concrete 4-state RP-gauged 2-leg spin-1/2 Heisenberg
ladder `H_RP_ladder L _ Jp Jl rotI`, handling BOTH:
- **Sub-band A (`isLam = true`, `Jp = 1`, `Jl = λ ∈ [p0, p1]`, `W = Z_H_leg`, `a1_eff = a1`)**, and
- **Sub-band B (`isLam = false`, `Jp ∈ [p0, p1]`, `Jl = 1`, `W = Z_V_trip`, `a1_eff = a1 - 3/4`)**,
uniformly across arbitrary even `nMax ∈ {6, 8, 10}`, arbitrary coprime two-temperature pairs
`(b1, b2)` (`0 < b1 ≤ b2`, `eNum * b1 = eDen * b2`), arbitrary seed multiplier `kMult ≥ 1`, and
arbitrary upward-rounded bootstrap chain lengths `r ≥ 1`!
-/

namespace LadderSpin12.LadderIntervalFilter

open scoped BigOperators Matrix
open Matrix PurityBootstrap PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1PhysicalGap
open PurityBootstrap.ExactCertificates PurityBootstrap.MomentInit PurityBootstrap.CandidateA
open HaldaneD6Transport.Spin1D6Transfer
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderConvexEnv
open LadderSpin12.LadderOctahedralTransfer

/-! ## Section 1: Concrete `SpectralSystem1D` for the 2-Leg Spin-1/2 Ladder -/

/-- Interleaves the 4 octahedral sector eigenvalue families (with recombined multiplicities
`1, 4, 5, 3`, total 13) into one `ℕ → ℝ` sequence reproducing `Z_ladder n _ Jp Jl a rotI b`. -/
private theorem ladder_spatial_eigs (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ lam : ℕ → ℝ,
      Summable (fun i => |lam i| ^ (4 : ℕ)) ∧
      ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_ladder n (by omega) Jp Jl a rotI b = ∑' i, (lam i) ^ n := by
  rcases ladder_O_four_sector_moments Jp hJl a hb with ⟨lam4, hsumm4, hI, _, _, _⟩
  let pick : Fin 13 → Fin 4 := fun r =>
    if r.val = 0 then 0 else if r.val < 5 then 1 else if r.val < 10 then 2 else 3
  let e : ℕ ≃ Fin 13 × ℕ :=
    { toFun := fun i => (⟨i % 13, Nat.mod_lt _ (by decide)⟩, i / 13)
      invFun := fun p => 13 * p.2 + p.1.val
      left_inv := fun i => by dsimp; omega
      right_inv := fun ⟨r, q⟩ => by ext <;> dsimp <;> omega }
  let lam : ℕ → ℝ := fun i => lam4 (pick (e i).1) (e i).2
  have hsumm_n : ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam i| ^ n) := fun n hn => by
    rw [← e.symm.summable_iff]
    have hcomp : (fun p : Fin 13 × ℕ => |lam (e.symm p)| ^ n) = (fun p : Fin 13 × ℕ => |lam4 (pick p.1) p.2| ^ n) := by
      funext p; simp [lam]
    change Summable (fun p : Fin 13 × ℕ => |lam (e.symm p)| ^ n)
    rw [hcomp]
    exact (summable_prod_of_nonneg (fun p => pow_nonneg (abs_nonneg _) n)).mpr
      ⟨fun r => hsumm4 (pick r) n hn, Summable.of_finite⟩
  refine ⟨lam, hsumm_n 4 le_rfl, fun n hn => ?_⟩
  rw [hI n hn]
  have hsumm_raw : Summable (fun p : Fin 13 × ℕ => lam4 (pick p.1) p.2 ^ n) := by
    refine Summable.of_abs ?_
    have h := (e.symm.summable_iff).mpr (hsumm_n n hn)
    simpa only [Function.comp_def, lam, e.apply_symm_apply, abs_pow] using h
  have htsum_eq : ∑' i : ℕ, lam i ^ n = ∑ r : Fin 13, ∑' q : ℕ, lam4 (pick r) q ^ n := by
    rw [← e.symm.tsum_eq (fun i => lam i ^ n)]
    have hcomp : (fun p : Fin 13 × ℕ => lam (e.symm p) ^ n) = (fun p : Fin 13 × ℕ => lam4 (pick p.1) p.2 ^ n) := by
      funext p; simp [lam]
    rw [hcomp, hsumm_raw.tsum_prod' (fun r => Summable.of_abs (by
      simpa only [abs_pow] using hsumm4 (pick r) n hn)), tsum_fintype]
  rw [htsum_eq]
  simp [Fin.sum_univ_succ, pick]
  ring

private noncomputable def ladderSpatialEig (Jp Jl a b : ℝ) : ℕ → ℝ :=
  if h : 0 ≤ Jl ∧ 0 < b then Classical.choose (ladder_spatial_eigs Jp h.1 a h.2) else fun _ => 0

private lemma ladderSpatialEig_spec (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Summable (fun i => |ladderSpatialEig Jp Jl a b i| ^ (4 : ℕ)) ∧
    ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_ladder n (by omega) Jp Jl a rotI b = ∑' i, (ladderSpatialEig Jp Jl a b i) ^ n := by
  have h : 0 ≤ Jl ∧ 0 < b := ⟨hJl, hb⟩
  have hspec := Classical.choose_spec (ladder_spatial_eigs Jp hJl a hb)
  have hfun : ladderSpatialEig Jp Jl a b = Classical.choose (ladder_spatial_eigs Jp hJl a hb) := by
    funext i; unfold ladderSpatialEig; rw [dif_pos h]
  simpa only [hfun] using hspec

/-- Concrete `SpectralSystem1D` for `H_RP_ladder L _ Jp Jl rotI` with shift `a` (for any `Jl ≥ 0`). -/
noncomputable def ladderSpectralSystem (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ) : SpectralSystem1D where
  spatialEig := ladderSpatialEig Jp Jl a
  spatial_summable := fun b hb => (ladderSpatialEig_spec Jp hJl a hb).1
  d := fun L => Fintype.card (LadderCfg L)
  d_pos := fun L _ _ => by simp
  E := fun L k =>
    if hL : 3 ≤ L then
      (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues ((Fintype.equivFin (LadderCfg L)).symm k)
    else 0
  a := a
  Z_eq := fun L b hLeven hL4 hb => by
    have hL3 : 3 ≤ L := by omega
    have hpow : ∀ x : ℝ, |x| ^ L = x ^ L := fun x => by
      rcases hLeven with ⟨m, rfl⟩
      rw [show m + m = 2 * m by omega, pow_mul, pow_mul, sq_abs]
    simp_rw [hpow]
    rw [← (ladderSpatialEig_spec Jp hJl a hb).2 L hL4, Z_ladder_eq_sum_exp]
    simp only [hL3, ↓reduceDIte]
    exact (Fintype.sum_equiv (Fintype.equivFin (LadderCfg L)).symm _ _ fun _ => rfl).symm

lemma ladderSpectralSystem_Z_eq (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ)
    {L : ℕ} (hLeven : Even L) (hL4 : 4 ≤ L) {b : ℝ} (hb : 0 < b) :
    (ladderSpectralSystem Jp hJl a).Z L b = Z_ladder L (by omega) Jp Jl a rotI b := by
  unfold SpectralSystem1D.Z
  change ∑' i, |ladderSpatialEig Jp Jl a b i| ^ L = Z_ladder L (by omega) Jp Jl a rotI b
  have hpow : ∀ x : ℝ, |x| ^ L = x ^ L := fun x => by
    rcases hLeven with ⟨m, rfl⟩
    rw [show m + m = 2 * m by omega, pow_mul, pow_mul, sq_abs]
  simp_rw [hpow]
  exact ((ladderSpatialEig_spec Jp hJl a hb).2 L hL4).symm

/-- Rayleigh-to-eigenvalue lemma for `H_RP_ladder`. -/
lemma exists_eig_le_of_rayleigh_ladder {n : ℕ} (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (ψ : LadderCfg n → ℝ)
    (hψ_nz : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_RP_ladder n hn Jp Jl g).mulVec ψ) + (a * (n : ℝ)) * dotProduct ψ ψ ≤ 0) :
    ∃ k : LadderCfg n, (H_RP_ladder_isHermitian n hn Jp Jl g).eigenvalues k + a * (n : ℝ) ≤ 0 := by
  have hH := H_RP_ladder_isHermitian n hn Jp Jl g
  have hmin : ∃ k₀ : LadderCfg n, ∀ k : LadderCfg n, hH.eigenvalues k₀ ≤ hH.eigenvalues k := by
    have hne : (Finset.univ : Finset (LadderCfg n)).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
    rcases Finset.exists_min_image Finset.univ hH.eigenvalues hne with ⟨k₀, _, hk₀⟩
    exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
  rcases hmin with ⟨k₀, hk₀⟩
  refine ⟨k₀, ?_⟩
  have hray : hH.eigenvalues k₀ * dotProduct ψ ψ ≤ dotProduct ψ ((H_RP_ladder n hn Jp Jl g).mulVec ψ) := by
    let U := (hH.eigenvectorUnitary : Matrix (LadderCfg n) (LadderCfg n) ℝ)
    have hU_orth : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hU_orthR : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hspec : H_RP_ladder n hn Jp Jl g = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      have h := hH.spectral_theorem
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using h
    let y : LadderCfg n → ℝ := Uᵀ.mulVec ψ
    have hnorm : dotProduct y y = dotProduct ψ ψ := by
      dsimp [y]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU_orthR, Matrix.one_mulVec]
    have hquad : dotProduct ψ ((H_RP_ladder n hn Jp Jl g).mulVec ψ) = ∑ k : LadderCfg n, hH.eigenvalues k * (y k) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      change dotProduct y ((Matrix.diagonal hH.eigenvalues).mulVec y) = _
      simp [dotProduct, Matrix.mulVec_diagonal, sq]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hquad, ← hnorm]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := hk₀ k; rw [sq]; nlinarith [mul_self_nonneg (y k)]
  nlinarith

/-! ## Section 2: Octahedral Anchor Enclosures, Affine Sandwich, & Variable-Degree Filter -/

/-- Exact rational lower/upper enclosure of `(Z, W)` (`W = Z_V_trip` on Sub-band B, `Z_H_leg` on Sub-band A). -/
structure AnchorEntry where
  zLo : ℚ
  zHi : ℚ
  wLo : ℚ
  wHi : ℚ
  deriving Repr, DecidableEq

/-- 4 `S^z`-conserving octahedral seams matching `ladder_O_four_sector_moments`:
`0 = rotI`, `1 = rotZ`, `2 = rotF`, `3 = rot6_2`. -/
noncomputable def seamMatOct : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => rotI
  | 1 => rotZ
  | 2 => rotF
  | 3 => rot6_2

lemma isSpin1Rot_seamMatOct (g : Fin 4) : IsSpin1Rot (seamMatOct g) := by
  fin_cases g
  · exact isAxialRot_rotI.toIsSpin1Rot
  · exact isAxialRot_rotZ.toIsSpin1Rot
  · exact isAxialRot_rotF.toIsSpin1Rot
  · exact isAxialRot_rot6_2.toIsSpin1Rot

/-- Table of `(n = 4..nMax, seam = 0..3)` rational boxes at one anchor and one temperature `b`. -/
abbrev AnchorTable := List (List AnchorEntry)

def getEntry (tbl : AnchorTable) (n : ℕ) (g : Fin 4) : AnchorEntry :=
  (tbl.getD (n - 4) []).getD g.val ⟨0, 0, 0, 0⟩

/-- Exact rational affine lower/upper endpoint pair `((l0, u0), (l1, u1))` at `tLo, tHi`
matching `19_replay_manifest_exact_q.py` bit-for-bit! -/
def affineEntryBounds (p0 p1 a1Eff tLo tHi : ℚ) (b n : ℕ) (e0 e1 : AnchorEntry) (side : Nat) :
    (ℚ × ℚ) × (ℚ × ℚ) :=
  let dp : ℚ := p1 - p0
  let u0 : ℚ := (1 - tLo) * e0.zHi + tLo * e1.zHi
  let u1 : ℚ := (1 - tHi) * e0.zHi + tHi * e1.zHi
  let (l0, l1) : ℚ × ℚ :=
    if side = 0 then
      let c0 := 1 - tLo * (b : ℚ) * dp * a1Eff * (n : ℚ)
      let c1 := 1 - tHi * (b : ℚ) * dp * a1Eff * (n : ℚ)
      if 0 ≤ c0 ∧ 0 ≤ c1 then
        (c0 * e0.zLo - tLo * (b : ℚ) * dp * e0.wHi,
         c1 * e0.zLo - tHi * (b : ℚ) * dp * e0.wHi)
      else (0, 0)
    else if side = 1 then
      let c0 := 1 + (1 - tLo) * (b : ℚ) * dp * a1Eff * (n : ℚ)
      let c1 := 1 + (1 - tHi) * (b : ℚ) * dp * a1Eff * (n : ℚ)
      if 0 ≤ c0 ∧ 0 ≤ c1 then
        (c0 * e1.zLo + (1 - tLo) * (b : ℚ) * dp * e1.wLo,
         c1 * e1.zLo + (1 - tHi) * (b : ℚ) * dp * e1.wLo)
      else if c0 ≤ 0 ∧ c1 ≤ 0 then
        (c0 * e1.zHi + (1 - tLo) * (b : ℚ) * dp * e1.wLo,
         c1 * e1.zHi + (1 - tHi) * (b : ℚ) * dp * e1.wLo)
      else
        let cmin := min 0 (min c0 c1)
        let err := cmin * (e1.zHi - e1.zLo)
        (c0 * e1.zLo + err + (1 - tLo) * (b : ℚ) * dp * e1.wLo,
         c1 * e1.zLo + err + (1 - tHi) * (b : ℚ) * dp * e1.wLo)
    else (0, 0)
  ((l0, u0), (l1, u1))

/-- Exact octahedral 4-sector character inverse matrix `(wI, wZ, wF, wC)` matching
`ladder_O_four_sector_moments` (recombined multiplicities `1, 4, 5, 3`)! -/
def oct4Weight (sec : Fin 4) (g : Fin 4) : ℚ :=
  match sec, g with
  | 0, 0 => 1 / 24 | 0, 1 =>  9 / 24 | 0, 2 =>  6 / 24 | 0, 3 =>  8 / 24
  | 1, 0 => 1 / 24 | 1, 1 => -3 / 24 | 1, 2 => -6 / 24 | 1, 3 =>  8 / 24
  | 2, 0 => 2 / 24 | 2, 1 =>  6 / 24 | 2, 2 =>  0      | 2, 3 => -8 / 24
  | 3, 0 => 3 / 24 | 3, 1 => -9 / 24 | 3, 2 =>  6 / 24 | 3, 3 =>  0

/-- Affine lower/upper moment bounds on sector `sec`, degree `d ∈ [4..nMax]`. -/
def sectorAffineBounds (p0 p1 a1Eff tLo tHi : ℚ) (b nMax : ℕ)
    (tbl0 tbl1 : AnchorTable) (side : Nat) (sec : Fin 4) (d : ℕ) :
    (ℚ × ℚ) × (ℚ × ℚ) :=
  if d < 4 ∨ nMax < d then ((0, 0), (0, 0))
  else
    let step (acc : (ℚ × ℚ) × (ℚ × ℚ)) (g : Fin 4) : (ℚ × ℚ) × (ℚ × ℚ) :=
      let w := oct4Weight sec g
      let ((l0, u0), (l1, u1)) := affineEntryBounds p0 p1 a1Eff tLo tHi b d
        (getEntry tbl0 d g) (getEntry tbl1 d g) side
      if 0 ≤ w then
        ((acc.1.1 + w * l0, acc.1.2 + w * u0), (acc.2.1 + w * l1, acc.2.2 + w * u1))
      else
        ((acc.1.1 + w * u0, acc.1.2 + w * l0), (acc.2.1 + w * u1, acc.2.2 + w * l1))
    List.foldl step ((0, 0), (0, 0)) [0, 1, 2, 3]

/-- Degree-`nMax` (`≤ 14`) filter polynomial `F(x) = x^4 * (∑ q_i x^i)^2` evaluated via `filterPoly14`
(whose terms above `4 + 2*(q.length - 1)` are identically `0`!). -/
def filterNAffineUpper (p0 p1 a1Eff tLo tHi : ℚ) (b nMax : ℕ)
    (tbl0 tbl1 : AnchorTable) (side : Nat) (sec : Fin 4) (coeffs : List ℤ) : ℚ × ℚ :=
  (List.range (nMax + 1)).foldl (fun acc d =>
    let c : ℤ := coeffs.getD d 0
    if c = 0 then acc
    else
      let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec d
      if 0 ≤ c then
        (acc.1 + (c : ℚ) * mh0, acc.2 + (c : ℚ) * mh1)
      else
        (acc.1 + (c : ℚ) * ml0, acc.2 + (c : ℚ) * ml1)) (0, 0)

/-- Integer Taylor coefficients of `qd^nMax * F(sign * (p / qd + y))` in `y` (`j = 0..nMax`). -/
def shiftedFilterNInt (nMax : ℕ) (coeffs : List ℤ) (sign p qd : ℤ) (j : ℕ) : ℤ :=
  (List.range (nMax + 1)).foldl (fun acc d =>
    if d < j then acc
    else
      let cd : ℤ := coeffs.getD d 0
      acc + cd * (sign ^ d) * (Nat.choose d j : ℤ) * (p ^ (d - j)) * (qd ^ (nMax - d))) 0

/-- Pure-kernel Boolean verifier for one affine degree-`nMax` ray `(sign, cap, q)` on `[tLo, tHi]`. -/
def checkRayNAffine (p0 p1 a1Eff tLo tHi : ℚ) (b nMax : ℕ)
    (tbl0 tbl1 : AnchorTable) (side : Nat) (sec : Fin 4)
    (ray : ℤ × ℚ × List ℤ) : Bool :=
  let (sign, cap, q) := ray
  let coeffs := filterPoly14 q
  let (B0, B1) := filterNAffineUpper p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec coeffs
  let p : ℤ := cap.num
  let qd : ℤ := (cap.den : ℤ)
  let c0 : ℤ := shiftedFilterNInt nMax coeffs sign p qd 0
  decide (0 < cap) &&
  decide (sign = 1 ∨ sign = -1) &&
  decide (1 ≤ q.length) &&
  decide (4 + 2 * (q.length - 1) ≤ nMax) &&
  decide (nMax ≤ 14) &&
  decide (B0.num * qd ^ nMax < c0 * (B0.den : ℤ)) &&
  decide (B1.num * qd ^ nMax < c0 * (B1.den : ℤ)) &&
  (List.range nMax).all (fun j => decide (0 ≤ shiftedFilterNInt nMax coeffs sign p qd (j + 1)))

def sectorMassN (p0 p1 a1Eff tLo tHi : ℚ) (b nMax : ℕ)
    (tbl0 tbl1 : AnchorTable) (side : Nat) (sec : Fin 4) : ℚ :=
  let ((_, mh0), (_, mh1)) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec nMax
  max mh0 mh1

/-! ## Section 3: Soundness of Affine Sandwich & Variable-Degree Polynomial Filter -/

private lemma filterPoly14_zero_hi (q : List ℤ) {nMax : ℕ} (hqlen : 1 ≤ q.length)
    (hdeg : 4 + 2 * (q.length - 1) ≤ nMax) (hn14 : nMax ≤ 14) (d : ℕ) (hd : nMax < d) :
    (filterPoly14 q).getD d 0 = 0 := by
  unfold filterPoly14
  by_cases hd15 : d < 15
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd15]
    simp only [Option.map_some, Option.getD_some]
    have hfold_const : ∀ (L : List ℕ) (f : ℤ → ℕ → ℤ) (acc : ℤ),
        (∀ a x, x ∈ L → f a x = a) → L.foldl f acc = acc := by
      intro L f; induction L with
      | nil => intro acc _; rfl
      | cons x xs ih =>
        intro acc hall
        rw [List.foldl_cons, hall acc x (List.mem_cons_self ..)]
        exact ih acc fun a y hy => hall a y (List.mem_cons_of_mem _ hy)
    refine hfold_const (List.range q.length) _ 0 fun acc i hi => ?_
    refine hfold_const (List.range q.length) _ acc fun acc2 j hj => ?_
    have hi_lt : i < q.length := List.mem_range.mp hi
    have hj_lt : j < q.length := List.mem_range.mp hj
    have hne : i + j + 4 ≠ d := by omega
    simp [hne]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

private lemma shiftedFilterNInt_eval_eq (nMax : ℕ) (coeffs : List ℤ) (sign : ℤ)
    (cap : ℚ) (y : ℝ) :
    (cap.den : ℝ) ^ nMax * ∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val =
      ∑ j : Fin (nMax + 1), (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) j.val : ℝ) *
        ((cap.den : ℝ) * y) ^ j.val := by
  have hfold_sum : ∀ (m : ℕ) (f : ℕ → ℤ),
      (List.range m).foldl (fun acc d => acc + f d) 0 = ∑ d ∈ Finset.range m, f d := by
    intro m f
    suffices ∀ init : ℤ, (List.range m).foldl (fun acc d => acc + f d) init = init + ∑ d ∈ Finset.range m, f d by
      simpa using this 0
    induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]; ring
  have hshift_eq : ∀ j : ℕ, (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) j : ℝ) =
      ∑ d : Fin (nMax + 1), if j ≤ d.val then
        (coeffs.getD d.val 0 : ℝ) * (sign : ℝ) ^ d.val * (Nat.choose d.val j : ℝ) *
          (cap.num : ℝ) ^ (d.val - j) * (cap.den : ℝ) ^ (nMax - d.val)
      else 0 := fun j => by
    unfold shiftedFilterNInt
    have heq : (fun acc d => if d < j then acc else acc + coeffs.getD d 0 * sign ^ d * (Nat.choose d j : ℤ) * cap.num ^ (d - j) * (cap.den : ℤ) ^ (nMax - d)) =
        (fun acc d => acc + if j ≤ d then coeffs.getD d 0 * sign ^ d * (Nat.choose d j : ℤ) * cap.num ^ (d - j) * (cap.den : ℤ) ^ (nMax - d) else 0) := by
      funext acc d; by_cases h : d < j
      · have h' : ¬ j ≤ d := by omega
        simp [h, h']
      · have h' : j ≤ d := by omega
        simp [h, h']
    rw [heq, hfold_sum, Int.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> push_cast <;> rfl
  simp_rw [hshift_eq, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hq_ne : (cap.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr cap.pos.ne'
  have hcap_q : (cap.den : ℝ) * (cap : ℝ) = (cap.num : ℝ) := by
    rw [Rat.cast_def]; field_simp [hq_ne]
  have hpow_split : (cap.den : ℝ) ^ nMax * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val =
      (cap.den : ℝ) ^ (nMax - d.val) * (sign : ℝ) ^ d.val * ((cap.num : ℝ) + (cap.den : ℝ) * y) ^ d.val := by
    have hdle : d.val ≤ nMax := by omega
    have hsplit : (cap.den : ℝ) ^ nMax = (cap.den : ℝ) ^ (nMax - d.val) * (cap.den : ℝ) ^ d.val := by
      rw [← pow_add, Nat.sub_add_cancel hdle]
    rw [hsplit, mul_pow]
    calc (cap.den : ℝ) ^ (nMax - d.val) * (cap.den : ℝ) ^ d.val * ((sign : ℝ) ^ d.val * ((cap : ℝ) + y) ^ d.val)
        = (cap.den : ℝ) ^ (nMax - d.val) * (sign : ℝ) ^ d.val * ((cap.den : ℝ) * ((cap : ℝ) + y)) ^ d.val := by
          rw [mul_pow]; ring
      _ = (cap.den : ℝ) ^ (nMax - d.val) * (sign : ℝ) ^ d.val * ((cap.num : ℝ) + (cap.den : ℝ) * y) ^ d.val := by
          rw [mul_add, hcap_q]
  rw [← mul_assoc, mul_comm ((cap.den : ℝ) ^ nMax), mul_assoc, hpow_split]
  have hbin : ((cap.num : ℝ) + (cap.den : ℝ) * y) ^ d.val =
      ∑ j : Fin (nMax + 1), if j.val ≤ d.val then
        (Nat.choose d.val j.val : ℝ) * (cap.num : ℝ) ^ (d.val - j.val) * ((cap.den : ℝ) * y) ^ j.val
      else 0 := by
    rw [add_comm (cap.num : ℝ), add_pow]
    have hsum_range : ∑ j : Fin (nMax + 1), (if j.val ≤ d.val then
          (Nat.choose d.val j.val : ℝ) * (cap.num : ℝ) ^ (d.val - j.val) * ((cap.den : ℝ) * y) ^ j.val
        else 0) =
        ∑ j ∈ Finset.range (d.val + 1),
          (Nat.choose d.val j : ℝ) * (cap.num : ℝ) ^ (d.val - j) * ((cap.den : ℝ) * y) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ d.val then
          (Nat.choose d.val j : ℝ) * (cap.num : ℝ) ^ (d.val - j) * ((cap.den : ℝ) * y) ^ j
        else 0) (nMax + 1)]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : d.val + 1 ≤ nMax + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (by have := Finset.mem_range.mp hj; omega)]
      · intro j _ hj; rw [if_neg (by simp only [Finset.mem_range] at hj; omega)]
    rw [hsum_range]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hbin, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

set_option maxHeartbeats 800000 in
/-- Unified affine-sandwich soundness for BOTH Sub-band B (`isLam = false`, `Jp` varying, `W = Z_V_trip`,
`a1Eff = a1 - 3/4`) AND Sub-band A (`isLam = true`, `Jl = λ` varying, `W = Z_H_leg`, `a1Eff = a1`)! -/
theorem Z_ladder_affine_sandwich (isLam : Bool) (n : ℕ) (hn : 4 ≤ n) (p0 p1 a0 a1 tLo tHi : ℚ)
    (hp01 : p0 < p1) (htLo0 : 0 ≤ tLo) (htLoHi : tLo < tHi) (htHi1 : tHi ≤ 1)
    (b : ℕ) (g : Fin 4) (e0 e1 : AnchorEntry) (side : Nat)
    (hZ0_lo : (e0.zLo : ℝ) ≤ Z_ladder n (by omega) (if isLam then 1 else (p0 : ℝ)) (if isLam then (p0 : ℝ) else 1) ((a0 + a1 * p0 : ℚ) : ℝ) (seamMatOct g) (b : ℝ))
    (hZ0_hi : Z_ladder n (by omega) (if isLam then 1 else (p0 : ℝ)) (if isLam then (p0 : ℝ) else 1) ((a0 + a1 * p0 : ℚ) : ℝ) (seamMatOct g) (b : ℝ) ≤ (e0.zHi : ℝ))
    (hW0_hi : (if isLam then Z_H_leg n (by omega) 1 (p0 : ℝ) ((a0 + a1 * p0 : ℚ) : ℝ) (seamMatOct g) (b : ℝ)
               else Z_V_trip n (by omega) (p0 : ℝ) 1 ((a0 + a1 * p0 : ℚ) : ℝ) (seamMatOct g) (b : ℝ)) ≤ (e0.wHi : ℝ))
    (hZ1_lo : (e1.zLo : ℝ) ≤ Z_ladder n (by omega) (if isLam then 1 else (p1 : ℝ)) (if isLam then (p1 : ℝ) else 1) ((a0 + a1 * p1 : ℚ) : ℝ) (seamMatOct g) (b : ℝ))
    (hZ1_hi : Z_ladder n (by omega) (if isLam then 1 else (p1 : ℝ)) (if isLam then (p1 : ℝ) else 1) ((a0 + a1 * p1 : ℚ) : ℝ) (seamMatOct g) (b : ℝ) ≤ (e1.zHi : ℝ))
    (hW1_lo : (e1.wLo : ℝ) ≤ (if isLam then Z_H_leg n (by omega) 1 (p1 : ℝ) ((a0 + a1 * p1 : ℚ) : ℝ) (seamMatOct g) (b : ℝ)
               else Z_V_trip n (by omega) (p1 : ℝ) 1 ((a0 + a1 * p1 : ℚ) : ℝ) (seamMatOct g) (b : ℝ)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let t : ℝ := (1 - s) * (tLo : ℝ) + s * (tHi : ℝ)
    let p : ℝ := (1 - t) * (p0 : ℝ) + t * (p1 : ℝ)
    let a1Eff : ℚ := if isLam then a1 else a1 - 3 / 4
    let ((l0, u0), (l1, u1)) := affineEntryBounds p0 p1 a1Eff tLo tHi b n e0 e1 side
    (1 - s) * (l0 : ℝ) + s * (l1 : ℝ) ≤
        Z_ladder n (by omega) (if isLam then 1 else p) (if isLam then p else 1) ((a0 : ℝ) + (a1 : ℝ) * p) (seamMatOct g) (b : ℝ) ∧
      Z_ladder n (by omega) (if isLam then 1 else p) (if isLam then p else 1) ((a0 : ℝ) + (a1 : ℝ) * p) (seamMatOct g) (b : ℝ) ≤
        (1 - s) * (u0 : ℝ) + s * (u1 : ℝ) := by
  intro t p a1Eff
  have ht0 : 0 ≤ t := by
    have : (0 : ℝ) ≤ (tLo : ℝ) := by exact_mod_cast htLo0
    have : (tLo : ℝ) < (tHi : ℝ) := by exact_mod_cast htLoHi
    dsimp [t]; nlinarith
  have ht1 : t ≤ 1 := by
    have : (tHi : ℝ) ≤ 1 := by exact_mod_cast htHi1
    have : (tLo : ℝ) < (tHi : ℝ) := by exact_mod_cast htLoHi
    dsimp [t]; nlinarith
  have h1t : 0 ≤ 1 - t := by linarith
  have hp01R : (0 : ℝ) < (p1 : ℝ) - (p0 : ℝ) := by
    have : (p0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp01
    linarith
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  -- Abstract out the unified `(Z_at, W_at)` family satisfying chord convexity and lower tangent!
  let Zf : ℝ → ℝ := fun q => Z_ladder n (by omega) (if isLam then 1 else q) (if isLam then q else 1) ((a0 : ℝ) + (a1 : ℝ) * q) (seamMatOct g) (b : ℝ)
  let Wf : ℝ → ℝ := fun q => if isLam then Z_H_leg n (by omega) 1 q ((a0 : ℝ) + (a1 : ℝ) * q) (seamMatOct g) (b : ℝ)
                             else Z_V_trip n (by omega) q 1 ((a0 : ℝ) + (a1 : ℝ) * q) (seamMatOct g) (b : ℝ)
  have hZ_chord : Zf p ≤ (1 - t) * Zf (p0 : ℝ) + t * Zf (p1 : ℝ) := by
    cases isLam
    · simpa only [Zf, Bool.false_eq_true, ↓reduceIte] using Z_ladder_Jp_chord_le n (by omega) (a0 : ℝ) (a1 : ℝ) (p0 : ℝ) (p1 : ℝ) t ht0 ht1 (seamMatOct g) (b : ℝ)
    · simpa only [Zf, ↓reduceIte] using Z_ladder_lam_chord_le n (by omega) (a0 : ℝ) (a1 : ℝ) (p0 : ℝ) (p1 : ℝ) t ht0 ht1 (isSpin1Rot_seamMatOct g) (b : ℝ)
  have hZ_tan : ∀ q0 q : ℝ, Zf q0 - (b : ℝ) * (q - q0) * (Wf q0 + (a1Eff : ℝ) * (n : ℝ) * Zf q0) ≤ Zf q := fun q0 q => by
    cases isLam
    · have h := Z_ladder_Jp_lower_tangent n (by omega) (a0 : ℝ) (a1 : ℝ) q0 q (seamMatOct g) (b : ℝ)
      simp only [Zf, Wf, a1Eff, Bool.false_eq_true, ↓reduceIte] at h ⊢
      push_cast; exact h
    · have h := Z_ladder_lam_lower_tangent n (by omega) (a0 : ℝ) (a1 : ℝ) q0 q (isSpin1Rot_seamMatOct g) (b : ℝ)
      simp only [Zf, Wf, a1Eff, ↓reduceIte] at h ⊢
      exact h
  have hZ_pos : 0 < Zf p := Z_ladder_pos n (by omega) _ _ _ (seamMatOct g) (b : ℝ)
  have hZ0_lo' : (e0.zLo : ℝ) ≤ Zf (p0 : ℝ) := by simpa only [Zf, Rat.cast_add, Rat.cast_mul] using hZ0_lo
  have hZ0_hi' : Zf (p0 : ℝ) ≤ (e0.zHi : ℝ) := by simpa only [Zf, Rat.cast_add, Rat.cast_mul] using hZ0_hi
  have hW0_hi' : Wf (p0 : ℝ) ≤ (e0.wHi : ℝ) := by cases isLam <;> simpa only [Wf, Rat.cast_add, Rat.cast_mul] using hW0_hi
  have hZ1_lo' : (e1.zLo : ℝ) ≤ Zf (p1 : ℝ) := by simpa only [Zf, Rat.cast_add, Rat.cast_mul] using hZ1_lo
  have hZ1_hi' : Zf (p1 : ℝ) ≤ (e1.zHi : ℝ) := by simpa only [Zf, Rat.cast_add, Rat.cast_mul] using hZ1_hi
  have hW1_lo' : (e1.wLo : ℝ) ≤ Wf (p1 : ℝ) := by cases isLam <;> simpa only [Wf, Rat.cast_add, Rat.cast_mul] using hW1_lo
  have hU : Zf p ≤ (1 - s) * (((1 - tLo) * e0.zHi + tLo * e1.zHi : ℚ) : ℝ) +
      s * (((1 - tHi) * e0.zHi + tHi * e1.zHi : ℚ) : ℝ) := by
    have hcomb : (1 - t) * Zf (p0 : ℝ) + t * Zf (p1 : ℝ) ≤ (1 - t) * (e0.zHi : ℝ) + t * (e1.zHi : ℝ) := by nlinarith
    have haff : (1 - t) * (e0.zHi : ℝ) + t * (e1.zHi : ℝ) =
        (1 - s) * (((1 - tLo) * e0.zHi + tLo * e1.zHi : ℚ) : ℝ) +
        s * (((1 - tHi) * e0.zHi + tHi * e1.zHi : ℚ) : ℝ) := by dsimp [t]; push_cast; ring
    linarith
  unfold affineEntryBounds; dsimp only
  refine ⟨?_, hU⟩
  by_cases hs_zero : side = 0
  · simp only [hs_zero, ↓reduceIte]
    by_cases hc : 0 ≤ 1 - tLo * (b : ℚ) * (p1 - p0) * a1Eff * (n : ℚ) ∧
        0 ≤ 1 - tHi * (b : ℚ) * (p1 - p0) * a1Eff * (n : ℚ)
    · simp only [hc, ↓reduceIte]
      have htan := hZ_tan (p0 : ℝ) p
      have hsub : p - (p0 : ℝ) = t * ((p1 : ℝ) - (p0 : ℝ)) := by dsimp [p]; ring
      rw [hsub] at htan
      have hc0R : 0 ≤ 1 - (tLo : ℝ) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) := by exact_mod_cast hc.1
      have hc1R : 0 ≤ 1 - (tHi : ℝ) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) := by exact_mod_cast hc.2
      have hct : 0 ≤ 1 - t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) := by
        have heq : 1 - t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) =
            (1 - s) * (1 - (tLo : ℝ) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) +
            s * (1 - (tHi : ℝ) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) := by dsimp [t]; ring
        rw [heq]; nlinarith
      have htb : 0 ≤ t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) := by positivity
      have hlin : (1 - t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (e0.zLo : ℝ) -
          t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (e0.wHi : ℝ) ≤
          Zf (p0 : ℝ) - (b : ℝ) * (t * ((p1 : ℝ) - (p0 : ℝ))) * (Wf (p0 : ℝ) + (a1Eff : ℝ) * (n : ℝ) * Zf (p0 : ℝ)) := by
        nlinarith
      change (1 - s) * (((1 - tLo * ↑b * (p1 - p0) * a1Eff * ↑n) * e0.zLo - tLo * ↑b * (p1 - p0) * e0.wHi : ℚ) : ℝ) +
          s * (((1 - tHi * ↑b * (p1 - p0) * a1Eff * ↑n) * e0.zLo - tHi * ↑b * (p1 - p0) * e0.wHi : ℚ) : ℝ) ≤ Zf p
      have haff : (1 - s) * (((1 - tLo * ↑b * (p1 - p0) * a1Eff * ↑n) * e0.zLo - tLo * ↑b * (p1 - p0) * e0.wHi : ℚ) : ℝ) +
          s * (((1 - tHi * ↑b * (p1 - p0) * a1Eff * ↑n) * e0.zLo - tHi * ↑b * (p1 - p0) * e0.wHi : ℚ) : ℝ) =
          (1 - t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (e0.zLo : ℝ) -
          t * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (e0.wHi : ℝ) := by dsimp [t]; push_cast; ring
      linarith
    · simp only [hc, ↓reduceIte]
      change (1 - s) * ((0 : ℚ) : ℝ) + s * ((0 : ℚ) : ℝ) ≤ Zf p; push_cast; linarith
  · simp only [hs_zero, ↓reduceIte]
    by_cases hs_one : side = 1
    · simp only [hs_one, ↓reduceIte]
      have htan := hZ_tan (p1 : ℝ) p
      have hsub : p - (p1 : ℝ) = -(1 - t) * ((p1 : ℝ) - (p0 : ℝ)) := by dsimp [p]; ring
      rw [hsub] at htan
      have h1tb : 0 ≤ (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) := by positivity
      set c0R : ℝ := 1 + (1 - (tLo : ℝ)) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)
      set c1R : ℝ := 1 + (1 - (tHi : ℝ)) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)
      have hct_eq : 1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) = (1 - s) * c0R + s * c1R := by
        dsimp [t, c0R, c1R]; ring
      by_cases hcpos : 0 ≤ 1 + (1 - tLo) * (b : ℚ) * (p1 - p0) * a1Eff * (n : ℚ) ∧
          0 ≤ 1 + (1 - tHi) * (b : ℚ) * (p1 - p0) * a1Eff * (n : ℚ)
      · simp only [hcpos, ↓reduceIte]
        have hc0 : 0 ≤ c0R := by dsimp only [c0R]; exact_mod_cast hcpos.1
        have hc1 : 0 ≤ c1R := by dsimp only [c1R]; exact_mod_cast hcpos.2
        have hct : 0 ≤ 1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) := by
          rw [hct_eq]; nlinarith only [hc0, hc1, hs0, hs1]
        have hm1 := mul_le_mul_of_nonneg_left hZ1_lo' hct
        have hm2 := mul_le_mul_of_nonneg_left hW1_lo' h1tb
        have hrhs : Zf (p1 : ℝ) - (b : ℝ) * (-(1 - t) * ((p1 : ℝ) - (p0 : ℝ))) * (Wf (p1 : ℝ) + (a1Eff : ℝ) * (n : ℝ) * Zf (p1 : ℝ)) =
            (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * Zf (p1 : ℝ) +
            (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * Wf (p1 : ℝ) := by ring
        change (1 - s) * (((1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo + (1 - tLo) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) +
            s * (((1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo + (1 - tHi) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) ≤ Zf p
        have haff : (1 - s) * (((1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo + (1 - tLo) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) +
            s * (((1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo + (1 - tHi) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) =
            (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
            (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (e1.wLo : ℝ) := by dsimp [t]; push_cast; ring
        linarith only [htan, hrhs, hm1, hm2, haff]
      · simp only [hcpos, ↓reduceIte]
        by_cases hcneg : 1 + (1 - tLo) * (b : ℚ) * (p1 - p0) * a1Eff * (n : ℚ) ≤ 0 ∧
            1 + (1 - tHi) * (b : ℚ) * (p1 - p0) * a1Eff * (n : ℚ) ≤ 0
        · simp only [hcneg, ↓reduceIte]
          have hc0 : c0R ≤ 0 := by dsimp only [c0R]; exact_mod_cast hcneg.1
          have hc1 : c1R ≤ 0 := by dsimp only [c1R]; exact_mod_cast hcneg.2
          have hct : 1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) ≤ 0 := by
            rw [hct_eq]; nlinarith only [hc0, hc1, hs0, hs1]
          have hm1 := mul_le_mul_of_nonpos_left hZ1_hi' hct
          have hm2 := mul_le_mul_of_nonneg_left hW1_lo' h1tb
          have hrhs : Zf (p1 : ℝ) - (b : ℝ) * (-(1 - t) * ((p1 : ℝ) - (p0 : ℝ))) * (Wf (p1 : ℝ) + (a1Eff : ℝ) * (n : ℝ) * Zf (p1 : ℝ)) =
              (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * Zf (p1 : ℝ) +
              (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * Wf (p1 : ℝ) := by ring
          change (1 - s) * (((1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zHi + (1 - tLo) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) +
              s * (((1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zHi + (1 - tHi) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) ≤ Zf p
          have haff : (1 - s) * (((1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zHi + (1 - tLo) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) +
              s * (((1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zHi + (1 - tHi) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) =
              (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (e1.zHi : ℝ) +
              (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (e1.wLo : ℝ) := by dsimp [t]; push_cast; ring
          linarith only [htan, hrhs, hm1, hm2, haff]
        · simp only [hcneg, ↓reduceIte]
          set cminR : ℝ := min 0 (min c0R c1R)
          have hcmin_le_0 : cminR ≤ 0 := min_le_left _ _
          have hcmin_le_ct : cminR ≤ 1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ) := by
            rw [hct_eq]
            have h0 : cminR ≤ c0R := le_trans (min_le_right _ _) (min_le_left _ _)
            have h1 : cminR ≤ c1R := le_trans (min_le_right _ _) (min_le_right _ _)
            nlinarith only [h0, h1, hs0, hs1]
          have hdz0 : 0 ≤ Zf (p1 : ℝ) - (e1.zLo : ℝ) := by linarith only [hZ1_lo']
          have hdz1 : Zf (p1 : ℝ) - (e1.zLo : ℝ) ≤ (e1.zHi : ℝ) - (e1.zLo : ℝ) := by linarith only [hZ1_hi']
          have hcross : cminR * ((e1.zHi : ℝ) - (e1.zLo : ℝ)) ≤
              (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (Zf (p1 : ℝ) - (e1.zLo : ℝ)) :=
            (mul_le_mul_of_nonpos_left hdz1 hcmin_le_0).trans (mul_le_mul_of_nonneg_right hcmin_le_ct hdz0)
          have hm2 := mul_le_mul_of_nonneg_left hW1_lo' h1tb
          have hrhs : Zf (p1 : ℝ) - (b : ℝ) * (-(1 - t) * ((p1 : ℝ) - (p0 : ℝ))) * (Wf (p1 : ℝ) + (a1Eff : ℝ) * (n : ℝ) * Zf (p1 : ℝ)) =
              (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
              (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (Zf (p1 : ℝ) - (e1.zLo : ℝ)) +
              (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * Wf (p1 : ℝ) := by ring
          change (1 - s) * (((1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo +
                min 0 (min (1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) (1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n)) * (e1.zHi - e1.zLo) +
                (1 - tLo) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) +
              s * (((1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo +
                min 0 (min (1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) (1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n)) * (e1.zHi - e1.zLo) +
                (1 - tHi) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) ≤ Zf p
          have haff : (1 - s) * (((1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo +
                min 0 (min (1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) (1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n)) * (e1.zHi - e1.zLo) +
                (1 - tLo) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) +
              s * (((1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n) * e1.zLo +
                min 0 (min (1 + (1 - tLo) * ↑b * (p1 - p0) * a1Eff * ↑n) (1 + (1 - tHi) * ↑b * (p1 - p0) * a1Eff * ↑n)) * (e1.zHi - e1.zLo) +
                (1 - tHi) * ↑b * (p1 - p0) * e1.wLo : ℚ) : ℝ) =
              (1 + (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (a1Eff : ℝ) * (n : ℝ)) * (e1.zLo : ℝ) +
              cminR * ((e1.zHi : ℝ) - (e1.zLo : ℝ)) +
              (1 - t) * (b : ℝ) * ((p1 : ℝ) - (p0 : ℝ)) * (e1.wLo : ℝ) := by dsimp [t, cminR, c0R, c1R]; push_cast; ring
          linarith only [htan, hrhs, hcross, hm2, haff]
    · simp only [hs_one, ↓reduceIte]; change (1 - s) * ((0 : ℚ) : ℝ) + s * ((0 : ℚ) : ℝ) ≤ Zf p; push_cast; linarith

lemma sector_affine_sandwich (p0 p1 a1Eff tLo tHi : ℚ) (b nMax d : ℕ) (hd4 : 4 ≤ d) (hdMax : d ≤ nMax)
    (tbl0 tbl1 : AnchorTable) (side : Nat) (sec : Fin 4)
    (Zval : Fin 4 → ℝ) (Mval : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hZ : ∀ g : Fin 4,
      let ((l0, u0), (l1, u1)) := affineEntryBounds p0 p1 a1Eff tLo tHi b d (getEntry tbl0 d g) (getEntry tbl1 d g) side
      (1 - s) * (l0 : ℝ) + s * (l1 : ℝ) ≤ Zval g ∧ Zval g ≤ (1 - s) * (u0 : ℝ) + s * (u1 : ℝ))
    (hM_eq : Mval = ∑ g : Fin 4, (oct4Weight sec g : ℝ) * Zval g) :
    let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec d
    (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ Mval ∧ Mval ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ) := by
  unfold sectorAffineBounds
  have hnot : ¬ (d < 4 ∨ nMax < d) := by omega
  simp only [hnot, ↓reduceIte]
  rw [hM_eq, Fin.sum_univ_four]
  have hstep : ∀ (g : Fin 4),
      let w := oct4Weight sec g
      let ((l0, u0), (l1, u1)) := affineEntryBounds p0 p1 a1Eff tLo tHi b d (getEntry tbl0 d g) (getEntry tbl1 d g) side
      (1 - s) * ((if 0 ≤ w then w * l0 else w * u0 : ℚ) : ℝ) +
        s * ((if 0 ≤ w then w * l1 else w * u1 : ℚ) : ℝ) ≤ (w : ℝ) * Zval g ∧
      (w : ℝ) * Zval g ≤
        (1 - s) * ((if 0 ≤ w then w * u0 else w * l0 : ℚ) : ℝ) +
        s * ((if 0 ≤ w then w * u1 else w * l1 : ℚ) : ℝ) := fun g => by
    have hg := hZ g; dsimp only at hg ⊢
    split_ifs with hw
    · have hwR : (0 : ℝ) ≤ (oct4Weight sec g : ℝ) := by exact_mod_cast hw
      push_cast; constructor <;> nlinarith
    · have hwR : (oct4Weight sec g : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hw).le
      push_cast; constructor <;> nlinarith
  have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
  dsimp only [List.foldl]
  by_cases hw0 : 0 ≤ oct4Weight sec 0 <;> by_cases hw1 : 0 ≤ oct4Weight sec 1 <;>
  by_cases hw2 : 0 ≤ oct4Weight sec 2 <;> by_cases hw3 : 0 ≤ oct4Weight sec 3 <;>
  · simp only [hw0, hw1, hw2, hw3, ↓reduceIte] at h0 h1 h2 h3 ⊢
    push_cast at h0 h1 h2 h3 ⊢
    exact ⟨by linarith only [h0.1, h1.1, h2.1, h3.1], by linarith only [h0.2, h1.2, h2.2, h3.2]⟩

set_option maxHeartbeats 600000 in
theorem polynomial_filterN_affine_tsum {ι : Type*} (lam : ι → ℝ)
    (p0 p1 a1Eff tLo tHi : ℚ) (b nMax : ℕ)
    (tbl0 tbl1 : AnchorTable) (side : Nat) (sec : Fin 4)
    (ray : ℤ × ℚ × List ℤ) (hcheck : checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec ray = true)
    (hsumm : ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam i| ^ n))
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hmom : ∀ n : ℕ, 4 ≤ n → n ≤ nMax →
      let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec n
      (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam i ^ n) ∧
        (∑' i, lam i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ)) :
    ∀ i : ι, (ray.1 : ℝ) * lam i < (ray.2.1 : ℝ) := by
  rcases ray with ⟨sign, cap, q⟩
  dsimp [checkRayNAffine] at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hcap_pos, hsign_pm⟩, hq_pos⟩, hq_deg⟩, hn14⟩, hB0_lt⟩, hB1_lt⟩, hall⟩
  have hq6 : q.length ≤ 6 := by omega
  set coeffs := filterPoly14 q
  set Bpair := filterNAffineUpper p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec coeffs
  set B0 := Bpair.1; set B1 := Bpair.2
  set Bs : ℝ := (1 - s) * (B0 : ℝ) + s * (B1 : ℝ)
  have hF_nn : ∀ x : ℝ, 0 ≤ ∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * x ^ d.val := fun x => by
    have heq : ∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * x ^ d.val =
        ∑ d : Fin 15, (coeffs.getD d.val 0 : ℝ) * x ^ d.val := by
      rw [Fin.sum_univ_eq_sum_range (fun d => (coeffs.getD d 0 : ℝ) * x ^ d),
          Fin.sum_univ_eq_sum_range (fun d => (coeffs.getD d 0 : ℝ) * x ^ d)]
      refine Finset.sum_subset (Finset.range_mono (by omega : nMax + 1 ≤ 15)) fun d _ hd => ?_
      have hgt : nMax < d := by simp only [Finset.mem_range] at hd; omega
      have h0 := filterPoly14_zero_hi q hq_pos hq_deg hn14 d hgt
      dsimp only [coeffs]; rw [h0]; simp
    rw [heq, filterPoly14_eval_eq q hq6 x]; positivity
  have hB0_lt_c0 : (cap.den : ℝ) ^ nMax * (B0 : ℝ) < (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
    have hden : (0 : ℝ) < (B0.den : ℝ) := Nat.cast_pos.mpr B0.pos
    have hR : (B0.num : ℝ) * (cap.den : ℝ) ^ nMax < (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) * (B0.den : ℝ) := by
      exact_mod_cast hB0_lt
    rw [Rat.cast_def]
    have : (cap.den : ℝ) ^ nMax * ((B0.num : ℝ) / (B0.den : ℝ)) = ((B0.num : ℝ) * (cap.den : ℝ) ^ nMax) / (B0.den : ℝ) := by ring
    rw [this, div_lt_iff₀ hden]; exact hR
  have hB1_lt_c0 : (cap.den : ℝ) ^ nMax * (B1 : ℝ) < (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
    have hden : (0 : ℝ) < (B1.den : ℝ) := Nat.cast_pos.mpr B1.pos
    have hR : (B1.num : ℝ) * (cap.den : ℝ) ^ nMax < (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) * (B1.den : ℝ) := by
      exact_mod_cast hB1_lt
    rw [Rat.cast_def]
    have : (cap.den : ℝ) ^ nMax * ((B1.num : ℝ) / (B1.den : ℝ)) = ((B1.num : ℝ) * (cap.den : ℝ) ^ nMax) / (B1.den : ℝ) := by ring
    rw [this, div_lt_iff₀ hden]; exact hR
  have hBs_lt_c0 : (cap.den : ℝ) ^ nMax * Bs < (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) 0 : ℝ) := by
    have h1s : 0 ≤ 1 - s := by linarith only [hs1]
    set c0R : ℝ := (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) 0 : ℝ)
    have hmul : (1 - s) * ((cap.den : ℝ) ^ nMax * (B0 : ℝ)) + s * ((cap.den : ℝ) ^ nMax * (B1 : ℝ)) <
        (1 - s) * c0R + s * c0R := by
      by_cases hs_zero : s = 0
      · subst hs_zero; simpa using hB0_lt_c0
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        linarith only [mul_le_mul_of_nonneg_left hB0_lt_c0.le h1s, mul_lt_mul_of_pos_left hB1_lt_c0 hs_pos]
    have hlhs : (cap.den : ℝ) ^ nMax * Bs = (1 - s) * ((cap.den : ℝ) ^ nMax * (B0 : ℝ)) + s * ((cap.den : ℝ) ^ nMax * (B1 : ℝ)) := by
      dsimp [Bs]; ring
    have hrhs : (1 - s) * c0R + s * c0R = c0R := by ring
    linarith only [hmul, hlhs, hrhs]
  have hF_gt : ∀ x : ℝ, (cap : ℝ) ≤ (sign : ℝ) * x →
      Bs < ∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * x ^ d.val := fun x hx => by
    set y : ℝ := (sign : ℝ) * x - (cap : ℝ)
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have hx_eq : x = (sign : ℝ) * ((cap : ℝ) + y) := by
      rcases hsign_pm with rfl | rfl <;> (dsimp [y]; push_cast; ring)
    have hq_pos : (0 : ℝ) < (cap.den : ℝ) := Nat.cast_pos.mpr cap.pos
    have hqN_pos : (0 : ℝ) < (cap.den : ℝ) ^ nMax := pow_pos hq_pos nMax
    rw [hx_eq]
    suffices hmul : (cap.den : ℝ) ^ nMax * Bs <
        (cap.den : ℝ) ^ nMax * ∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * ((sign : ℝ) * ((cap : ℝ) + y)) ^ d.val by
      exact lt_of_mul_lt_mul_left hmul hqN_pos.le
    rw [shiftedFilterNInt_eval_eq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
    have htail_nn : 0 ≤ ∑ j : Fin nMax,
        (shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) (j.val + 1) : ℝ) * ((cap.den : ℝ) * y) ^ (j.val + 1) := by
      refine Finset.sum_nonneg fun j _ => ?_
      have hj_ok : (0 : ℤ) ≤ shiftedFilterNInt nMax coeffs sign cap.num (cap.den : ℤ) (j.val + 1) :=
        of_decide_eq_true (List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt))
      exact mul_nonneg (by exact_mod_cast hj_ok) (pow_nonneg (mul_nonneg hq_pos.le hy) _)
    linarith
  have hfold_pair : ∀ (m : ℕ) (f0 f1 : ℕ → ℚ),
      (List.range m).foldl (fun (acc : ℚ × ℚ) d => (acc.1 + f0 d, acc.2 + f1 d)) (0, 0) =
        (∑ d ∈ Finset.range m, f0 d, ∑ d ∈ Finset.range m, f1 d) := by
    intro m f0 f1
    suffices ∀ init : ℚ × ℚ, (List.range m).foldl (fun acc d => (acc.1 + f0 d, acc.2 + f1 d)) init =
        (init.1 + ∑ d ∈ Finset.range m, f0 d, init.2 + ∑ d ∈ Finset.range m, f1 d) by simpa using this (0, 0)
    induction m with
    | zero => intro init; simp
    | succ k ih =>
      intro init; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, Finset.sum_range_succ]; ext <;> ring
  let term0 : ℕ → ℚ := fun d =>
    let c := coeffs.getD d 0
    if c = 0 then 0 else let ((ml0, mh0), _) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec d
    if 0 ≤ c then (c : ℚ) * mh0 else (c : ℚ) * ml0
  let term1 : ℕ → ℚ := fun d =>
    let c := coeffs.getD d 0
    if c = 0 then 0 else let (_, (ml1, mh1)) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec d
    if 0 ≤ c then (c : ℚ) * mh1 else (c : ℚ) * ml1
  have hBpair_eq : Bpair = (∑ d ∈ Finset.range (nMax + 1), term0 d, ∑ d ∈ Finset.range (nMax + 1), term1 d) := by
    dsimp [Bpair, filterNAffineUpper]
    have heq : (fun (acc : ℚ × ℚ) d =>
        let c : ℤ := coeffs.getD d 0
        if c = 0 then acc
        else let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec d
          if 0 ≤ c then (acc.1 + (c : ℚ) * mh0, acc.2 + (c : ℚ) * mh1)
          else (acc.1 + (c : ℚ) * ml0, acc.2 + (c : ℚ) * ml1)) =
        (fun acc d => (acc.1 + term0 d, acc.2 + term1 d)) := by
      funext acc d; dsimp only [term0, term1]; split_ifs <;> simp
    rw [heq, hfold_pair]
  have hBs_eq : Bs = ∑ d : Fin (nMax + 1), ((1 - s) * (term0 d.val : ℝ) + s * (term1 d.val : ℝ)) := by
    dsimp [Bs, B0, B1]; rw [hBpair_eq]
    simp only [Rat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Fin.sum_univ_eq_sum_range (fun d => (1 - s) * (term0 d : ℝ) + s * (term1 d : ℝ)) (nMax + 1)).symm
  have hterm_summ : ∀ d : Fin (nMax + 1), Summable (fun i => (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) := fun d => by
    by_cases h0 : (coeffs.getD d.val 0 : ℝ) = 0
    · simp_rw [h0, zero_mul]; exact summable_zero
    · have hd4 : 4 ≤ d.val := by
        by_contra hlt; push Not at hlt; apply h0
        dsimp only [coeffs]
        have hd15 : d.val < 15 := by omega
        have := filterPoly14_zero_low q ⟨d.val, hd15⟩ hlt
        rw [this]; norm_num
      have habs : Summable (fun i => |lam i ^ d.val|) := by
        have h := hsumm d.val hd4
        have heq : (fun i => |lam i ^ d.val|) = (fun i => |lam i| ^ d.val) := funext fun i => abs_pow (lam i) d.val
        rw [heq]; exact h
      exact (Summable.of_abs habs).mul_left _
  have hF_summ : Summable (fun i => ∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) :=
    summable_sum fun d _ => hterm_summ d
  have htsum_le : ∑' i, (∑ d : Fin (nMax + 1), (coeffs.getD d.val 0 : ℝ) * lam i ^ d.val) ≤ Bs := by
    rw [hBs_eq, Summable.tsum_finsetSum fun d _ => hterm_summ d]
    simp_rw [tsum_mul_left]
    refine Finset.sum_le_sum fun d _ => ?_
    by_cases h0 : coeffs.getD d.val 0 = 0
    · dsimp only [term0, term1]; rw [h0]; simp
    · have hd4 : 4 ≤ d.val := by
        by_contra hlt; push Not at hlt; apply h0
        dsimp only [coeffs]; exact filterPoly14_zero_low q ⟨d.val, by omega⟩ hlt
      have hm := hmom d.val hd4 (by omega)
      rcases hp : sectorAffineBounds p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side sec d.val with ⟨⟨ml0, mh0⟩, ⟨ml1, mh1⟩⟩
      rw [hp] at hm
      dsimp only [term0, term1]; simp only [h0, ↓reduceIte, hp]
      split_ifs with hcpos
      · have hcR : (0 : ℝ) ≤ (coeffs.getD d.val 0 : ℝ) := by exact_mod_cast hcpos
        push_cast; nlinarith only [hm.2, hcR]
      · have hcR : (coeffs.getD d.val 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hcpos).le
        push_cast; nlinarith only [hm.1, hcR]
  intro i
  by_contra hge; push Not at hge
  have hsingle := hF_summ.le_tsum i (fun k _ => hF_nn (lam k))
  have hgt := hF_gt (lam i) hge
  linarith

/-! ## Section 4: Generic Coprime Temperature Transfer & Inductive Bootstrap Chain -/

private lemma finset_rpow_sum_le_gen {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ k ∈ s, 0 ≤ u k) {r : ℝ} (hr : 1 ≤ r) :
    ∑ k ∈ s, u k ^ r ≤ (∑ k ∈ s, u k) ^ r := by
  set S := ∑ k ∈ s, u k
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hu
  by_cases hS0 : S = 0
  · have hall0 : ∀ k ∈ s, u k = 0 := (Finset.sum_eq_zero_iff_of_nonneg hu).mp hS0
    have hr_pos : 0 < r := by linarith
    rw [hS0, Real.zero_rpow hr_pos.ne']
    exact (Finset.sum_eq_zero fun k hk => by rw [hall0 k hk, Real.zero_rpow hr_pos.ne']).le
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hterm : ∀ k ∈ s, (u k / S) ^ r ≤ u k / S := fun k hk => by
      have hnn : 0 ≤ u k / S := div_nonneg (hu k hk) hS_pos.le
      have hle1 : u k / S ≤ 1 := (div_le_one hS_pos).mpr (Finset.single_le_sum hu hk)
      by_cases hx0 : u k / S = 0
      · rw [hx0, Real.zero_rpow (by linarith)]
      · exact (Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hnn (Ne.symm hx0)) hle1 hr).trans_eq (Real.rpow_one _)
    have hsum_le : ∑ k ∈ s, (u k / S) ^ r ≤ 1 :=
      (Finset.sum_le_sum hterm).trans (by rw [← Finset.sum_div, div_self hS_pos.ne'])
    have hSr_pos : 0 < S ^ r := Real.rpow_pos_of_pos hS_pos r
    have hmul := mul_le_mul_of_nonneg_right hsum_le hSr_pos.le
    rw [one_mul, Finset.sum_mul] at hmul
    rwa [Finset.sum_congr rfl fun k hk => by rw [Real.div_rpow (hu k hk) hS_pos.le, div_mul_cancel₀ _ hSr_pos.ne']] at hmul

/-- **Generic Coprime Temperature-Transfer Temporal Purity Bound (`b1 → b2`)**:
for ANY integers `0 < b1 ≤ b2`, `0 < eDen`, `eNum * b1 = eDen * b2`, proves
`(U - 1) ^ eNum ≤ R ^ eDen → (1 + R)⁻¹ ^ 2 ≤ T(L, b2)`! -/
theorem temp_transfer_gen {d : ℕ} (b1 b2 eNum eDen : ℕ)
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (heDen : 0 < eDen) (hcop : eNum * b1 = eDen * b2)
    (E : Fin d → ℝ) (k₀ : Fin d) (hE0_le : E k₀ ≤ 0)
    {U R : ℝ} (hU1 : 1 < U) (hR0 : 0 ≤ R)
    (hZ1_le : ∑ k : Fin d, Real.exp (-(b1 : ℝ) * E k) ≤ U)
    (hpow : (U - 1) ^ eNum ≤ R ^ eDen) :
    (1 + R)⁻¹ ^ 2 ≤
      (∑ k : Fin d, Real.exp (-(2 * (b2 : ℝ)) * E k)) / (∑ k : Fin d, Real.exp (-(b2 : ℝ) * E k)) ^ 2 := by
  let s' : Finset (Fin d) := Finset.univ.erase k₀
  have hb1R : (0 : ℝ) < (b1 : ℝ) := Nat.cast_pos.mpr hb1
  have heDenR : (0 : ℝ) < (eDen : ℝ) := Nat.cast_pos.mpr heDen
  have hw0_ge1 : (1 : ℝ) ≤ Real.exp (-(b1 : ℝ) * E k₀) := Real.one_le_exp (by nlinarith)
  let u : Fin d → ℝ := fun k => Real.exp (-(b1 : ℝ) * (E k - E k₀))
  have hu_nn : ∀ k ∈ s', 0 ≤ u k := fun k _ => (Real.exp_pos _).le
  have hsum_u_le : ∑ k ∈ s', u k ≤ U - 1 := by
    have hsplit : ∑ k : Fin d, Real.exp (-(b1 : ℝ) * E k) = Real.exp (-(b1 : ℝ) * E k₀) * (1 + ∑ k ∈ s', u k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by dsimp [u]; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hZ1_le
    have hnn : 0 ≤ ∑ k ∈ s', u k := Finset.sum_nonneg hu_nn
    nlinarith
  let r : ℝ := (eNum : ℝ) / (eDen : ℝ)
  have hr_eq : r = (b2 : ℝ) / (b1 : ℝ) := by
    dsimp [r]; rw [div_eq_div_iff heDenR.ne' hb1R.ne']
    have hcop' : eNum * b1 = b2 * eDen := by linarith [hcop, mul_comm eDen b2]
    exact_mod_cast hcop'
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hr_eq, one_le_div hb1R]; exact_mod_cast hb12
  have hsum_ur : ∑ k ∈ s', u k ^ r ≤ R := by
    have h1 := finset_rpow_sum_le_gen s' u hu_nn hr1
    have h2 : (∑ k ∈ s', u k) ^ r ≤ (U - 1) ^ r := Real.rpow_le_rpow (Finset.sum_nonneg hu_nn) hsum_u_le (by linarith)
    have h3 : (U - 1) ^ r ≤ R := by
      have hU_pos : 0 < U - 1 := by linarith
      have hpowD : ((U - 1) ^ r) ^ eDen ≤ R ^ eDen := by
        rw [← Real.rpow_natCast ((U - 1) ^ r) eDen, ← Real.rpow_mul hU_pos.le]
        have heq : r * (eDen : ℝ) = (eNum : ℝ) := by dsimp [r]; field_simp [heDenR.ne']
        rw [heq, Real.rpow_natCast]; exact hpow
      by_contra hgt; push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt hR0 heDen.ne'
      linarith
    exact h1.trans (h2.trans h3)
  have hZ2_eq : ∑ k : Fin d, Real.exp (-(b2 : ℝ) * E k) =
      Real.exp (-(b2 : ℝ) * E k₀) * (1 + ∑ k ∈ s', u k ^ r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [u]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1
    rw [hr_eq]; field_simp [hb1R.ne']; ring
  have hZ2_pos : 0 < ∑ k : Fin d, Real.exp (-(b2 : ℝ) * E k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨k₀, Finset.mem_univ k₀⟩
  have hZ22_ge : (Real.exp (-(b2 : ℝ) * E k₀)) ^ 2 ≤ ∑ k : Fin d, Real.exp (-(2 * (b2 : ℝ)) * E k) := by
    have hsq : (Real.exp (-(b2 : ℝ) * E k₀)) ^ 2 = Real.exp (-(2 * (b2 : ℝ)) * E k₀) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hsq]; exact Finset.single_le_sum (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ k₀)
  have hZ2_le : ∑ k : Fin d, Real.exp (-(b2 : ℝ) * E k) ≤ Real.exp (-(b2 : ℝ) * E k₀) * (1 + R) := by
    rw [hZ2_eq]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h1 : (Real.exp (-(b2 : ℝ) * E k₀)) ^ 2 / (Real.exp (-(b2 : ℝ) * E k₀) * (1 + R)) ^ 2 ≤
      (∑ k : Fin d, Real.exp (-(2 * (b2 : ℝ)) * E k)) / (∑ k : Fin d, Real.exp (-(b2 : ℝ) * E k)) ^ 2 :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hZ2_pos 2) (pow_le_pow_left₀ hZ2_pos.le hZ2_le 2)).trans
      (div_le_div_of_nonneg_right hZ22_ge (sq_nonneg _))
  have hcancel : (Real.exp (-(b2 : ℝ) * E k₀)) ^ 2 / (Real.exp (-(b2 : ℝ) * E k₀) * (1 + R)) ^ 2 = (1 + R)⁻¹ ^ 2 := by
    have he : Real.exp (-(b2 : ℝ) * E k₀) ≠ 0 := (Real.exp_pos _).ne'
    have hr1' : (1 + R) ≠ 0 := by linarith
    rw [mul_pow, inv_pow, ← one_div]; field_simp [he, hr1']
  rwa [hcancel] at h1

/-! ## Section 5: Generic `LadderSubChordCert` & Pure-Kernel Verifier -/

structure LadderSubChordCert where
  isLam : Bool
  nMax : ℕ
  b1 : ℕ
  b2 : ℕ
  eNum : ℕ
  eDen : ℕ
  kMult : ℕ
  p0 : ℚ
  p1 : ℚ
  a0 : ℚ
  a1 : ℚ
  tLo : ℚ
  tHi : ℚ
  side : Nat
  rays1 : List (ℤ × ℚ × List ℤ)
  rays2 : List (ℤ × ℚ × List ℤ)
  lo1 : ℚ
  lo1_lo : ℚ
  lo1_hi : ℚ
  cap1_0 : ℚ
  cap1_1 : ℚ
  cap1_2 : ℚ
  cap1_3 : ℚ
  u1_ceil : ℚ
  relTail : ℚ
  lo2 : ℚ
  lo2_lo : ℚ
  lo2_hi : ℚ
  cap2_0 : ℚ
  cap2_1 : ℚ
  cap2_2 : ℚ
  cap2_3 : ℚ
  chain : List (ℚ × ℚ)

def LadderSubChordCert.a1Eff (c : LadderSubChordCert) : ℚ :=
  if c.isLam then c.a1 else c.a1 - 3 / 4

def LadderSubChordCert.n0 (c : LadderSubChordCert) : ℕ := c.kMult * c.nMax
def LadderSubChordCert.rounds (c : LadderSubChordCert) : ℕ := c.chain.length - 1
def LadderSubChordCert.L_min (c : LadderSubChordCert) : ℕ := (2 ^ c.rounds) * c.n0
def LadderSubChordCert.b_fin (c : LadderSubChordCert) : ℕ := (2 ^ c.rounds) * c.b2

def checkSubDomain (c : LadderSubChordCert) : Bool :=
  decide (c.p0 < c.p1) && decide (0 ≤ c.p0) &&
  decide (0 ≤ c.tLo) && decide (c.tLo < c.tHi) && decide (c.tHi ≤ 1) &&
  decide (4 ≤ c.nMax) && decide (c.nMax ≤ 14) && decide (c.nMax % 2 = 0) &&
  decide (0 < c.b1) && decide (c.b1 ≤ c.b2) && decide (0 < c.eDen) &&
  decide (c.eNum * c.b1 = c.eDen * c.b2) &&
  decide (1 ≤ c.kMult) && decide (2 ≤ c.chain.length)

def checkSubRays (p0 p1 a1Eff tLo tHi : ℚ) (b nMax : ℕ) (tbl0 tbl1 : AnchorTable) (side : Nat)
    (rays : List (ℤ × ℚ × List ℤ)) : Bool :=
  let r := fun i => rays.getD i (1, 1, [])
  decide ((r 0).1 = 1) && decide ((r 1).1 = -1) &&
  decide ((r 2).1 = 1) && decide ((r 3).1 = -1) &&
  decide ((r 4).1 = 1) && decide ((r 5).1 = -1) &&
  decide ((r 6).1 = 1) && decide ((r 7).1 = -1) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 0 (r 0) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 0 (r 1) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 1 (r 2) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 1 (r 3) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 2 (r 4) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 2 (r 5) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 3 (r 6) &&
  checkRayNAffine p0 p1 a1Eff tLo tHi b nMax tbl0 tbl1 side 3 (r 7)

def checkSubPows (nMax : ℕ) (rays : List (ℤ × ℚ × List ℤ)) (lo lo_lo lo_hi c0 c1 c2 c3 : ℚ) : Bool :=
  let r := fun i => rays.getD i (1, 1, [])
  decide (0 < lo) && decide (0 < lo_lo) && decide (0 < lo_hi) &&
  decide (lo_lo ≤ lo ^ nMax) && decide (lo ^ nMax ≤ lo_hi) &&
  decide (0 < c1) && decide (0 < c2) && decide (0 < c3) &&
  decide ((max (r 0).2.1 (r 1).2.1) ^ nMax ≤ c0) &&
  decide ((max (r 2).2.1 (r 3).2.1) ^ nMax ≤ c1) &&
  decide ((max (r 4).2.1 (r 5).2.1) ^ nMax ≤ c2) &&
  decide ((max (r 6).2.1 (r 7).2.1) ^ nMax ≤ c3)

def checkSubDomInit (tbl0_1 tbl1_1 tbl0_2 tbl1_2 : AnchorTable) (c : LadderSubChordCert) : Bool :=
  let a1e := c.a1Eff
  let k := c.kMult
  let m1_0 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 0
  let m1_1 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 1
  let m1_2 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 2
  let m1_3 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 3
  let o1_2k := 4 * cappedMassQ m1_1 c.cap1_1 (2 * k) +
               5 * cappedMassQ m1_2 c.cap1_2 (2 * k) +
               3 * cappedMassQ m1_3 c.cap1_3 (2 * k)
  let tail1 := (m1_0 - c.lo1_lo) ^ (2 * k) + o1_2k
  let m2_0 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 0
  let m2_1 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 1
  let m2_2 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 2
  let m2_3 := sectorMassN c.p0 c.p1 a1e c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 3
  let o2_k := 4 * cappedMassQ m2_1 c.cap2_1 k +
              5 * cappedMassQ m2_2 c.cap2_2 k +
              3 * cappedMassQ m2_3 c.cap2_3 k
  let o2_2k := 4 * cappedMassQ m2_1 c.cap2_1 (2 * k) +
               5 * cappedMassQ m2_2 c.cap2_2 (2 * k) +
               3 * cappedMassQ m2_3 c.cap2_3 (2 * k)
  let tail2 := (m2_0 - c.lo2_lo) ^ k + o2_k
  let pq0 := c.chain.getD 0 (1, 1)
  decide (cappedMassQ m1_0 c.lo1_hi (2 * k) + o1_2k < 1) &&
  decide (c.lo1_lo ≤ m1_0) &&
  decide (cappedMassQ m2_0 c.lo2_hi (2 * k) + o2_2k < 1) &&
  decide (c.lo2_lo ≤ m2_0) &&
  decide (c.cap1_0 ^ (2 * k) + tail1 ≤ c.u1_ceil) &&
  decide ((1 : ℚ) < c.u1_ceil) &&
  decide (0 ≤ c.relTail) &&
  decide ((c.u1_ceil - 1) ^ c.eNum ≤ c.relTail ^ c.eDen) &&
  decide (1 - (1 + tail2 / c.lo2_lo ^ k)⁻¹ ^ 2 ≤ pq0.1) &&
  decide (1 - (1 + c.relTail)⁻¹ ^ 2 ≤ pq0.2) &&
  decide (0 ≤ tail2) &&
  decide (0 ≤ m1_1) && decide (0 ≤ m1_2) && decide (0 ≤ m1_3) &&
  decide (0 ≤ m2_1) && decide (0 ≤ m2_2) && decide (0 ≤ m2_3)

/-- Recursive pure-kernel checker for an upward-rounded bootstrap chain `[(p0,q0), ..., (p_r, q_r)]`! -/
def checkBootChain : List (ℚ × ℚ) → Bool
  | [] => false
  | [(p, q)] => decide (0 ≤ p) && decide (p < 1 / 100) && decide (0 ≤ q) && decide (q < 1 / 100)
  | (p, q) :: (p', q') :: rest =>
      decide (0 ≤ p) && decide (p < 1) && decide (0 ≤ q) && decide (q < 1) &&
      decide (0 ≤ p') && decide (p' < 1) && decide (0 ≤ q') && decide (q' < 1) &&
      decide (fQ (1 - (1 - p) ^ 2 * (1 - q)) ≤ p') &&
      decide (fQ (1 - (1 - q) ^ 2 * (1 - p')) ≤ q') &&
      checkBootChain ((p', q') :: rest)

def checkLadderSubChord (tbl0_1 tbl1_1 tbl0_2 tbl1_2 : AnchorTable) (c : LadderSubChordCert) : Bool :=
  checkSubDomain c &&
  checkSubRays c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side c.rays1 &&
  checkSubRays c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side c.rays2 &&
  checkSubPows c.nMax c.rays1 c.lo1 c.lo1_lo c.lo1_hi c.cap1_0 c.cap1_1 c.cap1_2 c.cap1_3 &&
  checkSubPows c.nMax c.rays2 c.lo2 c.lo2_lo c.lo2_hi c.cap2_0 c.cap2_1 c.cap2_2 c.cap2_3 &&
  checkSubDomInit tbl0_1 tbl1_1 tbl0_2 tbl1_2 c &&
  checkBootChain c.chain

/-! ## Section 6: Soundness of `checkBootChain` & Master Sub-Chord Gap Theorem -/

private lemma boot_chain_sound (sys : PuritySystem1D) :
    ∀ (L : List (ℚ × ℚ)) (n b : ℕ), Even n → 4 ≤ n → 0 < b →
      checkBootChain L = true →
      1 - sys.S n (b : ℝ) ≤ ((L.getD 0 (1, 1)).1 : ℝ) →
      1 - sys.T (2 * n) (b : ℝ) ≤ ((L.getD 0 (1, 1)).2 : ℝ) →
      1 - sys.S ((2 ^ (L.length - 1)) * n) (((2 ^ (L.length - 1)) * b : ℕ) : ℝ) ≤ (1 / 100 : ℝ) ∧
      1 - sys.T (2 * ((2 ^ (L.length - 1)) * n)) (((2 ^ (L.length - 1)) * b : ℕ) : ℝ) ≤ (1 / 100 : ℝ)
  | [], _, _, _, _, _, hchk, _, _ => by simp [checkBootChain] at hchk
  | [(p, q)], n, b, _, _, _, hchk, hS, hT => by
      simp only [checkBootChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [List.length_singleton, Nat.sub_self, pow_zero, one_mul, List.getD, List.getElem?_cons_zero,
        Option.getD_some] at hS hT ⊢
      have hpR : (p : ℝ) < (1 / 100 : ℝ) := by
        have h : (p : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hchk.1.1.2
        norm_num at h; exact h
      have hqR : (q : ℝ) < (1 / 100 : ℝ) := by
        have h : (q : ℝ) < ((1 / 100 : ℚ) : ℝ) := by exact_mod_cast hchk.2
        norm_num at h; exact h
      exact ⟨by linarith, by linarith⟩
  | (p, q) :: (p', q') :: rest, n, b, hn, h4, hb, hchk, hS, hT => by
      simp only [checkBootChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hq0⟩, hq1⟩, _⟩, hp'1⟩, _⟩, _⟩, hfp⟩, hfq⟩, hrest⟩
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hS hT
      have hp'_R : purityUpdate (1 - (1 - (p : ℝ)) ^ 2 * (1 - (q : ℝ))) ≤ (p' : ℝ) := by
        have hcast : ((fQ (1 - (1 - p) ^ 2 * (1 - q)) : ℚ) : ℝ) ≤ (p' : ℝ) := by exact_mod_cast hfp
        rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
      have hq'_R : purityUpdate (1 - (1 - (q : ℝ)) ^ 2 * (1 - (p' : ℝ))) ≤ (q' : ℝ) := by
        have hcast : ((fQ (1 - (1 - q) ^ 2 * (1 - p')) : ℚ) : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hfq
        rw [fQ_cast] at hcast; push_cast at hcast; exact hcast
      have hstep := sys.rounded_coupled_update hn h4 (Nat.cast_pos.mpr hb)
        (by exact_mod_cast hp0) (by exact_mod_cast hp1) (by exact_mod_cast hq0) (by exact_mod_cast hq1)
        (by exact_mod_cast hp'1) hS hT hp'_R hq'_R
      have hih := boot_chain_sound sys ((p', q') :: rest) (2 * n) (2 * b)
        ⟨n, by omega⟩ (by omega) (by omega) hrest
        (by simpa [List.getD, Nat.cast_mul, Nat.cast_ofNat] using hstep.1)
        (by simpa [List.getD, Nat.cast_mul, Nat.cast_ofNat, show 2 * (2 * n) = 4 * n by omega] using hstep.2)
      have hlen : ((p, q) :: (p', q') :: rest).length - 1 = (((p', q') :: rest).length - 1) + 1 := by simp
      rw [hlen, pow_succ]
      have hn_eq : 2 ^ (((p', q') :: rest).length - 1) * 2 * n = 2 ^ (((p', q') :: rest).length - 1) * (2 * n) := by ring
      have hb_eq : 2 ^ (((p', q') :: rest).length - 1) * 2 * b = 2 ^ (((p', q') :: rest).length - 1) * (2 * b) := by ring
      rw [hn_eq, hb_eq]
      exact hih

/-- Predicate stating that `tbl` encloses `(Z_ladder, W)` at anchor `p` (`isLam` selects Sub-band A vs B). -/
def AnchorEnclosed (isLam : Bool) (nMax : ℕ) (p a : ℚ) (b : ℕ) (tbl : AnchorTable) : Prop :=
  ∀ n : ℕ, ∀ hn : 4 ≤ n, n ≤ nMax → ∀ g : Fin 4,
    let e := getEntry tbl n g
    let JpR : ℝ := if isLam then 1 else (p : ℝ)
    let JlR : ℝ := if isLam then (p : ℝ) else 1
    (e.zLo : ℝ) ≤ Z_ladder n (by omega) JpR JlR (a : ℝ) (seamMatOct g) (b : ℝ) ∧
    Z_ladder n (by omega) JpR JlR (a : ℝ) (seamMatOct g) (b : ℝ) ≤ (e.zHi : ℝ) ∧
    (e.wLo : ℝ) ≤ (if isLam then Z_H_leg n (by omega) 1 (p : ℝ) (a : ℝ) (seamMatOct g) (b : ℝ)
                   else Z_V_trip n (by omega) (p : ℝ) 1 (a : ℝ) (seamMatOct g) (b : ℝ)) ∧
    (if isLam then Z_H_leg n (by omega) 1 (p : ℝ) (a : ℝ) (seamMatOct g) (b : ℝ)
     else Z_V_trip n (by omega) (p : ℝ) 1 (a : ℝ) (seamMatOct g) (b : ℝ)) ≤ (e.wHi : ℝ)

private lemma purity_of_dom_tail {Zn Z2n domn lon tailn p0 : ℝ}
    (hZn : 0 < Zn) (hlon : 0 < lon) (hdom_ge : lon ≤ domn) (htail_nn : 0 ≤ tailn)
    (hres : Zn - domn ≤ tailn) (hZ2n : domn ^ 2 ≤ Z2n)
    (hp : 1 - (1 + tailn / lon)⁻¹ ^ 2 ≤ p0) :
    1 - Z2n / Zn ^ 2 ≤ p0 := by
  have hdom : 0 < domn := lt_of_lt_of_le hlon hdom_ge
  have hrat_le : Zn / domn ≤ 1 + tailn / lon := by
    have h1 : Zn / domn = 1 + (Zn - domn) / domn := by rw [sub_div, div_self hdom.ne']; ring
    rw [h1]
    linarith only [div_le_div_of_nonneg_right hres hdom.le, div_le_div_of_nonneg_left htail_nn hlon hdom_ge]
  have hinv1 : (1 + tailn / lon)⁻¹ ≤ domn / Zn := by
    rw [← inv_div Zn domn]; exact inv_anti₀ (div_pos hZn hdom) hrat_le
  have hS_ge : (1 + tailn / lon)⁻¹ ^ 2 ≤ Z2n / Zn ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hinv1 2).trans (by rw [div_pow]; exact div_le_div_of_nonneg_right hZ2n (pow_nonneg hZn.le 2))
  linarith only [hS_ge, hp]

private lemma extract_dominant_and_tail_oct {ι : Fin 4 → Type*} (lam : ∀ s : Fin 4, ι s → ℝ)
    (Z : ℕ → ℝ) (nMax kMult : ℕ) (hn4 : 4 ≤ nMax) (hnEven : Even nMax) (hk1 : 1 ≤ kMult)
    (m0 m1 m2 m3 lo lo_lo lo_hi c1 c2 c3 : ℚ)
    (hsumm : ∀ s : Fin 4, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n))
    (hZ_even : ∀ n : ℕ, Even n → 4 ≤ n →
      Z n = (∑' i, lam 0 i ^ n) + 4 * (∑' i, lam 1 i ^ n) +
            5 * (∑' i, lam 2 i ^ n) + 3 * (∑' i, lam 3 i ^ n))
    (hm0_ub : ∑' i, lam 0 i ^ nMax ≤ (m0 : ℝ))
    (hm1_ub : ∑' i, lam 1 i ^ nMax ≤ (m1 : ℝ))
    (hm2_ub : ∑' i, lam 2 i ^ nMax ≤ (m2 : ℝ))
    (hm3_ub : ∑' i, lam 3 i ^ nMax ≤ (m3 : ℝ))
    (hcap1 : ∀ i, |lam 1 i| ^ nMax ≤ (c1 : ℝ))
    (hcap2 : ∀ i, |lam 2 i| ^ nMax ≤ (c2 : ℝ))
    (hcap3 : ∀ i, |lam 3 i| ^ nMax ≤ (c3 : ℝ))
    (hc1_pos : (0 : ℚ) < c1) (hc2_pos : (0 : ℚ) < c2) (hc3_pos : (0 : ℚ) < c3)
    (hlo_pos : (0 : ℚ) < lo) (hlo_hi_pos : (0 : ℚ) < lo_hi)
    (hlo_lo_le : lo_lo ≤ lo ^ nMax) (hlo_le_hi : lo ^ nMax ≤ lo_hi)
    (hm0_ge : lo_lo ≤ m0) (hm1_nn : 0 ≤ m1) (hm2_nn : 0 ≤ m2) (hm3_nn : 0 ≤ m3)
    (hdom_lt1 : cappedMassQ m0 lo_hi (2 * kMult) +
      (4 * cappedMassQ m1 c1 (2 * kMult) + 5 * cappedMassQ m2 c2 (2 * kMult) + 3 * cappedMassQ m3 c3 (2 * kMult)) < 1)
    (hZ2n0_ge1 : 1 ≤ Z (2 * (kMult * nMax))) :
    ∃ i₀ : ι 0, (lo : ℝ) < |lam 0 i₀| ∧
      (∀ r : ℕ, 1 ≤ r →
        Z (nMax * r) - |lam 0 i₀| ^ (nMax * r) ≤
          ((m0 - lo_lo) ^ r +
            (4 * cappedMassQ m1 c1 r + 5 * cappedMassQ m2 c2 r + 3 * cappedMassQ m3 c3 r) : ℚ)) := by
  have hpowN : ∀ x : ℝ, x ^ nMax = |x| ^ nMax := fun x => by
    rcases hnEven with ⟨m, hm⟩; rw [show nMax = 2 * m by omega, pow_mul, pow_mul, sq_abs]
  have hm0' : ∑' i, |lam 0 i| ^ nMax ≤ (m0 : ℝ) := by simpa [hpowN] using hm0_ub
  have hm1' : ∑' i, |lam 1 i| ^ nMax ≤ (m1 : ℝ) := by simpa [hpowN] using hm1_ub
  have hm2' : ∑' i, |lam 2 i| ^ nMax ≤ (m2 : ℝ) := by simpa [hpowN] using hm2_ub
  have hm3' : ∑' i, |lam 3 i| ^ nMax ≤ (m3 : ℝ) := by simpa [hpowN] using hm3_ub
  have hother : ∀ r : ℕ, 1 ≤ r →
      4 * (∑' i, lam 1 i ^ (nMax * r)) + 5 * (∑' i, lam 2 i ^ (nMax * r)) + 3 * (∑' i, lam 3 i ^ (nMax * r)) ≤
      ((4 * cappedMassQ m1 c1 r + 5 * cappedMassQ m2 c2 r + 3 * cappedMassQ m3 c3 r : ℚ) : ℝ) := fun r hr => by
    have hbnd : ∀ (s : Fin 4) (ms cN : ℚ), (0 : ℚ) < cN → 0 ≤ ms →
        (∑' i, |lam s i| ^ nMax ≤ (ms : ℝ)) → (∀ i, |lam s i| ^ nMax ≤ (cN : ℝ)) →
        ∑' i, lam s i ^ (nMax * r) ≤ (cappedMassQ ms cN r : ℝ) := fun s ms cN hc hm hmb hcap => by
      have hcm := capped_mass_tsum (fun i => |lam s i| ^ nMax)
        (by exact_mod_cast hc) (by exact_mod_cast hm)
        (fun i => pow_nonneg (abs_nonneg _) nMax) hcap (hsumm s nMax hn4) hmb hr
      have hrew : ∀ i, lam s i ^ (nMax * r) = (|lam s i| ^ nMax) ^ r := fun i => by rw [pow_mul, hpowN]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm.2
    have h1 := hbnd 1 m1 c1 hc1_pos hm1_nn hm1' hcap1
    have h2 := hbnd 2 m2 c2 hc2_pos hm2_nn hm2' hcap2
    have h3 := hbnd 3 m3 c3 hc3_pos hm3_nn hm3' hcap3
    push_cast; linarith
  have hex_dom : ∃ i₀ : ι 0, (lo : ℝ) < |lam 0 i₀| := by
    by_contra hno; push Not at hno
    have hcap0 : ∀ i, |lam 0 i| ^ nMax ≤ (lo_hi : ℝ) := fun i =>
      (pow_le_pow_left₀ (abs_nonneg _) (hno i) nMax).trans (by exact_mod_cast hlo_le_hi)
    have hm0_nn : (0 : ℚ) ≤ m0 := by
      have hR : (0 : ℝ) ≤ (m0 : ℝ) := le_trans (tsum_nonneg fun i => pow_nonneg (abs_nonneg _) nMax) hm0'
      exact_mod_cast hR
    have hcm0 := capped_mass_tsum (fun i => |lam 0 i| ^ nMax)
      (by exact_mod_cast hlo_hi_pos) (by exact_mod_cast hm0_nn)
      (fun i => pow_nonneg (abs_nonneg _) nMax) hcap0 (hsumm 0 nMax hn4) hm0' (r := 2 * kMult) (by omega)
    have hS0 : ∑' i, lam 0 i ^ (nMax * (2 * kMult)) ≤ (cappedMassQ m0 lo_hi (2 * kMult) : ℝ) := by
      have hrew : ∀ i, lam 0 i ^ (nMax * (2 * kMult)) = (|lam 0 i| ^ nMax) ^ (2 * kMult) := fun i => by rw [pow_mul, hpowN]
      simp_rw [hrew]; rw [cappedMassQ_cast]; exact hcm0.2
    have hO := hother (2 * kMult) (by omega)
    have hZ_eq := hZ_even (nMax * (2 * kMult)) ⟨nMax * kMult, by ring⟩ (by nlinarith)
    have hmul_eq : nMax * (2 * kMult) = 2 * (kMult * nMax) := by ring
    rw [hmul_eq] at hZ_eq
    have hlt1 : ((cappedMassQ m0 lo_hi (2 * kMult) +
        (4 * cappedMassQ m1 c1 (2 * kMult) + 5 * cappedMassQ m2 c2 (2 * kMult) + 3 * cappedMassQ m3 c3 (2 * kMult)) : ℚ) : ℝ) < 1 := by
      exact_mod_cast hdom_lt1
    push_cast at hlt1 hO
    rw [hmul_eq] at hS0 hO
    linarith
  rcases hex_dom with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun r hr => ?_⟩
  classical
  let tRem : ι 0 → ℝ := fun i => if i = i₀ then 0 else |lam 0 i| ^ nMax
  have htRem_nn : ∀ i, 0 ≤ tRem i := fun i => by dsimp [tRem]; split_ifs <;> positivity
  have htRem_s : Summable tRem :=
    Summable.of_nonneg_of_le htRem_nn (fun i => by dsimp [tRem]; split_ifs <;> [positivity; exact le_rfl]) (hsumm 0 nMax hn4)
  have htRem_sum : ∑' i, tRem i ≤ ((m0 - lo_lo : ℚ) : ℝ) := by
    have hadd : (∑' i, tRem i) + |lam 0 i₀| ^ nMax = ∑' i, |lam 0 i| ^ nMax := by
      have hpt : ∀ i, tRem i + (if i = i₀ then |lam 0 i₀| ^ nMax else 0) = |lam 0 i| ^ nMax := fun i => by
        dsimp [tRem]; by_cases h : i = i₀ <;> simp [h]
      have h1s := (hasSum_ite_eq i₀ (|lam 0 i₀| ^ nMax)).summable
      have hsum_add := htRem_s.tsum_add h1s
      simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; exact hsum_add.symm
    have hi₀_N : (lo_lo : ℝ) ≤ |lam 0 i₀| ^ nMax :=
      le_trans (by exact_mod_cast hlo_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo_pos.le) hi₀.le nMax)
    push_cast; linarith
  have hdiff_nn : 0 ≤ ((m0 - lo_lo : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hm0_ge
  have huncap := uncapped_mass_tsum tRem hdiff_nn htRem_nn htRem_s htRem_sum hr
  have hJ_split : (∑' i, lam 0 i ^ (nMax * r)) - |lam 0 i₀| ^ (nMax * r) = ∑' i, tRem i ^ r := by
    have hpt : ∀ i, tRem i ^ r + (if i = i₀ then |lam 0 i₀| ^ (nMax * r) else 0) = lam 0 i ^ (nMax * r) := fun i => by
      dsimp [tRem]; by_cases h : i = i₀
      · subst h; simp only [↓reduceIte, zero_pow (by omega : r ≠ 0), zero_add]; rw [pow_mul, ← hpowN, ← pow_mul]
      · simp only [h, ↓reduceIte, add_zero]; rw [pow_mul, ← hpowN, ← pow_mul]
    have hsum_add := huncap.1.tsum_add (hasSum_ite_eq i₀ (|lam 0 i₀| ^ (nMax * r))).summable
    simp_rw [hpt] at hsum_add; rw [tsum_ite_eq] at hsum_add; linarith
  have hZ_eq := hZ_even (nMax * r) (by rcases hnEven with ⟨m, hm⟩; exact ⟨m * r, by nlinarith⟩) (by nlinarith)
  have hO := hother r hr
  push_cast at huncap hO ⊢
  linarith [huncap.2]

private lemma checkLadderSubChord_ge4 {tbl0_1 tbl1_1 tbl0_2 tbl1_2 : AnchorTable} {c : LadderSubChordCert}
    (hcheck : checkLadderSubChord tbl0_1 tbl1_1 tbl0_2 tbl1_2 c = true) : 4 ≤ c.nMax ∧ 1 ≤ c.kMult := by
  unfold checkLadderSubChord checkSubDomain at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  exact ⟨hcheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hcheck.1.1.1.1.1.1.1.2⟩

set_option maxHeartbeats 1200000 in
/-- **MASTER PURE-KERNEL SUB-CHORD GAP THEOREM FOR THE 2-LEG SPIN-1/2 LADDER**:
works uniformly for ALL 24 chords (Sub-bands A, B1, B2; `nMax ∈ {6, 8, 10}`; arbitrary coprime `(b1, b2)`
and chain length `r = c.rounds`), taking ONLY endpoint enclosures `(tbl0_1, tbl1_1, tbl0_2, tbl1_2)`,
`checkLadderSubChord ... c = true`, and a pointwise real variational trial witness at `2 * c.n0`! -/
theorem ladder_subchord_gap_of_var
    (tbl0_1 tbl1_1 tbl0_2 tbl1_2 : AnchorTable) (c : LadderSubChordCert)
    (hcheck : checkLadderSubChord tbl0_1 tbl1_1 tbl0_2 tbl1_2 c = true)
    (hE0_1 : AnchorEnclosed c.isLam c.nMax c.p0 (c.a0 + c.a1 * c.p0) c.b1 tbl0_1)
    (hE1_1 : AnchorEnclosed c.isLam c.nMax c.p1 (c.a0 + c.a1 * c.p1) c.b1 tbl1_1)
    (hE0_2 : AnchorEnclosed c.isLam c.nMax c.p0 (c.a0 + c.a1 * c.p0) c.b2 tbl0_2)
    (hE1_2 : AnchorEnclosed c.isLam c.nMax c.p1 (c.a0 + c.a1 * c.p1) c.b2 tbl1_2)
    (hvar : ∀ (n_t : ℕ) (hnt : n_t = 2 * c.n0) (p' : ℝ), (c.p0 : ℝ) ≤ p' → p' ≤ (c.p1 : ℝ) →
      ∃ ψ : LadderCfg n_t → ℝ, 0 < dotProduct ψ ψ ∧
        dotProduct ψ ((H_RP_ladder n_t (by
          have h4k := checkLadderSubChord_ge4 hcheck
          dsimp [LadderSubChordCert.n0] at hnt; nlinarith)
            (if c.isLam then 1 else p') (if c.isLam then p' else 1) rotI).mulVec ψ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * p') * (n_t : ℝ)) * dotProduct ψ ψ ≤ 0) :
    ∀ p : ℝ, ((c.p0 + c.tLo * (c.p1 - c.p0) : ℚ) : ℝ) ≤ p →
             p ≤ ((c.p0 + c.tHi * (c.p1 - c.p0) : ℚ) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL_ge : c.L_min ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L,
            (H_RP_ladder_isHermitian L (by
              have h4k := checkLadderSubChord_ge4 hcheck
              have hn0 : 4 ≤ c.n0 := by dsimp [LadderSubChordCert.n0]; nlinarith
              have hpow : 1 ≤ 2 ^ c.rounds := Nat.one_le_pow _ _ (by norm_num)
              dsimp [LadderSubChordCert.L_min] at hL_ge; nlinarith)
              (if c.isLam then 1 else p) (if c.isLam then p else 1) rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by
              have h4k := checkLadderSubChord_ge4 hcheck
              have hn0 : 4 ≤ c.n0 := by dsimp [LadderSubChordCert.n0]; nlinarith
              have hpow : 1 ≤ 2 ^ c.rounds := Nat.one_le_pow _ _ (by norm_num)
              dsimp [LadderSubChordCert.L_min] at hL_ge; nlinarith)
              (if c.isLam then 1 else p) (if c.isLam then p else 1) rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (c.b_fin : ℝ) <
              (H_RP_ladder_isHermitian L (by
                have h4k := checkLadderSubChord_ge4 hcheck
                have hn0 : 4 ≤ c.n0 := by dsimp [LadderSubChordCert.n0]; nlinarith
                have hpow : 1 ≤ 2 ^ c.rounds := Nat.one_le_pow _ _ (by norm_num)
                dsimp [LadderSubChordCert.L_min] at hL_ge; nlinarith)
                (if c.isLam then 1 else p) (if c.isLam then p else 1) rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by
                have h4k := checkLadderSubChord_ge4 hcheck
                have hn0 : 4 ≤ c.n0 := by dsimp [LadderSubChordCert.n0]; nlinarith
                have hpow : 1 ≤ 2 ^ c.rounds := Nat.one_le_pow _ _ (by norm_num)
                dsimp [LadderSubChordCert.L_min] at hL_ge; nlinarith)
                (if c.isLam then 1 else p) (if c.isLam then p else 1) rotI).eigenvalues k₀) := by
  unfold checkLadderSubChord at hcheck
  simp only [Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨hDomC, hRays1C⟩, hRays2C⟩, hPows1C⟩, hPows2C⟩, hDomInitC⟩, hBootC⟩
  unfold checkSubDomain at hDomC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDomC
  rcases hDomC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp01, hp0_nn⟩, htLo0⟩, htLoHi⟩, htHi1⟩, hn4⟩, hn14⟩, hnMod2⟩,
    hb1_pos⟩, hb12⟩, heDen_pos⟩, hcop⟩, hk1⟩, hchLen⟩
  have hnEven : Even c.nMax := ⟨c.nMax / 2, by omega⟩
  have hb2_pos : 0 < c.b2 := lt_of_lt_of_le hb1_pos hb12
  have hn0_4 : 4 ≤ c.n0 := by dsimp [LadderSubChordCert.n0]; nlinarith
  have hn0_even : Even c.n0 := by rcases hnEven with ⟨m, hm⟩; exact ⟨c.kMult * m, by dsimp [LadderSubChordCert.n0]; nlinarith⟩
  intro p hplo hphi L hL_even hL_ge
  -- Parameterize `p` by `s ∈ [0, 1]`
  have hp01R : (0 : ℝ) < (c.p1 : ℝ) - (c.p0 : ℝ) := by
    have hlt : (c.p0 : ℝ) < (c.p1 : ℝ) := by exact_mod_cast hp01
    linarith
  have htLH_R : (0 : ℝ) < (c.tHi : ℝ) - (c.tLo : ℝ) := by
    have hlt : (c.tLo : ℝ) < (c.tHi : ℝ) := by exact_mod_cast htLoHi
    linarith
  have hsub_pos : 0 < ((c.tHi : ℝ) - (c.tLo : ℝ)) * ((c.p1 : ℝ) - (c.p0 : ℝ)) := mul_pos htLH_R hp01R
  set s : ℝ := (p - ((c.p0 : ℝ) + (c.tLo : ℝ) * ((c.p1 : ℝ) - (c.p0 : ℝ)))) /
      (((c.tHi : ℝ) - (c.tLo : ℝ)) * ((c.p1 : ℝ) - (c.p0 : ℝ)))
  have hplo' : (c.p0 : ℝ) + (c.tLo : ℝ) * ((c.p1 : ℝ) - (c.p0 : ℝ)) ≤ p := by simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub] using hplo
  have hphi' : p ≤ (c.p0 : ℝ) + (c.tHi : ℝ) * ((c.p1 : ℝ) - (c.p0 : ℝ)) := by simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub] using hphi
  have hs0 : 0 ≤ s := div_nonneg (by linarith only [hplo']) hsub_pos.le
  have hs1 : s ≤ 1 := (div_le_one hsub_pos).mpr (by linarith only [hphi'])
  set t : ℝ := (1 - s) * (c.tLo : ℝ) + s * (c.tHi : ℝ)
  have hp_eq : p = (1 - t) * (c.p0 : ℝ) + t * (c.p1 : ℝ) := by dsimp [t, s]; field_simp [hsub_pos.ne']; ring
  have hp_in0 : (c.p0 : ℝ) ≤ p := by
    have h0 : (0 : ℝ) ≤ (c.tLo : ℝ) := by exact_mod_cast htLo0
    nlinarith only [hplo', h0, hp01R]
  have hp_in1 : p ≤ (c.p1 : ℝ) := by
    have h1 : (c.tHi : ℝ) ≤ 1 := by exact_mod_cast htHi1
    nlinarith only [hphi', h1, hp01R]
  have hp_nn : 0 ≤ p := le_trans (by exact_mod_cast hp0_nn) hp_in0
  set JpR : ℝ := if c.isLam then 1 else p
  set JlR : ℝ := if c.isLam then p else 1
  have hJl_nn : 0 ≤ JlR := by dsimp [JlR]; split_ifs <;> linarith
  set aP : ℝ := (c.a0 : ℝ) + (c.a1 : ℝ) * p
  let sys := ladderSpectralSystem JpR hJl_nn aP
  rcases ladder_O_four_sector_moments JpR hJl_nn aP (Nat.cast_pos.mpr hb1_pos) with ⟨lam1, hsumm1, h1I, h1Z, h1F, h1C⟩
  rcases ladder_O_four_sector_moments JpR hJl_nn aP (Nat.cast_pos.mpr hb2_pos) with ⟨lam2, hsumm2, h2I, h2Z, h2F, h2C⟩
  -- Variational trial at `2 * c.n0`
  have htrial : ∃ k : Fin (sys.d (2 * c.n0)), sys.E (2 * c.n0) k + sys.a * ((2 * c.n0 : ℕ) : ℝ) ≤ 0 := by
    rcases hvar (2 * c.n0) rfl p hp_in0 hp_in1 with ⟨ψ, hψ_nz, hψ_le⟩
    rcases exists_eig_le_of_rayleigh_ladder (by omega) JpR JlR aP rotI ψ hψ_nz hψ_le with ⟨kt, hkt⟩
    exact ⟨Fintype.equivFin (LadderCfg (2 * c.n0)) kt, by simpa [sys, ladderSpectralSystem, show 3 ≤ 2 * c.n0 by omega] using hkt⟩
  have hZ2n0_ge1 : ∀ bR : ℝ, 0 < bR → 1 ≤ sys.Z (2 * c.n0) bR := fun bR hbR => by
    rcases htrial with ⟨k, hk⟩
    unfold SpectralSystem1D.Z
    rw [sys.Z_eq (2 * c.n0) bR ⟨c.n0, by omega⟩ (by omega) hbR]
    exact (Real.one_le_exp (by nlinarith only [hbR, hk])).trans
      (Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ k))
  -- Sector moment affine bounds at `b1` and `b2`
  have hmom_of_Z : ∀ (b : ℕ) (tbl0 tbl1 : AnchorTable)
      (hE0 : AnchorEnclosed c.isLam c.nMax c.p0 (c.a0 + c.a1 * c.p0) b tbl0)
      (hE1 : AnchorEnclosed c.isLam c.nMax c.p1 (c.a0 + c.a1 * c.p1) b tbl1)
      (lam : Fin 4 → ℕ → ℝ)
      (hI : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_ladder n (by omega) JpR JlR aP rotI (b : ℝ) =
        (∑' i, lam 0 i ^ n) + 4 * (∑' i, lam 1 i ^ n) + 5 * (∑' i, lam 2 i ^ n) + 3 * (∑' i, lam 3 i ^ n))
      (hZ : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_ladder n (by omega) JpR JlR aP rotZ (b : ℝ) =
        (∑' i, lam 0 i ^ n) + (∑' i, lam 2 i ^ n) - (∑' i, lam 3 i ^ n))
      (hF : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_ladder n (by omega) JpR JlR aP rotF (b : ℝ) =
        (∑' i, lam 0 i ^ n) - 2 * (∑' i, lam 1 i ^ n) - (∑' i, lam 2 i ^ n) + (∑' i, lam 3 i ^ n))
      (hC : ∀ n : ℕ, ∀ hn : 4 ≤ n, Z_ladder n (by omega) JpR JlR aP rot6_2 (b : ℝ) =
        (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - (∑' i, lam 2 i ^ n)),
      ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ c.nMax →
        let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec n
        (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam sec i ^ n) ∧
          (∑' i, lam sec i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ) := by
    intro b tbl0 tbl1 hE0 hE1 lam hI hZ hF hC sec n hn4' hnM
    refine sector_affine_sandwich c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax n hn4' hnM tbl0 tbl1 c.side sec
      (fun g => Z_ladder n (by omega) JpR JlR aP (seamMatOct g) (b : ℝ)) (∑' i, lam sec i ^ n) hs0 hs1 ?_ ?_
    · intro g
      have h0 := hE0 n hn4' hnM g; have h1 := hE1 n hn4' hnM g
      have hsw := Z_ladder_affine_sandwich c.isLam n hn4' c.p0 c.p1 c.a0 c.a1 c.tLo c.tHi hp01 htLo0 htLoHi htHi1
        b g (getEntry tbl0 n g) (getEntry tbl1 n g) c.side h0.1 h0.2.1 h0.2.2.2 h1.1 h1.2.1 h1.2.2.1 hs0 hs1
      have hp_raw : (1 - ((1 - s) * (c.tLo : ℝ) + s * (c.tHi : ℝ))) * (c.p0 : ℝ) +
          ((1 - s) * (c.tLo : ℝ) + s * (c.tHi : ℝ)) * (c.p1 : ℝ) = p := hp_eq.symm
      dsimp only at hsw; rw [hp_raw] at hsw; exact hsw
    · rw [Fin.sum_univ_four]
      have hIn := hI n hn4'; have hZn := hZ n hn4'; have hFn := hF n hn4'; have hCn := hC n hn4'
      fin_cases sec <;> (simp only [oct4Weight, seamMatOct]; push_cast; linarith only [hIn, hZn, hFn, hCn])
  have hmom1 := hmom_of_Z c.b1 tbl0_1 tbl1_1 hE0_1 hE1_1 lam1 h1I h1Z h1F h1C
  have hmom2 := hmom_of_Z c.b2 tbl0_2 tbl1_2 hE0_2 hE1_2 lam2 h2I h2Z h2F h2C
  have hmass_ub : ∀ (b : ℕ) (tbl0 tbl1 : AnchorTable) (lam : Fin 4 → ℕ → ℝ)
      (hm : ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ c.nMax →
        let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec n
        (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam sec i ^ n) ∧ (∑' i, lam sec i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ))
      (sec : Fin 4),
      ∑' i, lam sec i ^ c.nMax ≤ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec : ℝ) := by
    intro b tbl0 tbl1 lam hm sec
    have hM := hm sec c.nMax hn4 le_rfl
    unfold sectorMassN
    rcases hq : sectorAffineBounds c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec c.nMax with ⟨⟨ml0, mh0⟩, ⟨ml1, mh1⟩⟩
    rw [hq] at hM
    dsimp only at hM ⊢
    have hle0 : (mh0 : ℝ) ≤ ((max mh0 mh1 : ℚ) : ℝ) := by exact_mod_cast le_max_left mh0 mh1
    have hle1 : (mh1 : ℝ) ≤ ((max mh0 mh1 : ℚ) : ℝ) := by exact_mod_cast le_max_right mh0 mh1
    nlinarith only [hM.2, hle0, hle1, hs0, hs1]
  -- Extract `nMax`-th power caps at `b1` and `b2`
  have hcaps_of : ∀ (b : ℕ) (tbl0 tbl1 : AnchorTable) (lam : Fin 4 → ℕ → ℝ)
      (rays : List (ℤ × ℚ × List ℤ)) (lo lo_lo lo_hi c0 c1 c2 c3 : ℚ)
      (hRays : checkSubRays c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side rays = true)
      (hPows : checkSubPows c.nMax rays lo lo_lo lo_hi c0 c1 c2 c3 = true)
      (hsumm : ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam sec i| ^ n))
      (hm : ∀ sec : Fin 4, ∀ n : ℕ, 4 ≤ n → n ≤ c.nMax →
        let ((ml0, mh0), (ml1, mh1)) := sectorAffineBounds c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec n
        (1 - s) * (ml0 : ℝ) + s * (ml1 : ℝ) ≤ (∑' i, lam sec i ^ n) ∧ (∑' i, lam sec i ^ n) ≤ (1 - s) * (mh0 : ℝ) + s * (mh1 : ℝ)),
      (∀ i, |lam 0 i| ^ c.nMax ≤ (c0 : ℝ)) ∧ (∀ i, |lam 1 i| ^ c.nMax ≤ (c1 : ℝ)) ∧
      (∀ i, |lam 2 i| ^ c.nMax ≤ (c2 : ℝ)) ∧ (∀ i, |lam 3 i| ^ c.nMax ≤ (c3 : ℝ)) ∧
      (0 < lo ∧ 0 < lo_lo ∧ 0 < lo_hi ∧ lo_lo ≤ lo ^ c.nMax ∧ lo ^ c.nMax ≤ lo_hi ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3) := by
    intro b tbl0 tbl1 lam rays lo lo_lo lo_hi c0 c1 c2 c3 hRays hPows hsumm hm
    unfold checkSubRays at hRays; simp only [Bool.and_eq_true, decide_eq_true_eq] at hRays
    rcases hRays with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs0', hs1'⟩, hs2'⟩, hs3'⟩, hs4'⟩, hs5'⟩, hs6'⟩, hs7'⟩,
      hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩
    unfold checkSubPows at hPows; simp only [Bool.and_eq_true, decide_eq_true_eq] at hPows
    rcases hPows with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo_pos, hlolo_pos⟩, hlohi_pos⟩, hlo_lo⟩, hlo_hi⟩, hc1_pos⟩, hc2_pos⟩, hc3_pos⟩,
      hc0_le⟩, hc1_le⟩, hc2_le⟩, hc3_le⟩
    have abs_lt : ∀ (sec : Fin 4) (rP rN : ℤ × ℚ × List ℤ),
        rP.1 = 1 → rN.1 = -1 →
        checkRayNAffine c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec rP = true →
        checkRayNAffine c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec rN = true →
        ∀ i, |lam sec i| < ((max rP.2.1 rN.2.1 : ℚ) : ℝ) := fun sec rP rN hP hN hcP hcN i => by
      have h1 := polynomial_filterN_affine_tsum (lam sec) c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec rP hcP (hsumm sec) hs0 hs1 (hm sec) i
      have h2 := polynomial_filterN_affine_tsum (lam sec) c.p0 c.p1 c.a1Eff c.tLo c.tHi b c.nMax tbl0 tbl1 c.side sec rN hcN (hsumm sec) hs0 hs1 (hm sec) i
      rw [hP] at h1; rw [hN] at h2; push_cast at h1 h2 ⊢; rw [abs_lt]
      exact ⟨by linarith [le_max_right (rP.2.1 : ℝ) (rN.2.1 : ℝ)], by linarith [le_max_left (rP.2.1 : ℝ) (rN.2.1 : ℝ)]⟩
    exact ⟨
      fun i => (pow_le_pow_left₀ (abs_nonneg _) (abs_lt 0 _ _ hs0' hs1' hr0 hr1 i).le c.nMax).trans (by exact_mod_cast hc0_le),
      fun i => (pow_le_pow_left₀ (abs_nonneg _) (abs_lt 1 _ _ hs2' hs3' hr2 hr3 i).le c.nMax).trans (by exact_mod_cast hc1_le),
      fun i => (pow_le_pow_left₀ (abs_nonneg _) (abs_lt 2 _ _ hs4' hs5' hr4 hr5 i).le c.nMax).trans (by exact_mod_cast hc2_le),
      fun i => (pow_le_pow_left₀ (abs_nonneg _) (abs_lt 3 _ _ hs6' hs7' hr6 hr7 i).le c.nMax).trans (by exact_mod_cast hc3_le),
      ⟨hlo_pos, hlolo_pos, hlohi_pos, hlo_lo, hlo_hi, hc1_pos, hc2_pos, hc3_pos⟩⟩
  rcases hcaps_of c.b1 tbl0_1 tbl1_1 lam1 c.rays1 c.lo1 c.lo1_lo c.lo1_hi c.cap1_0 c.cap1_1 c.cap1_2 c.cap1_3 hRays1C hPows1C hsumm1 hmom1 with
    ⟨hcap1_0, hcap1_1, hcap1_2, hcap1_3, hlo1_pos, _, hlo1hi_pos, hlo1_lo_le, hlo1_le_hi, hc1_1_pos, hc1_2_pos, hc1_3_pos⟩
  rcases hcaps_of c.b2 tbl0_2 tbl1_2 lam2 c.rays2 c.lo2 c.lo2_lo c.lo2_hi c.cap2_0 c.cap2_1 c.cap2_2 c.cap2_3 hRays2C hPows2C hsumm2 hmom2 with
    ⟨_, hcap2_1, hcap2_2, hcap2_3, hlo2_pos, hlo2lo_pos, hlo2hi_pos, hlo2_lo_le, hlo2_le_hi, hc2_1_pos, hc2_2_pos, hc2_3_pos⟩
  unfold checkSubDomInit at hDomInitC
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hDomInitC
  rcases hDomInitC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdom1, hm1_0_ge⟩, hdom2⟩, hm2_0_ge⟩,
    hU1_le⟩, hU1_gt1⟩, hrel_nn⟩, hpow_cop⟩, hp0_le⟩, hq0_le⟩, htail2_nn⟩,
    hm1_1_nn⟩, hm1_2_nn⟩, hm1_3_nn⟩, hm2_1_nn⟩, hm2_2_nn⟩, hm2_3_nn⟩
  have hZ1_even : ∀ n : ℕ, Even n → 4 ≤ n →
      sys.Z n (c.b1 : ℝ) = (∑' i, lam1 0 i ^ n) + 4 * (∑' i, lam1 1 i ^ n) + 5 * (∑' i, lam1 2 i ^ n) + 3 * (∑' i, lam1 3 i ^ n) :=
    fun n hn h4 => by rw [ladderSpectralSystem_Z_eq _ _ _ hn h4 (Nat.cast_pos.mpr hb1_pos)]; exact h1I n h4
  have hZ2_even : ∀ n : ℕ, Even n → 4 ≤ n →
      sys.Z n (c.b2 : ℝ) = (∑' i, lam2 0 i ^ n) + 4 * (∑' i, lam2 1 i ^ n) + 5 * (∑' i, lam2 2 i ^ n) + 3 * (∑' i, lam2 3 i ^ n) :=
    fun n hn h4 => by rw [ladderSpectralSystem_Z_eq _ _ _ hn h4 (Nat.cast_pos.mpr hb2_pos)]; exact h2I n h4
  -- Dominant eigenvalue & `Z(2*n0, b1) ≤ u1_ceil`
  rcases extract_dominant_and_tail_oct lam1 (fun n => sys.Z n (c.b1 : ℝ)) c.nMax c.kMult hn4 hnEven hk1
      (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 0)
      (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 1)
      (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 2)
      (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 3)
      c.lo1 c.lo1_lo c.lo1_hi c.cap1_1 c.cap1_2 c.cap1_3 hsumm1 hZ1_even
      (hmass_ub c.b1 tbl0_1 tbl1_1 lam1 hmom1 0) (hmass_ub c.b1 tbl0_1 tbl1_1 lam1 hmom1 1)
      (hmass_ub c.b1 tbl0_1 tbl1_1 lam1 hmom1 2) (hmass_ub c.b1 tbl0_1 tbl1_1 lam1 hmom1 3)
      hcap1_1 hcap1_2 hcap1_3 hc1_1_pos hc1_2_pos hc1_3_pos
      hlo1_pos hlo1hi_pos hlo1_lo_le hlo1_le_hi hm1_0_ge hm1_1_nn hm1_2_nn hm1_3_nn
      hdom1 (hZ2n0_ge1 (c.b1 : ℝ) (Nat.cast_pos.mpr hb1_pos)) with ⟨i₀_1, _, htail1⟩
  have hZ2n0_le_U : sys.Z (2 * c.n0) (c.b1 : ℝ) ≤ (c.u1_ceil : ℝ) := by
    have ht2k := htail1 (2 * c.kMult) (by omega)
    have hmul_eq : c.nMax * (2 * c.kMult) = 2 * c.n0 := by dsimp [LadderSubChordCert.n0]; ring
    rw [hmul_eq] at ht2k
    have hc2k : |lam1 0 i₀_1| ^ (2 * c.n0) ≤ (c.cap1_0 : ℝ) ^ (2 * c.kMult) := by
      rw [← hmul_eq, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) c.nMax) (hcap1_0 i₀_1) (2 * c.kMult)
    have hU_rat : ((c.cap1_0 ^ (2 * c.kMult) +
        ((sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 0 - c.lo1_lo) ^ (2 * c.kMult) +
         (4 * cappedMassQ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 1) c.cap1_1 (2 * c.kMult) +
          5 * cappedMassQ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 2) c.cap1_2 (2 * c.kMult) +
          3 * cappedMassQ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b1 c.nMax tbl0_1 tbl1_1 c.side 3) c.cap1_3 (2 * c.kMult))) : ℚ) : ℝ) ≤ (c.u1_ceil : ℝ) := by
      exact_mod_cast hU1_le
    push_cast at ht2k hU_rat; linarith only [ht2k, hc2k, hU_rat]
  -- Initial temporal purity `1 - T(2*n0, b2) ≤ (chain.getD 0).2`
  have hT0 : 1 - sys.toPuritySystem1D.T (2 * c.n0) (c.b2 : ℝ) ≤ ((c.chain.getD 0 (1, 1)).2 : ℝ) := by
    rcases htrial with ⟨kt', hkt'⟩
    let E2n0 : Fin (sys.d (2 * c.n0)) → ℝ := fun k => sys.E (2 * c.n0) k + sys.a * ((2 * c.n0 : ℕ) : ℝ)
    have hd2n0 : 0 < sys.d (2 * c.n0) := sys.d_pos (2 * c.n0) ⟨c.n0, by omega⟩ (by omega)
    rcases Finset.exists_min_image Finset.univ E2n0 ⟨⟨0, hd2n0⟩, Finset.mem_univ _⟩ with ⟨k₀, _, hk₀_min⟩
    have hE0_le : E2n0 k₀ ≤ 0 := le_trans (hk₀_min kt' (Finset.mem_univ kt')) hkt'
    have hZ1_sum : ∑ k : Fin (sys.d (2 * c.n0)), Real.exp (-(c.b1 : ℝ) * E2n0 k) ≤ (c.u1_ceil : ℝ) := by
      rw [← sys.Z_eq (2 * c.n0) (c.b1 : ℝ) ⟨c.n0, by omega⟩ (by omega) (Nat.cast_pos.mpr hb1_pos)]; exact hZ2n0_le_U
    have htr := temp_transfer_gen c.b1 c.b2 c.eNum c.eDen hb1_pos hb12 heDen_pos hcop E2n0 k₀ hE0_le
      (U := (c.u1_ceil : ℝ)) (R := (c.relTail : ℝ)) (by exact_mod_cast hU1_gt1) (by exact_mod_cast hrel_nn)
      hZ1_sum (by exact_mod_cast hpow_cop)
    have hTeq : sys.toPuritySystem1D.T (2 * c.n0) (c.b2 : ℝ) =
        (∑ k : Fin (sys.d (2 * c.n0)), Real.exp (-(2 * (c.b2 : ℝ)) * E2n0 k)) /
          (∑ k : Fin (sys.d (2 * c.n0)), Real.exp (-(c.b2 : ℝ) * E2n0 k)) ^ 2 := by
      unfold PuritySystem1D.T
      change sys.Z (2 * c.n0) (2 * (c.b2 : ℝ)) / (sys.Z (2 * c.n0) (c.b2 : ℝ)) ^ 2 = _
      unfold SpectralSystem1D.Z
      rw [sys.Z_eq (2 * c.n0) (2 * (c.b2 : ℝ)) ⟨c.n0, by omega⟩ (by omega) (by positivity),
          sys.Z_eq (2 * c.n0) (c.b2 : ℝ) ⟨c.n0, by omega⟩ (by omega) (Nat.cast_pos.mpr hb2_pos)]
    have hq_rat : (1 : ℝ) - (1 + (c.relTail : ℝ))⁻¹ ^ 2 ≤ ((c.chain.getD 0 (1, 1)).2 : ℝ) := by
      have hq : ((1 - (1 + c.relTail)⁻¹ ^ 2 : ℚ) : ℝ) ≤ ((c.chain.getD 0 (1, 1)).2 : ℝ) := by exact_mod_cast hq0_le
      push_cast at hq; exact hq
    rw [hTeq]; linarith only [htr, hq_rat]
  -- Initial spatial purity `1 - S(n0, b2) ≤ (chain.getD 0).1`
  have hS0 : 1 - sys.toPuritySystem1D.S c.n0 (c.b2 : ℝ) ≤ ((c.chain.getD 0 (1, 1)).1 : ℝ) := by
    rcases extract_dominant_and_tail_oct lam2 (fun n => sys.Z n (c.b2 : ℝ)) c.nMax c.kMult hn4 hnEven hk1
        (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 0)
        (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 1)
        (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 2)
        (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 3)
        c.lo2 c.lo2_lo c.lo2_hi c.cap2_1 c.cap2_2 c.cap2_3 hsumm2 hZ2_even
        (hmass_ub c.b2 tbl0_2 tbl1_2 lam2 hmom2 0) (hmass_ub c.b2 tbl0_2 tbl1_2 lam2 hmom2 1)
        (hmass_ub c.b2 tbl0_2 tbl1_2 lam2 hmom2 2) (hmass_ub c.b2 tbl0_2 tbl1_2 lam2 hmom2 3)
        hcap2_1 hcap2_2 hcap2_3 hc2_1_pos hc2_2_pos hc2_3_pos
        hlo2_pos hlo2hi_pos hlo2_lo_le hlo2_le_hi hm2_0_ge hm2_1_nn hm2_2_nn hm2_3_nn
        hdom2 (hZ2n0_ge1 (c.b2 : ℝ) (Nat.cast_pos.mpr hb2_pos)) with ⟨i₀, hi₀, htail2⟩
    have hpowN : ∀ x : ℝ, x ^ c.nMax = |x| ^ c.nMax := fun x => by
      rcases hnEven with ⟨m, hm⟩; rw [show c.nMax = 2 * m by omega, pow_mul, pow_mul, sq_abs]
    set tail2Q : ℚ := (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 0 - c.lo2_lo) ^ c.kMult +
      (4 * cappedMassQ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 1) c.cap2_1 c.kMult +
       5 * cappedMassQ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 2) c.cap2_2 c.kMult +
       3 * cappedMassQ (sectorMassN c.p0 c.p1 c.a1Eff c.tLo c.tHi c.b2 c.nMax tbl0_2 tbl1_2 c.side 3) c.cap2_3 c.kMult)
    have hn0_eq : c.nMax * c.kMult = c.n0 := by dsimp [LadderSubChordCert.n0]; ring
    have hres : sys.Z c.n0 (c.b2 : ℝ) - |lam2 0 i₀| ^ c.n0 ≤ (tail2Q : ℝ) := by
      simpa only [hn0_eq] using htail2 c.kMult hk1
    have hZn0_pos : 0 < sys.Z c.n0 (c.b2 : ℝ) := sys.Z_pos hn0_even hn0_4 (Nat.cast_pos.mpr hb2_pos)
    have hZ2n0_ge_dom : |lam2 0 i₀| ^ (2 * c.n0) ≤ sys.Z (2 * c.n0) (c.b2 : ℝ) := by
      rw [hZ2_even (2 * c.n0) ⟨c.n0, by omega⟩ (by omega)]
      have h0 : |lam2 0 i₀| ^ (2 * c.n0) ≤ ∑' i, lam2 0 i ^ (2 * c.n0) := by
        have hrew : ∀ i, lam2 0 i ^ (2 * c.n0) = |lam2 0 i| ^ (2 * c.n0) := fun i => by rw [pow_mul, ← sq_abs, ← pow_mul]
        simp_rw [hrew]; exact (hsumm2 0 (2 * c.n0) (by omega)).le_tsum i₀ (fun k _ => pow_nonneg (abs_nonneg _) _)
      have hnn : ∀ sec : Fin 4, 0 ≤ ∑' i, lam2 sec i ^ (2 * c.n0) := fun sec => by
        have hrew : ∀ i, lam2 sec i ^ (2 * c.n0) = |lam2 sec i| ^ (2 * c.n0) := fun i => by rw [pow_mul, ← sq_abs, ← pow_mul]
        simp_rw [hrew]; exact tsum_nonneg fun k => pow_nonneg (abs_nonneg _) _
      linarith only [h0, hnn 1, hnn 2, hnn 3]
    have hlo_pos' : 0 < (c.lo2_lo : ℝ) := by exact_mod_cast hlo2lo_pos
    have hdom_ge : (c.lo2_lo : ℝ) ^ c.kMult ≤ |lam2 0 i₀| ^ c.n0 := by
      rw [← hn0_eq, pow_mul]
      exact pow_le_pow_left₀ hlo_pos'.le
        (le_trans (by exact_mod_cast hlo2_lo_le) (pow_le_pow_left₀ (by exact_mod_cast hlo2_pos.le) hi₀.le c.nMax)) c.kMult
    have hZ2n0_ge_dom2 : (|lam2 0 i₀| ^ c.n0) ^ 2 ≤ sys.Z (2 * c.n0) (c.b2 : ℝ) := by
      simpa only [← pow_mul, show c.n0 * 2 = 2 * c.n0 by omega] using hZ2n0_ge_dom
    have hp_rat : (1 : ℝ) - (1 + (tail2Q : ℝ) / (c.lo2_lo : ℝ) ^ c.kMult)⁻¹ ^ 2 ≤ ((c.chain.getD 0 (1, 1)).1 : ℝ) := by
      have hp : ((1 - (1 + tail2Q / c.lo2_lo ^ c.kMult)⁻¹ ^ 2 : ℚ) : ℝ) ≤ ((c.chain.getD 0 (1, 1)).1 : ℝ) := by exact_mod_cast hp0_le
      push_cast at hp; exact hp
    exact purity_of_dom_tail hZn0_pos (pow_pos hlo_pos' c.kMult) hdom_ge (by exact_mod_cast htail2_nn) hres hZ2n0_ge_dom2 hp_rat
  -- Run inductive bootstrap chain to `(c.L_min, c.b_fin)`!
  have hfin := boot_chain_sound sys.toPuritySystem1D c.chain c.n0 c.b2 hn0_even hn0_4 hb2_pos hBootC hS0 hT0
  have hG5 : bootstrapCoeff (1 / 100 : ℝ) ≤ 5 := by unfold bootstrapCoeff; norm_num
  have hLmin_even : Even c.L_min := by
    dsimp [LadderSubChordCert.L_min]
    rcases hn0_even with ⟨m, hm⟩; exact ⟨2 ^ c.rounds * m, by rw [hm]; ring⟩
  have hLmin_4 : 4 ≤ c.L_min := by
    dsimp [LadderSubChordCert.L_min]
    have hpow : 1 ≤ 2 ^ c.rounds := Nat.one_le_pow _ _ (by norm_num); nlinarith
  have hbfin_pos : (0 : ℝ) < (c.b_fin : ℝ) := by
    dsimp [LadderSubChordCert.b_fin]
    exact_mod_cast mul_pos (Nat.pos_of_ne_zero (by positivity)) hb2_pos
  have hd_pos : 0 < sys.d L := sys.d_pos L hL_even (by omega)
  rcases Finset.exists_min_image Finset.univ (sys.E L) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ with ⟨k₀, _, hk₀_min⟩
  have hres := uniform_gap_from_purities sys.toPuritySystem1D sys.interp
    (n₀ := c.L_min) (b₀ := (c.b_fin : ℝ)) (u₀ := 1 / 100) (C := 5)
    hLmin_even hLmin_4 hbfin_pos (by norm_num) (by norm_num) hG5 (by norm_num) (by norm_num)
    hfin.1 (by dsimp [LadderSubChordCert.L_min, LadderSubChordCert.b_fin, LadderSubChordCert.rounds]; exact hfin.2) hL_even hL_ge
    (fun k => sys.E L k + sys.a * (L : ℝ)) k₀
    (fun k => by linarith only [hk₀_min k (Finset.mem_univ k)])
    (fun bR hbR => sys.Z_eq L bR hL_even (by omega) hbR)
  have h20 : (1 : ℝ) / (5 * (1 / 100 : ℝ)) = 20 := by norm_num
  let e := Fintype.equivFin (LadderCfg L)
  refine ⟨e.symm k₀, fun k => ?_, fun k hne => ?_⟩
  · have h := hk₀_min (e k) (Finset.mem_univ _)
    simpa [sys, ladderSpectralSystem, e, show 3 ≤ L by omega] using h
  · have hne' : e k ≠ k₀ := fun heq => hne (by simpa [e] using congrArg e.symm heq)
    have h := hres.2 (e k) hne'
    rw [h20] at h
    have h' : Real.log 20 / (c.b_fin : ℝ) < sys.E L (e k) - sys.E L k₀ := by linarith only [h]
    simpa [sys, ladderSpectralSystem, e, show 3 ≤ L by omega] using h'

end LadderSpin12.LadderIntervalFilter
