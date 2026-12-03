import Mathlib.Tactic
import LadderSpin12.LadderPSDMPS
import LadderSpin12.LadderIntervalFilter

/-!
# Pure-Kernel PSD 2-Site Reflection-Positive MPS Verifier & RP Downward Transfer

This module closes the variational Rayleigh witness gap for all 24 production chords
with zero external oracles (`0 sorry`, `0 native_decide`, standard Lean axioms only):

1. **Section 1 (`RP_downward_var`)**:
   Reflection-positivity subadditivity of even-ring partition functions
   `Z_ladder (2*k*n) ≤ (Z_ladder (2*n))^k` for all `b > 0` proves that a variational
   Rayleigh witness for all even `L = 2*m ≥ 2*m₀` implies an exact real Rayleigh
   witness on **every** even ring `2*n ≥ 4`.
2. **Section 2 (Computable Pure-Kernel Checker `checkPSDMPSChordCert`)**:
   Verifies `U(1) × Σ` tensor symmetry, exact `(ΔM, Σ)` orbit partitions,
   `O(χ^3)` `T_2 *ᵥ v₀` / `T_2' *ᵥ u₀` residuals, `Tr(T_2)`, `F_e` / `F_o`,
   sparse 24-entry `h2_RP_sz` + diagonal `h2_V_rung` contractions,
   pure-integer `roundDiv` block Cholesky + Gershgorin certificates on `0+`, `0-`,
   and all `ΔM > 0` blocks, and endpoint Davis–Kahan + PSD trace-tail bounds at `p₀, p₁`.
3. **Section 3 (Soundness Theorem `psd_mps_chord_var`)**:
   `checkPSDMPSChordCert cert = true` proves the exact `hvar` premise required by
   `LadderIntervalFilter.ladder_subchord_gap_of_var` on `[cert.p0, cert.p1]`.
-/

namespace LadderSpin12.LadderPSDMPSCheck

open Matrix
open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12
open LadderSpin12.LadderHamiltonian
open LadderSpin12.LadderOctahedralTransfer
open LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderPSDMPS

/-! ## Section 1: Reflection-Positivity Downward Energy Transfer (`RP_downward_var`) -/

private lemma tsum_pow_le_pow_tsum {x : ℕ → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : Summable x)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑' i, x i ^ k) ≤ (∑' i, x i) ^ k := by
  set S : ℝ := ∑' i, x i
  have hS_nn : 0 ≤ S := tsum_nonneg hx_nn
  have hle_S : ∀ i, x i ≤ S := fun i => hx_sum.le_tsum i (fun j _ => hx_nn j)
  have hpt : ∀ i, x i ^ k ≤ S ^ (k - 1) * x i := fun i => by
    have hpow : x i ^ k = x i ^ (k - 1) * x i := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx_nn i) (hle_S i) (k - 1)) (hx_nn i)
  have hsum_k : Summable (fun i => x i ^ k) :=
    Summable.of_nonneg_of_le (fun i => pow_nonneg (hx_nn i) k) hpt (hx_sum.mul_left _)
  calc ∑' i, x i ^ k
      ≤ ∑' i, S ^ (k - 1) * x i := hsum_k.tsum_le_tsum hpt (hx_sum.mul_left _)
    _ = S ^ (k - 1) * S := by rw [tsum_mul_left]
    _ = S ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]

private lemma add_pow_ge_sum_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k + b ^ k ≤ (a + b) ^ k := by
  have h1 : a ^ k ≤ a * (a + b) ^ (k - 1) := by
    rw [show a ^ k = a * a ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) (k - 1)) ha
  have h2 : b ^ k ≤ b * (a + b) ^ (k - 1) := by
    rw [show b ^ k = b * b ^ (k - 1) by rw [← pow_succ', show k - 1 + 1 = k by omega]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by linarith) (k - 1)) hb
  have h3 : (a + b) ^ k = (a + b) * (a + b) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  nlinarith

private lemma weight_pow_le {w s : ℝ} (hw : 1 ≤ w) (hs : 0 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    w * s ^ k ≤ (w * s) ^ k := by
  rw [mul_pow]
  have hw_le : w ≤ w ^ k := by
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ k := pow_le_pow_right₀ hw hk
  exact mul_le_mul_of_nonneg_right hw_le (pow_nonneg hs k)

/-- Reflection-positivity downward variational transfer:
if `H_RP_ladder (2*m)` has shifted ground energy `≤ 0` for all `m ≥ m₀`, then
`H_RP_ladder (2*n)` has a real Rayleigh witness `≤ 0` for **every** `n ≥ 2`! -/
theorem RP_downward_var {Jp Jl a : ℝ} (hJl : 0 ≤ Jl) {m₀ n : ℕ} (hn : 2 ≤ n)
    (hvar_tail : ∀ m : ℕ, m₀ ≤ m → (hm : 2 ≤ m) →
      ∃ φ : LadderCfg (2 * m) → ℝ, 0 < dotProduct φ φ ∧
        dotProduct φ ((H_RP_ladder (2 * m) (by omega) Jp Jl rotI).mulVec φ) +
          (a * ((2 * m : ℕ) : ℝ)) * dotProduct φ φ ≤ 0) :
    ∃ φ : LadderCfg (2 * n) → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder (2 * n) (by omega) Jp Jl rotI).mulVec φ) +
        (a * ((2 * n : ℕ) : ℝ)) * dotProduct φ φ ≤ 0 := by
  let k : ℕ := max m₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hkn_m0 : m₀ ≤ k * n := by
    calc m₀ ≤ k := le_max_left _ _
      _ = k * 1 := (mul_one k).symm
      _ ≤ k * n := Nat.mul_le_mul_left k (by omega)
  have hkn_2 : 2 ≤ k * n := by nlinarith
  rcases hvar_tail (k * n) hkn_m0 hkn_2 with ⟨φb, hφb_pos, hφb_le⟩
  rcases exists_eig_le_of_rayleigh_ladder (by omega) Jp Jl a rotI φb hφb_pos hφb_le with ⟨jb, hjb⟩
  -- For EVERY `b > 0`, `1 ≤ Z_ladder (2*n) ... b` by RP subadditivity `Z(2*k*n) ≤ Z(2*n)^k`!
  have hZ2n_ge1 : ∀ b : ℝ, 0 < b → 1 ≤ Z_ladder (2 * n) (by omega) Jp Jl a rotI b := by
    intro b hb
    have hZbig_ge1 : 1 ≤ Z_ladder (2 * (k * n)) (by omega) Jp Jl a rotI b := by
      rw [Z_ladder_eq_sum_exp (2 * (k * n)) (by omega) Jp Jl a rotI b]
      have hterm : 1 ≤ Real.exp (-b * ((H_RP_ladder_isHermitian (2 * (k * n)) (by omega) Jp Jl rotI).eigenvalues jb +
          a * ((2 * (k * n) : ℕ) : ℝ))) := Real.one_le_exp (by nlinarith)
      exact hterm.trans (Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ jb))
    rcases ladder_O_four_sector_moments Jp hJl a hb with ⟨lam, hsumm, hI, _, _, _⟩
    have h2n4 : 4 ≤ 2 * n := by omega
    have h2kn4 : 4 ≤ 2 * (k * n) := by omega
    have hsec_le : ∀ sec : Fin 4,
        (∑' i, lam sec i ^ (2 * (k * n))) ≤ (∑' i, lam sec i ^ (2 * n)) ^ k := fun sec => by
      have hev1 : ∀ i, lam sec i ^ (2 * n) = |lam sec i| ^ (2 * n) := fun i => by
        rw [pow_mul, ← sq_abs, ← pow_mul]
      have hev2 : ∀ i, lam sec i ^ (2 * (k * n)) = (|lam sec i| ^ (2 * n)) ^ k := fun i => by
        rw [show 2 * (k * n) = (2 * n) * k by ring, pow_mul, hev1 i]
      simp_rw [hev1, hev2]
      exact tsum_pow_le_pow_tsum (fun i => pow_nonneg (abs_nonneg _) _) (hsumm sec (2 * n) h2n4) hk1
    have hs_nn : ∀ sec : Fin 4, 0 ≤ ∑' i, lam sec i ^ (2 * n) := fun sec => by
      have hev : ∀ i, lam sec i ^ (2 * n) = |lam sec i| ^ (2 * n) := fun i => by
        rw [pow_mul, ← sq_abs, ← pow_mul]
      simp_rw [hev]; exact tsum_nonneg fun i => pow_nonneg (abs_nonneg _) _
    set s0 := ∑' i, lam 0 i ^ (2 * n)
    set s1 := ∑' i, lam 1 i ^ (2 * n)
    set s2 := ∑' i, lam 2 i ^ (2 * n)
    set s3 := ∑' i, lam 3 i ^ (2 * n)
    have hZsub : Z_ladder (2 * (k * n)) (by omega) Jp Jl a rotI b ≤
        (Z_ladder (2 * n) (by omega) Jp Jl a rotI b) ^ k := by
      rw [hI (2 * (k * n)) h2kn4, hI (2 * n) h2n4]
      have h0 := hsec_le 0
      have h1 := mul_le_mul_of_nonneg_left (hsec_le 1) (by norm_num : (0 : ℝ) ≤ 4)
      have h2 := mul_le_mul_of_nonneg_left (hsec_le 2) (by norm_num : (0 : ℝ) ≤ 5)
      have h3 := mul_le_mul_of_nonneg_left (hsec_le 3) (by norm_num : (0 : ℝ) ≤ 3)
      have hw1 := weight_pow_le (by norm_num : (1 : ℝ) ≤ 4) (hs_nn 1) hk1
      have hw2 := weight_pow_le (by norm_num : (1 : ℝ) ≤ 5) (hs_nn 2) hk1
      have hw3 := weight_pow_le (by norm_num : (1 : ℝ) ≤ 3) (hs_nn 3) hk1
      have h4s1 : 0 ≤ (4 : ℝ) * s1 := mul_nonneg (by norm_num) (hs_nn 1)
      have h5s2 : 0 ≤ (5 : ℝ) * s2 := mul_nonneg (by norm_num) (hs_nn 2)
      have h3s3 : 0 ≤ (3 : ℝ) * s3 := mul_nonneg (by norm_num) (hs_nn 3)
      have ha1 := add_pow_ge_sum_pow (hs_nn 0) h4s1 hk1
      have ha2 := add_pow_ge_sum_pow (add_nonneg (hs_nn 0) h4s1) h5s2 hk1
      have ha3 := add_pow_ge_sum_pow (add_nonneg (add_nonneg (hs_nn 0) h4s1) h5s2) h3s3 hk1
      linarith
    have hZnn : 0 ≤ Z_ladder (2 * n) (by omega) Jp Jl a rotI b := by
      rw [Z_ladder_eq_sum_exp (2 * n) (by omega) Jp Jl a rotI b]
      exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    by_contra hlt; push_neg at hlt
    have hpow_lt : (Z_ladder (2 * n) (by omega) Jp Jl a rotI b) ^ k < 1 := by
      calc (Z_ladder (2 * n) (by omega) Jp Jl a rotI b) ^ k
          ≤ (Z_ladder (2 * n) (by omega) Jp Jl a rotI b) ^ 1 := pow_le_pow_of_le_one hZnn hlt.le hk1
        _ < 1 := by simpa using hlt
    linarith
  -- Letting `b → +∞` forces `min_j (E_j + a * 2n) ≤ 0`!
  let hH := H_RP_ladder_isHermitian (2 * n) (by omega) Jp Jl rotI
  have hne : (Finset.univ : Finset (LadderCfg (2 * n))).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ hH.eigenvalues hne with ⟨k₀, _, hk₀_min⟩
  have hE0_le : hH.eigenvalues k₀ + a * ((2 * n : ℕ) : ℝ) ≤ 0 := by
    by_contra hpos; push_neg at hpos
    set δ : ℝ := hH.eigenvalues k₀ + a * ((2 * n : ℕ) : ℝ)
    set d : ℕ := Fintype.card (LadderCfg (2 * n))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 0 < d := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
      exact_mod_cast this
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by
      have : 1 ≤ d := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
      exact_mod_cast this)
    set b : ℝ := (Real.log (d : ℝ) + 1) / δ
    have hb_pos : 0 < b := div_pos (by linarith) hpos
    have hZ1 := hZ2n_ge1 b hb_pos
    rw [Z_ladder_eq_sum_exp (2 * n) (by omega) Jp Jl a rotI b] at hZ1
    have hZ_ub : ∑ j : LadderCfg (2 * n), Real.exp (-b * (hH.eigenvalues j + a * ((2 * n : ℕ) : ℝ))) ≤
        (d : ℝ) * Real.exp (-b * δ) := by
      have hpt : ∀ j : LadderCfg (2 * n),
          Real.exp (-b * (hH.eigenvalues j + a * ((2 * n : ℕ) : ℝ))) ≤ Real.exp (-b * δ) := fun j => by
        apply Real.exp_le_exp.mpr
        have := hk₀_min j (Finset.mem_univ j)
        nlinarith
      calc ∑ j : LadderCfg (2 * n), Real.exp (-b * (hH.eigenvalues j + a * ((2 * n : ℕ) : ℝ)))
          ≤ ∑ _ : LadderCfg (2 * n), Real.exp (-b * δ) := Finset.sum_le_sum fun j _ => hpt j
        _ = (d : ℝ) * Real.exp (-b * δ) := by simp [d]
    have hbd : -b * δ = -(Real.log (d : ℝ) + 1) := by dsimp [b]; field_simp [hpos.ne']
    have hexp_eq : (d : ℝ) * Real.exp (-b * δ) = Real.exp (-1) := by
      rw [hbd, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hd_pos]
      field_simp [hd_pos.ne']
    have hexp_lt1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  -- Ground eigenvector `φ := col k₀` of `hH.eigenvectorUnitary` is the real Rayleigh witness!
  let U : Matrix (LadderCfg (2 * n)) (LadderCfg (2 * n)) ℝ := hH.eigenvectorUnitary
  let φ : LadderCfg (2 * n) → ℝ := fun i => U i k₀
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : H_RP_ladder (2 * n) (by omega) Jp Jl rotI = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hφ_norm : dotProduct φ φ = 1 := by
    have h := congrFun (congrFun hU_orth k₀) k₀
    simpa [dotProduct, φ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hφ_eig : (H_RP_ladder (2 * n) (by omega) Jp Jl rotI).mulVec φ = hH.eigenvalues k₀ • φ := by
    ext i
    have h1 : H_RP_ladder (2 * n) (by omega) Jp Jl rotI * U = U * Matrix.diagonal hH.eigenvalues := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_orth, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 i) k₀
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at h2
    simpa [Matrix.mulVec, dotProduct, φ, Pi.smul_apply, smul_eq_mul, mul_comm] using h2
  refine ⟨φ, by rw [hφ_norm]; norm_num, ?_⟩
  rw [hφ_eig, dotProduct_smul, hφ_norm, smul_eq_mul, mul_one, mul_one]
  exact hE0_le

/-! ## Section 2: Computable Pure-Kernel PSD MPS Certificate Checker -/

def mPhysInt : ℕ → ℤ
  | 1 => 1
  | 3 => -1
  | _ => 0

def sigPhysNat : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | n => n

def sigPhysSgnInt : ℕ → ℤ
  | 2 => -1
  | _ => 1

def tauLadNat : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | n => n

def epsLadInt : ℕ → ℤ
  | 1 => -1
  | 3 => -1
  | _ => 1

def v4IntNat : ℕ → ℤ
  | 0 => -3
  | _ => 1

/-- Exact 24 nonzero entries `(p, q, val)` of `h2_RP_sz_int` (with `p = 4*a1 + a2`, `q = 4*b1 + b2`). -/
def h2LegSparse : List (ℕ × ℕ × ℤ) :=
  [ (5, 5, 1),   (7, 7, -1),  (13, 13, -1), (15, 15, 1),
    (6, 9, 1),   (9, 6, 1),   (7, 10, 1),   (10, 7, 1),
    (10, 13, 1), (13, 10, 1), (11, 14, 1),  (14, 11, 1),
    (0, 10, -1), (10, 0, -1), (2, 8, -1),   (8, 2, -1),
    (0, 7, 1),   (7, 0, 1),   (0, 13, 1),   (13, 0, 1),
    (1, 4, -1),  (4, 1, -1),  (3, 12, -1),  (12, 3, -1) ]

/-- Compact pure-kernel PSD 2-site reflection-positive integer MPS chord certificate. -/
structure PSDMPSChordCert where
  isLam : Bool
  p0 : ℚ
  p1 : ℚ
  a0 : ℚ
  a1 : ℚ
  m0 : ℕ
  chi : ℕ
  hM : Array ℤ
  sigPair : Array ℕ
  sigSgn : Array ℤ
  plusOrbits : Array (ℕ × ℕ × ℕ)
  minusOrbits : Array (ℕ × ℕ × ℕ)
  posBlocks : Array (ℤ × Array (ℕ × ℕ) × Array (Array ℤ))
  ARows : Array (Array (Array ℤ))
  v0Coords : Array ℤ
  u0Coords : Array ℤ
  qCap : ℚ
  cShiftFrac : ℚ
  etaV : ℚ
  etaU : ℚ
  hFHi0 : ℚ
  hFHi1 : ℚ
  scaleNum : ℤ
  scaleDen : ℤ
  chol0Plus : Array (Array ℤ)
  chol0Minus : Array (Array ℤ)

/-! ### Linear-pass `List (List ℤ)` matrix operations (zero random indexing in kernel!) -/

def matTransposeList (χ : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  List.ofFn fun j : Fin χ => M.map fun row => row.getD j.1 0

def matAddList (X Y : List (List ℤ)) : List (List ℤ) :=
  List.zipWith (fun rx ry => List.zipWith (· + ·) rx ry) X Y

def matScaleList (s : ℤ) (X : List (List ℤ)) : List (List ℤ) :=
  X.map fun row => row.map (s * ·)

def matMulList (χ : ℕ) (X Y : List (List ℤ)) : List (List ℤ) :=
  let Yt := matTransposeList χ Y
  X.map fun rowX => Yt.map fun colY => dotList rowX colY

def matFrobDotList (X Y : List (List ℤ)) : ℤ :=
  (List.zipWith dotList X Y).foldl (· + ·) 0

def matFrobSqList (X : List (List ℤ)) : ℤ := matFrobDotList X X

def matZeroList (χ : ℕ) : List (List ℤ) :=
  List.replicate χ (List.replicate χ 0)

def arrMatToList (M : Array (Array ℤ)) : List (List ℤ) :=
  M.toList.map Array.toList

def applyEAList (χ : ℕ) (A4 : List (List (List ℤ))) (V : List (List ℤ)) : List (List ℤ) :=
  A4.foldl (fun acc As =>
    matAddList acc (matMulList χ (matMulList χ As V) (matTransposeList χ As))) (matZeroList χ)

def applyEATList (χ : ℕ) (A4 : List (List (List ℤ))) (U : List (List ℤ)) : List (List ℤ) :=
  A4.foldl (fun acc As =>
    matAddList acc (matMulList χ (matMulList χ (matTransposeList χ As) U) As)) (matZeroList χ)

def orbitVecEntry (sigPair : Array ℕ) (sigSgn : Array ℤ) (signMult : ℤ)
    (orbits : Array (ℕ × ℕ × ℕ)) (coords : Array ℤ) (a c : ℕ) : ℤ :=
  sumIntBelow orbits.size fun k =>
    let (oa, oc, w) := orbits.getD k (0, 0, 0)
    let cv := coords.getD k 0
    let t1 : ℤ := if a == oa && c == oc then cv else 0
    let sa := sigPair.getD oa 0
    let sc := sigPair.getD oc 0
    let sgn := sigSgn.getD oa 0 * sigSgn.getD oc 0
    let t2 : ℤ := if w == 2 && a == sa && c == sc then signMult * sgn * cv else 0
    t1 + t2

def buildOrbitMatList (χ : ℕ) (sigPair : Array ℕ) (sigSgn : Array ℤ)
    (orbits : Array (ℕ × ℕ × ℕ)) (coords : Array ℤ) : List (List ℤ) :=
  List.ofFn fun a : Fin χ =>
    List.ofFn fun c : Fin χ =>
      orbitVecEntry sigPair sigSgn 1 orbits coords a.1 c.1

def orbitHitCount (sigPair : Array ℕ) (orbits : Array (ℕ × ℕ × ℕ)) (a c : ℕ) : ℤ :=
  sumIntBelow orbits.size fun k =>
    let (oa, oc, w) := orbits.getD k (0, 0, 0)
    let sa := sigPair.getD oa 0
    let sc := sigPair.getD oc 0
    (if a == oa && c == oc then 1 else 0) +
    (if w == 2 && a == sa && c == sc then 1 else 0)

def posBlockHitCount (posBlocks : Array (ℤ × Array (ℕ × ℕ) × Array (Array ℤ))) (a c : ℕ) : ℤ :=
  sumIntBelow posBlocks.size fun bi =>
    let pairs := (posBlocks.getD bi (0, #[], #[])).2.1
    sumIntBelow pairs.size fun k =>
      let (pa, pc) := pairs.getD k (0, 0)
      if a == pa && c == pc then 1 else 0

def eaEntry (A : Array (Array (Array ℤ))) (a c b d : ℕ) : ℤ :=
  get3 A 0 a b * get3 A 0 c d + get3 A 1 a b * get3 A 1 c d +
  get3 A 2 a b * get3 A 2 c d + get3 A 3 a b * get3 A 3 c d

def buildIdx0 (χ : ℕ) (hM : Array ℤ) : List (ℕ × ℕ) :=
  (List.range χ).flatMap fun a =>
    ((List.range χ).filter fun c => hM.getD a 0 == hM.getD c 0).map fun c => (a, c)

def buildOrbitERows (A : Array (Array (Array ℤ))) (sigPair : Array ℕ) (sigSgn : Array ℤ)
    (signMult : ℤ) (orbits : Array (ℕ × ℕ × ℕ)) (idx0 : List (ℕ × ℕ)) : Array (List ℤ) :=
  Array.ofFn fun i : Fin orbits.size =>
    let (oa, oc, w) := orbits.getD i.1 (0, 0, 0)
    let sa := sigPair.getD oa 0
    let sc := sigPair.getD oc 0
    let sgn := sigSgn.getD oa 0 * sigSgn.getD oc 0
    idx0.map fun (b, d) =>
      eaEntry A oa oc b d +
        if w == 2 then signMult * sgn * eaEntry A sa sc b d else 0

def buildPosERows (A : Array (Array (Array ℤ))) (pairs : Array (ℕ × ℕ)) : Array (List ℤ) :=
  let pairList := pairs.toList
  Array.ofFn fun i : Fin pairs.size =>
    let (a, c) := pairs.getD i.1 (0, 0)
    pairList.map fun (b, d) => eaEntry A a c b d

def roundRatMulInt (q : ℚ) (x : ℤ) : ℤ :=
  roundDiv (q.num * x) (q.den : ℤ)

/-- Pure-integer rounding of `q_diag * (if i=j then w_i else 0) + q_rank1 * wc_i * wc_j - T_ij * scaleNum / scaleDen`. -/
def aFn0Plus (lam2Scale cScale : ℚ) (scaleNum scaleDen : ℤ)
    (orbits : Array (ℕ × ℕ × ℕ)) (v0Coords : Array ℤ) (ERows : Array (List ℤ))
    (i j : ℕ) : ℤ :=
  let tIJ := dotList (ERows.getD i []) (ERows.getD j [])
  let wi : ℤ := ((orbits.getD i (0, 0, 0)).2.2 : ℤ)
  let wj : ℤ := ((orbits.getD j (0, 0, 0)).2.2 : ℤ)
  let wci := wi * v0Coords.getD i 0
  let wcj := wj * v0Coords.getD j 0
  let dc : ℤ := (cScale.den : ℤ)
  if i == j then
    let dl : ℤ := (lam2Scale.den : ℤ)
    let den : ℤ := dl * dc * scaleDen
    let num : ℤ := lam2Scale.num * wi * dc * scaleDen +
      cScale.num * (wci * wcj) * dl * scaleDen -
      tIJ * scaleNum * dl * dc
    roundDiv num den
  else
    let den : ℤ := dc * scaleDen
    let num : ℤ := cScale.num * (wci * wcj) * scaleDen - tIJ * scaleNum * dc
    roundDiv num den

def aFn0Minus (lam2Scale : ℚ) (scaleNum scaleDen : ℤ)
    (orbits : Array (ℕ × ℕ × ℕ)) (ERows : Array (List ℤ)) (i j : ℕ) : ℤ :=
  let tIJ := dotList (ERows.getD i []) (ERows.getD j [])
  if i == j then
    let wi : ℤ := ((orbits.getD i (0, 0, 0)).2.2 : ℤ)
    let dl : ℤ := (lam2Scale.den : ℤ)
    roundDiv (lam2Scale.num * wi * scaleDen - tIJ * scaleNum * dl) (dl * scaleDen)
  else
    roundDiv (-(tIJ * scaleNum)) scaleDen

def aFnPos (lam2Scale : ℚ) (scaleNum scaleDen : ℤ) (ERows : Array (List ℤ)) (i j : ℕ) : ℤ :=
  let tIJ := dotList (ERows.getD i []) (ERows.getD j [])
  if i == j then
    let dl : ℤ := (lam2Scale.den : ℤ)
    roundDiv (lam2Scale.num * scaleDen - tIJ * scaleNum * dl) (dl * scaleDen)
  else
    roundDiv (-(tIJ * scaleNum)) scaleDen

def checkHFHi (Jp Jl a hFHi : ℚ) : Bool :=
  let hFSq : ℚ :=
    (List.range 16).foldl (fun acc p =>
      let a1 := (p / 4) % 4; let a2 := p % 4
      (List.range 16).foldl (fun acc2 q =>
        let b1 := (q / 4) % 4; let b2 := q % 4
        let legVal : ℤ := h2_RP_sz_int ⟨a1, Nat.mod_lt _ (by omega)⟩ ⟨a2, Nat.mod_lt _ (by omega)⟩
          ⟨b1, Nat.mod_lt _ (by omega)⟩ ⟨b2, Nat.mod_lt _ (by omega)⟩
        let diagVal : ℚ := if p == q then Jp * ((v4IntNat a1 + v4IntNat a2 : ℤ) : ℚ) / 8 + a else 0
        let entry : ℚ := Jl * (legVal : ℚ) / 2 + diagVal
        acc2 + entry * entry) acc) 0
  decide (0 ≤ hFHi ∧ hFSq ≤ hFHi * hFHi)

def checkSymmAndPart (c : PSDMPSChordCert) : Bool :=
  let χ := c.chi
  decide (0 < χ ∧ 2 ≤ c.m0 ∧ c.p0 < c.p1 ∧ 0 ≤ c.p0 ∧
    c.hM.size = χ ∧ c.sigPair.size = χ ∧ c.sigSgn.size = χ ∧
    c.ARows.size = 4 ∧ c.v0Coords.size = c.plusOrbits.size ∧
    c.u0Coords.size = c.plusOrbits.size ∧
    0 < c.scaleNum ∧ 0 < c.scaleDen ∧
    0 ≤ c.qCap ∧ c.qCap < 1 ∧ 0 ≤ c.cShiftFrac ∧
    0 ≤ c.etaV ∧ 0 ≤ c.etaU) &&
  -- Matrix dimensions `4 × χ × χ`
  allBelow 4 (fun s =>
    decide ((c.ARows.getD s #[]).size = χ) &&
    allBelow χ (fun a => decide (((c.ARows.getD s #[]).getD a #[]).size = χ))) &&
  -- `Σ` involution & `U(1)` parity on bond space
  allBelow χ (fun a =>
    let sa := c.sigPair.getD a 0
    let sg := c.sigSgn.getD a 0
    decide (sa < χ ∧ c.sigPair.getD sa 0 = a ∧ (sg = 1 ∨ sg = -1) ∧
      c.sigSgn.getD sa 0 = sg ∧ c.hM.getD sa 0 = -(c.hM.getD a 0))) &&
  -- `U(1) × Σ` symmetry on `A[0..3]`
  allBelow 4 (fun s =>
    allBelow χ (fun a =>
      allBelow χ (fun b =>
        let v := get3 c.ARows s a b
        let u1Ok := if c.hM.getD a 0 - c.hM.getD b 0 == mPhysInt s then true else (v == 0)
        let sigOk := get3 c.ARows (sigPhysNat s) (c.sigPair.getD a 0) (c.sigPair.getD b 0) ==
          sigPhysSgnInt s * c.sigSgn.getD a 0 * c.sigSgn.getD b 0 * v
        u1Ok && sigOk))) &&
  -- `plusOrbits` validity
  allBelow c.plusOrbits.size (fun k =>
    let (oa, oc, w) := c.plusOrbits.getD k (0, 0, 0)
    let sa := c.sigPair.getD oa 0; let sc := c.sigPair.getD oc 0
    let sgn := c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0
    decide (oa < χ ∧ oc < χ ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
      ((w = 1 ∧ sa = oa ∧ sc = oc ∧ sgn = 1) ∨ (w = 2 ∧ ¬(sa = oa ∧ sc = oc))))) &&
  -- `minusOrbits` validity
  allBelow c.minusOrbits.size (fun k =>
    let (oa, oc, w) := c.minusOrbits.getD k (0, 0, 0)
    let sa := c.sigPair.getD oa 0; let sc := c.sigPair.getD oc 0
    let sgn := c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0
    decide (oa < χ ∧ oc < χ ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
      ((w = 1 ∧ sa = oa ∧ sc = oc ∧ sgn = -1) ∨ (w = 2 ∧ ¬(sa = oa ∧ sc = oc))))) &&
  -- Exact count-1 partition on `ΔM = 0` for `plusOrbits` and `minusOrbits`
  allBelow χ (fun a =>
    allBelow χ (fun b =>
      if c.hM.getD a 0 == c.hM.getD b 0 then
        let isFix := (c.sigPair.getD a 0 == a) && (c.sigPair.getD b 0 == b)
        let sgn := c.sigSgn.getD a 0 * c.sigSgn.getD b 0
        let expP : ℤ := if isFix && sgn == -1 then 0 else 1
        let expM : ℤ := if isFix && sgn == 1 then 0 else 1
        (orbitHitCount c.sigPair c.plusOrbits a b == expP) &&
        (orbitHitCount c.sigPair c.minusOrbits a b == expM)
      else true)) &&
  -- `posBlocks` validity + distinct `dM`s + exact count-1 partition on `ΔM > 0`
  allBelow c.posBlocks.size (fun bi =>
    let (dM, pairs, _) := c.posBlocks.getD bi (0, #[], #[])
    decide (0 < dM) &&
    allBelow pairs.size (fun k =>
      let (pa, pc) := pairs.getD k (0, 0)
      decide (pa < χ ∧ pc < χ ∧ c.hM.getD pa 0 - c.hM.getD pc 0 = dM))) &&
  allBelow c.posBlocks.size (fun b1 =>
    allBelow c.posBlocks.size (fun b2 =>
      decide (b1 = b2 ∨ (c.posBlocks.getD b1 (0, #[], #[])).1 ≠ (c.posBlocks.getD b2 (0, #[], #[])).1))) &&
  allBelow χ (fun a =>
    allBelow χ (fun b =>
      if decide (0 < c.hM.getD a 0 - c.hM.getD b 0) then
        posBlockHitCount c.posBlocks a b == 1
      else true))

def checkPSDMPSChordCert (c : PSDMPSChordCert) : Bool :=
  if !checkSymmAndPart c then false else
  let χ := c.chi
  let A4 : List (List (List ℤ)) := List.ofFn fun s : Fin 4 => arrMatToList (c.ARows.getD s.1 #[])
  let B4 : List (List (List ℤ)) := List.ofFn fun s : Fin 4 =>
    matScaleList (epsLadInt s.1) (matTransposeList χ (arrMatToList (c.ARows.getD (tauLadNat s.1) #[])))
  let V0 := buildOrbitMatList χ c.sigPair c.sigSgn c.plusOrbits c.v0Coords
  let U0 := buildOrbitMatList χ c.sigPair c.sigSgn c.plusOrbits c.u0Coords
  let n0_v := matFrobSqList V0
  let m0_u := matFrobSqList U0
  let Tv0 := applyEAList χ A4 (applyEATList χ A4 V0)
  let Tu0 := applyEATList χ A4 (applyEAList χ A4 U0)
  let vTv := matFrobDotList V0 Tv0
  let uTu := matFrobDotList U0 Tu0
  if decide (n0_v ≤ 0 ∨ m0_u ≤ 0 ∨ vTv ≤ 0 ∨ uTu ≤ 0) then false else
  let muV : ℚ := (vTv : ℚ) / (n0_v : ℚ)
  let muU : ℚ := (uTu : ℚ) / (m0_u : ℚ)
  let muMin : ℚ := min muV muU
  let lam2Hi : ℚ := c.qCap * muMin
  let cShift : ℚ := c.cShiftFrac * muMin
  -- Exact residual check: `n0_v * ‖n0_v * Tv0 - vTv * V0‖_F^2 ≤ etaV^2 * n0_v^3 * (muV - lam2Hi)^2`
  let rvScaledSq : ℤ := matFrobSqList (matAddList (matScaleList n0_v Tv0) (matScaleList (-vTv) V0))
  let ruScaledSq : ℤ := matFrobSqList (matAddList (matScaleList m0_u Tu0) (matScaleList (-uTu) U0))
  let resVOk := decide ((rvScaledSq : ℚ) ≤ c.etaV * c.etaV * ((n0_v * n0_v * n0_v : ℤ) : ℚ) * (muV - lam2Hi) * (muV - lam2Hi))
  let resUOk := decide ((ruScaledSq : ℚ) ≤ c.etaU * c.etaU * ((m0_u * m0_u * m0_u : ℤ) : ℚ) * (muU - lam2Hi) * (muU - lam2Hi))
  if !(resVOk && resUOk) then false else
  -- Block Cholesky checks on `0_plus`, `0_minus`, and all `posBlocks`
  let scaleQ : ℚ := (c.scaleNum : ℚ) / (c.scaleDen : ℚ)
  let lam2Scale : ℚ := lam2Hi * scaleQ
  let cScale : ℚ := (cShift / (n0_v : ℚ)) * scaleQ
  let idx0 := buildIdx0 χ c.hM
  let E0p := buildOrbitERows c.ARows c.sigPair c.sigSgn 1 c.plusOrbits idx0
  let E0m := buildOrbitERows c.ARows c.sigPair c.sigSgn (-1) c.minusOrbits idx0
  let chol0pOk := checkCholFn c.plusOrbits.size
    (aFn0Plus lam2Scale cScale c.scaleNum c.scaleDen c.plusOrbits c.v0Coords E0p)
    c.chol0Plus (c.plusOrbits.size : ℤ)
  let chol0mOk := checkCholFn c.minusOrbits.size
    (aFn0Minus lam2Scale c.scaleNum c.scaleDen c.minusOrbits E0m)
    c.chol0Minus (c.minusOrbits.size : ℤ)
  let cholPosOk := allBelow c.posBlocks.size fun bi =>
    let (_, pairs, Lblk) := c.posBlocks.getD bi (0, #[], #[])
    let Eblk := buildPosERows c.ARows pairs
    checkCholFn pairs.size (aFnPos lam2Scale c.scaleNum c.scaleDen Eblk) Lblk (pairs.size : ℤ)
  if !(chol0pOk && chol0mOk && cholPosOk) then false else
  -- Exact `Tr(T_2) = ∑_{s,t<4} ⟨A_s, A_t⟩_F^2`
  let trT2 : ℤ := sumIntBelow 4 fun s => sumIntBelow 4 fun t =>
    let d := matFrobDotList (A4.getD s []) (A4.getD t [])
    d * d
  -- Exact `Me[0..15]`, `Mo[0..15]`, `F_e`, `F_o`, `O(χ^3)` bond contractions
  let Me16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 =>
    matMulList χ (A4.getD (p.1 / 4) []) (B4.getD (p.1 % 4) [])
  let Mo16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 =>
    matMulList χ (B4.getD (p.1 / 4) []) (A4.getD (p.1 % 4) [])
  let Fe : ℤ := sumIntBelow 16 fun p => matFrobSqList (Me16.getD p [])
  let Fo : ℤ := sumIntBelow 16 fun p => matFrobSqList (Mo16.getD p [])
  let Pe16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ (Me16.getD p.1 []) V0
  let Qe16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ V0 (Me16.getD p.1 [])
  let Po16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ (Mo16.getD p.1 []) U0
  let Qo16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ U0 (Mo16.getD p.1 [])
  let ve2Leg : ℤ := h2LegSparse.foldl (fun acc (p, q, v) =>
    acc + v * matFrobDotList (Pe16.getD p []) (Qe16.getD q [])) 0
  let uo2Leg : ℤ := h2LegSparse.foldl (fun acc (p, q, v) =>
    acc + v * matFrobDotList (Po16.getD p []) (Qo16.getD q [])) 0
  let ve8V : ℤ := sumIntBelow 16 fun p =>
    (v4IntNat (p / 4) + v4IntNat (p % 4)) * matFrobDotList (Pe16.getD p []) (Qe16.getD p [])
  let uo8V : ℤ := sumIntBelow 16 fun p =>
    (v4IntNat (p / 4) + v4IntNat (p % 4)) * matFrobDotList (Po16.getD p []) (Qo16.getD p [])
  let trTail : ℚ := (trT2 : ℚ) - muMin
  let qPow : ℚ := c.qCap ^ (c.m0 - 2)
  let checkEnd (pQ hFHi : ℚ) : Bool :=
    let JpQ := if c.isLam then (1 : ℚ) else pQ
    let JlQ := if c.isLam then pQ else (1 : ℚ)
    let aQ := c.a0 + c.a1 * pQ
    let MBe : ℚ := hFHi * (Fe : ℚ)
    let MBo : ℚ := hFHi * (Fo : ℚ)
    let topE : ℚ := (JlQ * (ve2Leg : ℚ) / 2 + JpQ * (ve8V : ℚ) / 8 + aQ * (vTv : ℚ)) / (n0_v : ℚ)
    let topO : ℚ := (JlQ * (uo2Leg : ℚ) / 2 + JpQ * (uo8V : ℚ) / 8 + aQ * (uTu : ℚ)) / (m0_u : ℚ)
    let dkE : ℚ := 2 * (c.etaV + c.etaV * c.etaV) * MBe
    let dkO : ℚ := 2 * (c.etaU + c.etaU * c.etaU) * MBo
    let tailE : ℚ := qPow * (trTail / muMin) * MBe
    let tailO : ℚ := qPow * (trTail / muMin) * MBo
    checkHFHi JpQ JlQ aQ hFHi && decide (topE + dkE + tailE + (topO + dkO + tailO) ≤ 0)
  checkEnd c.p0 c.hFHi0 && checkEnd c.p1 c.hFHi1

/-! ## Section 3: Pure-Kernel Soundness Bridge (`psd_mps_chord_var`) -/

noncomputable section

/-- Real matrix extracted from `c.ARows`. -/
def certA (c : PSDMPSChordCert) (s : Fin 4) : Matrix (Fin c.chi) (Fin c.chi) ℝ :=
  Matrix.of fun a b => (get3 c.ARows s.1 a.1 b.1 : ℝ)

private def matEq {χ : ℕ} (L : List (List ℤ)) (M : Matrix (Fin χ) (Fin χ) ℝ) : Prop :=
  L.length = χ ∧ (∀ i : Fin χ, (L.getD i.1 []).length = χ) ∧
    (∀ i j : Fin χ, ((L.getD i.1 []).getD j.1 0 : ℝ) = M i j)

private lemma list_getD_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.1 d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.2]

private lemma list_getD_map {α β : Type*} (f : α → β) (xs : List α) (da : α) (db : β) {i : ℕ}
    (hi : i < xs.length) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

private lemma list_getD_zipWith {α β γ : Type*} (f : α → β → γ) (xs : List α) (ys : List β)
    (da : α) (db : β) (dc : γ) {i : ℕ} (hx : i < xs.length) (hy : i < ys.length) :
    (List.zipWith f xs ys).getD i dc = f (xs.getD i da) (ys.getD i db) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_zipWith, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
  rfl

private lemma matEq_zero (χ : ℕ) : matEq (matZeroList χ) (0 : Matrix (Fin χ) (Fin χ) ℝ) := by
  refine ⟨by simp [matZeroList], fun i => ?_, fun i j => ?_⟩
  · simp [matZeroList, List.getD_eq_getElem?_getD, List.getElem?_replicate, i.2]
  · simp [matZeroList, List.getD_eq_getElem?_getD, List.getElem?_replicate, i.2, j.2]

private lemma array_toList_getD {α : Type*} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size) :
    a.toList.getD i d = a.getD i d := by
  have h1 : i < a.toList.length := by simpa [Array.length_toList] using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  simp [Array.getD, hi]

private lemma matEq_arrMat {χ : ℕ} (M : Array (Array ℤ))
    (h1 : M.size = χ) (h2 : ∀ a : Fin χ, (M.getD a.1 #[]).size = χ) :
    matEq (arrMatToList M) (Matrix.of fun a b : Fin χ => (get2 M a.1 b.1 : ℝ)) := by
  refine ⟨by simp [arrMatToList, h1], fun i => ?_, fun i j => ?_⟩
  · have hi_sz : i.1 < M.size := h1.symm ▸ i.2
    have hi : i.1 < M.toList.length := by simpa [Array.length_toList] using hi_sz
    rw [arrMatToList, list_getD_map _ _ #[] _ hi, array_toList_getD M i.1 #[] hi_sz, Array.length_toList]
    exact h2 i
  · have hi_sz : i.1 < M.size := h1.symm ▸ i.2
    have hi : i.1 < M.toList.length := by simpa [Array.length_toList] using hi_sz
    rw [arrMatToList, list_getD_map _ _ #[] _ hi, array_toList_getD M i.1 #[] hi_sz]
    simp only [Matrix.of_apply, get2]
    have hj : j.1 < (M.getD i.1 #[]).size := (h2 i).symm ▸ j.2
    rw [array_toList_getD (M.getD i.1 #[]) j.1 0 hj]

private lemma matEq_transpose {χ : ℕ} {L : List (List ℤ)} {M : Matrix (Fin χ) (Fin χ) ℝ}
    (hL : matEq L M) : matEq (matTransposeList χ L) Mᵀ := by
  refine ⟨by simp [matTransposeList], fun i => by simp [matTransposeList, list_getD_ofFn, hL.1], fun i j => ?_⟩
  simp only [matTransposeList, list_getD_ofFn, Matrix.transpose_apply]
  have hj : j.1 < L.length := hL.1.symm ▸ j.2
  rw [list_getD_map _ _ [] 0 hj]
  exact hL.2.2 j i

private lemma matEq_scale {χ : ℕ} {L : List (List ℤ)} {M : Matrix (Fin χ) (Fin χ) ℝ}
    (s : ℤ) (hL : matEq L M) : matEq (matScaleList s L) ((s : ℝ) • M) := by
  refine ⟨by simp [matScaleList, hL.1], fun i => ?_, fun i j => ?_⟩
  · have hi : i.1 < L.length := hL.1.symm ▸ i.2
    rw [matScaleList, list_getD_map _ _ [] [] hi, List.length_map]; exact hL.2.1 i
  · have hi : i.1 < L.length := hL.1.symm ▸ i.2
    have hj : j.1 < (L.getD i.1 []).length := (hL.2.1 i).symm ▸ j.2
    rw [matScaleList, list_getD_map _ _ [] [] hi, list_getD_map _ _ 0 0 hj]
    simp only [Int.cast_mul, Matrix.smul_apply, smul_eq_mul, hL.2.2 i j]

private lemma matEq_add {χ : ℕ} {L1 L2 : List (List ℤ)} {M1 M2 : Matrix (Fin χ) (Fin χ) ℝ}
    (h1 : matEq L1 M1) (h2 : matEq L2 M2) : matEq (matAddList L1 L2) (M1 + M2) := by
  refine ⟨by simp [matAddList, h1.1, h2.1], fun i => ?_, fun i j => ?_⟩
  · have hi1 : i.1 < L1.length := h1.1.symm ▸ i.2
    have hi2 : i.1 < L2.length := h2.1.symm ▸ i.2
    rw [matAddList, list_getD_zipWith _ _ _ [] [] [] hi1 hi2, List.length_zipWith, h1.2.1 i, h2.2.1 i, min_self]
  · have hi1 : i.1 < L1.length := h1.1.symm ▸ i.2
    have hi2 : i.1 < L2.length := h2.1.symm ▸ i.2
    have hj1 : j.1 < (L1.getD i.1 []).length := (h1.2.1 i).symm ▸ j.2
    have hj2 : j.1 < (L2.getD i.1 []).length := (h2.2.1 i).symm ▸ j.2
    rw [matAddList, list_getD_zipWith _ _ _ [] [] [] hi1 hi2, list_getD_zipWith _ _ _ 0 0 0 hj1 hj2]
    simp only [Int.cast_add, Matrix.add_apply, h1.2.2 i j, h2.2.2 i j]

private lemma matEq_mul {χ : ℕ} {L1 L2 : List (List ℤ)} {M1 M2 : Matrix (Fin χ) (Fin χ) ℝ}
    (h1 : matEq L1 M1) (h2 : matEq L2 M2) : matEq (matMulList χ L1 L2) (M1 * M2) := by
  have h2t := matEq_transpose h2
  refine ⟨by simp [matMulList, h1.1], fun i => ?_, fun i j => ?_⟩
  · have hi1 : i.1 < L1.length := h1.1.symm ▸ i.2
    rw [matMulList, list_getD_map _ _ [] [] hi1, List.length_map, h2t.1]
  · have hi1 : i.1 < L1.length := h1.1.symm ▸ i.2
    have hj2t : j.1 < (matTransposeList χ L2).length := h2t.1.symm ▸ j.2
    rw [matMulList, list_getD_map _ _ [] [] hi1, list_getD_map _ _ [] 0 hj2t]
    unfold dotList; rw [dotListGo_eq, zero_add]
    have hmin : min (L1.getD i.1 []).length ((matTransposeList χ L2).getD j.1 []).length = χ := by
      rw [h1.2.1 i, h2t.2.1 j, min_self]
    rw [Int.cast_sum, Matrix.mul_apply]
    let e : Fin (min (L1.getD i.1 []).length ((matTransposeList χ L2).getD j.1 []).length) ≃ Fin χ := finCongr hmin
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Int.cast_mul, h1.2.2 i k, h2t.2.2 j k,
      Matrix.transpose_apply]

private lemma list_foldl_add (xs : List ℤ) (acc : ℤ) :
    xs.foldl (· + ·) acc = acc + ∑ i : Fin xs.length, xs.getD i.1 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc + a), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]; ring

private lemma matEq_frobDot {χ : ℕ} {L1 L2 : List (List ℤ)} {M1 M2 : Matrix (Fin χ) (Fin χ) ℝ}
    (h1 : matEq L1 M1) (h2 : matEq L2 M2) :
    ((matFrobDotList L1 L2 : ℤ) : ℝ) = ∑ i : Fin χ, ∑ j : Fin χ, M1 i j * M2 i j := by
  unfold matFrobDotList
  rw [list_foldl_add, zero_add, Int.cast_sum]
  have hlen : (List.zipWith dotList L1 L2).length = χ := by rw [List.length_zipWith, h1.1, h2.1, min_self]
  let e : Fin (List.zipWith dotList L1 L2).length ≃ Fin χ := finCongr hlen
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi1 : i.1 < L1.length := h1.1.symm ▸ i.2
  have hi2 : i.1 < L2.length := h2.1.symm ▸ i.2
  simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
  rw [list_getD_zipWith _ _ _ [] [] 0 hi1 hi2]
  unfold dotList; rw [dotListGo_eq, zero_add, Int.cast_sum]
  have hmin : min (L1.getD i.1 []).length (L2.getD i.1 []).length = χ := by
    rw [h1.2.1 i, h2.2.1 i, min_self]
  let e2 : Fin (min (L1.getD i.1 []).length (L2.getD i.1 []).length) ≃ Fin χ := finCongr hmin
  rw [← Equiv.sum_comp e2.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [e2, finCongr_symm, finCongr_apply, Fin.val_cast, Int.cast_mul, h1.2.2 i j, h2.2.2 i j]

private lemma matEq_applyEA {χ : ℕ} {A4 : List (List (List ℤ))} {A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ}
    (hA4_len : A4.length = 4) (hA4 : ∀ s : Fin 4, matEq (A4.getD s.1 []) (A s))
    {LV : List (List ℤ)} {V : Matrix (Fin χ) (Fin χ) ℝ} (hV : matEq LV V) :
    matEq (applyEAList χ A4 LV)
      (Matrix.of fun a c => ((transferSingle A).mulVec (fun p => V p.1 p.2)) (a, c)) := by
  have hsum_eq : (Matrix.of fun a c => ((transferSingle A).mulVec (fun p => V p.1 p.2)) (a, c)) =
      A 0 * V * (A 0)ᵀ + A 1 * V * (A 1)ᵀ + A 2 * V * (A 2)ᵀ + A 3 * V * (A 3)ᵀ := by
    ext a c
    have hterm : ∀ s : Fin 4, (A s * V * (A s)ᵀ) a c =
        ∑ b : Fin χ, ∑ d : Fin χ, A s a b * A s c d * V b d := fun s => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, transferSingle, Fintype.sum_prod_type,
      Matrix.add_apply]
    calc ∑ b : Fin χ, ∑ d : Fin χ, (∑ s : Fin 4, A s a b * A s c d) * V b d
        = ∑ b : Fin χ, ∑ d : Fin χ, ∑ s : Fin 4, A s a b * A s c d * V b d := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ b : Fin χ, ∑ s : Fin 4, ∑ d : Fin χ, A s a b * A s c d * V b d :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ s : Fin 4, ∑ b : Fin χ, ∑ d : Fin χ, A s a b * A s c d * V b d := Finset.sum_comm
      _ = ∑ s : Fin 4, (A s * V * (A s)ᵀ) a c := Finset.sum_congr rfl fun s _ => (hterm s).symm
      _ = (A 0 * V * (A 0)ᵀ) a c + (A 1 * V * (A 1)ᵀ) a c + (A 2 * V * (A 2)ᵀ) a c + (A 3 * V * (A 3)ᵀ) a c := by
            rw [Fin.sum_univ_four]
  rw [hsum_eq]
  rcases List.length_eq_four.mp hA4_len with ⟨a0, a1, a2, a3, hAeq⟩
  rw [hAeq] at hA4 ⊢
  have h0 : matEq a0 (A 0) := by simpa using hA4 0
  have h1 : matEq a1 (A 1) := by simpa using hA4 1
  have h2 : matEq a2 (A 2) := by simpa using hA4 2
  have h3 : matEq a3 (A 3) := by simpa using hA4 3
  unfold applyEAList; simp only [List.foldl_cons, List.foldl_nil]
  have hs := fun {L} {M} (h : matEq L M) => matEq_mul (matEq_mul h hV) (matEq_transpose h)
  have hstep := matEq_add (matEq_add (matEq_add (matEq_add (matEq_zero χ) (hs h0)) (hs h1)) (hs h2)) (hs h3)
  simpa only [zero_add] using hstep

private lemma matEq_applyEAT {χ : ℕ} {A4 : List (List (List ℤ))} {A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ}
    (hA4_len : A4.length = 4) (hA4 : ∀ s : Fin 4, matEq (A4.getD s.1 []) (A s))
    {LU : List (List ℤ)} {U : Matrix (Fin χ) (Fin χ) ℝ} (hU : matEq LU U) :
    matEq (applyEATList χ A4 LU)
      (Matrix.of fun a c => (((transferSingle A)ᵀ).mulVec (fun p => U p.1 p.2)) (a, c)) := by
  have hsum_eq : (Matrix.of fun a c => (((transferSingle A)ᵀ).mulVec (fun p => U p.1 p.2)) (a, c)) =
      (A 0)ᵀ * U * A 0 + (A 1)ᵀ * U * A 1 + (A 2)ᵀ * U * A 2 + (A 3)ᵀ * U * A 3 := by
    ext a c
    have hterm : ∀ s : Fin 4, ((A s)ᵀ * U * A s) a c =
        ∑ b : Fin χ, ∑ d : Fin χ, A s b a * A s d c * U b d := fun s => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, transferSingle, Fintype.sum_prod_type,
      Matrix.add_apply, Matrix.transpose_apply]
    calc ∑ b : Fin χ, ∑ d : Fin χ, (∑ s : Fin 4, A s b a * A s d c) * U b d
        = ∑ b : Fin χ, ∑ d : Fin χ, ∑ s : Fin 4, A s b a * A s d c * U b d := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ b : Fin χ, ∑ s : Fin 4, ∑ d : Fin χ, A s b a * A s d c * U b d :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ s : Fin 4, ∑ b : Fin χ, ∑ d : Fin χ, A s b a * A s d c * U b d := Finset.sum_comm
      _ = ∑ s : Fin 4, ((A s)ᵀ * U * A s) a c := Finset.sum_congr rfl fun s _ => (hterm s).symm
      _ = ((A 0)ᵀ * U * A 0) a c + ((A 1)ᵀ * U * A 1) a c + ((A 2)ᵀ * U * A 2) a c + ((A 3)ᵀ * U * A 3) a c := by
            rw [Fin.sum_univ_four]
  rw [hsum_eq]
  rcases List.length_eq_four.mp hA4_len with ⟨a0, a1, a2, a3, hAeq⟩
  rw [hAeq] at hA4 ⊢
  have h0 : matEq a0 (A 0) := by simpa using hA4 0
  have h1 : matEq a1 (A 1) := by simpa using hA4 1
  have h2 : matEq a2 (A 2) := by simpa using hA4 2
  have h3 : matEq a3 (A 3) := by simpa using hA4 3
  unfold applyEATList; simp only [List.foldl_cons, List.foldl_nil]
  have hs := fun {L} {M} (h : matEq L M) => matEq_mul (matEq_mul (matEq_transpose h) hU) h
  have hstep := matEq_add (matEq_add (matEq_add (matEq_add (matEq_zero χ) (hs h0)) (hs h1)) (hs h2)) (hs h3)
  simpa only [zero_add] using hstep

private lemma quad_Beven_eq_frob {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ)
    (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) (V : Matrix (Fin χ) (Fin χ) ℝ) :
    dotProduct (fun p : Fin χ × Fin χ => V p.1 p.2)
      ((Beven A h).mulVec (fun p : Fin χ × Fin χ => V p.1 p.2)) =
    ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      h p q * ∑ a : Fin χ, ∑ d : Fin χ, (MeMat A p * V) a d * (V * MeMat A q) a d := by
  have hterm : ∀ p q : Fin 4 × Fin 4,
      (∑ a : Fin χ, ∑ d : Fin χ, (MeMat A p * V) a d * (V * MeMat A q) a d) =
      ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
        V a c * (MeMat A p a b * MeMat A q c d) * V b d := fun p q => by
    simp only [Matrix.mul_apply]
    calc ∑ a : Fin χ, ∑ d : Fin χ, (∑ b : Fin χ, MeMat A p a b * V b d) * (∑ c : Fin χ, V a c * MeMat A q c d)
        = ∑ a, ∑ d, ∑ b, ∑ c, V a c * (MeMat A p a b * MeMat A q c d) * V b d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ d, ∑ c, ∑ b, V a c * (MeMat A p a b * MeMat A q c d) * V b d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ d, ∑ b, V a c * (MeMat A p a b * MeMat A q c d) * V b d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ d, V a c * (MeMat A p a b * MeMat A q c d) * V b d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp_rw [hterm]
  simp only [dotProduct, Matrix.mulVec, Beven, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin χ, ∑ c : Fin χ, V a c *
          ∑ x : Fin χ × Fin χ, (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
            h p q * MeMat A p a x.1 * MeMat A q c x.2) * V x.1 x.2
      = ∑ a, ∑ c, ∑ b, ∑ d, ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
          h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d) := by
          have h1 : ∀ {ι : Type} [Fintype ι] (u : Fin χ → Fin χ → Fin χ → Fin χ → ι → ℝ),
              (∑ a, ∑ c, ∑ b, ∑ d, ∑ x, u a c b d x) = ∑ x, ∑ a, ∑ c, ∑ b, ∑ d, u a c b d x := by
            intro ι _ u
            calc ∑ a, ∑ c, ∑ b, ∑ d, ∑ x, u a c b d x
                = ∑ a, ∑ c, ∑ b, ∑ x, ∑ d, u a c b d x :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ a, ∑ c, ∑ x, ∑ b, ∑ d, u a c b d x :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
              _ = ∑ a, ∑ x, ∑ c, ∑ b, ∑ d, u a c b d x :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ x, ∑ a, ∑ c, ∑ b, ∑ d, u a c b d x := Finset.sum_comm
          calc ∑ a, ∑ c, ∑ b, ∑ d, ∑ p, ∑ q, h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d)
              = ∑ p, ∑ a, ∑ c, ∑ b, ∑ d, ∑ q, h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d) :=
                  h1 (fun a c b d p => ∑ q, h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d))
            _ = ∑ p, ∑ q, ∑ a, ∑ c, ∑ b, ∑ d, h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d) :=
                  Finset.sum_congr rfl fun p _ => h1 (fun a c b d q => h p q * (V a c * (MeMat A p a b * MeMat A q c d) * V b d))
    _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          h p q * ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
            V a c * (MeMat A p a b * MeMat A q c d) * V b d := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [Finset.mul_sum]

private lemma quad_Bodd_eq_frob {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ)
    (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) (U : Matrix (Fin χ) (Fin χ) ℝ) :
    dotProduct (fun p : Fin χ × Fin χ => U p.1 p.2)
      ((Bodd A h).mulVec (fun p : Fin χ × Fin χ => U p.1 p.2)) =
    ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      h p q * ∑ a : Fin χ, ∑ d : Fin χ, (MoMat A p * U) a d * (U * MoMat A q) a d := by
  have hterm : ∀ p q : Fin 4 × Fin 4,
      (∑ a : Fin χ, ∑ d : Fin χ, (MoMat A p * U) a d * (U * MoMat A q) a d) =
      ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
        U a c * (MoMat A p a b * MoMat A q c d) * U b d := fun p q => by
    simp only [Matrix.mul_apply]
    calc ∑ a : Fin χ, ∑ d : Fin χ, (∑ b : Fin χ, MoMat A p a b * U b d) * (∑ c : Fin χ, U a c * MoMat A q c d)
        = ∑ a, ∑ d, ∑ b, ∑ c, U a c * (MoMat A p a b * MoMat A q c d) * U b d := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ d, ∑ c, ∑ b, U a c * (MoMat A p a b * MoMat A q c d) * U b d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ d, ∑ b, U a c * (MoMat A p a b * MoMat A q c d) * U b d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, ∑ d, U a c * (MoMat A p a b * MoMat A q c d) * U b d :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp_rw [hterm]
  simp only [dotProduct, Matrix.mulVec, Bodd, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin χ, ∑ c : Fin χ, U a c *
          ∑ x : Fin χ × Fin χ, (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
            h p q * MoMat A p a x.1 * MoMat A q c x.2) * U x.1 x.2
      = ∑ a, ∑ c, ∑ b, ∑ d, ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
          h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d) := by
          have h1 : ∀ {ι : Type} [Fintype ι] (u : Fin χ → Fin χ → Fin χ → Fin χ → ι → ℝ),
              (∑ a, ∑ c, ∑ b, ∑ d, ∑ x, u a c b d x) = ∑ x, ∑ a, ∑ c, ∑ b, ∑ d, u a c b d x := by
            intro ι _ u
            calc ∑ a, ∑ c, ∑ b, ∑ d, ∑ x, u a c b d x
                = ∑ a, ∑ c, ∑ b, ∑ x, ∑ d, u a c b d x :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ a, ∑ c, ∑ x, ∑ b, ∑ d, u a c b d x :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
              _ = ∑ a, ∑ x, ∑ c, ∑ b, ∑ d, u a c b d x :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ x, ∑ a, ∑ c, ∑ b, ∑ d, u a c b d x := Finset.sum_comm
          calc ∑ a, ∑ c, ∑ b, ∑ d, ∑ p, ∑ q, h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d)
              = ∑ p, ∑ a, ∑ c, ∑ b, ∑ d, ∑ q, h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d) :=
                  h1 (fun a c b d p => ∑ q, h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d))
            _ = ∑ p, ∑ q, ∑ a, ∑ c, ∑ b, ∑ d, h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d) :=
                  Finset.sum_congr rfl fun p _ => h1 (fun a c b d q => h p q * (U a c * (MoMat A p a b * MoMat A q c d) * U b d))
    _ = ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          h p q * ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
            U a c * (MoMat A p a b * MoMat A q c d) * U b d := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [Finset.mul_sum]

private lemma h2LegSparse_entry_eq :
    ∀ p q : Fin 16,
      h2_RP_sz_int ⟨p.1 / 4, by omega⟩ ⟨p.1 % 4, by omega⟩ ⟨q.1 / 4, by omega⟩ ⟨q.1 % 4, by omega⟩ =
        h2LegSparse.foldl (fun acc (p', q', v) => if p' == p.1 && q' == q.1 then acc + v else acc) 0 := by
  decide

private lemma h2LegSparse_bounds : ∀ e ∈ h2LegSparse, e.1 < 16 ∧ e.2.1 < 16 := by decide

private lemma foldl_h2LegSparse_cast (g : ℕ → ℕ → ℤ) :
    ((h2LegSparse.foldl (fun acc (p, q, v) => acc + v * g p q) 0 : ℤ) : ℝ) =
    ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      h2_RP_sz p q * (g (4 * p.1.1 + p.2.1) (4 * q.1.1 + q.2.1) : ℝ) := by
  have hlist : ∀ (l : List (ℕ × ℕ × ℤ)), (∀ e ∈ l, e.1 < 16 ∧ e.2.1 < 16) →
      ∀ (acc : ℤ),
        l.foldl (fun a (p, q, v) => a + v * g p q) acc =
        acc + ∑ p : Fin 16, ∑ q : Fin 16,
          (l.foldl (fun a (p', q', v) => if p' == p.1 && q' == q.1 then a + v else a) 0) * g p.1 q.1 := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons hd tl ih =>
      intro hbd acc
      rcases hd with ⟨p0, q0, v0⟩
      have hbd0 := hbd (p0, q0, v0) (List.mem_cons_self ..)
      have htl := ih (fun e he => hbd e (List.mem_cons_of_mem _ he)) (acc + v0 * g p0 q0)
      have hshift : ∀ (l' : List (ℕ × ℕ × ℤ)) (p q : ℕ) (a0 : ℤ),
          l'.foldl (fun a (p', q', v) => if p' == p && q' == q then a + v else a) a0 =
          a0 + l'.foldl (fun a (p', q', v) => if p' == p && q' == q then a + v else a) 0 := by
        intro l' p q; induction l' with
        | nil => intro a0; simp
        | cons x xs ihx =>
          intro a0; rcases x with ⟨px, qx, vx⟩
          simp only [List.foldl_cons]
          by_cases h : (px == p && qx == q) = true
          · simp only [h, ↓reduceIte]; rw [ihx (a0 + vx), ihx (0 + vx)]; ring
          · simp only [h, ↓reduceIte]; exact ihx a0
      simp only [List.foldl_cons]
      rw [htl]
      have hsum_split : (∑ p : Fin 16, ∑ q : Fin 16,
          (tl.foldl (fun a (p', q', v) => if p' == p.1 && q' == q.1 then a + v else a)
            (if p0 == p.1 && q0 == q.1 then 0 + v0 else 0)) * g p.1 q.1) =
          v0 * g p0 q0 + ∑ p : Fin 16, ∑ q : Fin 16,
            (tl.foldl (fun a (p', q', v) => if p' == p.1 && q' == q.1 then a + v else a) 0) * g p.1 q.1 := by
        have hpt : ∀ p q : Fin 16,
            (tl.foldl (fun a (p', q', v) => if p' == p.1 && q' == q.1 then a + v else a)
              (if p0 == p.1 && q0 == q.1 then 0 + v0 else 0)) * g p.1 q.1 =
            (if p = ⟨p0, hbd0.1⟩ ∧ q = ⟨q0, hbd0.2⟩ then v0 * g p0 q0 else 0) +
            (tl.foldl (fun a (p', q', v) => if p' == p.1 && q' == q.1 then a + v else a) 0) * g p.1 q.1 := fun p q => by
          rw [hshift tl p.1 q.1]
          by_cases h : p = ⟨p0, hbd0.1⟩ ∧ q = ⟨q0, hbd0.2⟩
          · rcases h with ⟨rfl, rfl⟩; simp; ring
          · have hf : (p0 == p.1 && q0 == q.1) = false := by
              rw [Bool.and_eq_false_iff]; by_cases hp : p0 = p.1
              · right; exact beq_false_of_ne (fun hq => h ⟨Fin.ext hp.symm, Fin.ext hq.symm⟩)
              · left; exact beq_false_of_ne hp
            simp only [hf, Bool.false_eq_true, h, ↓reduceIte, zero_add]
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨p0, hbd0.1⟩]
        · rw [Finset.sum_eq_single ⟨q0, hbd0.2⟩]
          · simp
          · intro q _ hq; simp [hq]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro p _ hp; refine Finset.sum_eq_zero fun q _ => by simp [hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_split]; ring
  rw [hlist h2LegSparse h2LegSparse_bounds 0, zero_add, Int.cast_sum]
  let e16 : Fin 4 × Fin 4 ≃ Fin 16 :=
    { toFun := fun p => ⟨4 * p.1.1 + p.2.1, by omega⟩
      invFun := fun k => (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
      left_inv := fun p => Prod.ext (Fin.ext (by have := p.1.2; have := p.2.2; dsimp; omega))
        (Fin.ext (by have := p.1.2; have := p.2.2; dsimp; omega))
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e16]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Int.cast_sum, ← Equiv.sum_comp e16]
  refine Finset.sum_congr rfl fun q _ => ?_
  have he := h2LegSparse_entry_eq (e16 p) (e16 q)
  have hp1 : (⟨(e16 p).1 / 4, by omega⟩ : Fin 4) = p.1 := Fin.ext (by have := p.1.2; have := p.2.2; dsimp [e16]; omega)
  have hp2 : (⟨(e16 p).1 % 4, by omega⟩ : Fin 4) = p.2 := Fin.ext (by have := p.1.2; have := p.2.2; dsimp [e16]; omega)
  have hq1 : (⟨(e16 q).1 / 4, by omega⟩ : Fin 4) = q.1 := Fin.ext (by have := q.1.2; have := q.2.2; dsimp [e16]; omega)
  have hq2 : (⟨(e16 q).1 % 4, by omega⟩ : Fin 4) = q.2 := Fin.ext (by have := q.1.2; have := q.2.2; dsimp [e16]; omega)
  rw [hp1, hp2, hq1, hq2] at he
  rw [Int.cast_mul, ← he]
  simp only [h2_RP_sz, Matrix.of_apply, e16, Equiv.coe_fn_mk]

private lemma checkHFHi_sound {Jp Jl a hFHi : ℚ} (hchk : checkHFHi Jp Jl a hFHi = true) :
    0 ≤ (hFHi : ℝ) ∧
    ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, (hTotSz (Jp : ℝ) (Jl : ℝ) (a : ℝ) p q) ^ 2 ≤ (hFHi : ℝ) ^ 2 := by
  unfold checkHFHi at hchk
  simp only [decide_eq_true_eq] at hchk
  refine ⟨by exact_mod_cast hchk.1, ?_⟩
  have hsq : ∀ p q : Fin 4 × Fin 4,
      (hTotSz (Jp : ℝ) (Jl : ℝ) (a : ℝ) p q) =
      (((Jl * (h2_RP_sz_int p.1 p.2 q.1 q.2 : ℚ) / 2 +
        if (4 * p.1.1 + p.2.1) == (4 * q.1.1 + q.2.1) then
          Jp * ((v4IntNat p.1.1 + v4IntNat p.2.1 : ℤ) : ℚ) / 8 + a else 0 : ℚ) : ℝ)) := fun p q => by
    simp only [hTotSz, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h2_RP_sz, Matrix.of_apply,
      h2_V_rung_eq_v4, Matrix.one_apply]
    have hpq_iff : ((4 * p.1.1 + p.2.1) == (4 * q.1.1 + q.2.1)) = decide (p = q) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; ext <;> omega
      · intro h; subst h; rfl
    have hv4 : ∀ x : Fin 4, v4IntNat x.1 = v4Int x := fun x => by fin_cases x <;> rfl
    rw [hpq_iff, hv4 p.1, hv4 p.2]
    by_cases h : p = q
    · simp only [h, ↓reduceIte, decide_true]; push_cast; ring
    · simp only [h, ↓reduceIte, decide_false]; push_cast; ring
  have hfold : ∀ (f : ℕ → ℕ → ℚ),
      ((List.range 16).foldl (fun acc p => (List.range 16).foldl (fun acc2 q => acc2 + f p q) acc) (0 : ℚ)) =
      ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, f (4 * p.1.1 + p.2.1) (4 * q.1.1 + q.2.1) := by
    intro f
    have hfl : ∀ (l : List ℕ) (acc : ℚ) (u : ℕ → ℚ),
        l.foldl (fun a x => a + u x) acc = acc + (l.map u).sum := by
      intro l; induction l with
      | nil => intro acc u; simp
      | cons hd tl ih => intro acc u; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    have hr16 : ∀ u : ℕ → ℚ,
        ((List.range 16).map u).sum =
        ∑ p : Fin 4 × Fin 4, u (4 * p.1.1 + p.2.1) := fun u => by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_four, List.range_succ, List.range_zero, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
      norm_num; ring
    have hstep : ∀ (l : List ℕ) (acc : ℚ),
        l.foldl (fun a p => (List.range 16).foldl (fun a2 q => a2 + f p q) a) acc =
        acc + (l.map fun p => ((List.range 16).map (f p)).sum).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc; simp only [List.map_cons, List.sum_cons, hfl, ih]
    rw [hstep, zero_add, hr16]; refine Finset.sum_congr rfl fun p _ => hr16 (f (4 * p.1.1 + p.2.1))
  have hcast : ((∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      (Jl * (h2_RP_sz_int p.1 p.2 q.1 q.2 : ℚ) / 2 +
        if (4 * p.1.1 + p.2.1) == (4 * q.1.1 + q.2.1) then
          Jp * ((v4IntNat p.1.1 + v4IntNat p.2.1 : ℤ) : ℚ) / 8 + a else 0) ^ 2 : ℚ) : ℝ) ≤
      ((hFHi * hFHi : ℚ) : ℝ) := by
    have hle := hchk.2
    rw [hfold] at hle
    have heq : (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
        let a1 := ((4 * p.1.1 + p.2.1) / 4) % 4; let a2 := (4 * p.1.1 + p.2.1) % 4
        let b1 := ((4 * q.1.1 + q.2.1) / 4) % 4; let b2 := (4 * q.1.1 + q.2.1) % 4
        let legVal : ℤ := h2_RP_sz_int ⟨a1, Nat.mod_lt _ (by omega)⟩ ⟨a2, Nat.mod_lt _ (by omega)⟩
          ⟨b1, Nat.mod_lt _ (by omega)⟩ ⟨b2, Nat.mod_lt _ (by omega)⟩
        let diagVal : ℚ := if (4 * p.1.1 + p.2.1) == (4 * q.1.1 + q.2.1) then
          Jp * ((v4IntNat a1 + v4IntNat a2 : ℤ) : ℚ) / 8 + a else 0
        let entry : ℚ := Jl * (legVal : ℚ) / 2 + diagVal
        entry * entry) =
        ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          (Jl * (h2_RP_sz_int p.1 p.2 q.1 q.2 : ℚ) / 2 +
            if (4 * p.1.1 + p.2.1) == (4 * q.1.1 + q.2.1) then
              Jp * ((v4IntNat p.1.1 + v4IntNat p.2.1 : ℤ) : ℚ) / 8 + a else 0) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hp1 : ((4 * p.1.1 + p.2.1) / 4) % 4 = p.1.1 := by omega
      have hp2 : (4 * p.1.1 + p.2.1) % 4 = p.2.1 := by omega
      have hq1 : ((4 * q.1.1 + q.2.1) / 4) % 4 = q.1.1 := by omega
      have hq2 : (4 * q.1.1 + q.2.1) % 4 = q.2.1 := by omega
      have hfp1 : (⟨((4 * p.1.1 + p.2.1) / 4) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p.1 := Fin.ext hp1
      have hfp2 : (⟨(4 * p.1.1 + p.2.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = p.2 := Fin.ext hp2
      have hfq1 : (⟨((4 * q.1.1 + q.2.1) / 4) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = q.1 := Fin.ext hq1
      have hfq2 : (⟨(4 * q.1.1 + q.2.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = q.2 := Fin.ext hq2
      dsimp only; rw [hfp1, hfp2, hfq1, hfq2, hp1, hp2, sq]
    rw [heq] at hle; exact_mod_cast hle
  calc ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, (hTotSz (Jp : ℝ) (Jl : ℝ) (a : ℝ) p q) ^ 2
      = ((∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          (Jl * (h2_RP_sz_int p.1 p.2 q.1 q.2 : ℚ) / 2 +
            if (4 * p.1.1 + p.2.1) == (4 * q.1.1 + q.2.1) then
              Jp * ((v4IntNat p.1.1 + v4IntNat p.2.1 : ℤ) : ℚ) / 8 + a else 0) ^ 2 : ℚ) : ℝ) := by
        simp_rw [hsq]; push_cast; rfl
    _ ≤ ((hFHi * hFHi : ℚ) : ℝ) := hcast
    _ = (hFHi : ℝ) ^ 2 := by push_cast; ring

/-! ### Symmetry & Orbit Block Spectral Gap Transfer -/

private lemma sigPhys_invol (s : Fin 4) : (⟨sigPhysNat s.1, by fin_cases s <;> decide⟩ : Fin 4).1 = sigPhysNat s.1 := rfl

private def sigPhysFin : Fin 4 ≃ Fin 4 where
  toFun s := ⟨sigPhysNat s.1, by fin_cases s <;> decide⟩
  invFun s := ⟨sigPhysNat s.1, by fin_cases s <;> decide⟩
  left_inv s := by fin_cases s <;> rfl
  right_inv s := by fin_cases s <;> rfl

private lemma sigPhysSgn_sq (s : Fin 4) : (sigPhysSgnInt s.1 : ℝ) ^ 2 = 1 := by
  fin_cases s <;> norm_num [sigPhysSgnInt]

private lemma oddTensor_certA (c : PSDMPSChordCert) (s : Fin 4) :
    oddTensor (certA c) s =
      ((epsLadInt s.1 : ℝ) • (certA c ⟨tauLadNat s.1, by fin_cases s <;> decide⟩)ᵀ) := by
  fin_cases s <;> rfl

private lemma buildPosERows_getD (A : Array (Array (Array ℤ))) (pairs : Array (ℕ × ℕ))
    (k : Fin pairs.size) :
    (buildPosERows A pairs).getD k.1 [] =
      pairs.toList.map fun (b, d) =>
        eaEntry A (pairs.getD k.1 (0, 0)).1 (pairs.getD k.1 (0, 0)).2 b d := by
  simp [buildPosERows, Array.getD, k.2]

set_option maxHeartbeats 4000000 in
/-- Core spectral-cap lemma: from `checkSymmAndPart` + the `0+`, `0-`, and `ΔM > 0` Cholesky checks,
`xᵀ (lam2_hi I + (C_shift / n0_v) v₀ v₀ᵀ - T_2) x ≥ 0` holds for ALL `x : Fin χ × Fin χ → ℝ`! -/
private lemma T2_rank1_psd_of_cert (c : PSDMPSChordCert)
    (hSym : checkSymmAndPart c = true)
    (v0 : Fin c.chi × Fin c.chi → ℝ)
    (hv0_eq : ∀ a c' : Fin c.chi,
      v0 (a, c') = (orbitVecEntry c.sigPair c.sigSgn 1 c.plusOrbits c.v0Coords a.1 c'.1 : ℝ))
    {n0_v : ℤ} (hn0_pos : 0 < n0_v)
    {lam2Hi cShift : ℚ}
    (hchol0p : checkCholFn c.plusOrbits.size
      (aFn0Plus (lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ)))
        ((cShift / (n0_v : ℚ)) * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ)))
        c.scaleNum c.scaleDen c.plusOrbits c.v0Coords
        (buildOrbitERows c.ARows c.sigPair c.sigSgn 1 c.plusOrbits (buildIdx0 c.chi c.hM)))
      c.chol0Plus (c.plusOrbits.size : ℤ) = true)
    (hchol0m : checkCholFn c.minusOrbits.size
      (aFn0Minus (lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ)))
        c.scaleNum c.scaleDen c.minusOrbits
        (buildOrbitERows c.ARows c.sigPair c.sigSgn (-1) c.minusOrbits (buildIdx0 c.chi c.hM)))
      c.chol0Minus (c.minusOrbits.size : ℤ) = true)
    (hcholPos : allBelow c.posBlocks.size (fun bi =>
      let (_, pairs, Lblk) := c.posBlocks.getD bi (0, #[], #[])
      let Eblk := buildPosERows c.ARows pairs
      checkCholFn pairs.size
        (aFnPos (lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))) c.scaleNum c.scaleDen Eblk)
        Lblk (pairs.size : ℤ)) = true)
    (x : Fin c.chi × Fin c.chi → ℝ) :
    0 ≤ dotProduct x
      (((lam2Hi : ℝ) • (1 : Matrix (Fin c.chi × Fin c.chi) (Fin c.chi × Fin c.chi) ℝ) +
        ((cShift : ℝ) / (n0_v : ℝ)) • Matrix.of (fun p q => v0 p * v0 q) - T2Mat (certA c)).mulVec x) := by
  -- Unpack `checkSymmAndPart`
  unfold checkSymmAndPart at hSym
  simp only [Bool.and_eq_true] at hSym
  rcases hSym with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBasic, _hDim⟩, hInv⟩, hASym⟩, hPlusV⟩, hMinusV⟩, hZeroPart⟩, hPosV⟩, hPosDist⟩, hPosPart⟩
  simp only [decide_eq_true_eq] at hBasic
  rcases hBasic with ⟨hχ_pos, _, _, _, _, _, _, _, _, _, hScNum, hScDen, _, _, _, _, _⟩
  have hSc_pos : (0 : ℝ) < (c.scaleNum : ℝ) / (c.scaleDen : ℝ) :=
    div_pos (by exact_mod_cast hScNum) (by exact_mod_cast hScDen)
  have hScDen_pos : (0 : ℤ) < c.scaleDen := hScDen
  have hPosDist' : ∀ b1 b2 : Fin c.posBlocks.size, b1 ≠ b2 →
      (c.posBlocks.getD b1.1 (0, #[], #[])).1 ≠ (c.posBlocks.getD b2.1 (0, #[], #[])).1 := fun b1 b2 hne => by
    have h := allBelow_eq_true.mp (allBelow_eq_true.mp hPosDist b1) b2
    simp only [decide_eq_true_eq] at h
    rcases h with heq | hdiff
    · exact absurd (Fin.ext heq) hne
    · exact hdiff
  -- Involution `(σMap, σSgn)` on `Fin c.chi × Fin c.chi`
  have hSig : ∀ a : Fin c.chi,
      c.sigPair.getD a.1 0 < c.chi ∧
      c.sigPair.getD (c.sigPair.getD a.1 0) 0 = a.1 ∧
      (c.sigSgn.getD a.1 0 = 1 ∨ c.sigSgn.getD a.1 0 = -1) ∧
      c.sigSgn.getD (c.sigPair.getD a.1 0) 0 = c.sigSgn.getD a.1 0 ∧
      c.hM.getD (c.sigPair.getD a.1 0) 0 = -(c.hM.getD a.1 0) := fun a => by
    have h := allBelow_eq_true.mp hInv a; simpa only [decide_eq_true_eq] using h
  let σ1 : Fin c.chi → Fin c.chi := fun a => ⟨c.sigPair.getD a.1 0, (hSig a).1⟩
  let σMap : Fin c.chi × Fin c.chi → Fin c.chi × Fin c.chi := fun p => (σ1 p.1, σ1 p.2)
  let σSgn : Fin c.chi × Fin c.chi → ℝ := fun p => (c.sigSgn.getD p.1.1 0 : ℝ) * (c.sigSgn.getD p.2.1 0 : ℝ)
  have hσMap_inv : ∀ p, σMap (σMap p) = p := fun ⟨a, b⟩ =>
    Prod.ext (Fin.ext (hSig a).2.1) (Fin.ext (hSig b).2.1)
  have hσSgn_sq : ∀ p, (σSgn p) ^ 2 = 1 := fun ⟨a, b⟩ => by
    have ha := (hSig a).2.2.1; have hb := (hSig b).2.2.1
    dsimp [σSgn]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
  have hσSgn_inv : ∀ p, σSgn (σMap p) = σSgn p := fun ⟨a, b⟩ => by
    dsimp [σSgn, σMap, σ1]; rw [(hSig a).2.2.2.1, (hSig b).2.2.2.1]
  let dMOf : Fin c.chi × Fin c.chi → ℤ := fun p => c.hM.getD p.1.1 0 - c.hM.getD p.2.1 0
  have hdM_σ : ∀ p, dMOf (σMap p) = -(dMOf p) := fun ⟨a, b⟩ => by
    dsimp [dMOf, σMap, σ1]; rw [(hSig a).2.2.2.2, (hSig b).2.2.2.2]; ring
  -- `U(1)` & `Σ` properties on `certA c`, `transferSingle (certA c)`, and `T2Mat (certA c)`
  have hA_u1 : ∀ (s : Fin 4) (a b : Fin c.chi),
      c.hM.getD a.1 0 - c.hM.getD b.1 0 ≠ mPhysInt s.1 → certA c s a b = 0 := fun s a b hne => by
    have h := allBelow_eq_true.mp (allBelow_eq_true.mp (allBelow_eq_true.mp hASym s) a) b
    simp only [Bool.and_eq_true] at h
    have hu1 := h.1
    have hbf : (c.hM.getD a.1 0 - c.hM.getD b.1 0 == mPhysInt s.1) = false := beq_false_of_ne hne
    rw [hbf] at hu1; simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hu1
    simp [certA, hu1]
  have hA_sig : ∀ (s : Fin 4) (a b : Fin c.chi),
      certA c (sigPhysFin s) (σ1 a) (σ1 b) =
        (sigPhysSgnInt s.1 : ℝ) * (c.sigSgn.getD a.1 0 : ℝ) * (c.sigSgn.getD b.1 0 : ℝ) * certA c s a b := fun s a b => by
    have h := allBelow_eq_true.mp (allBelow_eq_true.mp (allBelow_eq_true.mp hASym s) a) b
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hs := h.2
    simp only [certA, Matrix.of_apply, sigPhysFin, σ1]
    exact_mod_cast hs
  have hEA_u1 : ∀ p q : Fin c.chi × Fin c.chi, dMOf p ≠ dMOf q → transferSingle (certA c) p q = 0 := by
    intro p q hne; simp only [transferSingle, Matrix.of_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : c.hM.getD p.1.1 0 - c.hM.getD q.1.1 0 = mPhysInt s.1
    · have h2 : c.hM.getD p.2.1 0 - c.hM.getD q.2.1 0 ≠ mPhysInt s.1 := by dsimp [dMOf] at hne; omega
      rw [hA_u1 s p.2 q.2 h2, mul_zero]
    · rw [hA_u1 s p.1 q.1 h1, zero_mul]
  have hEA_sig : ∀ p q : Fin c.chi × Fin c.chi,
      transferSingle (certA c) (σMap p) (σMap q) = σSgn p * σSgn q * transferSingle (certA c) p q := by
    intro p q; simp only [transferSingle, Matrix.of_apply]
    rw [← Equiv.sum_comp sigPhysFin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [σMap, σSgn]; rw [hA_sig s p.1 q.1, hA_sig s p.2 q.2]
    have hsq := sigPhysSgn_sq s
    linear_combination ((c.sigSgn.getD p.1.1 0 : ℝ) * (c.sigSgn.getD p.2.1 0 : ℝ) *
      (c.sigSgn.getD q.1.1 0 : ℝ) * (c.sigSgn.getD q.2.1 0 : ℝ) *
      certA c s p.1 q.1 * certA c s p.2 q.2) * hsq
  have hT2_u1 : ∀ p q : Fin c.chi × Fin c.chi, dMOf p ≠ dMOf q → T2Mat (certA c) p q = 0 := by
    intro p q hne; simp only [T2Mat, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : dMOf p = dMOf r
    · rw [hEA_u1 q r (by omega), mul_zero]
    · rw [hEA_u1 p r h1, zero_mul]
  have hT2_sig : ∀ p q : Fin c.chi × Fin c.chi,
      T2Mat (certA c) (σMap p) (σMap q) = σSgn p * σSgn q * T2Mat (certA c) p q := by
    intro p q; simp only [T2Mat, Matrix.mul_apply, Matrix.transpose_apply]
    let eσ : (Fin c.chi × Fin c.chi) ≃ (Fin c.chi × Fin c.chi) := ⟨σMap, σMap, hσMap_inv, hσMap_inv⟩
    rw [← Equiv.sum_comp eσ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [eσ]; rw [hEA_sig p r, hEA_sig q r]
    have hsq := hσSgn_sq r
    linear_combination (σSgn p * σSgn q * transferSingle (certA c) p r * transferSingle (certA c) q r) * hsq
  -- `v0` is supported on `dM = 0` and is `Σ`-even!
  have hPlusV' : ∀ k : Fin c.plusOrbits.size,
      let (oa, oc, w) := c.plusOrbits.getD k.1 (0, 0, 0)
      oa < c.chi ∧ oc < c.chi ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
      ((w = 1 ∧ c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc ∧
          c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0 = 1) ∨
       (w = 2 ∧ ¬(c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc))) := fun k => by
    have h := allBelow_eq_true.mp hPlusV k; simpa only [decide_eq_true_eq] using h
  have hMinusV' : ∀ k : Fin c.minusOrbits.size,
      let (oa, oc, w) := c.minusOrbits.getD k.1 (0, 0, 0)
      oa < c.chi ∧ oc < c.chi ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
      ((w = 1 ∧ c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc ∧
          c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0 = -1) ∨
       (w = 2 ∧ ¬(c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc))) := fun k => by
    have h := allBelow_eq_true.mp hMinusV k; simpa only [decide_eq_true_eq] using h
  have hv0_supp : ∀ p : Fin c.chi × Fin c.chi, dMOf p ≠ 0 → v0 p = 0 := by
    intro ⟨a, b⟩ hne; rw [hv0_eq a b]; unfold orbitVecEntry; rw [sumIntBelow_cast_real]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hPlusV' k
    rcases horb : c.plusOrbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
    rw [horb] at hk; dsimp only at hk ⊢
    have h1 : ¬(a.1 = oa ∧ b.1 = oc) := by
      intro ⟨h1, h2⟩; apply hne; dsimp [dMOf]; rw [h1, h2, hk.2.2.1]; ring
    have h2 : ¬(a.1 = c.sigPair.getD oa 0 ∧ b.1 = c.sigPair.getD oc 0) := by
      intro ⟨h1, h2⟩; apply hne; dsimp only [dMOf]
      have ha' : c.hM.getD (c.sigPair.getD oa 0) 0 = -(c.hM.getD oa 0) := (hSig ⟨oa, hk.1⟩).2.2.2.2
      have hb' : c.hM.getD (c.sigPair.getD oc 0) 0 = -(c.hM.getD oc 0) := (hSig ⟨oc, hk.2.1⟩).2.2.2.2
      rw [h1, h2, ha', hb', hk.2.2.1]; ring
    have hb1 : (a.1 == oa && b.1 == oc) = false := by
      rw [Bool.and_eq_false_iff]; by_cases h : a.1 = oa
      · right; exact beq_false_of_ne (fun hb => h1 ⟨h, hb⟩)
      · left; exact beq_false_of_ne h
    have hb2 : (w == 2 && a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = false := by
      by_cases h : a.1 = c.sigPair.getD oa 0
      · have hb : b.1 ≠ c.sigPair.getD oc 0 := fun hb => h2 ⟨h, hb⟩
        rw [beq_false_of_ne hb, Bool.and_false]
      · rw [beq_false_of_ne h, Bool.and_false, Bool.false_and]
    rw [hb1, hb2]; simp
  have hv0_sig : ∀ p : Fin c.chi × Fin c.chi, v0 (σMap p) = σSgn p * v0 p := by
    intro ⟨a, b⟩; rw [hv0_eq (σ1 a) (σ1 b), hv0_eq a b]; unfold orbitVecEntry
    rw [sumIntBelow_cast_real, sumIntBelow_cast_real, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hPlusV' k
    rcases horb : c.plusOrbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
    rw [horb] at hk; dsimp only at hk
    simp only [σMap, σ1, σSgn, horb]
    have hsa : c.sigPair.getD a.1 0 = oa ↔ a.1 = c.sigPair.getD oa 0 :=
      ⟨fun h => by rw [← h, (hSig a).2.1], fun h => by rw [h, (hSig ⟨oa, hk.1⟩).2.1]⟩
    have hsb : c.sigPair.getD b.1 0 = oc ↔ b.1 = c.sigPair.getD oc 0 :=
      ⟨fun h => by rw [← h, (hSig b).2.1], fun h => by rw [h, (hSig ⟨oc, hk.2.1⟩).2.1]⟩
    have hsa2 : c.sigPair.getD a.1 0 = c.sigPair.getD oa 0 ↔ a.1 = oa :=
      ⟨fun h => by have := congrArg (fun x => c.sigPair.getD x 0) h; rwa [(hSig a).2.1, (hSig ⟨oa, hk.1⟩).2.1] at this,
       fun h => by rw [h]⟩
    have hsb2 : c.sigPair.getD b.1 0 = c.sigPair.getD oc 0 ↔ b.1 = oc :=
      ⟨fun h => by have := congrArg (fun x => c.sigPair.getD x 0) h; rwa [(hSig b).2.1, (hSig ⟨oc, hk.2.1⟩).2.1] at this,
       fun h => by rw [h]⟩
    rcases hk.2.2.2 with ⟨hw1, hfa, hfb, hsgn1⟩ | ⟨hw2, hnf⟩
    · subst hw1
      have hw1f : ((1 : ℕ) == 2) = false := by decide
      by_cases hab : a.1 = oa ∧ b.1 = oc
      · rcases hab with ⟨ha, hb⟩
        simp only [ha, hb, hfa, hfb, hw1f, beq_self_eq_true, Bool.and_self, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, add_zero]
        have hs1R : (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) = 1 := by exact_mod_cast hsgn1
        rw [hs1R, one_mul]
      · have hne1 : (a.1 == oa && b.1 == oc) = false := by
          rw [Bool.and_eq_false_iff]; by_cases h : a.1 = oa
          · right; exact beq_false_of_ne (fun hb => hab ⟨h, hb⟩)
          · left; exact beq_false_of_ne h
        have hne2 : (c.sigPair.getD a.1 0 == oa && c.sigPair.getD b.1 0 == oc) = false := by
          rw [Bool.and_eq_false_iff]; by_cases h : a.1 = oa
          · right; exact beq_false_of_ne (fun hb => hab ⟨h, by rw [← hfb, ← hsb.mp hb]⟩)
          · left; exact beq_false_of_ne (fun ha => h (by rw [← hfa, ← hsa.mp ha]))
        simp only [hne1, hne2, hw1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_zero, mul_zero]
    · subst hw2
      have hsqa : (c.sigSgn.getD a.1 0 : ℝ) ^ 2 = 1 := by rcases (hSig a).2.2.1 with h | h <;> simp [h]
      have hsqb : (c.sigSgn.getD b.1 0 : ℝ) ^ 2 = 1 := by rcases (hSig b).2.2.1 with h | h <;> simp [h]
      by_cases h1 : a.1 = oa ∧ b.1 = oc
      · have hf1 : (c.sigPair.getD oa 0 == oa && c.sigPair.getD oc 0 == oc) = false := by
          rw [Bool.and_eq_false_iff]; by_cases ha : c.sigPair.getD oa 0 = oa
          · right; exact beq_false_of_ne (fun hb => hnf ⟨ha, hb⟩)
          · left; exact beq_false_of_ne ha
        have hf2 : (oa == c.sigPair.getD oa 0 && oc == c.sigPair.getD oc 0) = false := by
          rw [Bool.and_eq_false_iff]; by_cases ha : oa = c.sigPair.getD oa 0
          · right; exact beq_false_of_ne (fun hb => hnf ⟨ha.symm, hb.symm⟩)
          · left; exact beq_false_of_ne ha
        simp only [h1.1, h1.2, hf1, beq_self_eq_true, Bool.true_and, Bool.and_self, hf2,
          Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, one_mul, Int.cast_mul]
      · by_cases h2 : a.1 = c.sigPair.getD oa 0 ∧ b.1 = c.sigPair.getD oc 0
        · have h2s : c.sigPair.getD a.1 0 = oa ∧ c.sigPair.getD b.1 0 = oc := ⟨hsa.mpr h2.1, hsb.mpr h2.2⟩
          have hf1 : (a.1 == oa && b.1 == oc) = false := by
            rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = oa
            · right; exact beq_false_of_ne (fun hb => h1 ⟨ha, hb⟩)
            · left; exact beq_false_of_ne ha
          have hf2 : (oa == c.sigPair.getD oa 0 && oc == c.sigPair.getD oc 0) = false := by
            rw [Bool.and_eq_false_iff]; by_cases ha : oa = c.sigPair.getD oa 0
            · right; exact beq_false_of_ne (fun hb => hnf ⟨ha.symm, hb.symm⟩)
            · left; exact beq_false_of_ne ha
          have hsga : c.sigSgn.getD oa 0 = c.sigSgn.getD a.1 0 := by rw [h2.1, (hSig ⟨oa, hk.1⟩).2.2.2.1]
          have hsgb : c.sigSgn.getD oc 0 = c.sigSgn.getD b.1 0 := by rw [h2.2, (hSig ⟨oc, hk.2.1⟩).2.2.2.1]
          simp only [h2s.1, h2s.2, hf1, beq_self_eq_true, Bool.true_and, Bool.and_self, hf2,
            Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
          simp only [h2.1, h2.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, one_mul, Int.cast_mul]
          rw [← h2.1, ← h2.2, hsga, hsgb]
          linear_combination -((c.sigSgn.getD b.1 0 : ℝ) ^ 2 * (c.v0Coords.getD k.1 0 : ℝ)) * hsqa -
            (c.v0Coords.getD k.1 0 : ℝ) * hsqb
        · have hf1 : (a.1 == oa && b.1 == oc) = false := by
            rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = oa
            · right; exact beq_false_of_ne (fun hb => h1 ⟨ha, hb⟩)
            · left; exact beq_false_of_ne ha
          have hf2 : ((2 : ℕ) == 2 && a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = false := by
            have : (a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = false := by
              rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = c.sigPair.getD oa 0
              · right; exact beq_false_of_ne (fun hb => h2 ⟨ha, hb⟩)
              · left; exact beq_false_of_ne ha
            simpa [Bool.true_and, Bool.and_assoc] using this
          have hf3 : (c.sigPair.getD a.1 0 == oa && c.sigPair.getD b.1 0 == oc) = false := by
            rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = c.sigPair.getD oa 0
            · right; exact beq_false_of_ne (fun hb => h2 ⟨ha, hsb.mp hb⟩)
            · left; exact beq_false_of_ne (fun ha' => ha (hsa.mp ha'))
          have hf4 : ((2 : ℕ) == 2 && c.sigPair.getD a.1 0 == c.sigPair.getD oa 0 && c.sigPair.getD b.1 0 == c.sigPair.getD oc 0) = false := by
            have : (c.sigPair.getD a.1 0 == c.sigPair.getD oa 0 && c.sigPair.getD b.1 0 == c.sigPair.getD oc 0) = false := by
              rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = oa
              · right; exact beq_false_of_ne (fun hb => h1 ⟨ha, hsb2.mp hb⟩)
              · left; exact beq_false_of_ne (fun ha' => ha (hsa2.mp ha'))
            simpa [Bool.true_and, Bool.and_assoc] using this
          simp only [hf1, hf2, hf3, hf4, Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_zero, mul_zero]
  -- Define full matrix `Mfull` and split quadratic form by `dMOf`: `0`, `+dM > 0`, and `-dM < 0`!
  let R1 : Matrix (Fin c.chi × Fin c.chi) (Fin c.chi × Fin c.chi) ℝ := Matrix.of (fun p q => v0 p * v0 q)
  let Mfull : Matrix (Fin c.chi × Fin c.chi) (Fin c.chi × Fin c.chi) ℝ :=
    (lam2Hi : ℝ) • 1 + ((cShift : ℝ) / (n0_v : ℝ)) • R1 - T2Mat (certA c)
  have hMfull_symm : Mfullᵀ = Mfull := by
    dsimp only [Mfull]; ext p q
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, R1, Matrix.of_apply, smul_eq_mul]
    have hT := congrFun (congrFun (T2Mat_transpose (certA c)) p) q
    simp only [Matrix.transpose_apply] at hT; rw [hT]
    by_cases h : q = p
    · subst h; simp
    · have h' : p ≠ q := Ne.symm h
      simp only [h, h', ↓reduceIte, mul_zero, zero_add]; ring
  have hMfull_u1 : ∀ p q, dMOf p ≠ dMOf q → Mfull p q = 0 := fun p q hne => by
    dsimp only [Mfull]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, R1, Matrix.of_apply, smul_eq_mul]
    have hpq : p ≠ q := fun h => hne (by rw [h])
    have hv : v0 p * v0 q = 0 := by
      by_cases hp0 : dMOf p = 0
      · rw [hv0_supp q (by omega), mul_zero]
      · rw [hv0_supp p hp0, zero_mul]
    rw [if_neg hpq, hv, hT2_u1 p q hne]; ring
  have hMfull_sig : ∀ p q, Mfull (σMap p) (σMap q) = σSgn p * σSgn q * Mfull p q := fun p q => by
    dsimp only [Mfull]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, R1, Matrix.of_apply, smul_eq_mul, hv0_sig, hT2_sig]
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, mul_one]
      have hsq := hσSgn_sq p
      linear_combination -((lam2Hi : ℝ)) * hsq
    · have hne : σMap p ≠ σMap q := fun h => hpq (by rw [← hσMap_inv p, ← hσMap_inv q, h])
      simp only [hpq, hne, ↓reduceIte, mul_zero]; ring
  -- Split `x = x_0 + x_+ + x_-` across `dM = 0`, `dM > 0`, `dM < 0`!
  let x0 : Fin c.chi × Fin c.chi → ℝ := fun p => if dMOf p = 0 then x p else 0
  let xPos : Fin c.chi × Fin c.chi → ℝ := fun p => if 0 < dMOf p then x p else 0
  let xNeg : Fin c.chi × Fin c.chi → ℝ := fun p => if dMOf p < 0 then x p else 0
  have hx_split : dotProduct x (Mfull.mulVec x) =
      dotProduct x0 (Mfull.mulVec x0) + dotProduct xPos (Mfull.mulVec xPos) + dotProduct xNeg (Mfull.mulVec xNeg) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hdeq : dMOf p = dMOf q
    · dsimp [x0, xPos, xNeg]; rw [hdeq]
      rcases lt_trichotomy (dMOf q) 0 with hlt | heq | hgt
      · simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
      · simp [heq]
      · simp [hgt, ne_of_gt hgt, not_lt.mpr hgt.le]
    · rw [hMfull_u1 p q hdeq]; ring
  -- (A) Nonnegativity on ANY `dM > 0` supported vector `y` via `posBlocks` Cholesky checks!
  have hPos_ge0 : ∀ y : Fin c.chi × Fin c.chi → ℝ, (∀ p, ¬(0 < dMOf p) → y p = 0) →
      0 ≤ dotProduct y (Mfull.mulVec y) := by
    intro y hy_supp
    have hPosV' : ∀ bi : Fin c.posBlocks.size,
        0 < (c.posBlocks.getD bi.1 (0, #[], #[])).1 ∧
        ∀ k : Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size,
          ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 < c.chi ∧
          ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2 < c.chi ∧
          c.hM.getD ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 0 -
            c.hM.getD ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2 0 =
            (c.posBlocks.getD bi.1 (0, #[], #[])).1 := fun bi => by
      have h : (let (dM, pairs, _) := c.posBlocks.getD bi.1 (0, #[], #[])
          decide (0 < dM) && allBelow pairs.size (fun k =>
            let (pa, pc) := pairs.getD k (0, 0)
            decide (pa < c.chi ∧ pc < c.chi ∧ c.hM.getD pa 0 - c.hM.getD pc 0 = dM))) = true :=
        allBelow_eq_true.mp hPosV bi
      rcases hblk : c.posBlocks.getD bi.1 (0, #[], #[]) with ⟨dM, pairs, Lblk⟩
      rw [hblk] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, fun k => by
        have hk := allBelow_eq_true.mp h.2 k
        simpa only [decide_eq_true_eq] using hk⟩
    -- Decompose `yᵀ Mfull y` as a sum over `bi : Fin c.posBlocks.size`!
    let idxB : (bi : Fin c.posBlocks.size) → Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size →
        Fin c.chi × Fin c.chi := fun bi k =>
      have hk := (hPosV' bi).2 k
      (⟨((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1, hk.1⟩,
       ⟨((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2, hk.2.1⟩)
    have hblk_nn : ∀ bi : Fin c.posBlocks.size,
        0 ≤ ∑ i : Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size,
            ∑ j : Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size,
              y (idxB bi i) * Mfull (idxB bi i) (idxB bi j) * y (idxB bi j) := by
      intro bi
      have hchkB : (let (_, pairs, Lblk) := c.posBlocks.getD bi.1 (0, #[], #[])
          let Eblk := buildPosERows c.ARows pairs
          checkCholFn pairs.size
            (aFnPos (lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))) c.scaleNum c.scaleDen Eblk)
            Lblk (pairs.size : ℤ)) = true := allBelow_eq_true.mp hcholPos bi
      have hvb := hPosV' bi
      let dM := (c.posBlocks.getD bi.1 (0, #[], #[])).1
      let pairs := (c.posBlocks.getD bi.1 (0, #[], #[])).2.1
      let Lblk := (c.posBlocks.getD bi.1 (0, #[], #[])).2.2
      have hblk' : c.posBlocks.getD bi.1 (0, #[], #[]) = (dM, pairs, Lblk) := rfl
      let idx : Fin pairs.size → Fin c.chi × Fin c.chi := idxB bi
      change 0 ≤ ∑ i : Fin pairs.size, ∑ j : Fin pairs.size, y (idx i) * Mfull (idx i) (idx j) * y (idx j)
      have hchkB' : checkCholFn pairs.size
          (aFnPos (lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))) c.scaleNum c.scaleDen (buildPosERows c.ARows pairs))
          Lblk (pairs.size : ℤ) = true := hchkB
      have hidx_dM : ∀ k : Fin pairs.size, dMOf (idx k) = dM := fun k => (hvb.2 k).2.2
      have hidx_inj : Function.Injective idx := by
        intro i j hij
        by_contra hne
        have hp_hit := allBelow_eq_true.mp (allBelow_eq_true.mp hPosPart (idx i).1) (idx i).2
        have hpos_i : 0 < c.hM.getD (idx i).1.1 0 - c.hM.getD (idx i).2.1 0 := by
          have := (hvb.2 i).2.2; exact this.symm ▸ hvb.1
        rw [decide_eq_true hpos_i] at hp_hit; simp only [↓reduceIte, beq_iff_eq] at hp_hit
        have hge2 : (2 : ℤ) ≤ posBlockHitCount c.posBlocks (idx i).1.1 (idx i).2.1 := by
          unfold posBlockHitCount; rw [sumIntBelow_eq_finset_sum]
          have hterm_bi : (2 : ℤ) ≤ sumIntBelow pairs.size fun k =>
              let (pa, pc) := pairs.getD k (0, 0)
              if (idx i).1.1 == pa && (idx i).2.1 == pc then 1 else 0 := by
            rw [sumIntBelow_eq_finset_sum]
            have hi1 : (let (pa, pc) := pairs.getD i.1 (0, 0); if (idx i).1.1 == pa && (idx i).2.1 == pc then (1 : ℤ) else 0) = 1 := by
              rcases hpi : pairs.getD i.1 (0, 0) with ⟨pa, pc⟩
              have h1 : (idx i).1.1 = pa := by change (pairs.getD i.1 (0, 0)).1 = pa; rw [hpi]
              have h2 : (idx i).2.1 = pc := by change (pairs.getD i.1 (0, 0)).2 = pc; rw [hpi]
              simp only [h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            have hj1 : (let (pa, pc) := pairs.getD j.1 (0, 0); if (idx i).1.1 == pa && (idx i).2.1 == pc then (1 : ℤ) else 0) = 1 := by
              rcases hpj : pairs.getD j.1 (0, 0) with ⟨pa, pc⟩
              have h1 : (idx i).1.1 = pa :=
                (congrArg (fun p : Fin c.chi × Fin c.chi => p.1.1) hij).trans (by change (pairs.getD j.1 (0, 0)).1 = pa; rw [hpj])
              have h2 : (idx i).2.1 = pc :=
                (congrArg (fun p : Fin c.chi × Fin c.chi => p.2.1) hij).trans (by change (pairs.getD j.1 (0, 0)).2 = pc; rw [hpj])
              simp only [h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            have hnn : ∀ k : Fin pairs.size, (0 : ℤ) ≤ (let (pa, pc) := pairs.getD k.1 (0, 0); if (idx i).1.1 == pa && (idx i).2.1 == pc then 1 else 0) :=
              fun k => by dsimp only; split_ifs <;> norm_num
            have hsub : ({i, j} : Finset (Fin pairs.size)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn k)
            rw [Finset.sum_pair hne, hi1, hj1] at hle; exact hle
          have hnn_b : ∀ bj : Fin c.posBlocks.size, (0 : ℤ) ≤
              sumIntBelow (c.posBlocks.getD bj.1 (0, #[], #[])).2.1.size (fun k =>
                let (pa, pc) := (c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k (0, 0)
                if (idx i).1.1 == pa && (idx i).2.1 == pc then 1 else 0) := fun bj => by
            rw [sumIntBelow_eq_finset_sum]; exact Finset.sum_nonneg fun k _ => by dsimp only; split_ifs <;> norm_num
          have hle := Finset.single_le_sum (fun bj _ => hnn_b bj) (Finset.mem_univ bi)
          rw [hblk'] at hle; exact hterm_bi.trans hle
        omega
      -- Every `(b, d)` with `dMOf (b, d) = dM` appears in `pairs`!
      have hbij_dM : ∀ r : Fin c.chi × Fin c.chi, dMOf r = dM → ∃ k : Fin pairs.size, idx k = r := by
        intro r hr
        have hp_hit := allBelow_eq_true.mp (allBelow_eq_true.mp hPosPart r.1) r.2
        have hpos_r : 0 < c.hM.getD r.1.1 0 - c.hM.getD r.2.1 0 := by dsimp [dMOf] at hr; rw [hr]; exact hvb.1
        rw [decide_eq_true hpos_r] at hp_hit; simp only [↓reduceIte, beq_iff_eq] at hp_hit
        have hsum_bi : (sumIntBelow pairs.size fun k =>
            let (pa, pc) := pairs.getD k (0, 0)
            if r.1.1 == pa && r.2.1 == pc then (1 : ℤ) else 0) = 1 := by
          unfold posBlockHitCount at hp_hit; rw [sumIntBelow_eq_finset_sum] at hp_hit
          rw [Finset.sum_eq_single bi] at hp_hit
          · exact hp_hit
          · intro bj _ hbj; rw [sumIntBelow_eq_finset_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hvbj := hPosV' bj
            let dMj := (c.posBlocks.getD bj.1 (0, #[], #[])).1
            have hk_dM : c.hM.getD ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 0 -
                c.hM.getD ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2 0 = dMj := (hvbj.2 k).2.2
            dsimp only
            by_cases hhit : r.1.1 = ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 ∧
                r.2.1 = ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2
            · exfalso
              have hdiff := hPosDist' bi bj (Ne.symm hbj)
              have hdMj : dMOf r = dMj := by dsimp [dMOf]; rw [hhit.1, hhit.2, hk_dM]
              exact hdiff (hr.symm.trans hdMj)
            · have hf : (r.1.1 == ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 &&
                  r.2.1 == ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2) = false := by
                rw [Bool.and_eq_false_iff]; by_cases h1 : r.1.1 = ((c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1
                · right; exact beq_false_of_ne (fun h2 => hhit ⟨h1, h2⟩)
                · left; exact beq_false_of_ne h1
              rw [hf]; rfl
          · intro hmem; exact absurd (Finset.mem_univ bi) hmem
        rw [sumIntBelow_eq_finset_sum] at hsum_bi
        by_contra hall; push_neg at hall
        have h0 : (∑ k : Fin pairs.size, let (pa, pc) := pairs.getD k.1 (0, 0); if r.1.1 == pa && r.2.1 == pc then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          dsimp only
          have hne : ¬(r.1.1 = (pairs.getD k.1 (0, 0)).1 ∧ r.2.1 = (pairs.getD k.1 (0, 0)).2) := fun ⟨h1, h2⟩ =>
            hall k (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
          have hf : (r.1.1 == (pairs.getD k.1 (0, 0)).1 && r.2.1 == (pairs.getD k.1 (0, 0)).2) = false := by
            rw [Bool.and_eq_false_iff]; by_cases h1 : r.1.1 = (pairs.getD k.1 (0, 0)).1
            · right; exact beq_false_of_ne (fun h2 => hne ⟨h1, h2⟩)
            · left; exact beq_false_of_ne h1
          rw [hf]; rfl
        omega
      let Mblk : Matrix (Fin pairs.size) (Fin pairs.size) ℝ :=
        Matrix.of fun i j => Mfull (idx i) (idx j)
      have hMblk_symm : Mblkᵀ = Mblk := by
        ext i j; simp only [Mblk, Matrix.transpose_apply, Matrix.of_apply]
        have := congrFun (congrFun hMfull_symm (idx i)) (idx j); simpa [Matrix.transpose_apply] using this
      have hT_dot : ∀ i j : Fin pairs.size,
          ((dotList ((buildPosERows c.ARows pairs).getD i.1 []) ((buildPosERows c.ARows pairs).getD j.1 []) : ℤ) : ℝ) =
            T2Mat (certA c) (idx i) (idx j) := by
        intro i j
        have hof : ∀ (k : Fin pairs.size),
            (buildPosERows c.ARows pairs).getD k.1 [] =
              pairs.toList.map fun (b, d) => eaEntry c.ARows (idx k).1.1 (idx k).2.1 b d := fun k =>
          buildPosERows_getD c.ARows pairs k
        have hi_row := hof i
        have hj_row := hof j
        rw [hi_row, hj_row]; unfold dotList; rw [dotListGo_eq, zero_add, Int.cast_sum]
        have hlen : min (pairs.toList.map fun (b, d) => eaEntry c.ARows (idx i).1.1 (idx i).2.1 b d).length
            (pairs.toList.map fun (b, d) => eaEntry c.ARows (idx j).1.1 (idx j).2.1 b d).length = pairs.size := by
          simp [Array.length_toList]
        let e : Fin (min _ _) ≃ Fin pairs.size := finCongr hlen
        rw [← Equiv.sum_comp e.symm]
        have hea : ∀ (p q : Fin c.chi × Fin c.chi), (eaEntry c.ARows p.1.1 p.2.1 q.1.1 q.2.1 : ℝ) =
            transferSingle (certA c) p q := fun p q => by
          simp [eaEntry, transferSingle, certA, Fin.sum_univ_four]
        have hsum_k : (∑ k : Fin pairs.size,
            transferSingle (certA c) (idx i) (idx k) * transferSingle (certA c) (idx j) (idx k)) =
            T2Mat (certA c) (idx i) (idx j) := by
          simp only [T2Mat, Matrix.mul_apply, Matrix.transpose_apply]
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.image idx) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
          · intro r _ hnot
            by_cases hd : dMOf r = dM
            · rcases hbij_dM r hd with ⟨k, rfl⟩
              exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hnot
            · rw [hEA_u1 (idx i) r (by rw [hidx_dM i]; exact Ne.symm hd), zero_mul]
        rw [← hsum_k]; refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.1 < pairs.toList.length := by simpa [Array.length_toList] using k.2
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [list_getD_map _ _ (0, 0) 0 hk, list_getD_map _ _ (0, 0) 0 hk, array_toList_getD pairs k.1 (0, 0) k.2]
        rw [Int.cast_mul]; exact congrArg₂ (· * ·) (hea (idx i) (idx k)) (hea (idx j) (idx k))
      have happrox : ∀ i j : Fin pairs.size,
          |((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * Mblk i j -
            (aFnPos (lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))) c.scaleNum c.scaleDen
              (buildPosERows c.ARows pairs) i.1 j.1 : ℝ)| ≤ 1 := by
        intro i j
        have hv0i : v0 (idx i) = 0 := hv0_supp (idx i) (by rw [hidx_dM i]; omega)
        have hM_eq : Mblk i j = (if i = j then (lam2Hi : ℝ) else 0) - T2Mat (certA c) (idx i) (idx j) := by
          simp only [Mblk, Matrix.of_apply, Mfull, R1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, hv0i, zero_mul, mul_zero, add_zero]
          have hiff : idx i = idx j ↔ i = j := ⟨fun h => hidx_inj h, fun h => by rw [h]⟩
          by_cases h : i = j <;> simp [h, hiff]
        rw [hM_eq]; unfold aFnPos
        set lam2S : ℚ := lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))
        set tIJ : ℤ := dotList ((buildPosERows c.ARows pairs).getD i.1 []) ((buildPosERows c.ARows pairs).getD j.1 [])
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, beq_self_eq_true]
          have hden_pos : (0 : ℤ) < (lam2S.den : ℤ) * c.scaleDen :=
            mul_pos (Int.natCast_pos.mpr lam2S.pos) hScDen_pos
          have heq : ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * ((lam2Hi : ℝ) - T2Mat (certA c) (idx i) (idx i)) =
              ((lam2S.num * c.scaleDen - tIJ * c.scaleNum * (lam2S.den : ℤ) : ℤ) : ℝ) /
              (((lam2S.den : ℤ) * c.scaleDen : ℤ) : ℝ) := by
            rw [← hT_dot i i]
            have hlam2S : (lam2S : ℝ) = (lam2Hi : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by
              dsimp [lam2S]; push_cast; rfl
            have hrat : (lam2S : ℝ) = (lam2S.num : ℝ) / (lam2S.den : ℝ) := Rat.cast_def lam2S
            have hdl : ((lam2S.den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Int.natCast_pos.mpr lam2S.pos).ne'
            have hsd : (c.scaleDen : ℝ) ≠ 0 := by exact_mod_cast hScDen_pos.ne'
            push_cast at hdl ⊢
            calc ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * ((lam2Hi : ℝ) - (tIJ : ℝ))
                = (lam2S : ℝ) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by rw [hlam2S]; ring
              _ = (lam2S.num : ℝ) / (lam2S.den : ℝ) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by rw [hrat]
              _ = _ := by field_simp [hdl, hsd]
          rw [heq]; exact abs_sub_roundDiv_le_one hden_pos
        · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
          simp only [hij, ↓reduceIte, hne, Bool.false_eq_true, zero_sub, mul_neg]
          have heq : -(((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * T2Mat (certA c) (idx i) (idx j)) =
              ((-(tIJ * c.scaleNum) : ℤ) : ℝ) / (c.scaleDen : ℝ) := by
            rw [← hT_dot i j]; push_cast; ring
          rw [heq]; exact abs_sub_roundDiv_le_one hScDen_pos
      have hpsd := psd_of_checkCholFn hchkB' Mblk hMblk_symm hSc_pos (by norm_num) happrox (by norm_num) (fun k => y (idx k))
      simpa only [dotProduct, Matrix.mulVec, Mblk, Matrix.of_apply, Finset.mul_sum, mul_assoc] using hpsd
    -- Sum `hblk_nn` over all `bi : Fin c.posBlocks.size` by showing `Σ_{bi,k}` bijects with `{p | 0 < dMOf p}`!
    let gFlat : (Σ bi : Fin c.posBlocks.size, Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size) →
        Fin c.chi × Fin c.chi := fun s => idxB s.1 s.2
    have hgFlat_inj : Function.Injective gFlat := by
      rintro ⟨b1, k1⟩ ⟨b2, k2⟩ heq
      by_cases hb : b1 = b2
      · subst hb
        have hpos_p : 0 < dMOf (idxB b1 k1) := by
          have hk := (hPosV' b1).2 k1; dsimp only [dMOf, idxB]; rw [hk.2.2]; exact (hPosV' b1).1
        have hp_hit := allBelow_eq_true.mp (allBelow_eq_true.mp hPosPart (idxB b1 k1).1) (idxB b1 k1).2
        rw [decide_eq_true hpos_p] at hp_hit; simp only [↓reduceIte, beq_iff_eq] at hp_hit
        by_contra hne
        have hk_ne : k1 ≠ k2 := fun h => hne (by subst h; rfl)
        have hge2 : (2 : ℤ) ≤ posBlockHitCount c.posBlocks (idxB b1 k1).1.1 (idxB b1 k1).2.1 := by
          unfold posBlockHitCount; rw [sumIntBelow_eq_finset_sum]
          have hnn_b : ∀ bj : Fin c.posBlocks.size, (0 : ℤ) ≤
              sumIntBelow (c.posBlocks.getD bj.1 (0, #[], #[])).2.1.size (fun k =>
                let (pa, pc) := (c.posBlocks.getD bj.1 (0, #[], #[])).2.1.getD k (0, 0)
                if (idxB b1 k1).1.1 == pa && (idxB b1 k1).2.1 == pc then 1 else 0) := fun bj => by
            rw [sumIntBelow_eq_finset_sum]; exact Finset.sum_nonneg fun k _ => by dsimp only; split_ifs <;> norm_num
          have hterm : (2 : ℤ) ≤ sumIntBelow (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.size (fun k =>
              let (pa, pc) := (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k (0, 0)
              if (idxB b1 k1).1.1 == pa && (idxB b1 k1).2.1 == pc then 1 else 0) := by
            rw [sumIntBelow_eq_finset_sum]
            have hk1 : (let (pa, pc) := (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k1.1 (0, 0)
                if (idxB b1 k1).1.1 == pa && (idxB b1 k1).2.1 == pc then (1 : ℤ) else 0) = 1 := by
              rcases hp1 : (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k1.1 (0, 0) with ⟨pa, pc⟩
              have h1 : (idxB b1 k1).1.1 = pa := by change ((c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k1.1 (0, 0)).1 = pa; rw [hp1]
              have h2 : (idxB b1 k1).2.1 = pc := by change ((c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k1.1 (0, 0)).2 = pc; rw [hp1]
              simp only [h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            have hk2 : (let (pa, pc) := (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k2.1 (0, 0)
                if (idxB b1 k1).1.1 == pa && (idxB b1 k1).2.1 == pc then (1 : ℤ) else 0) = 1 := by
              rcases hp2 : (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k2.1 (0, 0) with ⟨pa, pc⟩
              have h1 : (idxB b1 k1).1.1 = pa :=
                (congrArg (fun p : Fin c.chi × Fin c.chi => p.1.1) heq).trans
                  (by change ((c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k2.1 (0, 0)).1 = pa; rw [hp2])
              have h2 : (idxB b1 k1).2.1 = pc :=
                (congrArg (fun p : Fin c.chi × Fin c.chi => p.2.1) heq).trans
                  (by change ((c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k2.1 (0, 0)).2 = pc; rw [hp2])
              simp only [h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            have hnn_k : ∀ k : Fin (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.size,
                (0 : ℤ) ≤ (let (pa, pc) := (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.getD k.1 (0, 0)
                  if (idxB b1 k1).1.1 == pa && (idxB b1 k1).2.1 == pc then 1 else 0) :=
              fun k => by dsimp only; split_ifs <;> norm_num
            have hsub : ({k1, k2} : Finset (Fin (c.posBlocks.getD b1.1 (0, #[], #[])).2.1.size)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn_k k)
            rw [Finset.sum_pair hk_ne, hk1, hk2] at hle; exact hle
          exact hterm.trans (Finset.single_le_sum (fun bj _ => hnn_b bj) (Finset.mem_univ b1))
        omega
      · exfalso
        have hdiff := hPosDist' b1 b2 hb
        have h1 : dMOf (idxB b1 k1) = (c.posBlocks.getD b1.1 (0, #[], #[])).1 := (hPosV' b1).2 k1 |>.2.2
        have h2 : dMOf (idxB b2 k2) = (c.posBlocks.getD b2.1 (0, #[], #[])).1 := (hPosV' b2).2 k2 |>.2.2
        have h3 : dMOf (idxB b1 k1) = dMOf (idxB b2 k2) := congrArg dMOf heq
        exact hdiff (h1.symm.trans (h3.trans h2))
    have hgFlat_surj : ∀ p : Fin c.chi × Fin c.chi, 0 < dMOf p → ∃ s, gFlat s = p := by
      intro p hp
      have hp_hit := allBelow_eq_true.mp (allBelow_eq_true.mp hPosPart p.1) p.2
      rw [decide_eq_true hp] at hp_hit; simp only [↓reduceIte, beq_iff_eq] at hp_hit
      unfold posBlockHitCount at hp_hit; rw [sumIntBelow_eq_finset_sum] at hp_hit
      by_contra hall; push_neg at hall
      have h0 : (∑ bi : Fin c.posBlocks.size,
          let (_, pairs, _) := c.posBlocks.getD bi.1 (0, #[], #[])
          sumIntBelow pairs.size fun k =>
            let (pa, pc) := pairs.getD k (0, 0)
            if p.1.1 == pa && p.2.1 == pc then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun bi _ => ?_
        dsimp only; rw [sumIntBelow_eq_finset_sum]; refine Finset.sum_eq_zero fun k _ => ?_
        have hne : ¬(p.1.1 = ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 ∧
            p.2.1 = ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2) := fun ⟨h1, h2⟩ =>
          hall ⟨bi, k⟩ (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
        have hf : (p.1.1 == ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1 &&
            p.2.1 == ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).2) = false := by
          rw [Bool.and_eq_false_iff]; by_cases h1 : p.1.1 = ((c.posBlocks.getD bi.1 (0, #[], #[])).2.1.getD k.1 (0, 0)).1
          · right; exact beq_false_of_ne (fun h2 => hne ⟨h1, h2⟩)
          · left; exact beq_false_of_ne h1
        rw [hf]; rfl
      rw [h0] at hp_hit; exact absurd hp_hit (by decide)
    have hsum_y : dotProduct y (Mfull.mulVec y) =
        ∑ bi : Fin c.posBlocks.size,
          ∑ i : Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size,
          ∑ j : Fin (c.posBlocks.getD bi.1 (0, #[], #[])).2.1.size,
            y (idxB bi i) * Mfull (idxB bi i) (idxB bi j) * y (idxB bi j) := by
      have hquad : dotProduct y (Mfull.mulVec y) =
          ∑ p : Fin c.chi × Fin c.chi, ∑ q : Fin c.chi × Fin c.chi, y p * Mfull p q * y q := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [hquad]
      have hsub1 : ∀ f : Fin c.chi × Fin c.chi → ℝ, (∀ p, ¬(0 < dMOf p) → f p = 0) →
          (∑ p : Fin c.chi × Fin c.chi, f p) = ∑ s, f (gFlat s) := fun f hf0 => by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image gFlat) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun a _ b _ h => hgFlat_inj h)]
        · intro p _ hnot
          by_cases hp : 0 < dMOf p
          · rcases hgFlat_surj p hp with ⟨s, rfl⟩
            exact absurd (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩) hnot
          · exact hf0 p hp
      rw [hsub1 _ (fun p hp => by simp [hy_supp p hp])]
      have hinner_eq : (∑ s, ∑ q : Fin c.chi × Fin c.chi, y (gFlat s) * Mfull (gFlat s) q * y q) =
          ∑ s, ∑ t, y (gFlat s) * Mfull (gFlat s) (gFlat t) * y (gFlat t) :=
        Finset.sum_congr rfl fun s _ => hsub1 _ (fun q hq => by simp [hy_supp q hq])
      rw [hinner_eq, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun bi _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single bi]
      · intro bj _ hbj; refine Finset.sum_eq_zero fun j _ => ?_
        have hdiff := hPosDist' bi bj (Ne.symm hbj)
        have h1 : dMOf (idxB bi i) = (c.posBlocks.getD bi.1 (0, #[], #[])).1 := (hPosV' bi).2 i |>.2.2
        have h2 : dMOf (idxB bj j) = (c.posBlocks.getD bj.1 (0, #[], #[])).1 := (hPosV' bj).2 j |>.2.2
        rw [hMfull_u1 (idxB bi i) (idxB bj j) (by rw [h1, h2]; exact hdiff), mul_zero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ bi) hmem
    rw [hsum_y]
    exact Finset.sum_nonneg fun bi _ => hblk_nn bi
  -- (B) Nonnegativity on `xNeg` (`dM < 0`) immediately from `Σ`-equivariance + `hPos_ge0`!
  have hNeg_ge0 : 0 ≤ dotProduct xNeg (Mfull.mulVec xNeg) := by
    let y : Fin c.chi × Fin c.chi → ℝ := fun p => σSgn p * xNeg (σMap p)
    have hy_supp : ∀ p, ¬(0 < dMOf p) → y p = 0 := fun p hp => by
      have hnot : ¬(dMOf (σMap p) < 0) := by rw [hdM_σ p]; omega
      simp [y, xNeg, hnot]
    have heq : dotProduct xNeg (Mfull.mulVec xNeg) = dotProduct y (Mfull.mulVec y) := by
      let eσ : (Fin c.chi × Fin c.chi) ≃ (Fin c.chi × Fin c.chi) := ⟨σMap, σMap, hσMap_inv, hσMap_inv⟩
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [← Equiv.sum_comp eσ]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Equiv.sum_comp eσ]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [eσ, y]; rw [hMfull_sig p q]; ring
    rw [heq]; exact hPos_ge0 y hy_supp
  -- (C) Nonnegativity on `x0` (`dM = 0`) via `quad_split_signed_involution` + `chol0Plus` + `chol0Minus`!
  have hZero_ge0 : 0 ≤ dotProduct x0 (Mfull.mulVec x0) := by
    have hsplit0 := quad_split_signed_involution Mfull hMfull_symm σMap σSgn hσMap_inv hσSgn_sq hσSgn_inv hMfull_sig x0
    rcases hsplit0 with ⟨hxp_eig, hxm_eig, _, hquad0⟩
    set xp : Fin c.chi × Fin c.chi → ℝ := fun p => (x0 p + σSgn p * x0 (σMap p)) / 2
    set xm : Fin c.chi × Fin c.chi → ℝ := fun p => (x0 p - σSgn p * x0 (σMap p)) / 2
    have hxp_supp : ∀ p, dMOf p ≠ 0 → xp p = 0 := fun p hp => by
      dsimp [xp, x0]; rw [hdM_σ p]; simp [hp, show -(dMOf p) ≠ 0 by omega]
    have hxm_supp : ∀ p, dMOf p ≠ 0 → xm p = 0 := fun p hp => by
      dsimp [xm, x0]; rw [hdM_σ p]; simp [hp, show -(dMOf p) ≠ 0 by omega]
    -- Helper: `buildIdx0` contains every `(b, d)` with `dMOf (b, d) = 0` without duplicates!
    have hidx0_sum : ∀ f : Fin c.chi × Fin c.chi → ℝ, (∀ r, dMOf r ≠ 0 → f r = 0) →
        ∀ g : ℕ → ℕ → ℤ, (∀ r : Fin c.chi × Fin c.chi, (g r.1.1 r.2.1 : ℝ) = f r) →
        ((sumIntBelow (buildIdx0 c.chi c.hM).length fun k =>
            let p := (buildIdx0 c.chi c.hM).getD k (0, 0)
            g p.1 p.2 : ℤ) : ℝ) = ∑ r : Fin c.chi × Fin c.chi, f r := by
      intro f hf0 g hg
      rw [sumIntBelow_cast_real]
      have hfold_list : ∀ (l : List (ℕ × ℕ)),
          (∑ k : Fin l.length, (g (l.getD k.1 (0, 0)).1 (l.getD k.1 (0, 0)).2 : ℝ)) =
            (l.map fun p => (g p.1 p.2 : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.length_cons]
          rw [Fin.sum_univ_succ]; simp only [List.map_cons, List.sum_cons,
            Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ih]
      rw [hfold_list]; unfold buildIdx0
      have hfm : ∀ (l : List ℕ) (u : ℕ → List (ℕ × ℕ)) (h : ℕ × ℕ → ℝ),
          ((l.flatMap u).map h).sum = (l.map fun a => ((u a).map h).sum).sum := by
        intro l u h; induction l with
        | nil => simp
        | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      have hfilt : ∀ (l : List ℕ) (P : ℕ → Bool) (h : ℕ → ℝ),
          (((l.filter P).map h).sum) = (l.map fun x => if P x then h x else 0).sum := by
        intro l P h; induction l with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases hP : P hd <;> simp [ih]
      have hrange : ∀ (n : ℕ) (h : ℕ → ℝ), ((List.range n).map h).sum = ∑ i : Fin n, h i.1 := by
        intro n h; induction n with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
          simp
      rw [hfm]; simp only [List.map_map]
      have hinner : ∀ a : ℕ,
          ((((List.range c.chi).filter fun b => c.hM.getD a 0 == c.hM.getD b 0).map
            (fun b => (g a b : ℝ))).sum) =
          ∑ b : Fin c.chi, if c.hM.getD a 0 == c.hM.getD b.1 0 then (g a b.1 : ℝ) else 0 := fun a => by
        rw [hfilt, hrange]
      simp_rw [Function.comp_def, hinner]; rw [hrange, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : c.hM.getD a.1 0 = c.hM.getD b.1 0
      · simp [h, hg (a, b)]
      · have hbf : (c.hM.getD a.1 0 == c.hM.getD b.1 0) = false := beq_false_of_ne h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact (hf0 (a, b) (by dsimp [dMOf]; omega)).symm
    -- Unified orbit-block PSD lemma for BOTH `signMult = +1` (`plusOrbits`) and `signMult = -1` (`minusOrbits`)!
    have hOrbit_psd : ∀ (signMult : ℤ) (hSM : signMult = 1 ∨ signMult = -1)
        (orbits : Array (ℕ × ℕ × ℕ))
        (hOV : ∀ k : Fin orbits.size,
          let (oa, oc, w) := orbits.getD k.1 (0, 0, 0)
          oa < c.chi ∧ oc < c.chi ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
          ((w = 1 ∧ c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc ∧
              c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0 = signMult) ∨
           (w = 2 ∧ ¬(c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc))))
        (hOCnt : ∀ a b : Fin c.chi, c.hM.getD a.1 0 = c.hM.getD b.1 0 →
          orbitHitCount c.sigPair orbits a.1 b.1 =
            if c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1 ∧
               c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -signMult then 0 else 1)
        (Lchol : Array (Array ℤ))
        (aFn : ℕ → ℕ → ℤ)
        (hchol : checkCholFn orbits.size aFn Lchol (orbits.size : ℤ) = true)
        (happroxQ : ∀ (Q : Matrix (Fin c.chi × Fin c.chi) (Fin orbits.size) ℝ),
          (∀ p k oa oc w, orbits.getD k.1 (0, 0, 0) = (oa, oc, w) →
            Q p k = (if p.1.1 = oa ∧ p.2.1 = oc then 1 else 0) +
              (if w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0 then
                (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) else 0)) →
          ∀ i j : Fin orbits.size,
            |((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * (Qᵀ * Mfull * Q) i j - (aFn i.1 j.1 : ℝ)| ≤ 1)
        (z : Fin c.chi × Fin c.chi → ℝ)
        (hz_supp : ∀ p, dMOf p ≠ 0 → z p = 0)
        (hz_eig : ∀ p, z (σMap p) = (signMult : ℝ) * σSgn p * z p),
        0 ≤ dotProduct z (Mfull.mulVec z) := by
      intro signMult hSM orbits hOV hOCnt Lchol aFn hchol happroxQ z hz_supp hz_eig
      let Q : Matrix (Fin c.chi × Fin c.chi) (Fin orbits.size) ℝ :=
        Matrix.of fun p k =>
          let (oa, oc, w) := orbits.getD k.1 (0, 0, 0)
          (if p.1.1 = oa ∧ p.2.1 = oc then 1 else 0) +
          (if w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0 then
            (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) else 0)
      let α : Fin orbits.size → ℝ := fun k =>
        have hk := hOV k
        z (⟨(orbits.getD k.1 (0, 0, 0)).1, hk.1⟩, ⟨(orbits.getD k.1 (0, 0, 0)).2.1, hk.2.1⟩)
      have hz_eq : Q.mulVec α = z := by
        funext p
        by_cases hd0 : dMOf p = 0
        · have hcnt := hOCnt p.1 p.2 (by dsimp [dMOf] at hd0; omega)
          let hit : Fin orbits.size → ℤ := fun j =>
            (if p.1.1 == (orbits.getD j.1 (0, 0, 0)).1 && p.2.1 == (orbits.getD j.1 (0, 0, 0)).2.1 then (1 : ℤ) else 0) +
            (if (orbits.getD j.1 (0, 0, 0)).2.2 == 2 &&
                p.1.1 == c.sigPair.getD (orbits.getD j.1 (0, 0, 0)).1 0 &&
                p.2.1 == c.sigPair.getD (orbits.getD j.1 (0, 0, 0)).2.1 0 then 1 else 0)
          have hhit_eq : ∀ j oa oc w, orbits.getD j.1 (0, 0, 0) = (oa, oc, w) →
              hit j = (if p.1.1 == oa && p.2.1 == oc then (1 : ℤ) else 0) +
                (if w == 2 && p.1.1 == c.sigPair.getD oa 0 && p.2.1 == c.sigPair.getD oc 0 then 1 else 0) :=
            fun j oa oc w horb => by dsimp only [hit]; rw [horb]
          have hhit_nn : ∀ j : Fin orbits.size, (0 : ℤ) ≤ hit j := fun j => by
            rcases horb : orbits.getD j.1 (0, 0, 0) with ⟨oa, oc, w⟩
            rw [hhit_eq j oa oc w horb]; split_ifs <;> norm_num
          have hcnt' : (∑ j : Fin orbits.size, hit j) =
              if c.sigPair.getD p.1.1 0 = p.1.1 ∧ c.sigPair.getD p.2.1 0 = p.2.1 ∧
                 c.sigSgn.getD p.1.1 0 * c.sigSgn.getD p.2.1 0 = -signMult then 0 else 1 := by
            unfold orbitHitCount at hcnt; rw [sumIntBelow_eq_finset_sum] at hcnt; exact hcnt
          have hQ_zero_of_hit0 : ∀ k : Fin orbits.size, hit k = 0 → Q p k = 0 := fun k hk0 => by
            rcases horb : orbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
            rw [hhit_eq k oa oc w horb] at hk0
            have h1 : ¬(p.1.1 = oa ∧ p.2.1 = oc) := by
              intro ⟨ha, hb⟩
              have ht : (p.1.1 == oa && p.2.1 == oc) = true := by rw [ha, hb]; simp
              rw [ht] at hk0; simp only [↓reduceIte] at hk0; split_ifs at hk0 <;> omega
            have h2 : ¬(w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) := by
              intro ⟨hw, ha, hb⟩
              have ht : (w == 2 && p.1.1 == c.sigPair.getD oa 0 && p.2.1 == c.sigPair.getD oc 0) = true := by
                rw [hw, ha, hb]; simp
              rw [ht] at hk0; simp only [↓reduceIte] at hk0; split_ifs at hk0 <;> omega
            simp only [Q, Matrix.of_apply, horb, h1, h2, ↓reduceIte, add_zero]
          by_cases hkill : c.sigPair.getD p.1.1 0 = p.1.1 ∧ c.sigPair.getD p.2.1 0 = p.2.1 ∧
              c.sigSgn.getD p.1.1 0 * c.sigSgn.getD p.2.1 0 = -signMult
          · rw [if_pos hkill] at hcnt'
            have hz0 : z p = 0 := by
              have he := hz_eig p
              have hfp : σMap p = p := Prod.ext (Fin.ext hkill.1) (Fin.ext hkill.2.1)
              have hsgn_neg : (signMult : ℝ) * σSgn p = -1 := by
                have hs : σSgn p = -(signMult : ℝ) := by dsimp [σSgn]; exact_mod_cast hkill.2.2
                rw [hs]; rcases hSM with rfl | rfl <;> norm_num
              rw [hfp, hsgn_neg] at he; linarith
            rw [hz0]; simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk0 : hit k = 0 := by
              have hle := Finset.single_le_sum (fun j _ => hhit_nn j) (Finset.mem_univ k)
              have hge := hhit_nn k
              omega
            rw [hQ_zero_of_hit0 k hk0, zero_mul]
          · rw [if_neg hkill] at hcnt'
            have hex : ∃ k0 : Fin orbits.size, hit k0 = 1 := by
              by_contra hall; push_neg at hall
              have h0 : (∑ k : Fin orbits.size, hit k) = 0 := by
                refine Finset.sum_eq_zero fun k _ => ?_
                have hne1 := hall k
                have hle := Finset.single_le_sum (fun j _ => hhit_nn j) (Finset.mem_univ k)
                have hge := hhit_nn k
                omega
              omega
            rcases hex with ⟨k0, hk0⟩
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single k0]
            · have hv0 := hOV k0
              rcases horb : orbits.getD k0.1 (0, 0, 0) with ⟨oa, oc, w⟩
              rw [hhit_eq k0 oa oc w horb] at hk0
              rw [horb] at hv0; dsimp only at hv0
              have hα_eq : α k0 = z (⟨oa, hv0.1⟩, ⟨oc, hv0.2.1⟩) := by
                dsimp only [α]; congr 1
                exact Prod.ext (Fin.ext (congrArg Prod.fst horb)) (Fin.ext (congrArg (fun t => t.2.1) horb))
              rw [hα_eq]; simp only [Q, Matrix.of_apply, horb]
              by_cases h1 : p.1.1 = oa ∧ p.2.1 = oc
              · have hnot2 : ¬(w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) := by
                  intro ⟨hw, ha, hb⟩; rcases hv0.2.2.2 with ⟨hw1, _⟩ | ⟨_, hnf⟩
                  · omega
                  · exact hnf ⟨ha.symm.trans h1.1, hb.symm.trans h1.2⟩
                rw [if_pos h1, if_neg hnot2, add_zero, one_mul]
                apply congrArg z
                exact Prod.ext (Fin.ext h1.1.symm) (Fin.ext h1.2.symm)
              · have h2 : w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0 := by
                  have hf1 : (p.1.1 == oa && p.2.1 == oc) = false := by
                    rw [Bool.and_eq_false_iff]; by_cases ha : p.1.1 = oa
                    · right; exact beq_false_of_ne (fun hb => h1 ⟨ha, hb⟩)
                    · left; exact beq_false_of_ne ha
                  rw [hf1] at hk0; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hk0
                  by_contra hnot2
                  have hf2 : (w == 2 && p.1.1 == c.sigPair.getD oa 0 && p.2.1 == c.sigPair.getD oc 0) = false := by
                    by_cases hw : w = 2
                    · by_cases ha : p.1.1 = c.sigPair.getD oa 0
                      · have hb : p.2.1 ≠ c.sigPair.getD oc 0 := fun hb => hnot2 ⟨hw, ha, hb⟩
                        rw [beq_false_of_ne hb, Bool.and_false]
                      · rw [beq_false_of_ne ha, Bool.and_false, Bool.false_and]
                    · rw [beq_false_of_ne hw, Bool.false_and, Bool.false_and]
                  rw [hf2] at hk0; simp at hk0
                rw [if_neg h1, if_pos h2, zero_add]
                let po : Fin c.chi × Fin c.chi := (⟨oa, hv0.1⟩, ⟨oc, hv0.2.1⟩)
                have hpeq : p = σMap po := Prod.ext (Fin.ext h2.2.1) (Fin.ext h2.2.2)
                rw [hpeq, hz_eig po]; dsimp [po, σSgn]; ring
            · intro k _ hkk0
              have hk_zero : hit k = 0 := by
                have hsub : ({k0, k} : Finset (Fin orbits.size)) ⊆ Finset.univ := Finset.subset_univ _
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hhit_nn j)
                rw [Finset.sum_pair (Ne.symm hkk0), hk0, hcnt'] at hle
                have hge0 := hhit_nn k
                omega
              rw [hQ_zero_of_hit0 k hk_zero, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ k0) hmem
        · rw [hz_supp p hd0]; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hk := hOV k
          rcases horb : orbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
          rw [horb] at hk; dsimp only at hk
          have h1 : ¬(p.1.1 = oa ∧ p.2.1 = oc) := fun ⟨h1, h2⟩ =>
            hd0 (by dsimp only [dMOf]; rw [h1, h2, hk.2.2.1]; ring)
          have h2 : ¬(w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) := fun ⟨_, h1, h2⟩ => by
            apply hd0; dsimp only [dMOf]
            have ha' : c.hM.getD (c.sigPair.getD oa 0) 0 = -(c.hM.getD oa 0) := (hSig ⟨oa, hk.1⟩).2.2.2.2
            have hb' : c.hM.getD (c.sigPair.getD oc 0) 0 = -(c.hM.getD oc 0) := (hSig ⟨oc, hk.2.1⟩).2.2.2.2
            rw [h1, h2, ha', hb', hk.2.2.1]; ring
          simp only [Q, Matrix.of_apply, horb, h1, h2, ↓reduceIte, add_zero, zero_mul]
      have hquad_Q : dotProduct z (Mfull.mulVec z) = dotProduct α ((Qᵀ * Mfull * Q).mulVec α) := by
        calc dotProduct z (Mfull.mulVec z)
            = dotProduct (Q.mulVec α) ((Mfull * Q).mulVec α) := by rw [← hz_eq, Matrix.mulVec_mulVec]
          _ = dotProduct α (Qᵀ.mulVec ((Mfull * Q).mulVec α)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
          _ = dotProduct α ((Qᵀ * Mfull * Q).mulVec α) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hsym_Q : (Qᵀ * Mfull * Q)ᵀ = Qᵀ * Mfull * Q := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMfull_symm, Matrix.mul_assoc]
      rw [hquad_Q]
      exact psd_of_checkCholFn hchol (Qᵀ * Mfull * Q) hsym_Q hSc_pos (by norm_num)
        (happroxQ Q (fun p k oa oc w horb => by simp only [Q, Matrix.of_apply, horb])) (by norm_num) α
    -- Helper: `(Qᵀ * T_2 * Q) i j = dotList (ERows i) (ERows j)` for both `0+` and `0-`!
    have hQT2Q : ∀ (signMult : ℤ) (orbits : Array (ℕ × ℕ × ℕ))
        (hOV : ∀ k : Fin orbits.size,
          let (oa, oc, w) := orbits.getD k.1 (0, 0, 0)
          oa < c.chi ∧ oc < c.chi ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
          ((w = 1 ∧ c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc ∧
              c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0 = signMult) ∨
           (w = 2 ∧ ¬(c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc))))
        (Q : Matrix (Fin c.chi × Fin c.chi) (Fin orbits.size) ℝ)
        (hQ : ∀ p k oa oc w, orbits.getD k.1 (0, 0, 0) = (oa, oc, w) →
          Q p k = (if p.1.1 = oa ∧ p.2.1 = oc then 1 else 0) +
            (if w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0 then
              (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) else 0))
        (i j : Fin orbits.size),
        (Qᵀ * T2Mat (certA c) * Q) i j =
          ((dotList ((buildOrbitERows c.ARows c.sigPair c.sigSgn signMult orbits (buildIdx0 c.chi c.hM)).getD i.1 [])
                    ((buildOrbitERows c.ARows c.sigPair c.sigSgn signMult orbits (buildIdx0 c.chi c.hM)).getD j.1 []) : ℤ) : ℝ) := by
      intro signMult orbits hOV Q hQ i j
      have hQEA : ∀ (k : Fin orbits.size) (r : Fin c.chi × Fin c.chi),
          (Qᵀ * transferSingle (certA c)) k r =
            let (oa, oc, w) := orbits.getD k.1 (0, 0, 0)
            ((eaEntry c.ARows oa oc r.1.1 r.2.1 +
              if w == 2 then signMult * (c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0) *
                eaEntry c.ARows (c.sigPair.getD oa 0) (c.sigPair.getD oc 0) r.1.1 r.2.1 else 0 : ℤ) : ℝ) := by
        intro k r
        have hk := hOV k
        rcases horb : orbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
        rw [horb] at hk; dsimp only at hk ⊢
        let po : Fin c.chi × Fin c.chi := (⟨oa, hk.1⟩, ⟨oc, hk.2.1⟩)
        let pso : Fin c.chi × Fin c.chi := σMap po
        have hpo_ea : (eaEntry c.ARows oa oc r.1.1 r.2.1 : ℝ) = transferSingle (certA c) po r := by
          simp [eaEntry, transferSingle, certA, po, Fin.sum_univ_four]
        have hpso_ea : (eaEntry c.ARows (c.sigPair.getD oa 0) (c.sigPair.getD oc 0) r.1.1 r.2.1 : ℝ) =
            transferSingle (certA c) pso r := by
          simp [eaEntry, transferSingle, certA, pso, σMap, σ1, po, Fin.sum_univ_four]
        rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
        have hsplit : ∀ p : Fin c.chi × Fin c.chi, Q p k * transferSingle (certA c) p r =
            (if p = po then transferSingle (certA c) po r else 0) +
            (if w = 2 ∧ p = pso then (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) *
              transferSingle (certA c) pso r else 0) := fun p => by
          rw [hQ p k oa oc w horb]
          have heq1 : (p.1.1 = oa ∧ p.2.1 = oc) ↔ p = po := ⟨fun ⟨h1, h2⟩ => Prod.ext (Fin.ext h1) (Fin.ext h2), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
          have heq2 : (p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) ↔ p = pso :=
            ⟨fun ⟨h1, h2⟩ => Prod.ext (Fin.ext h1) (Fin.ext h2), fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
          rw [add_mul]; congr 1
          · by_cases h : p = po
            · rw [if_pos (heq1.mpr h), if_pos h, h, one_mul]
            · rw [if_neg (mt heq1.mp h), if_neg h, zero_mul]
          · by_cases h : w = 2 ∧ p = pso
            · rw [if_pos ⟨h.1, heq2.mpr h.2⟩, if_pos h, h.2]
            · have h' : ¬(w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) :=
                fun ⟨hw, ha, hb⟩ => h ⟨hw, heq2.mp ⟨ha, hb⟩⟩
              rw [if_neg h', if_neg h, zero_mul]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hw : w = 2
        · subst hw
          have hsum2 : (∑ x : Fin c.chi × Fin c.chi,
              if (2 : ℕ) = 2 ∧ x = pso then (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) *
                (c.sigSgn.getD oc 0 : ℝ) * transferSingle (certA c) pso r else 0) =
              (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) *
                transferSingle (certA c) pso r := by
            simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hsum2, ← hpo_ea, ← hpso_ea]
          simp only [beq_self_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul]; ring
        · have hbf : (w == 2) = false := beq_false_of_ne hw
          simp only [hw, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, hbf, Bool.false_eq_true, hpo_ea]
      have hmat_eq : (Qᵀ * T2Mat (certA c) * Q) i j =
          ∑ r : Fin c.chi × Fin c.chi, (Qᵀ * transferSingle (certA c)) i r * (Qᵀ * transferSingle (certA c)) j r := by
        have hmul : Qᵀ * T2Mat (certA c) * Q = (Qᵀ * transferSingle (certA c)) * (Qᵀ * transferSingle (certA c))ᵀ := by
          unfold T2Mat; rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
        rw [hmul, Matrix.mul_apply]; simp only [Matrix.transpose_apply]
      rw [hmat_eq]
      -- Connect RHS `dotList` over `buildIdx0` to `∑ r` via `hidx0_sum`!
      have hi_row : (buildOrbitERows c.ARows c.sigPair c.sigSgn signMult orbits (buildIdx0 c.chi c.hM)).getD i.1 [] =
          (buildIdx0 c.chi c.hM).map fun (b, d) =>
            let (oa, oc, w) := orbits.getD i.1 (0, 0, 0)
            eaEntry c.ARows oa oc b d +
              if w == 2 then signMult * (c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0) *
                eaEntry c.ARows (c.sigPair.getD oa 0) (c.sigPair.getD oc 0) b d else 0 := by
        simp [buildOrbitERows, Array.getD, i.2]
      have hj_row : (buildOrbitERows c.ARows c.sigPair c.sigSgn signMult orbits (buildIdx0 c.chi c.hM)).getD j.1 [] =
          (buildIdx0 c.chi c.hM).map fun (b, d) =>
            let (oa, oc, w) := orbits.getD j.1 (0, 0, 0)
            eaEntry c.ARows oa oc b d +
              if w == 2 then signMult * (c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0) *
                eaEntry c.ARows (c.sigPair.getD oa 0) (c.sigPair.getD oc 0) b d else 0 := by
        simp [buildOrbitERows, Array.getD, j.2]
      rw [hi_row, hj_row]; unfold dotList; rw [dotListGo_eq, zero_add]
      set idx0 := buildIdx0 c.chi c.hM
      let gi : ℕ → ℕ → ℤ := fun b d =>
        let (oa, oc, w) := orbits.getD i.1 (0, 0, 0)
        eaEntry c.ARows oa oc b d +
          if w == 2 then signMult * (c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0) *
            eaEntry c.ARows (c.sigPair.getD oa 0) (c.sigPair.getD oc 0) b d else 0
      let gj : ℕ → ℕ → ℤ := fun b d =>
        let (oa, oc, w) := orbits.getD j.1 (0, 0, 0)
        eaEntry c.ARows oa oc b d +
          if w == 2 then signMult * (c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0) *
            eaEntry c.ARows (c.sigPair.getD oa 0) (c.sigPair.getD oc 0) b d else 0
      have hmin : min (idx0.map fun (b, d) => gi b d).length (idx0.map fun (b, d) => gj b d).length = idx0.length := by
        simp
      have hsum_idx : ((∑ k : Fin (min (idx0.map fun (b, d) => gi b d).length (idx0.map fun (b, d) => gj b d).length),
          (idx0.map fun (b, d) => gi b d).getD k.1 0 * (idx0.map fun (b, d) => gj b d).getD k.1 0 : ℤ) : ℝ) =
          ((sumIntBelow idx0.length fun k => let p := idx0.getD k (0, 0); gi p.1 p.2 * gj p.1 p.2 : ℤ) : ℝ) := by
        rw [sumIntBelow_eq_finset_sum]
        let e : Fin (min _ _) ≃ Fin idx0.length := finCongr hmin
        rw [← Equiv.sum_comp e.symm]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast]
        rw [list_getD_map _ _ (0, 0) 0 k.2, list_getD_map _ _ (0, 0) 0 k.2]
      rw [hsum_idx]
      symm
      refine hidx0_sum (fun r => (Qᵀ * transferSingle (certA c)) i r * (Qᵀ * transferSingle (certA c)) j r) ?_
        (fun b d => gi b d * gj b d) (fun r => by rw [Int.cast_mul, hQEA i r, hQEA j r])
      intro r hr
      have hi0 : (Qᵀ * transferSingle (certA c)) i r = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hdp : dMOf p = 0
        · rw [hEA_u1 p r (by omega), mul_zero]
        · have hk := hOV i; rcases horb : orbits.getD i.1 (0, 0, 0) with ⟨oa, oc, w⟩
          rw [horb] at hk; dsimp only at hk
          rw [Matrix.transpose_apply, hQ p i oa oc w horb]
          have h1 : ¬(p.1.1 = oa ∧ p.2.1 = oc) := fun ⟨h1, h2⟩ => hdp (by dsimp only [dMOf]; rw [h1, h2, hk.2.2.1]; ring)
          have h2 : ¬(w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) := fun ⟨_, h1, h2⟩ => by
            apply hdp; dsimp only [dMOf]
            have ha' : c.hM.getD (c.sigPair.getD oa 0) 0 = -(c.hM.getD oa 0) := (hSig ⟨oa, hk.1⟩).2.2.2.2
            have hb' : c.hM.getD (c.sigPair.getD oc 0) 0 = -(c.hM.getD oc 0) := (hSig ⟨oc, hk.2.1⟩).2.2.2.2
            rw [h1, h2, ha', hb', hk.2.2.1]; ring
          simp only [h1, h2, ↓reduceIte, add_zero, zero_mul]
      rw [hi0, zero_mul]
    -- Helper: `(Qᵀ * 1 * Q) i j = if i = j then w_i else 0`
    have hQ1Q : ∀ (signMult : ℤ) (hSM : signMult = 1 ∨ signMult = -1)
        (orbits : Array (ℕ × ℕ × ℕ))
        (hOV : ∀ k : Fin orbits.size,
          let (oa, oc, w) := orbits.getD k.1 (0, 0, 0)
          oa < c.chi ∧ oc < c.chi ∧ c.hM.getD oa 0 = c.hM.getD oc 0 ∧
          ((w = 1 ∧ c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc ∧
              c.sigSgn.getD oa 0 * c.sigSgn.getD oc 0 = signMult) ∨
           (w = 2 ∧ ¬(c.sigPair.getD oa 0 = oa ∧ c.sigPair.getD oc 0 = oc))))
        (hOCnt : ∀ a b : Fin c.chi, c.hM.getD a.1 0 = c.hM.getD b.1 0 →
          orbitHitCount c.sigPair orbits a.1 b.1 =
            if c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1 ∧
               c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -signMult then 0 else 1)
        (Q : Matrix (Fin c.chi × Fin c.chi) (Fin orbits.size) ℝ)
        (hQ : ∀ p k oa oc w, orbits.getD k.1 (0, 0, 0) = (oa, oc, w) →
          Q p k = (if p.1.1 = oa ∧ p.2.1 = oc then 1 else 0) +
            (if w = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0 then
              (signMult : ℝ) * (c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ) else 0))
        (i j : Fin orbits.size),
        (Qᵀ * Q) i j = if i = j then ((orbits.getD i.1 (0, 0, 0)).2.2 : ℝ) else 0 := by
      intro signMult hSM orbits hOV hOCnt Q hQ i j
      rw [Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Matrix.transpose_apply]
        have hi := hOV i; rcases horb : orbits.getD i.1 (0, 0, 0) with ⟨oa, oc, w⟩
        rw [horb] at hi; dsimp only at hi ⊢
        let po : Fin c.chi × Fin c.chi := (⟨oa, hi.1⟩, ⟨oc, hi.2.1⟩)
        let pso : Fin c.chi × Fin c.chi := σMap po
        rcases hi.2.2.2 with ⟨hw1, _⟩ | ⟨hw2, hnf⟩
        · subst hw1
          rw [Finset.sum_eq_single po]
          · rw [hQ po i oa oc 1 horb]; simp [po]
          · intro p _ hp; rw [hQ p i oa oc 1 horb]
            have hne : ¬(p.1.1 = oa ∧ p.2.1 = oc) := fun ⟨h1, h2⟩ => hp (Prod.ext (Fin.ext h1) (Fin.ext h2))
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ po) hm
        · subst hw2
          have hne_s : po ≠ pso := fun h => hnf ⟨(congrArg (fun p : Fin c.chi × Fin c.chi => p.1.1) h).symm,
            (congrArg (fun p : Fin c.chi × Fin c.chi => p.2.1) h).symm⟩
          rw [← Finset.sum_subset (s₁ := {po, pso}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne_s, hQ po i oa oc 2 horb, hQ pso i oa oc 2 horb]
            have h1 : ¬(po.1.1 = c.sigPair.getD oa 0 ∧ po.2.1 = c.sigPair.getD oc 0) := fun ⟨ha, hb⟩ => hnf ⟨ha.symm, hb.symm⟩
            have h2 : ¬(pso.1.1 = oa ∧ pso.2.1 = oc) := fun ⟨ha, hb⟩ => hnf ⟨ha, hb⟩
            simp only [po, pso, σMap, σ1, true_and, h1, h2, ↓reduceIte, add_zero, zero_add, one_mul]
            have hsq := hσSgn_sq po; dsimp [po, σSgn] at hsq
            have hsm2 : (signMult : ℝ) ^ 2 = 1 := by rcases hSM with rfl | rfl <;> norm_num
            push_cast
            linear_combination ((c.sigSgn.getD oa 0 : ℝ) * (c.sigSgn.getD oc 0 : ℝ)) ^ 2 * hsm2 + hsq
          · intro p _ hnot
            rw [Finset.mem_insert, Finset.mem_singleton] at hnot; push_neg at hnot
            rw [hQ p i oa oc 2 horb]
            have h1 : ¬(p.1.1 = oa ∧ p.2.1 = oc) := fun ⟨ha, hb⟩ => hnot.1 (Prod.ext (Fin.ext ha) (Fin.ext hb))
            have h2 : ¬(2 = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) := fun ⟨_, ha, hb⟩ => hnot.2 (Prod.ext (Fin.ext ha) (Fin.ext hb))
            rw [if_neg h1, if_neg h2]; ring
      · simp only [hij, ↓reduceIte, Matrix.transpose_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hQp : Q p i = 0
        · rw [hQp, zero_mul]
        · have hQpj : Q p j = 0 := by
            have hi := hOV i; rcases horbi : orbits.getD i.1 (0, 0, 0) with ⟨oai, oci, wi⟩
            rw [horbi] at hi; dsimp only at hi
            have hQpi := hQ p i oai oci wi horbi
            have hd0 : c.hM.getD p.1.1 0 = c.hM.getD p.2.1 0 := by
              rw [hQpi] at hQp
              by_cases h1 : p.1.1 = oai ∧ p.2.1 = oci
              · rw [h1.1, h1.2]; exact hi.2.2.1
              · by_cases h2 : wi = 2 ∧ p.1.1 = c.sigPair.getD oai 0 ∧ p.2.1 = c.sigPair.getD oci 0
                · have ha' : c.hM.getD (c.sigPair.getD oai 0) 0 = -(c.hM.getD oai 0) := (hSig ⟨oai, hi.1⟩).2.2.2.2
                  have hb' : c.hM.getD (c.sigPair.getD oci 0) 0 = -(c.hM.getD oci 0) := (hSig ⟨oci, hi.2.1⟩).2.2.2.2
                  rw [h2.2.1, h2.2.2, ha', hb', hi.2.2.1]
                · exfalso; apply hQp; rw [if_neg h1, if_neg h2, add_zero]
            have hcnt := hOCnt p.1 p.2 hd0
            let hit : Fin orbits.size → ℤ := fun k =>
              (if p.1.1 == (orbits.getD k.1 (0, 0, 0)).1 && p.2.1 == (orbits.getD k.1 (0, 0, 0)).2.1 then (1 : ℤ) else 0) +
              (if (orbits.getD k.1 (0, 0, 0)).2.2 == 2 &&
                  p.1.1 == c.sigPair.getD (orbits.getD k.1 (0, 0, 0)).1 0 &&
                  p.2.1 == c.sigPair.getD (orbits.getD k.1 (0, 0, 0)).2.1 0 then 1 else 0)
            have hhit_eq : ∀ k oa oc w, orbits.getD k.1 (0, 0, 0) = (oa, oc, w) →
                hit k = (if p.1.1 == oa && p.2.1 == oc then (1 : ℤ) else 0) +
                  (if w == 2 && p.1.1 == c.sigPair.getD oa 0 && p.2.1 == c.sigPair.getD oc 0 then 1 else 0) :=
              fun k oa oc w horb => by dsimp only [hit]; rw [horb]
            have hhit_nn : ∀ k : Fin orbits.size, (0 : ℤ) ≤ hit k := fun k => by
              rcases horb : orbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
              rw [hhit_eq k oa oc w horb]; split_ifs <;> norm_num
            have hcnt' : (∑ k : Fin orbits.size, hit k) =
                if c.sigPair.getD p.1.1 0 = p.1.1 ∧ c.sigPair.getD p.2.1 0 = p.2.1 ∧
                   c.sigSgn.getD p.1.1 0 * c.sigSgn.getD p.2.1 0 = -signMult then 0 else 1 := by
              unfold orbitHitCount at hcnt; rw [sumIntBelow_eq_finset_sum] at hcnt; exact hcnt
            have hit_i : (1 : ℤ) ≤ hit i := by
              rw [hQpi] at hQp; rw [hhit_eq i oai oci wi horbi]
              by_cases h1 : p.1.1 = oai ∧ p.2.1 = oci
              · have ht : (p.1.1 == oai && p.2.1 == oci) = true := by rw [h1.1, h1.2]; simp
                rw [ht]; simp only [↓reduceIte]; split_ifs <;> norm_num
              · by_cases h2 : wi = 2 ∧ p.1.1 = c.sigPair.getD oai 0 ∧ p.2.1 = c.sigPair.getD oci 0
                · have ht : (wi == 2 && p.1.1 == c.sigPair.getD oai 0 && p.2.1 == c.sigPair.getD oci 0) = true := by
                    rw [h2.1, h2.2.1, h2.2.2]; simp
                  rw [ht]; simp only [↓reduceIte]; split_ifs <;> norm_num
                · exfalso; apply hQp; rw [if_neg h1, if_neg h2, add_zero]
            have hsub : ({i, j} : Finset (Fin orbits.size)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hhit_nn k)
            rw [Finset.sum_pair hij, hcnt'] at hle
            have hit_j0 : hit j = 0 := by
              have hge0 := hhit_nn j
              split_ifs at hle <;> omega
            rcases horbj : orbits.getD j.1 (0, 0, 0) with ⟨oaj, ocj, wj⟩
            rw [hhit_eq j oaj ocj wj horbj] at hit_j0
            rw [hQ p j oaj ocj wj horbj]
            have h1 : ¬(p.1.1 = oaj ∧ p.2.1 = ocj) := by
              intro ⟨ha, hb⟩
              have ht : (p.1.1 == oaj && p.2.1 == ocj) = true := by rw [ha, hb]; simp
              rw [ht] at hit_j0; simp only [↓reduceIte] at hit_j0; split_ifs at hit_j0 <;> omega
            have h2 : ¬(wj = 2 ∧ p.1.1 = c.sigPair.getD oaj 0 ∧ p.2.1 = c.sigPair.getD ocj 0) := by
              intro ⟨hw, ha, hb⟩
              have ht : (wj == 2 && p.1.1 == c.sigPair.getD oaj 0 && p.2.1 == c.sigPair.getD ocj 0) = true := by
                rw [hw, ha, hb]; simp
              rw [ht] at hit_j0; simp only [↓reduceIte] at hit_j0; split_ifs at hit_j0 <;> omega
            simp only [h1, h2, ↓reduceIte, add_zero]
          rw [hQpj, mul_zero]
    -- Apply `hOrbit_psd` to `xp` (`0+`) and `xm` (`0-`)!
    have hZeroPart' : ∀ a b : Fin c.chi, c.hM.getD a.1 0 = c.hM.getD b.1 0 →
        orbitHitCount c.sigPair c.plusOrbits a.1 b.1 =
          (if c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1 ∧
              c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -(1 : ℤ) then 0 else 1) ∧
        orbitHitCount c.sigPair c.minusOrbits a.1 b.1 =
          (if c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1 ∧
              c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -(-1 : ℤ) then 0 else 1) := by
      intro a b hab
      have h := allBelow_eq_true.mp (allBelow_eq_true.mp hZeroPart a) b
      have hbt : (c.hM.getD a.1 0 == c.hM.getD b.1 0) = true := beq_iff_eq.mpr hab
      rw [hbt] at h; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      constructor
      · rw [h.1]
        by_cases hP : c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1 ∧
            c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -(1 : ℤ)
        · have hL : (c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1) ∧
              c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -1 := ⟨⟨hP.1, hP.2.1⟩, hP.2.2⟩
          rw [if_pos hL, if_pos hP]
        · have hL : ¬((c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1) ∧
              c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -1) := fun hc => hP ⟨hc.1.1, hc.1.2, hc.2⟩
          rw [if_neg hL, if_neg hP]
      · rw [h.2]
        by_cases hM : c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1 ∧
            c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = -(-1 : ℤ)
        · have hL : (c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1) ∧
              c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = 1 := ⟨⟨hM.1, hM.2.1⟩, by omega⟩
          rw [if_pos hL, if_pos hM]
        · have hL : ¬((c.sigPair.getD a.1 0 = a.1 ∧ c.sigPair.getD b.1 0 = b.1) ∧
              c.sigSgn.getD a.1 0 * c.sigSgn.getD b.1 0 = 1) := fun hc => hM ⟨hc.1.1, hc.1.2, by omega⟩
          rw [if_neg hL, if_neg hM]
    have hxp_nn : 0 ≤ dotProduct xp (Mfull.mulVec xp) := by
      refine hOrbit_psd 1 (Or.inl rfl) c.plusOrbits hPlusV' (fun a b hab => (hZeroPart' a b hab).1)
        c.chol0Plus _ hchol0p ?_ xp hxp_supp (fun p => by simpa using hxp_eig p)
      intro Q hQ i j
      -- Compute `(Qᵀ * Mfull * Q) i j`!
      have hv0_Q : ∀ p : Fin c.chi × Fin c.chi,
          v0 p = (Q.mulVec fun k : Fin c.plusOrbits.size => (c.v0Coords.getD k.1 0 : ℝ)) p := fun ⟨a, b⟩ => by
        rw [hv0_eq a b]; unfold orbitVecEntry; rw [sumIntBelow_cast_real, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rcases horb : c.plusOrbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
        rw [hQ (a, b) k oa oc w horb]; dsimp only
        by_cases h1 : a.1 = oa ∧ b.1 = oc <;> by_cases h2 : w = 2 ∧ a.1 = c.sigPair.getD oa 0 ∧ b.1 = c.sigPair.getD oc 0
        · have ht1 : (a.1 == oa && b.1 == oc) = true := by rw [h1.1, h1.2]; simp
          have ht2 : (w == 2 && a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = true := by
            rw [h2.1, h2.2.1, h2.2.2]; simp
          rw [ht1, ht2, if_pos rfl, if_pos rfl, if_pos h1, if_pos h2]
          simp only [Int.cast_add, Int.cast_mul, Int.cast_one]; ring
        · have ht1 : (a.1 == oa && b.1 == oc) = true := by rw [h1.1, h1.2]; simp
          have hf2 : (w == 2 && a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = false := by
            by_cases hw : w = 2
            · by_cases ha : a.1 = c.sigPair.getD oa 0
              · rw [beq_false_of_ne (fun hb => h2 ⟨hw, ha, hb⟩), Bool.and_false]
              · rw [beq_false_of_ne ha, Bool.and_false, Bool.false_and]
            · rw [beq_false_of_ne hw, Bool.false_and, Bool.false_and]
          rw [ht1, hf2, if_pos rfl, if_neg (by decide), if_pos h1, if_neg h2]; ring
        · have hf1 : (a.1 == oa && b.1 == oc) = false := by
            rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = oa
            · right; exact beq_false_of_ne (fun hb => h1 ⟨ha, hb⟩)
            · left; exact beq_false_of_ne ha
          have ht2 : (w == 2 && a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = true := by
            rw [h2.1, h2.2.1, h2.2.2]; simp
          rw [hf1, ht2, if_neg (by decide), if_pos rfl, if_neg h1, if_pos h2]
          simp only [zero_add, Int.cast_mul, Int.cast_one]; ring
        · have hf1 : (a.1 == oa && b.1 == oc) = false := by
            rw [Bool.and_eq_false_iff]; by_cases ha : a.1 = oa
            · right; exact beq_false_of_ne (fun hb => h1 ⟨ha, hb⟩)
            · left; exact beq_false_of_ne ha
          have hf2 : (w == 2 && a.1 == c.sigPair.getD oa 0 && b.1 == c.sigPair.getD oc 0) = false := by
            by_cases hw : w = 2
            · by_cases ha : a.1 = c.sigPair.getD oa 0
              · rw [beq_false_of_ne (fun hb => h2 ⟨hw, ha, hb⟩), Bool.and_false]
              · rw [beq_false_of_ne ha, Bool.and_false, Bool.false_and]
            · rw [beq_false_of_ne hw, Bool.false_and, Bool.false_and]
          rw [hf1, hf2, if_neg (by decide), if_neg (by decide), if_neg h1, if_neg h2]
          simp only [add_zero, Int.cast_zero, zero_mul]
      have hQv0 : ∀ k : Fin c.plusOrbits.size,
          (Qᵀ.mulVec v0) k = ((c.plusOrbits.getD k.1 (0, 0, 0)).2.2 : ℝ) * (c.v0Coords.getD k.1 0 : ℝ) := fun k => by
        have hveq : v0 = Q.mulVec fun t : Fin c.plusOrbits.size => (c.v0Coords.getD t.1 0 : ℝ) := funext hv0_Q
        rw [hveq, Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        have hdiag := fun t => hQ1Q 1 (Or.inl rfl) c.plusOrbits hPlusV' (fun a b hab => (hZeroPart' a b hab).1) Q hQ k t
        simp_rw [hdiag]; simp
      have hM_ij : (Qᵀ * Mfull * Q) i j =
          (if i = j then (lam2Hi : ℝ) * ((c.plusOrbits.getD i.1 (0, 0, 0)).2.2 : ℝ) else 0) +
          ((cShift : ℝ) / (n0_v : ℝ)) *
            ((((c.plusOrbits.getD i.1 (0, 0, 0)).2.2 : ℤ) * c.v0Coords.getD i.1 0 : ℤ) : ℝ) *
            ((((c.plusOrbits.getD j.1 (0, 0, 0)).2.2 : ℤ) * c.v0Coords.getD j.1 0 : ℤ) : ℝ) -
          (Qᵀ * T2Mat (certA c) * Q) i j := by
        have h1 : Qᵀ * Mfull * Q =
            (lam2Hi : ℝ) • (Qᵀ * Q) +
            ((cShift : ℝ) / (n0_v : ℝ)) • (Qᵀ * R1 * Q) -
            (Qᵀ * T2Mat (certA c) * Q) := by
          dsimp only [Mfull]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        have hrank1 : (Qᵀ * R1 * Q) i j =
            (Qᵀ.mulVec v0) i * (Qᵀ.mulVec v0) j := by
          simp only [Matrix.mul_apply, R1, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          calc ∑ r, (∑ p, Q p i * (v0 p * v0 r)) * Q r j
              = ∑ r, (∑ p, Q p i * v0 p) * (Q r j * v0 r) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
            _ = (∑ p, Q p i * v0 p) * (∑ r, Q r j * v0 r) := (Finset.mul_sum _ _ _).symm
        rw [h1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul,
          hQ1Q 1 (Or.inl rfl) c.plusOrbits hPlusV' (fun a b hab => (hZeroPart' a b hab).1) Q hQ i j,
          hrank1, hQv0 i, hQv0 j]
        push_cast; split_ifs <;> ring
      rw [hM_ij, hQT2Q 1 c.plusOrbits hPlusV' Q hQ i j]
      unfold aFn0Plus
      set lam2S : ℚ := lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))
      set cS : ℚ := (cShift / (n0_v : ℚ)) * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))
      set tIJ : ℤ := dotList ((buildOrbitERows c.ARows c.sigPair c.sigSgn 1 c.plusOrbits (buildIdx0 c.chi c.hM)).getD i.1 [])
        ((buildOrbitERows c.ARows c.sigPair c.sigSgn 1 c.plusOrbits (buildIdx0 c.chi c.hM)).getD j.1 [])
      set wi : ℤ := ((c.plusOrbits.getD i.1 (0, 0, 0)).2.2 : ℤ)
      set wj : ℤ := ((c.plusOrbits.getD j.1 (0, 0, 0)).2.2 : ℤ)
      set wci : ℤ := wi * c.v0Coords.getD i.1 0
      set wcj : ℤ := wj * c.v0Coords.getD j.1 0
      have hdc_pos : (0 : ℤ) < (cS.den : ℤ) := Int.natCast_pos.mpr cS.pos
      have hdl_pos : (0 : ℤ) < (lam2S.den : ℤ) := Int.natCast_pos.mpr lam2S.pos
      have hlam2S_r : (lam2S : ℝ) = (lam2Hi : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by dsimp [lam2S]; push_cast; rfl
      have hcS_r : (cS : ℝ) = ((cShift : ℝ) / (n0_v : ℝ)) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by dsimp [cS]; push_cast; rfl
      have hratL : (lam2S : ℝ) = (lam2S.num : ℝ) / (lam2S.den : ℝ) := Rat.cast_def lam2S
      have hratC : (cS : ℝ) = (cS.num : ℝ) / (cS.den : ℝ) := Rat.cast_def cS
      have hdl_ne : (lam2S.den : ℝ) ≠ 0 := by exact_mod_cast hdl_pos.ne'
      have hdc_ne : (cS.den : ℝ) ≠ 0 := by exact_mod_cast hdc_pos.ne'
      have hsd_ne : (c.scaleDen : ℝ) ≠ 0 := by exact_mod_cast hScDen_pos.ne'
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, beq_self_eq_true]
        have hden_pos : (0 : ℤ) < (lam2S.den : ℤ) * (cS.den : ℤ) * c.scaleDen := mul_pos (mul_pos hdl_pos hdc_pos) hScDen_pos
        have heq : ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) *
            ((lam2Hi : ℝ) * ((c.plusOrbits.getD i.1 (0, 0, 0)).2.2 : ℝ) +
              ((cShift : ℝ) / (n0_v : ℝ)) * (wci : ℝ) * (wci : ℝ) - (tIJ : ℝ)) =
            ((lam2S.num * wi * (cS.den : ℤ) * c.scaleDen +
              cS.num * (wci * wci) * (lam2S.den : ℤ) * c.scaleDen -
              tIJ * c.scaleNum * (lam2S.den : ℤ) * (cS.den : ℤ) : ℤ) : ℝ) /
            (((lam2S.den : ℤ) * (cS.den : ℤ) * c.scaleDen : ℤ) : ℝ) := by
          have hwi_cast : ((c.plusOrbits.getD i.1 (0, 0, 0)).2.2 : ℝ) = (wi : ℝ) := by dsimp [wi]; norm_cast
          rw [hwi_cast]; push_cast
          calc ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * ((lam2Hi : ℝ) * (wi : ℝ) + ((cShift : ℝ) / (n0_v : ℝ)) * (wci : ℝ) * (wci : ℝ) - (tIJ : ℝ))
              = (lam2S : ℝ) * (wi : ℝ) + (cS : ℝ) * ((wci : ℝ) * (wci : ℝ)) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by
                rw [hlam2S_r, hcS_r]; ring
            _ = (lam2S.num : ℝ) / (lam2S.den : ℝ) * (wi : ℝ) + (cS.num : ℝ) / (cS.den : ℝ) * ((wci : ℝ) * (wci : ℝ)) -
                (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by rw [hratL, hratC]
            _ = _ := by field_simp [hdl_ne, hdc_ne, hsd_ne]
        rw [heq]; exact abs_sub_roundDiv_le_one hden_pos
      · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp only [hij, ↓reduceIte, hne, Bool.false_eq_true, zero_add]
        have hden_pos : (0 : ℤ) < (cS.den : ℤ) * c.scaleDen := mul_pos hdc_pos hScDen_pos
        have heq : ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) *
            (((cShift : ℝ) / (n0_v : ℝ)) * (wci : ℝ) * (wcj : ℝ) - (tIJ : ℝ)) =
            ((cS.num * (wci * wcj) * c.scaleDen - tIJ * c.scaleNum * (cS.den : ℤ) : ℤ) : ℝ) /
            (((cS.den : ℤ) * c.scaleDen : ℤ) : ℝ) := by
          push_cast
          calc ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * (((cShift : ℝ) / (n0_v : ℝ)) * (wci : ℝ) * (wcj : ℝ) - (tIJ : ℝ))
              = (cS : ℝ) * ((wci : ℝ) * (wcj : ℝ)) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by
                rw [hcS_r]; ring
            _ = (cS.num : ℝ) / (cS.den : ℝ) * ((wci : ℝ) * (wcj : ℝ)) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by
                rw [hratC]
            _ = _ := by field_simp [hdc_ne, hsd_ne]
        rw [heq]; exact abs_sub_roundDiv_le_one hden_pos
    have hxm_nn : 0 ≤ dotProduct xm (Mfull.mulVec xm) := by
      refine hOrbit_psd (-1) (Or.inr rfl) c.minusOrbits hMinusV' (fun a b hab => (hZeroPart' a b hab).2)
        c.chol0Minus _ hchol0m ?_ xm hxm_supp (fun p => by simpa using hxm_eig p)
      intro Q hQ i j
      -- On `0-` block, `Qᵀ *ᵥ v0 = 0` because `v0` is `Σ`-even!
      have hQv0_zero : ∀ k : Fin c.minusOrbits.size, (Qᵀ.mulVec v0) k = 0 := fun k => by
        have hk := hMinusV' k; rcases horb : c.minusOrbits.getD k.1 (0, 0, 0) with ⟨oa, oc, w⟩
        rw [horb] at hk; dsimp only at hk
        let po : Fin c.chi × Fin c.chi := (⟨oa, hk.1⟩, ⟨oc, hk.2.1⟩)
        let pso : Fin c.chi × Fin c.chi := σMap po
        rw [Matrix.mulVec, dotProduct]; simp only [Matrix.transpose_apply]
        rcases hk.2.2.2 with ⟨hw1, hfa, hfb, hsgnm1⟩ | ⟨hw2, hnf⟩
        · subst hw1
          rw [Finset.sum_eq_single po]
          · have hfp : σMap po = po := Prod.ext (Fin.ext hfa) (Fin.ext hfb)
            have hsig_v := hv0_sig po
            have hsm1 : σSgn po = -1 := by dsimp [po, σSgn]; exact_mod_cast hsgnm1
            rw [hfp, hsm1] at hsig_v
            have hv00 : v0 po = 0 := by linarith
            rw [hv00, mul_zero]
          · intro p _ hp; rw [hQ p k oa oc 1 horb]
            have hne : ¬(p.1.1 = oa ∧ p.2.1 = oc) := fun ⟨h1, h2⟩ => hp (Prod.ext (Fin.ext h1) (Fin.ext h2))
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ po) hm
        · subst hw2
          have hne_s : po ≠ pso := fun h => hnf ⟨(congrArg (fun p : Fin c.chi × Fin c.chi => p.1.1) h).symm,
            (congrArg (fun p : Fin c.chi × Fin c.chi => p.2.1) h).symm⟩
          rw [← Finset.sum_subset (s₁ := {po, pso}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne_s, hQ po k oa oc 2 horb, hQ pso k oa oc 2 horb]
            have h1 : ¬(po.1.1 = c.sigPair.getD oa 0 ∧ po.2.1 = c.sigPair.getD oc 0) := fun ⟨ha, hb⟩ => hnf ⟨ha.symm, hb.symm⟩
            have h2 : ¬(pso.1.1 = oa ∧ pso.2.1 = oc) := fun ⟨ha, hb⟩ => hnf ⟨ha, hb⟩
            simp only [po, pso, σMap, σ1, true_and, h1, h2, ↓reduceIte, add_zero, zero_add, one_mul]
            have hsig_v := hv0_sig po
            have hsq := hσSgn_sq po; dsimp [po, σSgn] at hsig_v hsq
            rw [show (⟨c.sigPair.getD oa 0, _⟩, ⟨c.sigPair.getD oc 0, _⟩) = σMap po from rfl, hv0_sig po]
            dsimp [po, σSgn]; push_cast
            linear_combination -(v0 po) * hsq
          · intro p _ hnot
            rw [Finset.mem_insert, Finset.mem_singleton] at hnot; push_neg at hnot
            rw [hQ p k oa oc 2 horb]
            have h1 : ¬(p.1.1 = oa ∧ p.2.1 = oc) := fun ⟨ha, hb⟩ => hnot.1 (Prod.ext (Fin.ext ha) (Fin.ext hb))
            have h2 : ¬(2 = 2 ∧ p.1.1 = c.sigPair.getD oa 0 ∧ p.2.1 = c.sigPair.getD oc 0) := fun ⟨_, ha, hb⟩ => hnot.2 (Prod.ext (Fin.ext ha) (Fin.ext hb))
            rw [if_neg h1, if_neg h2]; ring
      have hM_ij : (Qᵀ * Mfull * Q) i j =
          (if i = j then (lam2Hi : ℝ) * ((c.minusOrbits.getD i.1 (0, 0, 0)).2.2 : ℝ) else 0) -
          (Qᵀ * T2Mat (certA c) * Q) i j := by
        have h1 : Qᵀ * Mfull * Q =
            (lam2Hi : ℝ) • (Qᵀ * Q) +
            ((cShift : ℝ) / (n0_v : ℝ)) • (Qᵀ * R1 * Q) -
            (Qᵀ * T2Mat (certA c) * Q) := by
          dsimp only [Mfull]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        have hrank1 : (Qᵀ * R1 * Q) i j =
            (Qᵀ.mulVec v0) i * (Qᵀ.mulVec v0) j := by
          simp only [Matrix.mul_apply, R1, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          calc ∑ r, (∑ p, Q p i * (v0 p * v0 r)) * Q r j
              = ∑ r, (∑ p, Q p i * v0 p) * (Q r j * v0 r) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
            _ = (∑ p, Q p i * v0 p) * (∑ r, Q r j * v0 r) := (Finset.mul_sum _ _ _).symm
        rw [h1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul,
          hQ1Q (-1) (Or.inr rfl) c.minusOrbits hMinusV' (fun a b hab => (hZeroPart' a b hab).2) Q hQ i j,
          hrank1, hQv0_zero i, zero_mul, mul_zero, add_zero]
        split_ifs <;> ring
      rw [hM_ij, hQT2Q (-1) c.minusOrbits hMinusV' Q hQ i j]
      unfold aFn0Minus
      set lam2S : ℚ := lam2Hi * ((c.scaleNum : ℚ) / (c.scaleDen : ℚ))
      set tIJ : ℤ := dotList ((buildOrbitERows c.ARows c.sigPair c.sigSgn (-1) c.minusOrbits (buildIdx0 c.chi c.hM)).getD i.1 [])
        ((buildOrbitERows c.ARows c.sigPair c.sigSgn (-1) c.minusOrbits (buildIdx0 c.chi c.hM)).getD j.1 [])
      set wi : ℤ := ((c.minusOrbits.getD i.1 (0, 0, 0)).2.2 : ℤ)
      have hdl_pos : (0 : ℤ) < (lam2S.den : ℤ) := Int.natCast_pos.mpr lam2S.pos
      have hlam2S_r : (lam2S : ℝ) = (lam2Hi : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by dsimp [lam2S]; push_cast; rfl
      have hratL : (lam2S : ℝ) = (lam2S.num : ℝ) / (lam2S.den : ℝ) := Rat.cast_def lam2S
      have hdl_ne : (lam2S.den : ℝ) ≠ 0 := by exact_mod_cast hdl_pos.ne'
      have hsd_ne : (c.scaleDen : ℝ) ≠ 0 := by exact_mod_cast hScDen_pos.ne'
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, beq_self_eq_true]
        have hden_pos : (0 : ℤ) < (lam2S.den : ℤ) * c.scaleDen := mul_pos hdl_pos hScDen_pos
        have heq : ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) *
            ((lam2Hi : ℝ) * ((c.minusOrbits.getD i.1 (0, 0, 0)).2.2 : ℝ) - (tIJ : ℝ)) =
            ((lam2S.num * wi * c.scaleDen - tIJ * c.scaleNum * (lam2S.den : ℤ) : ℤ) : ℝ) /
            (((lam2S.den : ℤ) * c.scaleDen : ℤ) : ℝ) := by
          have hwi_cast : ((c.minusOrbits.getD i.1 (0, 0, 0)).2.2 : ℝ) = (wi : ℝ) := by dsimp [wi]; norm_cast
          rw [hwi_cast]; push_cast
          calc ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * ((lam2Hi : ℝ) * (wi : ℝ) - (tIJ : ℝ))
              = (lam2S : ℝ) * (wi : ℝ) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by rw [hlam2S_r]; ring
            _ = (lam2S.num : ℝ) / (lam2S.den : ℝ) * (wi : ℝ) - (tIJ : ℝ) * ((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) := by rw [hratL]
            _ = _ := by field_simp [hdl_ne, hsd_ne]
        rw [heq]; exact abs_sub_roundDiv_le_one hden_pos
      · have hne : (i.1 == j.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp only [hij, ↓reduceIte, hne, Bool.false_eq_true, zero_sub, mul_neg]
        have heq : -(((c.scaleNum : ℝ) / (c.scaleDen : ℝ)) * (tIJ : ℝ)) =
            ((-(tIJ * c.scaleNum) : ℤ) : ℝ) / (c.scaleDen : ℝ) := by push_cast; ring
        rw [heq]; exact abs_sub_roundDiv_le_one hScDen_pos
    rw [hquad0]; linarith
  -- Combine `dM = 0`, `dM > 0`, and `dM < 0`!
  rw [hx_split]
  have hPos0 : 0 ≤ dotProduct xPos (Mfull.mulVec xPos) := hPos_ge0 xPos (fun p hp => by simp [xPos, hp])
  linarith

/-! ### Top-Eigenvalue Equality Between `T_2 = E Eᵀ` and `T_2' = Eᵀ E` -/

private lemma top_eig_eq_T2_T2p {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : Matrix ι ι ℝ) {lamE lamO : ℝ} (hlamE_nn : 0 ≤ lamE) (hlamO_nn : 0 ≤ lamO)
    (hE_herm : (E * Eᵀ).IsHermitian) (hO_herm : (Eᵀ * E).IsHermitian)
    (hE_max : ∀ i : ι, hE_herm.eigenvalues i ≤ lamE)
    (hO_max : ∀ i : ι, hO_herm.eigenvalues i ≤ lamO)
    (hE_att : ∃ i : ι, hE_herm.eigenvalues i = lamE)
    (hO_att : ∃ i : ι, hO_herm.eigenvalues i = lamO) :
    lamE = lamO := by
  have hquad_le : ∀ (T : Matrix ι ι ℝ) (hT : T.IsHermitian) (M : ℝ),
      (∀ i : ι, hT.eigenvalues i ≤ M) → ∀ x : ι → ℝ, dotProduct x (T.mulVec x) ≤ M * dotProduct x x := by
    intro T hT M hM x
    let U : Matrix ι ι ℝ := hT.eigenvectorUnitary
    have hU_orth : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hT.eigenvectorUnitary
    have hU_orthR : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hT.eigenvectorUnitary
    have hspec : T = U * Matrix.diagonal hT.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
    let y : ι → ℝ := Uᵀ.mulVec x
    have hy_norm : dotProduct y y = dotProduct x x := by
      dsimp [y]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU_orthR, Matrix.one_mulVec]
    have hq : dotProduct x (T.mulVec x) = ∑ i : ι, hT.eigenvalues i * (y i) ^ 2 := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal, y, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hq, ← hy_norm]; simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have h := mul_le_mul_of_nonneg_right (hM i) (sq_nonneg (y i))
      simpa [sq] using h
  have hquad_att : ∀ (T : Matrix ι ι ℝ) (hT : T.IsHermitian) (i : ι),
      ∃ x : ι → ℝ, dotProduct x x = 1 ∧ dotProduct x (T.mulVec x) = hT.eigenvalues i := by
    intro T hT i
    let U : Matrix ι ι ℝ := hT.eigenvectorUnitary
    let x : ι → ℝ := fun k => U k i
    have hU_orth : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hT.eigenvectorUnitary
    have hspec : T = U * Matrix.diagonal hT.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hT.spectral_theorem
    have hx_norm : dotProduct x x = 1 := by
      have h := congrFun (congrFun hU_orth i) i
      simpa [dotProduct, x, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hx_eig : T.mulVec x = hT.eigenvalues i • x := by
      ext k
      have h1 : T * U = U * Matrix.diagonal hT.eigenvalues := by
        conv_lhs => rw [hspec]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_orth, Matrix.mul_one]
      have h2 := congrFun (congrFun h1 k) i
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at h2
      simpa [Matrix.mulVec, dotProduct, x, Pi.smul_apply, smul_eq_mul, mul_comm] using h2
    exact ⟨x, hx_norm, by rw [hx_eig, dotProduct_smul, hx_norm, smul_eq_mul, mul_one]⟩
  have hle1 : lamE ≤ lamO := by
    have hT2 := quad_T2_le_of_T2p_le E hlamO_nn (hquad_le (Eᵀ * E) hO_herm lamO hO_max)
    rcases hE_att with ⟨i, hi⟩
    rcases hquad_att (E * Eᵀ) hE_herm i with ⟨x, hx1, hxq⟩
    have := hT2 x; rw [hx1, hxq, hi, mul_one] at this; exact this
  have hle2 : lamO ≤ lamE := by
    have hE' : ∀ x, dotProduct x ((Eᵀᵀ * Eᵀ).mulVec x) ≤ lamE * dotProduct x x := by
      simpa [Matrix.transpose_transpose] using hquad_le (E * Eᵀ) hE_herm lamE hE_max
    have hT2p := quad_T2_le_of_T2p_le Eᵀ hlamE_nn hE'
    rw [Matrix.transpose_transpose] at hT2p
    rcases hO_att with ⟨i, hi⟩
    rcases hquad_att (Eᵀ * E) hO_herm i with ⟨y, hy1, hyq⟩
    have := hT2p y; rw [hy1, hyq, hi, mul_one] at this; exact this
  exact le_antisymm hle1 hle2

set_option maxHeartbeats 1200000 in
/-- **MASTER PURE-KERNEL PSD MPS VARIATIONAL WITNESS THEOREM**:
If `checkPSDMPSChordCert c = true`, then for EVERY even ring length `n_t ≥ 4` and EVERY real
parameter `p' ∈ [c.p0, c.p1]`, there exists a nonzero real vector `φ : LadderCfg n_t → ℝ`
with shifted Rayleigh quotient `≤ 0` under `H_RP_ladder n_t`! -/
theorem psd_mps_chord_var (c : PSDMPSChordCert) (hchk : checkPSDMPSChordCert c = true) :
    ∀ (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ),
      (c.p0 : ℝ) ≤ p' → p' ≤ (c.p1 : ℝ) →
      ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
        dotProduct φ ((H_RP_ladder n_t (by omega)
          (if c.isLam then 1 else p') (if c.isLam then p' else 1) rotI).mulVec φ) +
          (((c.a0 : ℝ) + (c.a1 : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  -- Step 1: Unpack every `if` guard in `checkPSDMPSChordCert`!
  unfold checkPSDMPSChordCert at hchk
  by_cases hSym : checkSymmAndPart c = true
  swap
  · simp [hSym] at hchk
  simp only [hSym, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hSym_copy := hSym
  unfold checkSymmAndPart at hSym_copy
  simp only [Bool.and_eq_true] at hSym_copy
  rcases hSym_copy with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBasic, hDim⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  simp only [decide_eq_true_eq] at hBasic
  rcases hBasic with ⟨hχ_pos, hm0_2, hp01, hp0_nn, _, _, _, hAR_sz, _, _, hScNum, hScDen, hq0, hq1, hcS_nn, hetaV0, hetaU0⟩
  haveI : Nonempty (Fin c.chi × Fin c.chi) := ⟨(⟨0, hχ_pos⟩, ⟨0, hχ_pos⟩)⟩
  set χ := c.chi
  set A4 : List (List (List ℤ)) := List.ofFn fun s : Fin 4 => arrMatToList (c.ARows.getD s.1 #[])
  set B4 : List (List (List ℤ)) := List.ofFn fun s : Fin 4 =>
    matScaleList (epsLadInt s.1) (matTransposeList χ (arrMatToList (c.ARows.getD (tauLadNat s.1) #[])))
  set V0L := buildOrbitMatList χ c.sigPair c.sigSgn c.plusOrbits c.v0Coords
  set U0L := buildOrbitMatList χ c.sigPair c.sigSgn c.plusOrbits c.u0Coords
  set n0_v := matFrobSqList V0L
  set m0_u := matFrobSqList U0L
  set Tv0L := applyEAList χ A4 (applyEATList χ A4 V0L)
  set Tu0L := applyEATList χ A4 (applyEAList χ A4 U0L)
  set vTv := matFrobDotList V0L Tv0L
  set uTu := matFrobDotList U0L Tu0L
  by_cases hpos_bad : n0_v ≤ 0 ∨ m0_u ≤ 0 ∨ vTv ≤ 0 ∨ uTu ≤ 0
  · simp [hpos_bad] at hchk
  simp only [decide_eq_false hpos_bad, Bool.false_eq_true, ↓reduceIte] at hchk
  push_neg at hpos_bad
  rcases hpos_bad with ⟨hn0_pos, hm0_u_pos, hvTv_pos, huTu_pos⟩
  set muV : ℚ := (vTv : ℚ) / (n0_v : ℚ)
  set muU : ℚ := (uTu : ℚ) / (m0_u : ℚ)
  set muMin : ℚ := min muV muU
  set lam2Hi : ℚ := c.qCap * muMin
  set cShift : ℚ := c.cShiftFrac * muMin
  set rvScaledSq : ℤ := matFrobSqList (matAddList (matScaleList n0_v Tv0L) (matScaleList (-vTv) V0L))
  set ruScaledSq : ℤ := matFrobSqList (matAddList (matScaleList m0_u Tu0L) (matScaleList (-uTu) U0L))
  set resVOk := decide ((rvScaledSq : ℚ) ≤ c.etaV * c.etaV * ((n0_v * n0_v * n0_v : ℤ) : ℚ) * (muV - lam2Hi) * (muV - lam2Hi))
  set resUOk := decide ((ruScaledSq : ℚ) ≤ c.etaU * c.etaU * ((m0_u * m0_u * m0_u : ℤ) : ℚ) * (muU - lam2Hi) * (muU - lam2Hi))
  by_cases hRes : (resVOk && resUOk) = true
  swap
  · simp [hRes] at hchk
  simp only [hRes, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, resVOk, resUOk, decide_eq_true_eq] at hRes
  rcases hRes with ⟨hresV_q, hresU_q⟩
  set scaleQ : ℚ := (c.scaleNum : ℚ) / (c.scaleDen : ℚ)
  set lam2Scale : ℚ := lam2Hi * scaleQ
  set cScale : ℚ := (cShift / (n0_v : ℚ)) * scaleQ
  set idx0 := buildIdx0 χ c.hM
  set E0p := buildOrbitERows c.ARows c.sigPair c.sigSgn 1 c.plusOrbits idx0
  set E0m := buildOrbitERows c.ARows c.sigPair c.sigSgn (-1) c.minusOrbits idx0
  set chol0pOk := checkCholFn c.plusOrbits.size
    (aFn0Plus lam2Scale cScale c.scaleNum c.scaleDen c.plusOrbits c.v0Coords E0p)
    c.chol0Plus (c.plusOrbits.size : ℤ)
  set chol0mOk := checkCholFn c.minusOrbits.size
    (aFn0Minus lam2Scale c.scaleNum c.scaleDen c.minusOrbits E0m)
    c.chol0Minus (c.minusOrbits.size : ℤ)
  set cholPosOk := allBelow c.posBlocks.size fun bi =>
    let (_, pairs, Lblk) := c.posBlocks.getD bi (0, #[], #[])
    let Eblk := buildPosERows c.ARows pairs
    checkCholFn pairs.size (aFnPos lam2Scale c.scaleNum c.scaleDen Eblk) Lblk (pairs.size : ℤ)
  by_cases hChol : (chol0pOk && chol0mOk && cholPosOk) = true
  swap
  · simp [hChol] at hchk
  simp only [hChol, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true] at hChol hchk
  rcases hChol with ⟨⟨hchol0p, hchol0m⟩, hcholPos⟩
  rcases hchk with ⟨⟨hHF0, hEnd0⟩, ⟨hHF1, hEnd1⟩⟩
  simp only [decide_eq_true_eq] at hEnd0 hEnd1
  -- Step 2: Establish `matEq` bridges for `A4`, `B4`, `V0`, `U0`, `Tv0`, `Tu0`, `Me`, `Mo`, `Pe`, `Qe`, `Po`, `Qo`!
  let A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ := certA c
  have hA4_len : A4.length = 4 := by simp [A4]
  have hA4_eq : ∀ s : Fin 4, matEq (A4.getD s.1 []) (A s) := fun s => by
    have hd := allBelow_eq_true.mp hDim s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    dsimp [A4]; rw [list_getD_ofFn]
    exact matEq_arrMat (c.ARows.getD s.1 #[]) hd.1 (fun a => by
      have ha := allBelow_eq_true.mp hd.2 a; simpa only [decide_eq_true_eq] using ha)
  have hB4_eq : ∀ s : Fin 4, matEq (B4.getD s.1 []) (oddTensor A s) := fun s => by
    dsimp [B4]; rw [list_getD_ofFn, oddTensor_certA c s]
    let st : Fin 4 := ⟨tauLadNat s.1, by fin_cases s <;> decide⟩
    have hst := hA4_eq st
    have hget : arrMatToList (c.ARows.getD (tauLadNat s.1) #[]) = A4.getD st.1 [] := by
      dsimp only [A4]; rw [list_getD_ofFn]
    rw [hget]; exact matEq_scale (epsLadInt s.1) (matEq_transpose hst)
  let V0 : Matrix (Fin χ) (Fin χ) ℝ := Matrix.of fun a b =>
    (orbitVecEntry c.sigPair c.sigSgn 1 c.plusOrbits c.v0Coords a.1 b.1 : ℝ)
  let U0 : Matrix (Fin χ) (Fin χ) ℝ := Matrix.of fun a b =>
    (orbitVecEntry c.sigPair c.sigSgn 1 c.plusOrbits c.u0Coords a.1 b.1 : ℝ)
  let v0 : Fin χ × Fin χ → ℝ := fun p => V0 p.1 p.2
  let u0 : Fin χ × Fin χ → ℝ := fun p => U0 p.1 p.2
  have hV0_eq : matEq V0L V0 := by
    refine ⟨by simp [V0L, buildOrbitMatList], fun i => by simp [V0L, buildOrbitMatList, list_getD_ofFn], fun i j => ?_⟩
    simp [V0L, buildOrbitMatList, list_getD_ofFn, V0]
  have hU0_eq : matEq U0L U0 := by
    refine ⟨by simp [U0L, buildOrbitMatList], fun i => by simp [U0L, buildOrbitMatList, list_getD_ofFn], fun i j => ?_⟩
    simp [U0L, buildOrbitMatList, list_getD_ofFn, U0]
  have hTv0_eq : matEq Tv0L (Matrix.of fun a b => ((T2Mat A).mulVec v0) (a, b)) := by
    have h1 := matEq_applyEAT hA4_len hA4_eq hV0_eq
    have h2 := matEq_applyEA hA4_len hA4_eq h1
    simpa [T2Mat, Matrix.mulVec_mulVec, v0] using h2
  have hTu0_eq : matEq Tu0L (Matrix.of fun a b => ((T2pMat A).mulVec u0) (a, b)) := by
    have h1 := matEq_applyEA hA4_len hA4_eq hU0_eq
    have h2 := matEq_applyEAT hA4_len hA4_eq h1
    simpa [T2pMat, Matrix.mulVec_mulVec, u0] using h2
  have hn0_dot : dotProduct v0 v0 = (n0_v : ℝ) := by
    have h := matEq_frobDot hV0_eq hV0_eq
    rw [show matFrobDotList V0L V0L = n0_v from rfl] at h
    simpa [dotProduct, v0, Fintype.sum_prod_type] using h.symm
  have hm0_dot : dotProduct u0 u0 = (m0_u : ℝ) := by
    have h := matEq_frobDot hU0_eq hU0_eq
    rw [show matFrobDotList U0L U0L = m0_u from rfl] at h
    simpa [dotProduct, u0, Fintype.sum_prod_type] using h.symm
  have hvTv_dot : dotProduct v0 ((T2Mat A).mulVec v0) = (vTv : ℝ) := by
    have h := matEq_frobDot hV0_eq hTv0_eq
    simpa [dotProduct, v0, vTv, Fintype.sum_prod_type] using h.symm
  have huTu_dot : dotProduct u0 ((T2pMat A).mulVec u0) = (uTu : ℝ) := by
    have h := matEq_frobDot hU0_eq hTu0_eq
    simpa [dotProduct, u0, uTu, Fintype.sum_prod_type] using h.symm
  have hn0_posR : (0 : ℝ) < (n0_v : ℝ) := by exact_mod_cast hn0_pos
  have hm0_posR : (0 : ℝ) < (m0_u : ℝ) := by exact_mod_cast hm0_u_pos
  have hmuV_eq : dotProduct v0 ((T2Mat A).mulVec v0) = (muV : ℝ) * dotProduct v0 v0 := by
    rw [hvTv_dot, hn0_dot]; dsimp [muV]; push_cast; field_simp [hn0_posR.ne']
  have hmuU_eq : dotProduct u0 ((T2pMat A).mulVec u0) = (muU : ℝ) * dotProduct u0 u0 := by
    rw [huTu_dot, hm0_dot]; dsimp [muU]; push_cast; field_simp [hm0_posR.ne']
  have hmuMin_pos : (0 : ℝ) < (muMin : ℝ) := by
    dsimp [muMin, muV, muU]; push_cast
    exact lt_min (div_pos (by exact_mod_cast hvTv_pos) hn0_posR) (div_pos (by exact_mod_cast huTu_pos) hm0_posR)
  have hmuMin_le_V : (muMin : ℝ) ≤ (muV : ℝ) := by exact_mod_cast min_le_left muV muU
  have hmuMin_le_U : (muMin : ℝ) ≤ (muU : ℝ) := by exact_mod_cast min_le_right muV muU
  -- Exact residual inequalities for `v0` and `u0`
  have hresV_real : dotProduct ((T2Mat A).mulVec v0 - (muV : ℝ) • v0) ((T2Mat A).mulVec v0 - (muV : ℝ) • v0) ≤
      (c.etaV : ℝ) ^ 2 * dotProduct v0 v0 * ((muV : ℝ) - (lam2Hi : ℝ)) ^ 2 := by
    have hmatR := matEq_add (matEq_scale n0_v hTv0_eq) (matEq_scale (-vTv) hV0_eq)
    have hsq := matEq_frobDot hmatR hmatR
    have hrw : ((rvScaledSq : ℤ) : ℝ) = (n0_v : ℝ) ^ 2 *
        dotProduct ((T2Mat A).mulVec v0 - (muV : ℝ) • v0) ((T2Mat A).mulVec v0 - (muV : ℝ) • v0) := by
      dsimp [rvScaledSq, matFrobSqList]; rw [hsq]
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hv : ((muV : ℝ)) = (vTv : ℝ) / (n0_v : ℝ) := by dsimp [muV]; push_cast; rfl
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Int.cast_neg, hv, v0]
      field_simp [hn0_posR.ne']; ring
    have hq_r : ((rvScaledSq : ℤ) : ℝ) ≤
        (c.etaV : ℝ) ^ 2 * (n0_v : ℝ) ^ 3 * ((muV : ℝ) - (lam2Hi : ℝ)) ^ 2 := by
      have h' : ((rvScaledSq : ℚ) : ℝ) ≤ ((c.etaV * c.etaV * ((n0_v * n0_v * n0_v : ℤ) : ℚ) *
          (muV - lam2Hi) * (muV - lam2Hi) : ℚ) : ℝ) := by exact_mod_cast hresV_q
      push_cast at h'; linarith only [h']
    rw [hrw] at hq_r; rw [hn0_dot]
    have hn0_sq : (0 : ℝ) < (n0_v : ℝ) ^ 2 := sq_pos_of_pos hn0_posR
    nlinarith only [hq_r, hn0_sq]
  have hresU_real : dotProduct ((T2pMat A).mulVec u0 - (muU : ℝ) • u0) ((T2pMat A).mulVec u0 - (muU : ℝ) • u0) ≤
      (c.etaU : ℝ) ^ 2 * dotProduct u0 u0 * ((muU : ℝ) - (lam2Hi : ℝ)) ^ 2 := by
    have hmatR := matEq_add (matEq_scale m0_u hTu0_eq) (matEq_scale (-uTu) hU0_eq)
    have hsq := matEq_frobDot hmatR hmatR
    have hrw : ((ruScaledSq : ℤ) : ℝ) = (m0_u : ℝ) ^ 2 *
        dotProduct ((T2pMat A).mulVec u0 - (muU : ℝ) • u0) ((T2pMat A).mulVec u0 - (muU : ℝ) • u0) := by
      dsimp [ruScaledSq, matFrobSqList]; rw [hsq]
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hu : ((muU : ℝ)) = (uTu : ℝ) / (m0_u : ℝ) := by dsimp [muU]; push_cast; rfl
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Int.cast_neg, hu, u0]
      field_simp [hm0_posR.ne']; ring
    have hq_r : ((ruScaledSq : ℤ) : ℝ) ≤
        (c.etaU : ℝ) ^ 2 * (m0_u : ℝ) ^ 3 * ((muU : ℝ) - (lam2Hi : ℝ)) ^ 2 := by
      have h' : ((ruScaledSq : ℚ) : ℝ) ≤ ((c.etaU * c.etaU * ((m0_u * m0_u * m0_u : ℤ) : ℚ) *
          (muU - lam2Hi) * (muU - lam2Hi) : ℚ) : ℝ) := by exact_mod_cast hresU_q
      push_cast at h'; linarith only [h']
    rw [hrw] at hq_r; rw [hm0_dot]
    have hm0_sq : (0 : ℝ) < (m0_u : ℝ) ^ 2 := sq_pos_of_pos hm0_posR
    nlinarith only [hq_r, hm0_sq]
  -- Step 3: Rank-1 orthogonal spectral cap on `T_2` and transfer to `T_2'`!
  have hT2_cap : ∀ x : Fin χ × Fin χ → ℝ, dotProduct v0 x = 0 →
      dotProduct x ((T2Mat A).mulVec x) ≤ (lam2Hi : ℝ) * dotProduct x x := by
    intro x hxv
    have hpsd := T2_rank1_psd_of_cert c hSym v0 (fun a b => rfl) hn0_pos hchol0p hchol0m hcholPos x
    have hrank0 : dotProduct x ((Matrix.of fun p q => v0 p * v0 q).mulVec x) = 0 := by
      have heq : dotProduct x ((Matrix.of fun p q => v0 p * v0 q).mulVec x) = (dotProduct v0 x) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [heq, hxv, zero_pow (by norm_num)]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hrank0, mul_zero, add_zero] at hpsd
    linarith
  have hlam2_nn : (0 : ℝ) ≤ (lam2Hi : ℝ) := by
    dsimp [lam2Hi]; push_cast; exact mul_nonneg (by exact_mod_cast hq0) hmuMin_pos.le
  have hT2p_cap : ∀ y : Fin χ × Fin χ → ℝ, dotProduct ((transferSingle A)ᵀ.mulVec v0) y = 0 →
      dotProduct y ((T2pMat A).mulVec y) ≤ (lam2Hi : ℝ) * dotProduct y y :=
    T2p_sub_le_of_T2_sub_le (transferSingle A) v0 hlam2_nn hT2_cap
  -- Step 4: Exact `Tr(T_2) = Tr(T_2') = trT2`, `Fe`, `Fo`, and `Beven`/`Bodd` contractions!
  let trT2 : ℤ := sumIntBelow 4 fun s => sumIntBelow 4 fun t =>
    let d := matFrobDotList (A4.getD s []) (A4.getD t [])
    d * d
  have hTrT2 : Matrix.trace (T2Mat A) = (trT2 : ℝ) := by
    rw [trace_T2_eq_sum_frob_sq A]; dsimp [trT2]
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sumIntBelow_cast_real]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Int.cast_mul, matEq_frobDot (hA4_eq s) (hA4_eq t), sq]
  have hTrT2p : Matrix.trace (T2pMat A) = (trT2 : ℝ) := by
    rw [← hTrT2]; exact Matrix.trace_mul_comm _ _
  let Me16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 =>
    matMulList χ (A4.getD (p.1 / 4) []) (B4.getD (p.1 % 4) [])
  let Mo16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 =>
    matMulList χ (B4.getD (p.1 / 4) []) (A4.getD (p.1 % 4) [])
  have hMe_eq : ∀ p : Fin 4 × Fin 4, matEq (Me16.getD (4 * p.1.1 + p.2.1) []) (MeMat A p) := fun p => by
    have hlt : 4 * p.1.1 + p.2.1 < 16 := by omega
    have hget : Me16.getD (4 * p.1.1 + p.2.1) [] =
        matMulList χ (A4.getD p.1.1 []) (B4.getD p.2.1 []) := by
      simp [Me16, Array.getD, hlt, show (4 * p.1.1 + p.2.1) / 4 = p.1.1 by omega,
        show (4 * p.1.1 + p.2.1) % 4 = p.2.1 by omega]
    rw [hget]; exact matEq_mul (hA4_eq p.1) (hB4_eq p.2)
  have hMo_eq : ∀ p : Fin 4 × Fin 4, matEq (Mo16.getD (4 * p.1.1 + p.2.1) []) (MoMat A p) := fun p => by
    have hlt : 4 * p.1.1 + p.2.1 < 16 := by omega
    have hget : Mo16.getD (4 * p.1.1 + p.2.1) [] =
        matMulList χ (B4.getD p.1.1 []) (A4.getD p.2.1 []) := by
      simp [Mo16, Array.getD, hlt, show (4 * p.1.1 + p.2.1) / 4 = p.1.1 by omega,
        show (4 * p.1.1 + p.2.1) % 4 = p.2.1 by omega]
    rw [hget]; exact matEq_mul (hB4_eq p.1) (hA4_eq p.2)
  let e16 : Fin 4 × Fin 4 ≃ Fin 16 :=
    { toFun := fun p => ⟨4 * p.1.1 + p.2.1, by omega⟩
      invFun := fun k => (⟨k.1 / 4, by omega⟩, ⟨k.1 % 4, by omega⟩)
      left_inv := fun p => Prod.ext (Fin.ext (by have := p.1.2; have := p.2.2; dsimp; omega))
        (Fin.ext (by have := p.1.2; have := p.2.2; dsimp; omega))
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  let Fe : ℤ := sumIntBelow 16 fun p => matFrobSqList (Me16.getD p [])
  let Fo : ℤ := sumIntBelow 16 fun p => matFrobSqList (Mo16.getD p [])
  have hFe_eq : (Fe : ℝ) = ∑ p : Fin 4 × Fin 4, ∑ a : Fin χ, ∑ b : Fin χ, (MeMat A p a b) ^ 2 := by
    dsimp [Fe]; rw [sumIntBelow_cast_real, ← Equiv.sum_comp e16]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [e16, matFrobSqList]; rw [matEq_frobDot (hMe_eq p) (hMe_eq p)]
    simp_rw [sq]
  have hFo_eq : (Fo : ℝ) = ∑ p : Fin 4 × Fin 4, ∑ a : Fin χ, ∑ b : Fin χ, (MoMat A p a b) ^ 2 := by
    dsimp [Fo]; rw [sumIntBelow_cast_real, ← Equiv.sum_comp e16]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [e16, matFrobSqList]; rw [matEq_frobDot (hMo_eq p) (hMo_eq p)]
    simp_rw [sq]
  let Pe16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ (Me16.getD p.1 []) V0L
  let Qe16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ V0L (Me16.getD p.1 [])
  let Po16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ (Mo16.getD p.1 []) U0L
  let Qo16 : Array (List (List ℤ)) := Array.ofFn fun p : Fin 16 => matMulList χ U0L (Mo16.getD p.1 [])
  have hPe_eq : ∀ p : Fin 4 × Fin 4, matEq (Pe16.getD (4 * p.1.1 + p.2.1) []) (MeMat A p * V0) := fun p => by
    have hlt : 4 * p.1.1 + p.2.1 < 16 := by omega
    rw [show Pe16.getD (4 * p.1.1 + p.2.1) [] = matMulList χ (Me16.getD (4 * p.1.1 + p.2.1) []) V0L by simp [Pe16, Array.getD, hlt]]
    exact matEq_mul (hMe_eq p) hV0_eq
  have hQe_eq : ∀ p : Fin 4 × Fin 4, matEq (Qe16.getD (4 * p.1.1 + p.2.1) []) (V0 * MeMat A p) := fun p => by
    have hlt : 4 * p.1.1 + p.2.1 < 16 := by omega
    rw [show Qe16.getD (4 * p.1.1 + p.2.1) [] = matMulList χ V0L (Me16.getD (4 * p.1.1 + p.2.1) []) by simp [Qe16, Array.getD, hlt]]
    exact matEq_mul hV0_eq (hMe_eq p)
  have hPo_eq : ∀ p : Fin 4 × Fin 4, matEq (Po16.getD (4 * p.1.1 + p.2.1) []) (MoMat A p * U0) := fun p => by
    have hlt : 4 * p.1.1 + p.2.1 < 16 := by omega
    rw [show Po16.getD (4 * p.1.1 + p.2.1) [] = matMulList χ (Mo16.getD (4 * p.1.1 + p.2.1) []) U0L by simp [Po16, Array.getD, hlt]]
    exact matEq_mul (hMo_eq p) hU0_eq
  have hQo_eq : ∀ p : Fin 4 × Fin 4, matEq (Qo16.getD (4 * p.1.1 + p.2.1) []) (U0 * MoMat A p) := fun p => by
    have hlt : 4 * p.1.1 + p.2.1 < 16 := by omega
    rw [show Qo16.getD (4 * p.1.1 + p.2.1) [] = matMulList χ U0L (Mo16.getD (4 * p.1.1 + p.2.1) []) by simp [Qo16, Array.getD, hlt]]
    exact matEq_mul hU0_eq (hMo_eq p)
  let ve2Leg : ℤ := h2LegSparse.foldl (fun acc (p, q, v) => acc + v * matFrobDotList (Pe16.getD p []) (Qe16.getD q [])) 0
  let uo2Leg : ℤ := h2LegSparse.foldl (fun acc (p, q, v) => acc + v * matFrobDotList (Po16.getD p []) (Qo16.getD q [])) 0
  let ve8V : ℤ := sumIntBelow 16 fun p => (v4IntNat (p / 4) + v4IntNat (p % 4)) * matFrobDotList (Pe16.getD p []) (Qe16.getD p [])
  let uo8V : ℤ := sumIntBelow 16 fun p => (v4IntNat (p / 4) + v4IntNat (p % 4)) * matFrobDotList (Po16.getD p []) (Qo16.getD p [])
  have hve_B : ∀ Jp Jl a : ℝ,
      dotProduct v0 ((Beven A (hTotSz Jp Jl a)).mulVec v0) =
        Jl * (ve2Leg : ℝ) / 2 + Jp * (ve8V : ℝ) / 8 + a * (vTv : ℝ) := by
    intro Jp Jl a
    have hleg : dotProduct v0 ((Beven A h2_RP_sz).mulVec v0) = (ve2Leg : ℝ) := by
      rw [quad_Beven_eq_frob A h2_RP_sz V0]
      dsimp [ve2Leg]
      rw [foldl_h2LegSparse_cast (fun p q => matFrobDotList (Pe16.getD p []) (Qe16.getD q []))]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [matEq_frobDot (hPe_eq p) (hQe_eq q)]
    have hvr : dotProduct v0 ((Beven A h2_V_rung).mulVec v0) = (ve8V : ℝ) / 8 := by
      rw [quad_Beven_eq_frob A h2_V_rung V0]
      dsimp [ve8V]; rw [sumIntBelow_cast_real, ← Equiv.sum_comp e16, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · rw [h2_V_rung_eq_v4 p p, if_pos rfl]
        have hv4 : ∀ x : Fin 4, v4IntNat x.1 = v4Int x := fun x => by fin_cases x <;> rfl
        dsimp [e16]
        rw [show (4 * p.1.1 + p.2.1) / 4 = p.1.1 by omega, show (4 * p.1.1 + p.2.1) % 4 = p.2.1 by omega,
          hv4 p.1, hv4 p.2, Int.cast_mul, Int.cast_add, matEq_frobDot (hPe_eq p) (hQe_eq p)]; ring
      · intro q _ hqp; rw [h2_V_rung_eq_v4 p q, if_neg (Ne.symm hqp), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have hsplit : Beven A (hTotSz Jp Jl a) =
        (Jl / 2) • Beven A h2_RP_sz + Jp • Beven A h2_V_rung + a • T2Mat A := by
      rw [← Beven_one A]; ext r s
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Beven, Matrix.of_apply]
      have hent : ∀ p q, hTotSz Jp Jl a p q =
          (Jl / 2) * h2_RP_sz p q + Jp * h2_V_rung p q + a * (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q :=
        fun p q => by simp [hTotSz]
      calc ∑ p, ∑ q, hTotSz Jp Jl a p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2
          = ∑ p, ∑ q, ((Jl / 2) * (h2_RP_sz p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2) +
              Jp * (h2_V_rung p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2) +
              a * ((1 : Matrix _ _ ℝ) p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hent]; ring
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hleg, hvr, hvTv_dot]; ring
  have huo_B : ∀ Jp Jl a : ℝ,
      dotProduct u0 ((Bodd A (hTotSz Jp Jl a)).mulVec u0) =
        Jl * (uo2Leg : ℝ) / 2 + Jp * (uo8V : ℝ) / 8 + a * (uTu : ℝ) := by
    intro Jp Jl a
    have hleg : dotProduct u0 ((Bodd A h2_RP_sz).mulVec u0) = (uo2Leg : ℝ) := by
      rw [quad_Bodd_eq_frob A h2_RP_sz U0]
      dsimp [uo2Leg]
      rw [foldl_h2LegSparse_cast (fun p q => matFrobDotList (Po16.getD p []) (Qo16.getD q []))]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [matEq_frobDot (hPo_eq p) (hQo_eq q)]
    have hvr : dotProduct u0 ((Bodd A h2_V_rung).mulVec u0) = (uo8V : ℝ) / 8 := by
      rw [quad_Bodd_eq_frob A h2_V_rung U0]
      dsimp [uo8V]; rw [sumIntBelow_cast_real, ← Equiv.sum_comp e16, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · rw [h2_V_rung_eq_v4 p p, if_pos rfl]
        have hv4 : ∀ x : Fin 4, v4IntNat x.1 = v4Int x := fun x => by fin_cases x <;> rfl
        dsimp [e16]
        rw [show (4 * p.1.1 + p.2.1) / 4 = p.1.1 by omega, show (4 * p.1.1 + p.2.1) % 4 = p.2.1 by omega,
          hv4 p.1, hv4 p.2, Int.cast_mul, Int.cast_add, matEq_frobDot (hPo_eq p) (hQo_eq p)]; ring
      · intro q _ hqp; rw [h2_V_rung_eq_v4 p q, if_neg (Ne.symm hqp), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have hsplit : Bodd A (hTotSz Jp Jl a) =
        (Jl / 2) • Bodd A h2_RP_sz + Jp • Bodd A h2_V_rung + a • T2pMat A := by
      rw [← Bodd_one A]; ext r s
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Bodd, Matrix.of_apply]
      have hent : ∀ p q, hTotSz Jp Jl a p q =
          (Jl / 2) * h2_RP_sz p q + Jp * h2_V_rung p q + a * (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q :=
        fun p q => by simp [hTotSz]
      calc ∑ p, ∑ q, hTotSz Jp Jl a p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2
          = ∑ p, ∑ q, ((Jl / 2) * (h2_RP_sz p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2) +
              Jp * (h2_V_rung p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2) +
              a * ((1 : Matrix _ _ ℝ) p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hent]; ring
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hleg, hvr, huTu_dot]; ring
  -- Step 5: Certify negative shifted `S^z` MPS energy at BOTH endpoints `p0` and `p1` for EVERY `m ≥ c.m0`!
  have hendpoint_le : ∀ (pQ hFHi : ℚ),
      checkHFHi (if c.isLam then 1 else pQ) (if c.isLam then pQ else 1) (c.a0 + c.a1 * pQ) hFHi = true →
      ((if c.isLam then pQ else 1) * (ve2Leg : ℚ) / 2 + (if c.isLam then 1 else pQ) * (ve8V : ℚ) / 8 + (c.a0 + c.a1 * pQ) * (vTv : ℚ)) / (n0_v : ℚ) +
        2 * (c.etaV + c.etaV * c.etaV) * (hFHi * (Fe : ℚ)) +
        c.qCap ^ (c.m0 - 2) * (((trT2 : ℚ) - muMin) / muMin) * (hFHi * (Fe : ℚ)) +
      (((if c.isLam then pQ else 1) * (uo2Leg : ℚ) / 2 + (if c.isLam then 1 else pQ) * (uo8V : ℚ) / 8 + (c.a0 + c.a1 * pQ) * (uTu : ℚ)) / (m0_u : ℚ) +
        2 * (c.etaU + c.etaU * c.etaU) * (hFHi * (Fo : ℚ)) +
        c.qCap ^ (c.m0 - 2) * (((trT2 : ℚ) - muMin) / muMin) * (hFHi * (Fo : ℚ))) ≤ 0 →
      ∀ m : ℕ, (hm : c.m0 ≤ m) →
        dotProduct (mpsVec A m) ((H_RP_sz_ring (2 * m) (by omega)
          (if c.isLam then 1 else (pQ : ℝ)) (if c.isLam then (pQ : ℝ) else 1)).mulVec (mpsVec A m)) +
        (((c.a0 : ℝ) + (c.a1 : ℝ) * (pQ : ℝ)) * ((2 * m : ℕ) : ℝ)) * dotProduct (mpsVec A m) (mpsVec A m) ≤ 0 := by
    intro pQ hFHi hHF hsumQ m hm
    set JpQ : ℚ := if c.isLam then 1 else pQ
    set JlQ : ℚ := if c.isLam then pQ else 1
    set aQ : ℚ := c.a0 + c.a1 * pQ
    have hJpR : (JpQ : ℝ) = if c.isLam then 1 else (pQ : ℝ) := by dsimp [JpQ]; split_ifs <;> simp
    have hJlR : (JlQ : ℝ) = if c.isLam then (pQ : ℝ) else 1 := by dsimp [JlQ]; split_ifs <;> simp
    have haR : (aQ : ℝ) = (c.a0 : ℝ) + (c.a1 : ℝ) * (pQ : ℝ) := by dsimp [aQ]; push_cast; rfl
    rcases checkHFHi_sound hHF with ⟨hhF_nn, hhF_sq⟩
    have hFe_nn : (0 : ℝ) ≤ (Fe : ℝ) := by rw [hFe_eq]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hFo_nn : (0 : ℝ) ≤ (Fo : ℝ) := by rw [hFo_eq]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hBe_b : ∀ x y, |dotProduct x ((Beven A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ))).mulVec y)| ≤
        ((hFHi : ℝ) * (Fe : ℝ)) * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := fun x y => by
      rw [hFe_eq]; exact bilin_kron_sum_le_frobenius (MeMat A) (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)) hhF_nn hhF_sq x y
    have hBo_b : ∀ x y, |dotProduct x ((Bodd A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ))).mulVec y)| ≤
        ((hFHi : ℝ) * (Fo : ℝ)) * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := fun x y => by
      rw [hFo_eq]; exact bilin_kron_sum_le_frobenius (MoMat A) (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)) hhF_nn hhF_sq x y
    have hq0R : (0 : ℝ) ≤ (c.qCap : ℝ) := by exact_mod_cast hq0
    have hq1R : (c.qCap : ℝ) < 1 := by exact_mod_cast hq1
    rcases psd_trace_upper_bound (T2Mat A) (Beven A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)))
      (T2Mat_isHerm A) (T2Mat_psd A) v0 v0 hmuMin_pos hmuMin_le_V
      hq0R hq1R (by dsimp [lam2Hi]; push_cast; rfl)
      hT2_cap (by rw [hn0_dot]; exact hn0_posR) hmuV_eq (by exact_mod_cast hetaV0) hresV_real
      (mul_nonneg hhF_nn hFe_nn) hBe_b hm0_2 hm with ⟨lamE, hlamE_ge, hlamE_max, hlamE_att, htrE⟩
    rcases psd_trace_upper_bound (T2pMat A) (Bodd A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)))
      (T2pMat_isHerm A) (T2pMat_psd A) ((transferSingle A)ᵀ.mulVec v0) u0 hmuMin_pos hmuMin_le_U
      hq0R hq1R (by dsimp [lam2Hi]; push_cast; rfl)
      hT2p_cap (by rw [hm0_dot]; exact hm0_posR) hmuU_eq (by exact_mod_cast hetaU0) hresU_real
      (mul_nonneg hhF_nn hFo_nn) hBo_b hm0_2 hm with ⟨lamO, hlamO_ge, hlamO_max, hlamO_att, htrO⟩
    have hlamE_pos : 0 < lamE := lt_of_lt_of_le (lt_of_lt_of_le hmuMin_pos hmuMin_le_V) hlamE_ge
    have hlamO_pos : 0 < lamO := lt_of_lt_of_le (lt_of_lt_of_le hmuMin_pos hmuMin_le_U) hlamO_ge
    -- Show `lamE = lamO` (top eigenvalues of `E Eᵀ` and `Eᵀ E` are identical!)
    have hlam_eq : lamE = lamO :=
      top_eig_eq_T2_T2p (transferSingle A) hlamE_pos.le hlamO_pos.le
        (T2Mat_isHerm A) (T2pMat_isHerm A) hlamE_max hlamO_max hlamE_att hlamO_att
    rw [← hlam_eq] at htrO
    have hsumR : ((JlQ : ℝ) * (ve2Leg : ℝ) / 2 + (JpQ : ℝ) * (ve8V : ℝ) / 8 + (aQ : ℝ) * (vTv : ℝ)) / (n0_v : ℝ) +
        2 * ((c.etaV : ℝ) + (c.etaV : ℝ) ^ 2) * ((hFHi : ℝ) * (Fe : ℝ)) +
        (c.qCap : ℝ) ^ (c.m0 - 2) * (((trT2 : ℝ) - (muMin : ℝ)) / (muMin : ℝ)) * ((hFHi : ℝ) * (Fe : ℝ)) +
      (((JlQ : ℝ) * (uo2Leg : ℝ) / 2 + (JpQ : ℝ) * (uo8V : ℝ) / 8 + (aQ : ℝ) * (uTu : ℝ)) / (m0_u : ℝ) +
        2 * ((c.etaU : ℝ) + (c.etaU : ℝ) ^ 2) * ((hFHi : ℝ) * (Fo : ℝ)) +
        (c.qCap : ℝ) ^ (c.m0 - 2) * (((trT2 : ℝ) - (muMin : ℝ)) / (muMin : ℝ)) * ((hFHi : ℝ) * (Fo : ℝ))) ≤ 0 := by
      have hcast : ((JlQ * (ve2Leg : ℚ) / 2 + JpQ * (ve8V : ℚ) / 8 + aQ * (vTv : ℚ)) / (n0_v : ℚ) +
          2 * (c.etaV + c.etaV * c.etaV) * (hFHi * (Fe : ℚ)) +
          c.qCap ^ (c.m0 - 2) * (((trT2 : ℚ) - muMin) / muMin) * (hFHi * (Fe : ℚ)) +
        ((JlQ * (uo2Leg : ℚ) / 2 + JpQ * (uo8V : ℚ) / 8 + aQ * (uTu : ℚ)) / (m0_u : ℚ) +
          2 * (c.etaU + c.etaU * c.etaU) * (hFHi * (Fo : ℚ)) +
          c.qCap ^ (c.m0 - 2) * (((trT2 : ℚ) - muMin) / muMin) * (hFHi * (Fo : ℚ))) : ℚ) ≤ 0 := hsumQ
      have hcastR : (((JlQ * (ve2Leg : ℚ) / 2 + JpQ * (ve8V : ℚ) / 8 + aQ * (vTv : ℚ)) / (n0_v : ℚ) +
          2 * (c.etaV + c.etaV * c.etaV) * (hFHi * (Fe : ℚ)) +
          c.qCap ^ (c.m0 - 2) * (((trT2 : ℚ) - muMin) / muMin) * (hFHi * (Fe : ℚ)) +
        ((JlQ * (uo2Leg : ℚ) / 2 + JpQ * (uo8V : ℚ) / 8 + aQ * (uTu : ℚ)) / (m0_u : ℚ) +
          2 * (c.etaU + c.etaU * c.etaU) * (hFHi * (Fo : ℚ)) +
          c.qCap ^ (c.m0 - 2) * (((trT2 : ℚ) - muMin) / muMin) * (hFHi * (Fo : ℚ))) : ℚ) : ℝ) ≤ 0 := by
        exact_mod_cast hcast
      push_cast at hcastR; simp only [← sq] at hcastR; exact hcastR
    rw [hve_B, hn0_dot, hTrT2] at htrE
    rw [huo_B, hm0_dot, hTrT2p] at htrO
    have htr_sum_le : (Matrix.trace (Beven A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)) * (T2Mat A) ^ (m - 1)) +
        Matrix.trace (Bodd A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)) * (T2pMat A) ^ (m - 1))) / lamE ^ (m - 1) ≤ 0 := by
      rw [add_div]; linarith only [htrE, htrO, hsumR]
    have hpow_pos : 0 < lamE ^ (m - 1) := pow_pos hlamE_pos _
    have htr_le : Matrix.trace (Beven A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)) * (T2Mat A) ^ (m - 1)) +
        Matrix.trace (Bodd A (hTotSz (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)) * (T2pMat A) ^ (m - 1)) ≤ 0 := by
      have h1 := (div_le_iff₀ hpow_pos).mp htr_sum_le; linarith
    rw [← hJpR, ← hJlR, ← haR, mpsVec_H_RP_sz_shifted A (by omega) (JpQ : ℝ) (JlQ : ℝ) (aQ : ℝ)]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) htr_le
  -- Step 6: `0 < dotProduct (mpsVec A m) (mpsVec A m)` for every `m ≥ 2`!
  have hmps_pos : ∀ m : ℕ, 2 ≤ m → 0 < dotProduct (mpsVec A m) (mpsVec A m) := by
    intro m hm
    rw [mpsVec_dot_self]
    let hH := T2Mat_isHerm A
    let U : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ := hH.eigenvectorUnitary
    have hU_orth : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hU_orthR : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hspec : T2Mat A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hpow : ∀ k : ℕ, (T2Mat A) ^ k = U * Matrix.diagonal (fun i => hH.eigenvalues i ^ k) * Uᵀ := by
      intro k; induction k with
      | zero => simp [hU_orthR]
      | succ k ih =>
        rw [pow_succ, ih]
        conv_lhs => arg 2; rw [hspec]
        calc U * Matrix.diagonal (fun i => hH.eigenvalues i ^ k) * Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ)
            = U * Matrix.diagonal (fun i => hH.eigenvalues i ^ k) * (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ := by
              simp [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => hH.eigenvalues i ^ k) * Matrix.diagonal hH.eigenvalues) * Uᵀ := by
              rw [hU_orth, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => hH.eigenvalues i ^ (k + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hf : (fun i => hH.eigenvalues i ^ k * hH.eigenvalues i) = (fun i => hH.eigenvalues i ^ (k + 1)) :=
                funext fun i => (pow_succ _ _).symm
              rw [hf]
    have htr_eq : Matrix.trace ((T2Mat A) ^ m) = ∑ i : Fin χ × Fin χ, hH.eigenvalues i ^ m := by
      rw [hpow m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul, Matrix.trace_diagonal]
    have hev_nn : ∀ i : Fin χ × Fin χ, 0 ≤ hH.eigenvalues i := fun i => by
      let u : Fin χ × Fin χ → ℝ := fun k => U k i
      have hu_norm : dotProduct u u = 1 := by
        have h := congrFun (congrFun hU_orth i) i
        simpa [dotProduct, u, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      have hu_eig : (T2Mat A).mulVec u = hH.eigenvalues i • u := by
        ext k
        have h1 : T2Mat A * U = U * Matrix.diagonal hH.eigenvalues := by
          conv_lhs => rw [hspec]
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hU_orth, Matrix.mul_one]
        have h2 := congrFun (congrFun h1 k) i
        rw [Matrix.mul_diagonal, Matrix.mul_apply] at h2
        simpa [Matrix.mulVec, dotProduct, u, Pi.smul_apply, smul_eq_mul, mul_comm] using h2
      have h1 := T2Mat_psd A u
      rw [hu_eig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one] at h1; exact h1
    rcases Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty with ⟨i₁, _, hi₁_max⟩
    have hi₁_pos : 0 < hH.eigenvalues i₁ := by
      by_contra hle; push_neg at hle
      have h0 : ∀ i, hH.eigenvalues i = 0 := fun i => le_antisymm (le_trans (hi₁_max i (Finset.mem_univ _)) hle) (hev_nn i)
      have hT0 : T2Mat A = 0 := by
        rw [hspec, show Matrix.diagonal hH.eigenvalues = 0 by ext i j; simp [Matrix.diagonal, h0]]
        simp
      rw [hT0, Matrix.zero_mulVec, dotProduct_zero] at hvTv_dot
      have : (0 : ℝ) < (vTv : ℝ) := by exact_mod_cast hvTv_pos
      linarith
    rw [htr_eq]
    exact lt_of_lt_of_le (pow_pos hi₁_pos m)
      (Finset.single_le_sum (fun i _ => pow_nonneg (hev_nn i) m) (Finset.mem_univ i₁))
  -- Step 7: Affine interpolation from `p0, p1` to arbitrary `p' ∈ [p0, p1]`, unitary bridge, & `RP_downward_var`!
  intro n_t hn4 heven p' hp0_le hp1_le
  rcases heven with ⟨n, hn_eq⟩
  have hn_2 : 2 ≤ n := by omega
  have hnt_eq : n_t = 2 * n := by omega
  subst hnt_eq
  have hJl_nn : 0 ≤ (if c.isLam then p' else 1 : ℝ) := by
    split_ifs
    · exact le_trans (by exact_mod_cast hp0_nn) hp0_le
    · norm_num
  refine RP_downward_var hJl_nn hn_2 (m₀ := c.m0) ?_
  intro m hm hm2
  have h0 := hendpoint_le c.p0 c.hFHi0 hHF0 hEnd0 m hm
  have h1 := hendpoint_le c.p1 c.hFHi1 hHF1 hEnd1 m hm
  have hp01R : (0 : ℝ) < (c.p1 : ℝ) - (c.p0 : ℝ) := by
    have : (c.p0 : ℝ) < (c.p1 : ℝ) := by exact_mod_cast hp01
    linarith
  set t : ℝ := (p' - (c.p0 : ℝ)) / ((c.p1 : ℝ) - (c.p0 : ℝ))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hp01R.le
  have ht1 : t ≤ 1 := (div_le_one hp01R).mpr (by linarith)
  have hp'_eq : p' = (1 - t) * (c.p0 : ℝ) + t * (c.p1 : ℝ) := by dsimp [t]; field_simp [hp01R.ne']; ring
  have haff_H : H_RP_sz_ring (2 * m) (by omega) (if c.isLam then 1 else p') (if c.isLam then p' else 1) =
      (1 - t) • H_RP_sz_ring (2 * m) (by omega) (if c.isLam then 1 else (c.p0 : ℝ)) (if c.isLam then (c.p0 : ℝ) else 1) +
      t • H_RP_sz_ring (2 * m) (by omega) (if c.isLam then 1 else (c.p1 : ℝ)) (if c.isLam then (c.p1 : ℝ) else 1) := by
    unfold H_RP_sz_ring
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext σ τ; simp only [twoSiteOp4, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ((try rw [hp'_eq]); ring)
  have hsz_le : dotProduct (mpsVec A m) ((H_RP_sz_ring (2 * m) (by omega)
      (if c.isLam then 1 else p') (if c.isLam then p' else 1)).mulVec (mpsVec A m)) +
      (((c.a0 : ℝ) + (c.a1 : ℝ) * p') * ((2 * m : ℕ) : ℝ)) * dotProduct (mpsVec A m) (mpsVec A m) ≤ 0 := by
    rw [haff_H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have ha_aff : ((c.a0 : ℝ) + (c.a1 : ℝ) * p') =
        (1 - t) * ((c.a0 : ℝ) + (c.a1 : ℝ) * (c.p0 : ℝ)) + t * ((c.a0 : ℝ) + (c.a1 : ℝ) * (c.p1 : ℝ)) := by
      rw [hp'_eq]; ring
    rw [ha_aff]
    nlinarith only [h0, h1, ht0, ht1]
  exact real_rayleigh_of_sz_rayleigh (by omega) _ _ _ (mpsVec A m) (hmps_pos m hm2) hsz_le

end

end LadderSpin12.LadderPSDMPSCheck
