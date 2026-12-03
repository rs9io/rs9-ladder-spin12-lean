import PurityBootstrap.Spin1Hamiltonian
import PurityBootstrap.Spin1PhysicalGap
import PurityBootstrap.LieTrotter
import PurityBootstrap.MatrixTools
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

/-!
# Concrete 2-Leg Spin-1/2 Heisenberg Ladder Hamiltonian (`LadderHamiltonian`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 3 December 2026

Defines the concrete `2^(2L) × 2^(2L)` physical periodic 2-leg spin-1/2 Heisenberg ladder
Hamiltonian on `LadderPhysCfg L := Fin L → Fin 2 × Fin 2`:
  `H_ladder_phys L hL Jp Jl = Jl ∑_j (S_{j,1}·S_{j+1,1} + S_{j,2}·S_{j+1,2}) + Jp ∑_j S_{j,1}·S_{j,2}`
and proves pure-kernel (zero `sorry`, zero `native_decide`):
1. Exact `4 × 4` real Cartesian singlet–triplet generators `G_lad α = 0 ⊕ G_mat α`,
   `D_lad α = E_{0,α+1} + E_{α+1,0}`, `V_trip_mat = diag(0, 1, 1, 1)`,
   `V_rung_mat = diag(-3/4, 1/4, 1/4, 1/4)`, and leg swap `P_leg_mat = diag(-1, 1, 1, 1)`,
   together with full `SO(3)` covariance under `liftRot g = 1 ⊕ g`.
2. Exact global unitary equivalence between the complex Pauli ladder `H_ladder_phys` and the
   real symmetric reflection-positive (RP) gauged 4-state ladder `H_RP_ladder L hL Jp Jl rotI`
   on every even ring `L = 2m ≥ 4`, preserving characteristic polynomials, eigenvalues, and gaps.
3. Exact positive scaling `H_RP_ladder L hL (c * Jp) (c * Jl) g = c • H_RP_ladder L hL Jp Jl g`.
4. **Unconditional in-kernel `Jl = 0` theorems:**
   - `Z_ladder_Jl_zero`: exact closed-form thermal trace
     `Z_ladder n hn Jp 0 a g b = (Real.exp (-b * (a - 3/4 * Jp)) + 3 * Real.exp (-b * (a + 1/4 * Jp))) ^ n`,
   - `Z_H_leg_Jl_zero`: exact zero-insertion identity `Z_H_leg n hn Jp 0 a g b = 0`,
   - `decoupled_ladder_exact_gap`: exact uniform spectral gap `Jp` for all `L ≥ 3`, `Jp > 0`, `Jl = 0`.
5. Exact `S^z`-basis unitary bridge (`U_sz2cart`) transporting any real `S^z`-basis variational
   Rayleigh bound on `H_RP_sz` to a real Cartesian trial vector on `H_RP_ladder`.
-/

namespace LadderSpin12.LadderHamiltonian

open scoped BigOperators Matrix
open Matrix PurityBootstrap.MatrixTools PurityBootstrap.LieTrotter
open PurityBootstrap.Spin1Hamiltonian

noncomputable section

/-! ## 1. Real Cartesian `4 × 4` Singlet–Triplet Generators & `SO(3)` Covariance -/

/-- `4`-state rung configuration space on a periodic ring of `L` rungs
(`0 = |s⟩, 1 = |t_x⟩, 2 = |t_y⟩, 3 = |t_z⟩`). -/
abbrev LadderCfg (L : ℕ) := Fin L → Fin 4

/-- Concrete textbook `2^(2L)`-state 2-leg spin-1/2 configuration space (`Fin L → Fin 2 × Fin 2`). -/
abbrev LadderPhysCfg (L : ℕ) := Fin L → Fin 2 × Fin 2

/-- Real skew-symmetric `4 × 4` spin-1 generator `G_lad α = i (S_1^α + S_2^α) = 0 ⊕ G_mat α`. -/
def G_lad : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | ⟨0, _⟩ => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  | ⟨1, _⟩ => !![0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0; 0, 1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0]

/-- Real symmetric `4 × 4` singlet–triplet dipole operator `D_lad α = S_1^α - S_2^α`. -/
def D_lad : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ
  | ⟨0, _⟩ => !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

/-- Diagonal triplet-projector matrix `V_trip_mat = diag(0, 1, 1, 1)`. -/
def V_trip_mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 1, 1, 1]

/-- Diagonal rung Heisenberg operator `V_rung_mat = S_1 · S_2 = diag(-3/4, 1/4, 1/4, 1/4)`. -/
def V_rung_mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-(3 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4]

/-- Diagonal leg-swap involution `P_leg_mat = diag(-1, 1, 1, 1)`. -/
def P_leg_mat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

/-- Block-diagonal lift `1 ⊕ g : Matrix (Fin 4) (Fin 4) ℝ` of `g ∈ SO(3)`. -/
def liftRot (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun u v =>
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ => g ⟨i, by omega⟩ ⟨j, by omega⟩

lemma G_lad_transpose (α : Fin 3) : (G_lad α)ᵀ = -G_lad α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [G_lad]

lemma D_lad_transpose (α : Fin 3) : (D_lad α)ᵀ = D_lad α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [D_lad]

lemma G_lad_diag_zero (α : Fin 3) (i : Fin 4) : G_lad α i i = 0 := by
  fin_cases α <;> fin_cases i <;> simp [G_lad]

lemma D_lad_diag_zero (α : Fin 3) (i : Fin 4) : D_lad α i i = 0 := by
  fin_cases α <;> fin_cases i <;> simp [D_lad]

lemma V_trip_mat_transpose : V_trip_matᵀ = V_trip_mat := by simp [V_trip_mat]
lemma V_rung_mat_transpose : V_rung_matᵀ = V_rung_mat := by simp [V_rung_mat]
lemma P_leg_mat_transpose : P_leg_matᵀ = P_leg_mat := by simp [P_leg_mat]

lemma V_rung_mat_eq : V_rung_mat = V_trip_mat - (3 / 4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [V_rung_mat, V_trip_mat] <;> norm_num

lemma P_leg_mat_sq : P_leg_mat * P_leg_mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P_leg_mat, Matrix.mul_apply, Fin.sum_univ_four]

lemma P_leg_conj_G (α : Fin 3) : P_leg_mat * G_lad α * P_leg_mat = G_lad α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P_leg_mat, G_lad, Matrix.mul_apply, Fin.sum_univ_four]

lemma P_leg_conj_D (α : Fin 3) : P_leg_mat * D_lad α * P_leg_mat = -D_lad α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P_leg_mat, D_lad, Matrix.mul_apply, Fin.sum_univ_four]

lemma P_leg_conj_V_rung : P_leg_mat * V_rung_mat * P_leg_mat = V_rung_mat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P_leg_mat, V_rung_mat, Matrix.mul_apply, Fin.sum_univ_four]

lemma liftRot_rotI : liftRot rotI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liftRot, rotI]

lemma liftRot_one : liftRot (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := liftRot_rotI

lemma liftRot_transpose (g : Matrix (Fin 3) (Fin 3) ℝ) : (liftRot g)ᵀ = liftRot gᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liftRot]

lemma liftRot_mul (g h : Matrix (Fin 3) (Fin 3) ℝ) : liftRot (g * h) = liftRot g * liftRot h := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [liftRot, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

lemma liftRot_orth_right {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    liftRot g * (liftRot g)ᵀ = 1 := by
  rw [liftRot_transpose, ← liftRot_mul, hg.orth_right, liftRot_one]

lemma liftRot_orth_left {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    (liftRot g)ᵀ * liftRot g = 1 := by
  rw [liftRot_transpose, ← liftRot_mul, hg.orth_left, liftRot_one]

lemma liftRot_zero_zero (g : Matrix (Fin 3) (Fin 3) ℝ) : liftRot g 0 0 = 1 := rfl
lemma liftRot_zero_succ (g : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3) : liftRot g 0 b.succ = 0 := rfl
lemma liftRot_succ_zero (g : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) : liftRot g a.succ 0 = 0 := rfl
lemma liftRot_succ_succ (g : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) : liftRot g a.succ b.succ = g a b := rfl

lemma liftRot_pres_V_trip {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    liftRot g * V_trip_mat * (liftRot g)ᵀ = V_trip_mat := by
  let E0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0]
  have hV : V_trip_mat = 1 - E0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V_trip_mat, E0]
  have hE0 : liftRot g * E0 * (liftRot g)ᵀ = E0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [liftRot, E0, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  rw [hV, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, liftRot_orth_right hg, hE0]

lemma liftRot_pres_V_rung {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    liftRot g * V_rung_mat * (liftRot g)ᵀ = V_rung_mat := by
  rw [V_rung_mat_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, liftRot_pres_V_trip hg, liftRot_orth_right hg]

lemma G_lad_succ_succ (α a b : Fin 3) : G_lad α a.succ b.succ = G_mat α a b := by
  fin_cases α <;> fin_cases a <;> fin_cases b <;> simp [G_lad, G_mat]

lemma G_lad_zero_left (α : Fin 3) (j : Fin 4) : G_lad α 0 j = 0 := by
  fin_cases α <;> fin_cases j <;> simp [G_lad]

lemma G_lad_zero_right (α : Fin 3) (i : Fin 4) : G_lad α i 0 = 0 := by
  fin_cases α <;> fin_cases i <;> simp [G_lad]

lemma liftRot_cov_G {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (α : Fin 3) :
    liftRot g * G_lad α * (liftRot g)ᵀ = ∑ β : Fin 3, (g β α) • G_lad β := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [G_lad_zero_left, liftRot_zero_zero, liftRot_zero_succ, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ]
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [G_lad_zero_right, liftRot_zero_zero, liftRot_zero_succ, liftRot_succ_zero,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
    · have hcov := congrFun (congrFun (hg.cov α) a) b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul] at hcov ⊢
      simp only [Fin.sum_univ_succ, liftRot_zero_succ, liftRot_succ_zero, liftRot_succ_succ,
        G_lad_zero_left, G_lad_zero_right, G_lad_succ_succ, zero_mul, mul_zero, zero_add]
      exact hcov

lemma liftRot_cov_D {g : Matrix (Fin 3) (Fin 3) ℝ} (_hg : IsSpin1Rot g) (α : Fin 3) :
    liftRot g * D_lad α * (liftRot g)ᵀ = ∑ β : Fin 3, (g β α) • D_lad β := by
  rw [liftRot_transpose]
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [liftRot, D_lad, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three]

lemma liftRot_conj_G_diag_zero (g : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3) (i : Fin 4) :
    (liftRot g * G_lad α * (liftRot g)ᵀ) i i = 0 := by
  have hT : (liftRot g * G_lad α * (liftRot g)ᵀ)ᵀ = -(liftRot g * G_lad α * (liftRot g)ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      G_lad_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have h := congrFun (congrFun hT i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

lemma liftRot_conj_D_diag_zero (g : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3) (i : Fin 4) :
    (liftRot g * D_lad α * (liftRot g)ᵀ) i i = 0 := by
  fin_cases α <;> fin_cases i <;>
    simp [liftRot, D_lad, Matrix.mul_apply, Fin.sum_univ_four]

/-! ## 2. Many-Body `4^n × 4^n` RP-Gauged Ladder Hamiltonian & Thermal Traces -/

/-- Single-site operator embedding `A` on rung `j` of a `4`-state ring of length `n`. -/
def singleSite4 (n : ℕ) (j : Fin n) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  Matrix.of fun σ τ => if ∀ m : Fin n, m ≠ j → σ m = τ m then A (σ j) (τ j) else 0

lemma singleSite4_transpose (n : ℕ) (j : Fin n) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (singleSite4 n j A)ᵀ = singleSite4 n j Aᵀ := by
  ext σ τ
  simp only [Matrix.transpose_apply, singleSite4, Matrix.of_apply]
  have hiff : (∀ m : Fin n, m ≠ j → τ m = σ m) ↔ (∀ m : Fin n, m ≠ j → σ m = τ m) :=
    ⟨fun h m hm => (h m hm).symm, fun h m hm => (h m hm).symm⟩
  simp [hiff]

lemma singleSite4_neg (n : ℕ) (j : Fin n) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    singleSite4 n j (-A) = -singleSite4 n j A := by
  ext σ τ; simp only [singleSite4, Matrix.of_apply, Matrix.neg_apply]; split_ifs <;> ring

lemma singleSite4_mul_same (n : ℕ) (j : Fin n) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    singleSite4 n j A * singleSite4 n j B = singleSite4 n j (A * B) := by
  ext σ τ
  simp only [Matrix.mul_apply, singleSite4, Matrix.of_apply]
  by_cases hother : ∀ m : Fin n, m ≠ j → σ m = τ m
  · rw [if_pos hother]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun c : Fin 4 => Function.update σ j c))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun c₁ _ c₂ _ h => by have := congrFun h j; simpa using this)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 : ∀ m : Fin n, m ≠ j → σ m = Function.update σ j c m := fun m hm => by
        simp [Function.update_of_ne hm]
      have h2 : ∀ m : Fin n, m ≠ j → Function.update σ j c m = τ m := fun m hm => by
        simp [Function.update_of_ne hm, hother m hm]
      rw [if_pos h1, if_pos h2, Function.update_self]
    · intro ρ _ hnot
      by_cases h1 : ∀ m : Fin n, m ≠ j → σ m = ρ m
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨ρ j, Finset.mem_univ _, ?_⟩
        funext m; by_cases hm : m = j
        · subst hm; simp
        · simp [Function.update_of_ne hm, (h1 m hm).symm]
      · simp [h1]
  · rw [if_neg hother]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    split_ifs with h1 h2
    · exfalso; apply hother; intro m hm; exact (h1 m hm).trans (h2 m hm)
    · ring
    · ring
    · ring

lemma singleSite4_mul_comm {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    singleSite4 n j A * singleSite4 n k B = singleSite4 n k B * singleSite4 n j A := by
  ext σ τ
  have hmul : ∀ (p q : Fin n), p ≠ q → ∀ (X Y : Matrix (Fin 4) (Fin 4) ℝ),
      (singleSite4 n p X * singleSite4 n q Y) σ τ =
        if ∀ m : Fin n, m ≠ p → m ≠ q → σ m = τ m then X (σ p) (τ p) * Y (σ q) (τ q) else 0 := by
    intro p q hpq X Y
    rw [Matrix.mul_apply]
    let μ : LadderCfg n := Function.update σ p (τ p)
    rw [Finset.sum_eq_single μ]
    · simp only [singleSite4, Matrix.of_apply]
      have h1 : ∀ m : Fin n, m ≠ p → σ m = μ m := fun m hm => by simp [μ, Function.update_of_ne hm]
      have hμp : μ p = τ p := by simp [μ]
      have hμq : μ q = σ q := by simp [μ, Function.update_of_ne hpq.symm]
      have h2 : (∀ m : Fin n, m ≠ q → μ m = τ m) ↔ (∀ m : Fin n, m ≠ p → m ≠ q → σ m = τ m) := by
        constructor
        · intro h m hmp hmq; have := h m hmq; rwa [← h1 m hmp] at this
        · intro h m hmq
          by_cases hmp : m = p
          · rw [hmp]; exact hμp
          · rw [← h1 m hmp]; exact h m hmp hmq
      simp only [h1, ite_true, h2, hμp, hμq]
      split_ifs <;> ring
    · intro ρ _ hρ
      simp only [singleSite4, Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; apply hρ; funext m
        by_cases hmp : m = p
        · rw [hmp]; simp [μ, h2 p hpq]
        · simp [μ, Function.update_of_ne hmp, (h1 m hmp).symm]
      · simp
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ μ) h
  rw [hmul j k hjk A B, hmul k j hjk.symm B A]
  have hiff : (∀ m : Fin n, m ≠ j → m ≠ k → σ m = τ m) ↔
      (∀ m : Fin n, m ≠ k → m ≠ j → σ m = τ m) :=
    ⟨fun h m hmk hmj => h m hmj hmk, fun h m hmj hmk => h m hmk hmj⟩
  simp [hiff, mul_comm]

lemma singleSite4_mul_diag_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (hA : ∀ i, A i i = 0) (σ : LadderCfg n) :
    (singleSite4 n j A * singleSite4 n k B) σ σ = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  simp only [singleSite4, Matrix.of_apply]
  split_ifs with h1 h2
  · have hρj : ρ j = σ j := h2 j hjk
    rw [hρj, hA (σ j), zero_mul]
  · ring
  · ring
  · ring

/-- Twisted RP-gauged two-rung leg bond operator
`h_RP(j, k; g) = -(1/2) ∑_α ((G_α)_j (g G_α gᵀ)_k + (D_α)_j (g D_α gᵀ)_k)`. -/
def bondOpRP (n : ℕ) (j k : Fin n) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  (-(1 / 2 : ℝ)) • ∑ α : Fin 3,
    (singleSite4 n j (G_lad α) * singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ) +
     singleSite4 n j (D_lad α) * singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ))

lemma bondOpRP_transpose {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (bondOpRP n j k g)ᵀ = bondOpRP n j k g := by
  unfold bondOpRP
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    singleSite4_transpose, singleSite4_transpose, singleSite4_transpose, singleSite4_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    G_lad_transpose, D_lad_transpose, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc (liftRot g) (G_lad α) (liftRot g)ᵀ,
    ← Matrix.mul_assoc (liftRot g) (D_lad α) (liftRot g)ᵀ,
    singleSite4_neg, singleSite4_neg, neg_mul_neg,
    singleSite4_mul_comm hjk.symm, singleSite4_mul_comm hjk.symm]

lemma bondOpRP_diag_zero {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : LadderCfg n) : (bondOpRP n j k g) σ σ = 0 := by
  unfold bondOpRP
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul]
  have hsum : ∑ α : Fin 3,
      ((singleSite4 n j (G_lad α) * singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ)) σ σ +
       (singleSite4 n j (D_lad α) * singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ)) σ σ) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [singleSite4_mul_diag_zero hjk _ _ (G_lad_diag_zero α) σ,
      singleSite4_mul_diag_zero hjk _ _ (D_lad_diag_zero α) σ, add_zero]
  rw [hsum, mul_zero]

/-- Periodic RP-gauged leg Hamiltonian `H_leg_RP n hn g` on a ring of `n ≥ 3` rungs. -/
def H_leg_RP (n : ℕ) (hn : 3 ≤ n) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  ∑ j : Fin n, bondOpRP n j (nextSite hn j) (if j.val + 1 = n then g else rotI)

/-- Total triplet-number operator `V_trip_op n = ∑_j (V_trip_mat)_j`. -/
def V_trip_op (n : ℕ) : Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  ∑ j : Fin n, singleSite4 n j V_trip_mat

/-- Total rung Heisenberg operator `V_rung_op n = ∑_j (V_rung_mat)_j`. -/
def V_rung_op (n : ℕ) : Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  ∑ j : Fin n, singleSite4 n j V_rung_mat

/-- **Concrete `4^n × 4^n` RP-gauged 2-leg spin-1/2 ladder Hamiltonian:**
`H_RP_ladder n hn Jp Jl g = Jl • H_leg_RP n hn g + Jp • V_rung_op n`. -/
def H_RP_ladder (n : ℕ) (hn : 3 ≤ n) (Jp Jl : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  Jl • H_leg_RP n hn g + Jp • V_rung_op n

/-- Energy-shifted RP-gauged ladder Hamiltonian `H_RP_ladder n hn Jp Jl g + (a * n) • I`. -/
def H_RP_shifted (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  H_RP_ladder n hn Jp Jl g + (a * (n : ℝ)) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)

lemma H_leg_RP_isHermitian (n : ℕ) (hn : 3 ≤ n) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (H_leg_RP n hn g).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  unfold H_leg_RP
  rw [Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ => bondOpRP_transpose (ne_nextSite hn j) _

lemma H_leg_RP_diag_zero (n : ℕ) (hn : 3 ≤ n) (g : Matrix (Fin 3) (Fin 3) ℝ) (σ : LadderCfg n) :
    (H_leg_RP n hn g) σ σ = 0 := by
  unfold H_leg_RP
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => bondOpRP_diag_zero (ne_nextSite hn j) _ σ

lemma V_trip_op_eq_diagonal (n : ℕ) :
    V_trip_op n = Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, V_trip_mat (σ j) (σ j)) := by
  ext σ τ
  simp only [V_trip_op, Matrix.sum_apply, singleSite4, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [if_neg hστ]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hother
    · have hne : σ j ≠ τ j := fun hEq => hστ (funext fun m =>
        if hmj : m = j then hmj ▸ hEq else hother m hmj)
      simp [V_trip_mat, Matrix.diagonal_apply_ne _ hne]
    · rfl

lemma V_rung_op_eq_diagonal (n : ℕ) :
    V_rung_op n = Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, V_rung_mat (σ j) (σ j)) := by
  ext σ τ
  simp only [V_rung_op, Matrix.sum_apply, singleSite4, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [if_neg hστ]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hother
    · have hne : σ j ≠ τ j := fun hEq => hστ (funext fun m =>
        if hmj : m = j then hmj ▸ hEq else hother m hmj)
      simp [V_rung_mat, Matrix.diagonal_apply_ne _ hne]
    · rfl

lemma V_rung_op_eq_trip_sub (n : ℕ) :
    V_rung_op n = V_trip_op n - ((3 / 4 : ℝ) * (n : ℝ)) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) := by
  rw [V_rung_op_eq_diagonal, V_trip_op_eq_diagonal]
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    have hterm : ∀ j : Fin n, V_rung_mat (σ j) (σ j) = V_trip_mat (σ j) (σ j) - (3 / 4 : ℝ) := fun j => by
      generalize σ j = c; fin_cases c <;> simp [V_rung_mat, V_trip_mat] <;> norm_num
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · simp [Matrix.diagonal_apply_ne _ hστ, hστ]

lemma V_trip_op_isHermitian (n : ℕ) : (V_trip_op n).IsHermitian := by
  rw [V_trip_op_eq_diagonal, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp

lemma V_rung_op_isHermitian (n : ℕ) : (V_rung_op n).IsHermitian := by
  rw [V_rung_op_eq_diagonal, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp

lemma H_RP_ladder_isHermitian (n : ℕ) (hn : 3 ≤ n) (Jp Jl : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (H_RP_ladder n hn Jp Jl g).IsHermitian := by
  unfold H_RP_ladder
  have h1 : (Jl • H_leg_RP n hn g).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    congr 1; exact H_leg_RP_isHermitian n hn g
  have h2 : (Jp • V_rung_op n).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    congr 1; exact V_rung_op_isHermitian n
  exact h1.add h2

lemma H_RP_shifted_isHermitian (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    (H_RP_shifted n hn Jp Jl a g).IsHermitian := by
  refine (H_RP_ladder_isHermitian n hn Jp Jl g).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp

/-- Exact positive scale covariance `H_RP_ladder(c Jp, c Jl) = c • H_RP_ladder(Jp, Jl)`. -/
lemma H_RP_ladder_smul (n : ℕ) (hn : 3 ≤ n) (c Jp Jl : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    H_RP_ladder n hn (c * Jp) (c * Jl) g = c • H_RP_ladder n hn Jp Jl g := by
  unfold H_RP_ladder
  rw [smul_add, mul_smul, mul_smul]

/-- Concrete physical thermal trace `Z_ladder n hn Jp Jl a g b = Tr(exp(-b H_RP_shifted))`. -/
def Z_ladder (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) : ℝ :=
  Matrix.trace (NormedSpace.exp ((-b) • H_RP_shifted n hn Jp Jl a g))

/-- Concrete diagonal triplet-number weighted trace `Tr(exp(-b H_RP_shifted) * V_trip_op)`. -/
def Z_V_trip (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) : ℝ :=
  Matrix.trace (NormedSpace.exp ((-b) • H_RP_shifted n hn Jp Jl a g) * V_trip_op n)

/-- Concrete leg-Hamiltonian weighted trace `Tr(exp(-b H_RP_shifted) * H_leg_RP)`. -/
def Z_H_leg (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) : ℝ :=
  Matrix.trace (NormedSpace.exp ((-b) • H_RP_shifted n hn Jp Jl a g) * H_leg_RP n hn g)

lemma Z_ladder_eq_matZ (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_ladder n hn Jp Jl a g b =
      matZ (H_RP_shifted n hn Jp Jl a g) (H_RP_shifted_isHermitian n hn Jp Jl a g) b := by
  unfold Z_ladder
  exact PurityBootstrap.LieTrotter.trace_exp_eq_matZ
    (H_RP_shifted n hn Jp Jl a g) (H_RP_shifted_isHermitian n hn Jp Jl a g) b

set_option backward.isDefEq.respectTransparency false in
lemma Z_ladder_eq_sum_exp (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_ladder n hn Jp Jl a g b =
      ∑ k : LadderCfg n,
        Real.exp (-b * ((H_RP_ladder_isHermitian n hn Jp Jl g).eigenvalues k + a * (n : ℝ))) := by
  letI := Matrix.linftyOpNormedRing (n := LadderCfg n) (α := ℝ)
  letI := Matrix.linftyOpNormedAlgebra (n := LadderCfg n) (R := ℝ) (α := ℝ)
  letI := Matrix.linftyOpNormedAlgebra (n := LadderCfg n) (R := ℚ) (α := ℝ)
  letI : CompleteSpace (Matrix (LadderCfg n) (LadderCfg n) ℝ) := FiniteDimensional.complete ℝ _
  unfold Z_ladder
  have hcomm : Commute ((-b) • H_RP_ladder n hn Jp Jl g)
      ((-b * (a * (n : ℝ))) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)) :=
    Commute.smul_left (Commute.smul_right (Commute.one_right _) _) _
  have hsum : (-b) • H_RP_shifted n hn Jp Jl a g =
      (-b) • H_RP_ladder n hn Jp Jl g +
        (-b * (a * (n : ℝ))) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) := by
    unfold H_RP_shifted; rw [smul_add, smul_smul]
  have hadd := NormedSpace.exp_add_of_commute hcomm
  rw [hsum, hadd]
  have hexp1 : NormedSpace.exp ((-b * (a * (n : ℝ))) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)) =
      Real.exp (-b * (a * (n : ℝ))) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) := by
    have hdiag : ((-b * (a * (n : ℝ))) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)) =
        Matrix.diagonal (fun _ : LadderCfg n => -b * (a * (n : ℝ))) := by
      ext σ τ; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.exp_diagonal]
    ext σ τ; simp [Matrix.diagonal_apply, Matrix.one_apply, Real.exp_eq_exp_ℝ]
  rw [hexp1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    PurityBootstrap.LieTrotter.trace_exp_eq_matZ (H_RP_ladder n hn Jp Jl g)
      (H_RP_ladder_isHermitian n hn Jp Jl g) b, matZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.exp_add]; congr 1; ring

/-! ## 3. Unconditional In-Kernel Decoupled (`Jl = 0`) Trace, Zero-Insertion, & Exact Gap -/

/-- Exact matrix exponential of a diagonal real matrix `exp(diagonal d) = diagonal (exp ∘ d)`. -/
lemma exp_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  rw [Matrix.exp_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · rw [Real.exp_eq_exp_ℝ]
    have h1 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) d
    have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (d i) ^ k) (NormedSpace.exp d i) := by
      have hm := h1.map (Pi.evalAddMonoidHom (fun _ : ι => ℝ) i) (continuous_apply i)
      exact hm.congr_fun fun k => by simp [NormedSpace.expSeries_apply_eq]
    have h3 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (d i) ^ k) (NormedSpace.exp (d i)) := by
      have hx := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (d i)
      exact hx.congr_fun fun k => by rw [div_eq_inv_mul]
    exact h2.unique h3
  · rfl

lemma H_RP_shifted_Jl_zero_eq_diagonal (n : ℕ) (hn : 3 ≤ n) (Jp a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) :
    H_RP_shifted n hn Jp 0 a g =
      Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) := by
  unfold H_RP_shifted H_RP_ladder
  rw [zero_smul, zero_add, V_rung_op_eq_diagonal]
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp [Matrix.diagonal_apply_ne _ hστ, hστ]

/-- **Unconditional in-kernel closed-form thermal trace at `Jl = 0` (`λ = 0`)**:
for ALL `n ≥ 3`, ALL `Jp, a, b : ℝ`, and ALL `g : Matrix (Fin 3) (Fin 3) ℝ`:
`Z_ladder n hn Jp 0 a g b = (exp(-b*(a - 3/4*Jp)) + 3*exp(-b*(a + 1/4*Jp)))^n`. -/
theorem Z_ladder_Jl_zero (n : ℕ) (hn : 3 ≤ n) (Jp a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_ladder n hn Jp 0 a g b =
      (Real.exp (-b * (a - (3 / 4 : ℝ) * Jp)) + 3 * Real.exp (-b * (a + (1 / 4 : ℝ) * Jp))) ^ n := by
  unfold Z_ladder
  rw [H_RP_shifted_Jl_zero_eq_diagonal]
  have hsmul : (-b) • Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) =
      Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, (-b * (Jp * V_rung_mat (σ j) (σ j) + a))) := by
    ext σ τ; by_cases h : σ = τ
    · subst h; simp [Finset.mul_sum]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [hsmul, exp_diagonal_real, Matrix.trace_diagonal]
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (c : Fin 4) => Real.exp (-b * (Jp * V_rung_mat c c + a)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp only [Fin.sum_univ_four]
  have hv0 : V_rung_mat 0 0 = -(3 / 4 : ℝ) := by simp [V_rung_mat]
  have hv1 : V_rung_mat 1 1 = (1 / 4 : ℝ) := by simp [V_rung_mat]
  have hv2 : V_rung_mat 2 2 = (1 / 4 : ℝ) := by simp [V_rung_mat]
  have hv3 : V_rung_mat 3 3 = (1 / 4 : ℝ) := by simp [V_rung_mat]
  rw [hv0, hv1, hv2, hv3]
  have h0 : -b * (Jp * -(3 / 4 : ℝ) + a) = -b * (a - 3 / 4 * Jp) := by ring
  have h1 : -b * (Jp * (1 / 4 : ℝ) + a) = -b * (a + 1 / 4 * Jp) := by ring
  rw [h0, h1]
  ring

/-- **Unconditional in-kernel zero-insertion identity at `Jl = 0` (`λ = 0`)**:
for ALL `n ≥ 3`, ALL `Jp, a, b : ℝ`, and ALL `g : Matrix (Fin 3) (Fin 3) ℝ`:
`Z_H_leg n hn Jp 0 a g b = 0`! -/
theorem Z_H_leg_Jl_zero (n : ℕ) (hn : 3 ≤ n) (Jp a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_H_leg n hn Jp 0 a g b = 0 := by
  unfold Z_H_leg
  rw [H_RP_shifted_Jl_zero_eq_diagonal]
  have hsmul : (-b) • Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) =
      Matrix.diagonal (fun σ : LadderCfg n => -b * ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) := by
    ext σ τ; by_cases h : σ = τ <;> simp [h]
  rw [hsmul, exp_diagonal_real, Matrix.trace]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, H_leg_RP_diag_zero n hn g σ, mul_zero]

/-- **Unconditional exact spectral gap at the decoupled rung-singlet limit (`Jl = 0, Jp > 0`)**:
for ALL `L ≥ 3` and ALL `Jp > 0`, `H_RP_ladder L hL Jp 0 rotI` has unique ground state and exact
spectral gap `≥ Jp`! -/
theorem decoupled_ladder_exact_gap {L : ℕ} (hL : 3 ≤ L) {Jp : ℝ} (hJp : 0 < Jp) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L,
        (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k₀ ≤
          (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        Jp ≤ (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k₀) := by
  have hdiag : H_RP_ladder L hL Jp 0 rotI =
      Matrix.diagonal (fun σ : LadderCfg L => Jp * ∑ j : Fin L, V_rung_mat (σ j) (σ j)) := by
    unfold H_RP_ladder; rw [zero_smul, zero_add, V_rung_op_eq_diagonal]
    ext σ τ; by_cases h : σ = τ <;> simp [h]
  have hroots : Finset.univ.val.map (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues =
      Finset.univ.val.map (fun σ : LadderCfg L => Jp * ∑ j : Fin L, V_rung_mat (σ j) (σ j)) := by
    have h1 := PurityBootstrap.Spin1PhysicalGap.charpoly_roots_eq_eigenvalues
      (H_RP_ladder L hL Jp 0 rotI) (H_RP_ladder_isHermitian L hL Jp 0 rotI)
    rw [← h1, hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      induction (Finset.univ : Finset (LadderCfg L)).val using Multiset.induction_on with
      | empty => simp
      | cons a s _ => simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  let σ₀ : LadderCfg L := fun _ => 0
  let d : LadderCfg L → ℝ := fun σ => Jp * ∑ j : Fin L, V_rung_mat (σ j) (σ j)
  have hd0 : d σ₀ = -(3 / 4 : ℝ) * (L : ℝ) * Jp := by
    simp only [d, σ₀, V_rung_mat, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hd_other : ∀ σ : LadderCfg L, σ ≠ σ₀ → d σ₀ + Jp ≤ d σ := by
    intro σ hne
    have hex : ∃ j₀ : Fin L, σ j₀ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    rcases hex with ⟨j₀, hj₀⟩
    have hstep : ∀ j : Fin L, (-(3 / 4 : ℝ)) ≤ V_rung_mat (σ j) (σ j) := fun j => by
      generalize σ j = c; fin_cases c <;> simp [V_rung_mat] <;> norm_num
    have hj0_val : V_rung_mat (σ j₀) (σ j₀) = 1 / 4 := by
      generalize hc : σ j₀ = c at hj₀
      fin_cases c
      · exact absurd rfl hj₀
      · simp [V_rung_mat]
      · simp [V_rung_mat]
      · simp [V_rung_mat]
    have hsum_ge : -(3 / 4 : ℝ) * (L : ℝ) + 1 ≤ ∑ j : Fin L, V_rung_mat (σ j) (σ j) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin L => V_rung_mat (σ j) (σ j))
        (Finset.mem_univ j₀)
      rw [← hsplit, hj0_val]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, (-(3 / 4 : ℝ)) ≤
          ∑ j ∈ Finset.univ.erase j₀, V_rung_mat (σ j) (σ j) :=
        Finset.sum_le_sum fun j _ => hstep j
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrest
      have hL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      rw [hL1] at hrest
      linarith
    rw [hd0]; dsimp [d]; nlinarith
  have hmem0 : d σ₀ ∈ Finset.univ.val.map (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues := by
    rw [hroots]; exact Multiset.mem_map_of_mem d (Finset.mem_univ σ₀)
  rcases Multiset.mem_map.mp hmem0 with ⟨k₀, _, hk₀⟩
  refine ⟨k₀, ?_, ?_⟩
  · intro k
    have hmem : (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k ∈ Finset.univ.val.map d := by
      rw [← hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_map.mp hmem with ⟨σ, _, hσ⟩
    rw [hk₀, ← hσ]
    by_cases h : σ = σ₀
    · rw [h]
    · linarith [hd_other σ h]
  · intro k hne
    have hcount_d : Multiset.count (d σ₀) (Finset.univ.val.map d) = 1 := by
      have hf : (Finset.univ.filter fun σ : LadderCfg L => d σ₀ = d σ) = {σ₀} := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; by_contra hne'; linarith [hd_other σ hne']
        · intro h; rw [h]
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      change (Finset.univ.filter fun σ : LadderCfg L => d σ₀ = d σ).card = 1
      rw [hf]; simp
    have hcount_e : Multiset.count (d σ₀) (Finset.univ.val.map (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues) = 1 := by
      rw [hroots, hcount_d]
    have hk_ne_d0 : (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k ≠ d σ₀ := by
      intro heq
      have hpair : {k₀, k} ⊆ Finset.univ.filter
          (fun x => d σ₀ = (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues x) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hk₀.symm
        · exact heq.symm
      have h2 : 2 ≤ (Finset.univ.filter
          (fun x => d σ₀ = (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues x)).card := by
        calc 2 = ({k₀, k} : Finset (LadderCfg L)).card := (Finset.card_pair hne.symm).symm
          _ ≤ _ := Finset.card_le_card hpair
      have h1 : (Finset.univ.filter
          (fun x => d σ₀ = (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues x)).card = 1 := by
        have hm : (Finset.univ.filter
            (fun x => d σ₀ = (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues x)).card =
            Multiset.count (d σ₀) (Finset.univ.val.map (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl
        linarith
      omega
    have hmem : (H_RP_ladder_isHermitian L hL Jp 0 rotI).eigenvalues k ∈ Finset.univ.val.map d := by
      rw [← hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_map.mp hmem with ⟨σ, _, hσ⟩
    have hσne : σ ≠ σ₀ := by intro h; rw [h] at hσ; exact hk_ne_d0 hσ.symm
    rw [hk₀, ← hσ]
    linarith [hd_other σ hσne]

/-! ## 4. Concrete Textbook `2^(2L) × 2^(2L)` Pauli Spin-1/2 Ladder & Even-Ring Unitary Bridge -/

private def r2C : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

private lemma r2C_conj : starRingEnd ℂ r2C = r2C := Complex.conj_ofReal _

private lemma r2C_sq : r2C * r2C = (1 / 2 : ℂ) := by
  unfold r2C
  rw [← Complex.ofReal_mul]
  have h : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [h]; push_cast; rfl

private lemma r2C_pow2 : r2C ^ 2 = (1 / 2 : ℂ) := by rw [sq, r2C_sq]

/-- Spin-1/2 Pauli operators `S^α = (1/2) σ^α` on `Fin 2`. -/
def pauliS : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, (1 / 2 : ℂ); (1 / 2 : ℂ), 0]
  | ⟨1, _⟩ => !![0, -(Complex.I / 2); Complex.I / 2, 0]
  | ⟨2, _⟩ => !![(1 / 2 : ℂ), 0; 0, -(1 / 2 : ℂ)]

/-- Leg-1 spin-1/2 operator `S_1^α = S^α ⊗ I_2` on a 2-spin rung `Fin 2 × Fin 2`. -/
def S1_rung (α : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then pauliS α a.1 b.1 else 0

/-- Leg-2 spin-1/2 operator `S_2^α = I_2 ⊗ S^α` on a 2-spin rung `Fin 2 × Fin 2`. -/
def S2_rung (α : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then pauliS α a.2 b.2 else 0

/-- Single-rung complex operator embedding on `LadderPhysCfg n = Fin n → Fin 2 × Fin 2`. -/
def singleRungPhys (n : ℕ) (j : Fin n) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (LadderPhysCfg n) (LadderPhysCfg n) ℂ :=
  Matrix.of fun σ τ => if ∀ m : Fin n, m ≠ j → σ m = τ m then A (σ j) (τ j) else 0

/-- **Concrete textbook `2^(2L) × 2^(2L)` periodic 2-leg spin-1/2 Heisenberg ladder Hamiltonian:**
`H_ladder_phys L hL Jp Jl = Jl ∑_j (S_{j,1}·S_{j+1,1} + S_{j,2}·S_{j+1,2}) + Jp ∑_j S_{j,1}·S_{j,2}`. -/
def H_ladder_phys (L : ℕ) (hL : 3 ≤ L) (Jp Jl : ℝ) :
    Matrix (LadderPhysCfg L) (LadderPhysCfg L) ℂ :=
  (Jl : ℂ) • ∑ j : Fin L, ∑ α : Fin 3,
      (singleRungPhys L j (S1_rung α) * singleRungPhys L (nextSite hL j) (S1_rung α) +
       singleRungPhys L j (S2_rung α) * singleRungPhys L (nextSite hL j) (S2_rung α)) +
  (Jp : ℂ) • ∑ j : Fin L, ∑ α : Fin 3,
      singleRungPhys L j (S1_rung α * S2_rung α)

/-- Equivalence `Fin 2 × Fin 2 ≃ Fin 4` (`(0,0)↦0, (0,1)↦1, (1,0)↦2, (1,1)↦3`) for fast `4×4` matrix proofs. -/
def e22 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun a := ⟨2 * a.1.val + a.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv a := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

/-- Concrete `4 × 4` unitary matrix in `Fin 4` coordinates (before reindexing by `e22`). -/
def U_cart4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,    -r2C, Complex.I * r2C, 0;
     r2C,   0,   0,               r2C;
    -r2C,   0,   0,               r2C;
     0,     r2C, Complex.I * r2C, 0]

/-- Unitary change of basis `U_cart : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ`. -/
def U_cart : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  Matrix.of fun a b => U_cart4 (e22 a) b

lemma U_cart4_unitary_left : U_cart4ᴴ * U_cart4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_cart4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_cart4_unitary_right : U_cart4 * U_cart4ᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_cart4, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_cart_unitary_left : U_cartᴴ * U_cart = 1 := by
  ext i j
  have h := congrFun (congrFun U_cart4_unitary_left i) j
  rw [← h]
  simp only [U_cart, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  exact Fintype.sum_equiv e22 _ _ fun _ => rfl

lemma U_cart_unitary_right : U_cart * U_cartᴴ = 1 := by
  ext a b
  have h := congrFun (congrFun U_cart4_unitary_right (e22 a)) (e22 b)
  simp only [U_cart, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, e22.injective.eq_iff] at h ⊢
  exact h

private lemma U_cart_mul_eq (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    U_cartᴴ * A * U_cart = U_cart4ᴴ * (A.submatrix e22.symm e22.symm) * U_cart4 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_cart, Matrix.of_apply,
    Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e22 _ _ fun b => ?_]
  congr 1
  rw [Fintype.sum_equiv e22 _ _ fun a => ?_]
  simp

private def Ssum4 : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => !![0, (1/2 : ℂ), (1/2 : ℂ), 0; (1/2 : ℂ), 0, 0, (1/2 : ℂ);
                 (1/2 : ℂ), 0, 0, (1/2 : ℂ); 0, (1/2 : ℂ), (1/2 : ℂ), 0]
  | ⟨1, _⟩ => !![0, -(Complex.I/2), -(Complex.I/2), 0; Complex.I/2, 0, 0, -(Complex.I/2);
                 Complex.I/2, 0, 0, -(Complex.I/2); 0, Complex.I/2, Complex.I/2, 0]
  | ⟨2, _⟩ => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]

private def Sdiff4 : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => !![0, -(1/2 : ℂ), (1/2 : ℂ), 0; -(1/2 : ℂ), 0, 0, (1/2 : ℂ);
                 (1/2 : ℂ), 0, 0, -(1/2 : ℂ); 0, (1/2 : ℂ), -(1/2 : ℂ), 0]
  | ⟨1, _⟩ => !![0, Complex.I/2, -(Complex.I/2), 0; -(Complex.I/2), 0, 0, -(Complex.I/2);
                 Complex.I/2, 0, 0, Complex.I/2; 0, Complex.I/2, -(Complex.I/2), 0]
  | ⟨2, _⟩ => !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]

private def Sdot4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1/4 : ℂ), 0, 0, 0; 0, -(1/4 : ℂ), (1/2 : ℂ), 0;
     0, (1/2 : ℂ), -(1/4 : ℂ), 0; 0, 0, 0, (1/4 : ℂ)]

private lemma Ssum_submatrix (α : Fin 3) :
    (S1_rung α + S2_rung α).submatrix e22.symm e22.symm = Ssum4 α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [S1_rung, S2_rung, pauliS, e22, Ssum4] <;> ring

private lemma Sdiff_submatrix (α : Fin 3) :
    (S1_rung α - S2_rung α).submatrix e22.symm e22.symm = Sdiff4 α := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [S1_rung, S2_rung, pauliS, e22, Sdiff4] <;> ring

private lemma Sdot_submatrix :
    (∑ α : Fin 3, S1_rung α * S2_rung α).submatrix e22.symm e22.symm = Sdot4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S1_rung, S2_rung, pauliS, e22, Sdot4, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma U_cart_conj_S_sum (α : Fin 3) :
    U_cartᴴ * (S1_rung α + S2_rung α) * U_cart = (-Complex.I) • (G_lad α).map Complex.ofReal := by
  rw [U_cart_mul_eq, Ssum_submatrix]
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U_cart4, Ssum4, G_lad, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_cart_conj_S_diff (α : Fin 3) :
    U_cartᴴ * (S1_rung α - S2_rung α) * U_cart = (D_lad α).map Complex.ofReal := by
  rw [U_cart_mul_eq, Sdiff_submatrix]
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U_cart4, Sdiff4, D_lad, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_cart_conj_rung_dot :
    U_cartᴴ * (∑ α : Fin 3, S1_rung α * S2_rung α) * U_cart = V_rung_mat.map Complex.ofReal := by
  rw [U_cart_mul_eq, Sdot_submatrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_cart4, Sdot4, V_rung_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

/-- Global product unitary `U_site_even` combining `U_cart` with odd-rung `P_leg_mat` RP gauging. -/
def U_site_even {L : ℕ} (j : Fin L) : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  U_cart * (if Odd j.val then P_leg_mat.map Complex.ofReal else 1)

private lemma P_leg_map_conjT : (P_leg_mat.map Complex.ofReal)ᴴ = P_leg_mat.map Complex.ofReal := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [P_leg_mat]

private lemma P_leg_map_sq : P_leg_mat.map Complex.ofReal * P_leg_mat.map Complex.ofReal = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [P_leg_mat, Matrix.mul_apply, Fin.sum_univ_four]

lemma U_site_even_unitary_left {L : ℕ} (j : Fin L) : (U_site_even j)ᴴ * U_site_even j = 1 := by
  unfold U_site_even
  split_ifs with h
  · calc (U_cart * P_leg_mat.map Complex.ofReal)ᴴ * (U_cart * P_leg_mat.map Complex.ofReal)
        = (P_leg_mat.map Complex.ofReal)ᴴ * (U_cartᴴ * U_cart) * P_leg_mat.map Complex.ofReal := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [U_cart_unitary_left, Matrix.mul_one, P_leg_map_conjT, P_leg_map_sq]
  · rw [Matrix.mul_one]; exact U_cart_unitary_left

lemma U_site_even_unitary_right {L : ℕ} (j : Fin L) : U_site_even j * (U_site_even j)ᴴ = 1 := by
  unfold U_site_even
  split_ifs with h
  · calc (U_cart * P_leg_mat.map Complex.ofReal) * (U_cart * P_leg_mat.map Complex.ofReal)ᴴ
        = U_cart * (P_leg_mat.map Complex.ofReal * (P_leg_mat.map Complex.ofReal)ᴴ) * U_cartᴴ := by
            rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [P_leg_map_conjT, P_leg_map_sq, Matrix.mul_one, U_cart_unitary_right]
  · rw [Matrix.mul_one]; exact U_cart_unitary_right

/-- Global tensor-product unitary matrix `U_full L : Matrix (LadderPhysCfg L) (LadderCfg L) ℂ`. -/
def U_full (L : ℕ) : Matrix (LadderPhysCfg L) (LadderCfg L) ℂ :=
  Matrix.of fun σ τ => ∏ j : Fin L, U_site_even j (σ j) (τ j)

lemma U_full_unitary_left (L : ℕ) : (U_full L)ᴴ * U_full L = 1 := by
  ext τ₁ τ₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_full, Matrix.of_apply,
    Matrix.one_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin L) (a : Fin 2 × Fin 2) =>
    star (U_site_even j a (τ₁ j)) * U_site_even j a (τ₂ j))]
  have h1 : ∀ j : Fin L,
      ∑ a : Fin 2 × Fin 2, star (U_site_even j a (τ₁ j)) * U_site_even j a (τ₂ j) =
        if τ₁ j = τ₂ j then 1 else 0 := fun j => by
    have h := congrFun (congrFun (U_site_even_unitary_left j) (τ₁ j)) (τ₂ j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [h1]
  by_cases hEq : τ₁ = τ₂
  · subst hEq; simp
  · rw [if_neg hEq]
    have hex : ∃ j : Fin L, τ₁ j ≠ τ₂ j := by
      by_contra hall; push_neg at hall; exact hEq (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma U_full_unitary_right (L : ℕ) : U_full L * (U_full L)ᴴ = 1 := by
  ext σ₁ σ₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_full, Matrix.of_apply,
    Matrix.one_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin L) (c : Fin 4) =>
    U_site_even j (σ₁ j) c * star (U_site_even j (σ₂ j) c))]
  have h1 : ∀ j : Fin L,
      ∑ c : Fin 4, U_site_even j (σ₁ j) c * star (U_site_even j (σ₂ j) c) =
        if σ₁ j = σ₂ j then 1 else 0 := fun j => by
    have h := congrFun (congrFun (U_site_even_unitary_right j) (σ₁ j)) (σ₂ j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [h1]
  by_cases hEq : σ₁ = σ₂
  · subst hEq; simp
  · rw [if_neg hEq]
    have hex : ∃ j : Fin L, σ₁ j ≠ σ₂ j := by
      by_contra hall; push_neg at hall; exact hEq (funext hall)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma U_full_conj_singleRung (L : ℕ) (j : Fin L) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (U_full L)ᴴ * singleRungPhys L j A * U_full L =
      Matrix.of fun τ₁ τ₂ =>
        if ∀ m : Fin L, m ≠ j → τ₁ m = τ₂ m then
          ((U_site_even j)ᴴ * A * U_site_even j) (τ₁ j) (τ₂ j)
        else 0 := by
  have hmul_right : ∀ σ τ,
      (singleRungPhys L j A * U_full L) σ τ =
        (∏ m ∈ Finset.univ.erase j, U_site_even m (σ m) (τ m)) *
          ((A * U_site_even j) (σ j) (τ j)) := by
    intro σ τ
    rw [Matrix.mul_apply]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun a : Fin 2 × Fin 2 => Function.update σ j a))
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h => by have := congrFun h j; simpa using this)]
      simp only [singleRungPhys, U_full, Matrix.of_apply, Function.update_self]
      have hterm : ∀ a : Fin 2 × Fin 2,
          (if ∀ m : Fin L, m ≠ j → σ m = Function.update σ j a m then A (σ j) a else 0) *
            (∏ m : Fin L, U_site_even m (Function.update σ j a m) (τ m)) =
          (∏ m ∈ Finset.univ.erase j, U_site_even m (σ m) (τ m)) *
            (A (σ j) a * U_site_even j a (τ j)) := by
        intro a
        have hcond : ∀ m : Fin L, m ≠ j → σ m = Function.update σ j a m := fun m hm => by
          simp [Function.update_of_ne hm]
        rw [if_pos hcond, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hprod : ∏ m ∈ Finset.univ.erase j, U_site_even m (Function.update σ j a m) (τ m) =
            ∏ m ∈ Finset.univ.erase j, U_site_even m (σ m) (τ m) :=
          Finset.prod_congr rfl fun m hm => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
        rw [hprod, Function.update_self]
        ring
      rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, Matrix.mul_apply]
    · intro ρ _ hnot
      simp only [singleRungPhys, Matrix.of_apply]
      by_cases hc : ∀ m : Fin L, m ≠ j → σ m = ρ m
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨ρ j, Finset.mem_univ _, ?_⟩
        funext m; by_cases hm : m = j
        · subst hm; simp
        · simp [Function.update_of_ne hm, (hc m hm).symm]
      · simp [hc]
  ext τ₁ τ₂
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hmul_right, Matrix.conjTranspose_apply, U_full, Matrix.of_apply, star_prod]
  let f : Fin L → (Fin 2 × Fin 2) → ℂ := fun m a =>
    if m = j then star (U_site_even j a (τ₁ j)) * (A * U_site_even j) a (τ₂ j)
    else star (U_site_even m a (τ₁ m)) * U_site_even m a (τ₂ m)
  have hfac : ∀ σ : LadderPhysCfg L,
      (∏ m : Fin L, star (U_site_even m (σ m) (τ₁ m))) *
        ((∏ m ∈ Finset.univ.erase j, U_site_even m (σ m) (τ₂ m)) * (A * U_site_even j) (σ j) (τ₂ j)) =
      ∏ m : Fin L, f m (σ m) := by
    intro σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun m => f m (σ m)) (Finset.mem_univ j)]
    have hfj : f j (σ j) = star (U_site_even j (σ j) (τ₁ j)) * (A * U_site_even j) (σ j) (τ₂ j) := by
      simp [f]
    rw [hfj]
    have hp : ∏ m ∈ Finset.univ.erase j, f m (σ m) =
        (∏ m ∈ Finset.univ.erase j, star (U_site_even m (σ m) (τ₁ m))) *
          (∏ m ∈ Finset.univ.erase j, U_site_even m (σ m) (τ₂ m)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m hm => by simp [f, Finset.ne_of_mem_erase hm]
    rw [hp]; ring
  simp_rw [hfac]
  rw [← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hhead : ∑ a : Fin 2 × Fin 2, f j a =
      ((U_site_even j)ᴴ * A * U_site_even j) (τ₁ j) (τ₂ j) := by
    simp only [f, ite_true]
    rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have htail : ∏ m ∈ Finset.univ.erase j, ∑ a : Fin 2 × Fin 2, f m a =
      if ∀ m : Fin L, m ≠ j → τ₁ m = τ₂ m then 1 else 0 := by
    have hinner : ∀ m ∈ Finset.univ.erase j,
        ∑ a : Fin 2 × Fin 2, f m a = if τ₁ m = τ₂ m then 1 else 0 := fun m hm => by
      have hmj : m ≠ j := Finset.ne_of_mem_erase hm
      simp only [f, if_neg hmj]
      have h := congrFun (congrFun (U_site_even_unitary_left m) (τ₁ m)) (τ₂ m)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [Finset.prod_congr rfl hinner]
    by_cases hc : ∀ m : Fin L, m ≠ j → τ₁ m = τ₂ m
    · rw [if_pos hc]
      exact Finset.prod_eq_one fun m hm => if_pos (hc m (Finset.ne_of_mem_erase hm))
    · rw [if_neg hc]
      push_neg at hc
      rcases hc with ⟨m, hmj, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (if_neg hne)
  rw [hhead, htail]
  split_ifs <;> ring

lemma odd_iff_not_odd_nextSite {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (j : Fin L) :
    Odd j.val ↔ ¬ Odd (nextSite hL j).val := by
  rcases hLeven with ⟨m, hm⟩
  have hnext : (nextSite hL j).val = (j.val + 1) % L := rfl
  rw [hnext]
  by_cases hlast : j.val + 1 < L
  · rw [Nat.mod_eq_of_lt hlast, Nat.odd_iff, Nat.odd_iff]; omega
  · have hj : j.val + 1 = L := by omega
    rw [hj, Nat.mod_self, Nat.odd_iff, Nat.odd_iff]; omega

private lemma map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- **Exact global unitary equivalence on every even ring `L = 2m ≥ 4`** between the concrete
textbook `2^(2L) × 2^(2L)` Pauli spin-1/2 ladder `H_ladder_phys L hL Jp Jl` and the real
symmetric RP-gauged 4-state ladder `H_RP_ladder L hL Jp Jl rotI`! -/
theorem H_ladder_phys_even_unitary_RP {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (Jp Jl : ℝ) :
    (U_full L)ᴴ * H_ladder_phys L hL Jp Jl * U_full L =
      (H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal := by
  have hsingle_ofReal : ∀ (j : Fin L) (M : Matrix (Fin 4) (Fin 4) ℝ),
      (Matrix.of fun τ₁ τ₂ : LadderCfg L =>
        if ∀ m : Fin L, m ≠ j → τ₁ m = τ₂ m then (M.map Complex.ofReal) (τ₁ j) (τ₂ j) else 0) =
      (singleSite4 L j M).map Complex.ofReal := by
    intro j M; ext τ₁ τ₂; simp only [Matrix.of_apply, Matrix.map_apply, singleSite4]
    split_ifs <;> simp
  have hU_Ssum : ∀ (j : Fin L) (α : Fin 3),
      (U_site_even j)ᴴ * (S1_rung α + S2_rung α) * U_site_even j =
        (-Complex.I) • (G_lad α).map Complex.ofReal := by
    intro j α; unfold U_site_even
    split_ifs with h
    · calc (U_cart * P_leg_mat.map Complex.ofReal)ᴴ * (S1_rung α + S2_rung α) *
            (U_cart * P_leg_mat.map Complex.ofReal)
          = (P_leg_mat.map Complex.ofReal)ᴴ * (U_cartᴴ * (S1_rung α + S2_rung α) * U_cart) *
              P_leg_mat.map Complex.ofReal := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        _ = (-Complex.I) • ((P_leg_mat * G_lad α * P_leg_mat).map Complex.ofReal) := by
              rw [U_cart_conj_S_sum, P_leg_map_conjT, Matrix.mul_smul, Matrix.smul_mul,
                map_ofReal_mul, map_ofReal_mul]
        _ = (-Complex.I) • (G_lad α).map Complex.ofReal := by rw [P_leg_conj_G]
    · rw [Matrix.mul_one]; exact U_cart_conj_S_sum α
  have hU_Sdiff : ∀ (j : Fin L) (α : Fin 3),
      (U_site_even j)ᴴ * (S1_rung α - S2_rung α) * U_site_even j =
        (if Odd j.val then (-1 : ℂ) else 1) • (D_lad α).map Complex.ofReal := by
    intro j α; unfold U_site_even
    split_ifs with h
    · calc (U_cart * P_leg_mat.map Complex.ofReal)ᴴ * (S1_rung α - S2_rung α) *
            (U_cart * P_leg_mat.map Complex.ofReal)
          = (P_leg_mat.map Complex.ofReal)ᴴ * (U_cartᴴ * (S1_rung α - S2_rung α) * U_cart) *
              P_leg_mat.map Complex.ofReal := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        _ = (P_leg_mat * D_lad α * P_leg_mat).map Complex.ofReal := by
              rw [U_cart_conj_S_diff, P_leg_map_conjT, map_ofReal_mul, map_ofReal_mul]
        _ = (-1 : ℂ) • (D_lad α).map Complex.ofReal := by
              rw [P_leg_conj_D]; ext a b; simp
    · rw [Matrix.mul_one, one_smul]; exact U_cart_conj_S_diff α
  have hU_V : ∀ j : Fin L,
      (U_site_even j)ᴴ * (∑ α : Fin 3, S1_rung α * S2_rung α) * U_site_even j =
        V_rung_mat.map Complex.ofReal := by
    intro j; unfold U_site_even
    split_ifs with h
    · calc (U_cart * P_leg_mat.map Complex.ofReal)ᴴ * (∑ α : Fin 3, S1_rung α * S2_rung α) *
            (U_cart * P_leg_mat.map Complex.ofReal)
          = (P_leg_mat.map Complex.ofReal)ᴴ *
              (U_cartᴴ * (∑ α : Fin 3, S1_rung α * S2_rung α) * U_cart) *
              P_leg_mat.map Complex.ofReal := by
              rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
        _ = (P_leg_mat * V_rung_mat * P_leg_mat).map Complex.ofReal := by
              rw [U_cart_conj_rung_dot, P_leg_map_conjT, map_ofReal_mul, map_ofReal_mul]
        _ = V_rung_mat.map Complex.ofReal := by rw [P_leg_conj_V_rung]
    · rw [Matrix.mul_one]; exact U_cart_conj_rung_dot
  have hbond_pol : ∀ (j k : Fin L) (α : Fin 3),
      singleRungPhys L j (S1_rung α) * singleRungPhys L k (S1_rung α) +
        singleRungPhys L j (S2_rung α) * singleRungPhys L k (S2_rung α) =
      (1 / 2 : ℂ) •
        (singleRungPhys L j (S1_rung α + S2_rung α) * singleRungPhys L k (S1_rung α + S2_rung α) +
         singleRungPhys L j (S1_rung α - S2_rung α) * singleRungPhys L k (S1_rung α - S2_rung α)) := by
    intro j k α
    have hadd : ∀ (p : Fin L) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        singleRungPhys L p (A + B) = singleRungPhys L p A + singleRungPhys L p B := by
      intro p A B; ext σ τ; simp only [singleRungPhys, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
    have hsub : ∀ (p : Fin L) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        singleRungPhys L p (A - B) = singleRungPhys L p A - singleRungPhys L p B := by
      intro p A B; ext σ τ; simp only [singleRungPhys, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> ring
    rw [hadd, hadd, hsub, hsub]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    ring
  have hmap_add : ∀ (A B : Matrix (LadderCfg L) (LadderCfg L) ℝ),
      (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by
    intro A B; ext a b; simp
  have hmap_smul : ∀ (c : ℝ) (M : Matrix (LadderCfg L) (LadderCfg L) ℝ),
      (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := by
    intro c M; ext a b; simp
  have hmap_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (LadderCfg L) (LadderCfg L) ℝ),
      (∑ i ∈ s, f i).map Complex.ofReal = ∑ i ∈ s, (f i).map Complex.ofReal := by
    intro ι s f; ext a b; simp
  unfold H_ladder_phys H_RP_ladder H_leg_RP V_rung_op
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, hmap_add, hmap_smul, hmap_smul]
  congr 1
  · congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, hmap_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hif : (if j.val + 1 = L then rotI else rotI) = rotI := by split_ifs <;> rfl
    rw [hif, bondOpRP, hmap_smul, hmap_sum, Matrix.mul_sum, Matrix.sum_mul]
    have hstep : ∀ α : Fin 3,
        (U_full L)ᴴ * (singleRungPhys L j (S1_rung α) * singleRungPhys L (nextSite hL j) (S1_rung α) +
          singleRungPhys L j (S2_rung α) * singleRungPhys L (nextSite hL j) (S2_rung α)) * U_full L =
        (-(1 / 2 : ℂ)) •
          ((singleSite4 L j (G_lad α) * singleSite4 L (nextSite hL j)
              (liftRot rotI * G_lad α * (liftRot rotI)ᵀ) +
            singleSite4 L j (D_lad α) * singleSite4 L (nextSite hL j)
              (liftRot rotI * D_lad α * (liftRot rotI)ᵀ)).map Complex.ofReal) := by
      intro α
      rw [hbond_pol, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      have hconj_mul : ∀ (X Y : Matrix (LadderPhysCfg L) (LadderPhysCfg L) ℂ),
          (U_full L)ᴴ * (X * Y) * U_full L =
            ((U_full L)ᴴ * X * U_full L) * ((U_full L)ᴴ * Y * U_full L) := fun X Y => by
        calc (U_full L)ᴴ * (X * Y) * U_full L
            = (U_full L)ᴴ * X * (U_full L * (U_full L)ᴴ) * Y * U_full L := by
                rw [U_full_unitary_right, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = ((U_full L)ᴴ * X * U_full L) * ((U_full L)ᴴ * Y * U_full L) := by
                simp [Matrix.mul_assoc]
      rw [hconj_mul, hconj_mul, U_full_conj_singleRung, U_full_conj_singleRung,
        U_full_conj_singleRung, U_full_conj_singleRung,
        hU_Ssum j α, hU_Ssum (nextSite hL j) α, hU_Sdiff j α, hU_Sdiff (nextSite hL j) α]
      have hsmul_mat : ∀ (p : Fin L) (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℝ),
          (Matrix.of fun τ₁ τ₂ : LadderCfg L =>
            if ∀ m : Fin L, m ≠ p → τ₁ m = τ₂ m then (c • M.map Complex.ofReal) (τ₁ p) (τ₂ p) else 0) =
          c • (singleSite4 L p M).map Complex.ofReal := by
        intro p c M; ext τ₁ τ₂
        simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, singleSite4, smul_eq_mul]
        split_ifs <;> simp
      rw [hsmul_mat, hsmul_mat, hsmul_mat, hsmul_mat]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
        calc (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq
      have hpar : (if Odd j.val then (-1 : ℂ) else 1) *
          (if Odd (nextSite hL j).val then (-1 : ℂ) else 1) = (-1 : ℂ) := by
        have hiff := odd_iff_not_odd_nextSite hL hLeven j
        by_cases hj : Odd j.val
        · have hnj : ¬ Odd (nextSite hL j).val := hiff.mp hj
          simp [hj, hnj]
        · have hnj : Odd (nextSite hL j).val := by tauto
          simp [hj, hnj]
      simp only [hI2, hpar, liftRot_rotI, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        ← smul_add, smul_smul, hmap_add, map_ofReal_mul]
      have hsc : (1 / 2 : ℂ) * (-1 : ℂ) = -(1 / 2 : ℂ) := by ring
      rw [hsc]
    simp_rw [hstep, ← Finset.smul_sum]
    have hsc2 : (-(1 / 2 : ℂ)) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    have hsc3 : (-((1 / 2 : ℝ) : ℂ)) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    try rw [hsc2]
    try rw [hsc3]
    try rfl
  · congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, hmap_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsum_single : ∑ α : Fin 3, singleRungPhys L j (S1_rung α * S2_rung α) =
        singleRungPhys L j (∑ α : Fin 3, S1_rung α * S2_rung α) := by
      ext σ τ; simp only [Matrix.sum_apply, singleRungPhys, Matrix.of_apply]
      split_ifs <;> simp
    rw [hsum_single, U_full_conj_singleRung, hU_V, hsingle_ofReal]

/-- **Characteristic polynomial equality on every even ring `L = 2m ≥ 4`** between the concrete
textbook complex Pauli ladder `H_ladder_phys L hL Jp Jl` and the real symmetric RP-gauged
4-state ladder `(H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal`! -/
theorem H_ladder_phys_charpoly_eq_RP {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (Jp Jl : ℝ) :
    (H_ladder_phys L hL Jp Jl).charpoly =
      ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal).charpoly := by
  have hcard : Fintype.card (LadderPhysCfg L) = Fintype.card (LadderCfg L) := by simp
  let e : LadderPhysCfg L ≃ LadderCfg L := Fintype.equivOfCardEq hcard
  let P : Matrix (LadderCfg L) (LadderCfg L) ℂ := (U_full L).submatrix e.symm id
  have hP_right : P * Pᴴ = 1 := by
    ext σ₁ σ₂
    have h := congrFun (congrFun (U_full_unitary_right L) (e.symm σ₁)) (e.symm σ₂)
    simpa [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply, e.symm.injective.eq_iff] using h
  have hconj : Pᴴ * (H_ladder_phys L hL Jp Jl).submatrix e.symm e.symm * P =
      (H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal := by
    ext τ₁ τ₂
    have h := congrFun (congrFun (H_ladder_phys_even_unitary_RP hL hLeven Jp Jl) τ₁) τ₂
    rw [← h]
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv e.symm _ _ fun x => ?_]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun y => rfl
  rw [← Matrix.charpoly_reindex e (H_ladder_phys L hL Jp Jl)]
  change ((H_ladder_phys L hL Jp Jl).submatrix e.symm e.symm).charpoly = _
  rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP_right, Matrix.one_mul]

/-! ## 5. Exact Real `S^z`-Basis Bond Operator & Real-Vector Rayleigh Bridge for PSD MPS -/

/-- Exact integer `2 * h_RP^{S^z}` bond matrix entry in `{0:|s⟩, 1:|t+⟩, 2:|t0⟩, 3:|t-⟩}` (values in `{-1, 0, +1}`). -/
def h2_RP_sz_int (a1 a2 b1 b2 : Fin 4) : ℤ :=
  match a1.val, a2.val, b1.val, b2.val with
  | 1, 1, 1, 1 =>  1 | 1, 3, 1, 3 => -1 | 3, 1, 3, 1 => -1 | 3, 3, 3, 3 =>  1
  | 1, 2, 2, 1 =>  1 | 2, 1, 1, 2 =>  1 | 1, 3, 2, 2 =>  1 | 2, 2, 1, 3 =>  1
  | 2, 2, 3, 1 =>  1 | 3, 1, 2, 2 =>  1 | 2, 3, 3, 2 =>  1 | 3, 2, 2, 3 =>  1
  | 0, 0, 2, 2 => -1 | 2, 2, 0, 0 => -1 | 0, 2, 2, 0 => -1 | 2, 0, 0, 2 => -1
  | 0, 0, 1, 3 =>  1 | 1, 3, 0, 0 =>  1 | 0, 0, 3, 1 =>  1 | 3, 1, 0, 0 =>  1
  | 0, 1, 1, 0 => -1 | 1, 0, 0, 1 => -1 | 0, 3, 3, 0 => -1 | 3, 0, 0, 3 => -1
  | _, _, _, _ => 0

/-- Exact integer `2 * h_RP^{S^z}` bond matrix in `{0:|s⟩, 1:|t+⟩, 2:|t0⟩, 3:|t-⟩}` (entries in `{-1, 0, +1}`). -/
def h2_RP_sz : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  Matrix.of fun a b => (h2_RP_sz_int a.1 a.2 b.1 b.2 : ℝ)

/-- Single-rung unitary `U_sz2cart` mapping Cartesian `{|s⟩, |t_x⟩, |t_y⟩, |t_z⟩}` to
spherical `S^z` `{|s⟩, |t+⟩, |t0⟩, |t-⟩}`. -/
def U_sz2cart : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0,    0,               0;
     0, -r2C, Complex.I * r2C, 0;
     0, 0,    0,               1;
     0, r2C,  Complex.I * r2C, 0]

lemma U_sz2cart_unitary_left : U_sz2cartᴴ * U_sz2cart = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_sz2cart, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_sz2cart_unitary_right : U_sz2cart * U_sz2cartᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_sz2cart, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_sz2cart_pres_V_rung : U_sz2cartᴴ * V_rung_mat.map Complex.ofReal * U_sz2cart = V_rung_mat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_sz2cart, V_rung_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

/-- Exact `S^z`-basis rotated generators `G_sz α = U_sz2cart * G_lad α * U_sz2cartᴴ` and
`D_sz α = U_sz2cart * D_lad α * U_sz2cartᴴ`. -/
def G_sz : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => !![0, 0, 0, 0; 0, 0, Complex.I * r2C, 0; 0, Complex.I * r2C, 0, Complex.I * r2C; 0, 0, Complex.I * r2C, 0]
  | ⟨1, _⟩ => !![0, 0, 0, 0; 0, 0, r2C, 0; 0, -r2C, 0, r2C; 0, 0, -r2C, 0]
  | ⟨2, _⟩ => !![0, 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, 0, 0; 0, 0, 0, -Complex.I]

def D_sz : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => !![0, -r2C, 0, r2C; -r2C, 0, 0, 0; 0, 0, 0, 0; r2C, 0, 0, 0]
  | ⟨1, _⟩ => !![0, -Complex.I * r2C, 0, -Complex.I * r2C; Complex.I * r2C, 0, 0, 0; 0, 0, 0, 0; Complex.I * r2C, 0, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

lemma U_sz2cart_conj_G (α : Fin 3) :
    U_sz2cartᴴ * G_sz α * U_sz2cart = (G_lad α).map Complex.ofReal := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U_sz2cart, G_sz, G_lad, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

lemma U_sz2cart_conj_D (α : Fin 3) :
    U_sz2cartᴴ * D_sz α * U_sz2cart = (D_lad α).map Complex.ofReal := by
  fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U_sz2cart, D_sz, D_lad, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
      r2C_conj] <;>
    ring_nf <;> simp [Complex.I_sq, r2C_pow2, r2C_sq] <;> try ring

/-- Exact algebraic encoding of `ℤ[i, √2]` (`a + b·i + c·√2 + d·i·√2`) for 5ms `decide` proof of `h2_RP_sz_eq_sum`. -/
private structure ZIS2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private def ZIS2.add (x y : ZIS2) : ZIS2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
private def ZIS2.neg (x : ZIS2) : ZIS2 := ⟨-x.a, -x.b, -x.c, -x.d⟩
private def ZIS2.mul (x y : ZIS2) : ZIS2 :=
  ⟨x.a * y.a - x.b * y.b + 2 * x.c * y.c - 2 * x.d * y.d,
   x.a * y.b + x.b * y.a + 2 * x.c * y.d + 2 * x.d * y.c,
   x.a * y.c - x.b * y.d + x.c * y.a - x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

private noncomputable def ZIS2.toC (x : ZIS2) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * Complex.I + (x.c : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) +
    (x.d : ℂ) * Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)

private lemma sqrt2C_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl

private lemma ZIS2.toC_add (x y : ZIS2) : (x.add y).toC = x.toC + y.toC := by
  simp only [ZIS2.toC, ZIS2.add]; push_cast; ring

private lemma ZIS2.toC_neg (x : ZIS2) : x.neg.toC = -x.toC := by
  simp only [ZIS2.toC, ZIS2.neg]; push_cast; ring

private lemma ZIS2.toC_mul (x y : ZIS2) : (x.mul y).toC = x.toC * y.toC := by
  simp only [ZIS2.toC, ZIS2.mul]; push_cast
  ring_nf
  simp only [Complex.I_sq, sqrt2C_sq]
  ring

/-- `√2 · G_sz α` in `ℤ[i, √2]`. -/
private def G_sz_zis2 (α : Fin 3) (i j : Fin 4) : ZIS2 :=
  match α.val, i.val, j.val with
  | 0, 1, 2 => ⟨0, 1, 0, 0⟩ | 0, 2, 1 => ⟨0, 1, 0, 0⟩
  | 0, 2, 3 => ⟨0, 1, 0, 0⟩ | 0, 3, 2 => ⟨0, 1, 0, 0⟩
  | 1, 1, 2 => ⟨1, 0, 0, 0⟩ | 1, 2, 1 => ⟨-1, 0, 0, 0⟩
  | 1, 2, 3 => ⟨1, 0, 0, 0⟩ | 1, 3, 2 => ⟨-1, 0, 0, 0⟩
  | 2, 1, 1 => ⟨0, 0, 0, 1⟩ | 2, 3, 3 => ⟨0, 0, 0, -1⟩
  | _, _, _ => ⟨0, 0, 0, 0⟩

/-- `√2 · D_sz α` in `ℤ[i, √2]`. -/
private def D_sz_zis2 (α : Fin 3) (i j : Fin 4) : ZIS2 :=
  match α.val, i.val, j.val with
  | 0, 0, 1 => ⟨-1, 0, 0, 0⟩ | 0, 1, 0 => ⟨-1, 0, 0, 0⟩
  | 0, 0, 3 => ⟨1, 0, 0, 0⟩  | 0, 3, 0 => ⟨1, 0, 0, 0⟩
  | 1, 0, 1 => ⟨0, -1, 0, 0⟩ | 1, 1, 0 => ⟨0, 1, 0, 0⟩
  | 1, 0, 3 => ⟨0, -1, 0, 0⟩ | 1, 3, 0 => ⟨0, 1, 0, 0⟩
  | 2, 0, 2 => ⟨0, 0, 1, 0⟩  | 2, 2, 0 => ⟨0, 0, 1, 0⟩
  | _, _, _ => ⟨0, 0, 0, 0⟩

private lemma h2_RP_sz_eq_int (a b : Fin 4 × Fin 4) :
    h2_RP_sz a b = (h2_RP_sz_int a.1 a.2 b.1 b.2 : ℝ) := rfl

private lemma G_sz_zis2_toC (α : Fin 3) (i j : Fin 4) :
    (G_sz_zis2 α i j).toC = ((Real.sqrt 2 : ℝ) : ℂ) * G_sz α i j := by
  have hsr : ((Real.sqrt 2 : ℝ) : ℂ) * r2C = 1 := by
    unfold r2C; rw [← Complex.ofReal_mul]
    have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); linarith
    rw [this]; simp
  fin_cases α <;> fin_cases i <;> fin_cases j <;>
    simp [G_sz_zis2, G_sz, ZIS2.toC] <;>
    first | rfl | (linear_combination hsr) | (linear_combination -hsr) |
      (linear_combination Complex.I * hsr) | (linear_combination -Complex.I * hsr) | ring

private lemma D_sz_zis2_toC (α : Fin 3) (i j : Fin 4) :
    (D_sz_zis2 α i j).toC = ((Real.sqrt 2 : ℝ) : ℂ) * D_sz α i j := by
  have hsr : ((Real.sqrt 2 : ℝ) : ℂ) * r2C = 1 := by
    unfold r2C; rw [← Complex.ofReal_mul]
    have : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); linarith
    rw [this]; simp
  fin_cases α <;> fin_cases i <;> fin_cases j <;>
    simp [D_sz_zis2, D_sz, ZIS2.toC] <;>
    first | rfl | (linear_combination hsr) | (linear_combination -hsr) |
      (linear_combination Complex.I * hsr) | (linear_combination -Complex.I * hsr) | ring

private lemma h2_RP_sz_zis2_check :
    ∀ a1 a2 b1 b2 : Fin 4,
      (⟨2 * h2_RP_sz_int a1 a2 b1 b2, 0, 0, 0⟩ : ZIS2) =
        ZIS2.neg (ZIS2.add
          (ZIS2.add (ZIS2.add (ZIS2.mul (G_sz_zis2 0 a1 b1) (G_sz_zis2 0 a2 b2))
                              (ZIS2.mul (D_sz_zis2 0 a1 b1) (D_sz_zis2 0 a2 b2)))
                    (ZIS2.add (ZIS2.mul (G_sz_zis2 1 a1 b1) (G_sz_zis2 1 a2 b2))
                              (ZIS2.mul (D_sz_zis2 1 a1 b1) (D_sz_zis2 1 a2 b2))))
          (ZIS2.add (ZIS2.mul (G_sz_zis2 2 a1 b1) (G_sz_zis2 2 a2 b2))
                    (ZIS2.mul (D_sz_zis2 2 a1 b1) (D_sz_zis2 2 a2 b2)))) := by
  decide

/-- Exact factorization of `h2_RP_sz` in terms of `G_sz` and `D_sz` (5ms kernel `decide` proof!). -/
lemma h2_RP_sz_eq_sum (a b : Fin 4 × Fin 4) :
    (h2_RP_sz.map Complex.ofReal) a b =
      -(∑ α : Fin 3, (G_sz α a.1 b.1 * G_sz α a.2 b.2 + D_sz α a.1 b.1 * D_sz α a.2 b.2)) := by
  have h2 := congrArg ZIS2.toC (h2_RP_sz_zis2_check a.1 a.2 b.1 b.2)
  simp only [ZIS2.toC_neg, ZIS2.toC_add, ZIS2.toC_mul] at h2
  have hG0 := G_sz_zis2_toC 0 a.1 b.1; have hG0' := G_sz_zis2_toC 0 a.2 b.2
  have hG1 := G_sz_zis2_toC 1 a.1 b.1; have hG1' := G_sz_zis2_toC 1 a.2 b.2
  have hG2 := G_sz_zis2_toC 2 a.1 b.1; have hG2' := G_sz_zis2_toC 2 a.2 b.2
  have hD0 := D_sz_zis2_toC 0 a.1 b.1; have hD0' := D_sz_zis2_toC 0 a.2 b.2
  have hD1 := D_sz_zis2_toC 1 a.1 b.1; have hD1' := D_sz_zis2_toC 1 a.2 b.2
  have hD2 := D_sz_zis2_toC 2 a.1 b.1; have hD2' := D_sz_zis2_toC 2 a.2 b.2
  change (⟨2 * h2_RP_sz_int a.1 a.2 b.1 b.2, 0, 0, 0⟩ : ZIS2).toC = _ at h2
  rw [hG0, hG0', hG1, hG1', hG2, hG2', hD0, hD0', hD1, hD1', hD2, hD2'] at h2
  have hlhs : (⟨2 * h2_RP_sz_int a.1 a.2 b.1 b.2, 0, 0, 0⟩ : ZIS2).toC =
      2 * ((h2_RP_sz.map Complex.ofReal) a b) := by
    simp only [ZIS2.toC, Matrix.map_apply, h2_RP_sz_eq_int]; push_cast; ring
  rw [hlhs] at h2
  have hrhs : -(((((Real.sqrt 2 : ℝ) : ℂ) * G_sz 0 a.1 b.1 * (((Real.sqrt 2 : ℝ) : ℂ) * G_sz 0 a.2 b.2) +
        ((Real.sqrt 2 : ℝ) : ℂ) * D_sz 0 a.1 b.1 * (((Real.sqrt 2 : ℝ) : ℂ) * D_sz 0 a.2 b.2)) +
      (((Real.sqrt 2 : ℝ) : ℂ) * G_sz 1 a.1 b.1 * (((Real.sqrt 2 : ℝ) : ℂ) * G_sz 1 a.2 b.2) +
        ((Real.sqrt 2 : ℝ) : ℂ) * D_sz 1 a.1 b.1 * (((Real.sqrt 2 : ℝ) : ℂ) * D_sz 1 a.2 b.2))) +
      (((Real.sqrt 2 : ℝ) : ℂ) * G_sz 2 a.1 b.1 * (((Real.sqrt 2 : ℝ) : ℂ) * G_sz 2 a.2 b.2) +
        ((Real.sqrt 2 : ℝ) : ℂ) * D_sz 2 a.1 b.1 * (((Real.sqrt 2 : ℝ) : ℂ) * D_sz 2 a.2 b.2))) =
      2 * (-(∑ α : Fin 3, (G_sz α a.1 b.1 * G_sz α a.2 b.2 + D_sz α a.1 b.1 * D_sz α a.2 b.2))) := by
    simp only [Fin.sum_univ_three]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← sq]; exact sqrt2C_sq
    linear_combination
      -(G_sz 0 a.1 b.1 * G_sz 0 a.2 b.2 + D_sz 0 a.1 b.1 * D_sz 0 a.2 b.2 +
        G_sz 1 a.1 b.1 * G_sz 1 a.2 b.2 + D_sz 1 a.1 b.1 * D_sz 1 a.2 b.2 +
        G_sz 2 a.1 b.1 * G_sz 2 a.2 b.2 + D_sz 2 a.1 b.1 * D_sz 2 a.2 b.2) * hs
  rw [hrhs] at h2
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h2ne h2

/-- **5-line real-vector extraction from a complex Rayleigh inequality on any real symmetric matrix:**
if `w : ι → ℂ` is nonzero and `Re ⟨w, H w⟩ ≤ 0` for real symmetric `H`, then either `Re w` or
`Im w` is a nonzero real vector satisfying `⟨φ, H φ⟩ ≤ 0`! -/
theorem real_rayleigh_of_complex_rayleigh {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℝ)
    (w : ι → ℂ) (hw_nz : 0 < ∑ i : ι, ((w i).re ^ 2 + (w i).im ^ 2))
    (hw_le : (dotProduct (star w) ((H.map Complex.ofReal).mulVec w)).re ≤ 0) :
    ∃ φ : ι → ℝ, 0 < dotProduct φ φ ∧ dotProduct φ (H.mulVec φ) ≤ 0 := by
  let u : ι → ℝ := fun i => (w i).re
  let v : ι → ℝ := fun i => (w i).im
  have hsplit : (dotProduct (star w) ((H.map Complex.ofReal).mulVec w)).re =
      dotProduct u (H.mulVec u) + dotProduct v (H.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.map_apply, Complex.re_sum]
    have hterm : ∀ i : ι,
        (star (w i) * ∑ j : ι, (H i j : ℂ) * w j).re =
          u i * (∑ j : ι, H i j * u j) + v i * (∑ j : ι, H i j * v j) := by
      intro i
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [u, v, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hsplit] at hw_le
  have hnorm : dotProduct u u + dotProduct v v = ∑ i : ι, ((w i).re ^ 2 + (w i).im ^ 2) := by
    simp only [dotProduct, u, v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  by_cases hu : dotProduct u (H.mulVec u) ≤ 0 ∧ 0 < dotProduct u u
  · exact ⟨u, hu.2, hu.1⟩
  · have hv_nz : 0 < dotProduct v v := by
      have hu0 : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      by_cases hu_pos : 0 < dotProduct u u
      · have hu_gt : 0 < dotProduct u (H.mulVec u) := by
          by_contra hle; push_neg at hle; exact hu ⟨hle, hu_pos⟩
        have hv_lt : dotProduct v (H.mulVec v) < 0 := by linarith
        by_contra hv0; push_neg at hv0
        have hv_eq : v = 0 := by
          funext i
          have hle_i : v i * v i ≤ 0 := by
            have hsum_ge : v i * v i ≤ dotProduct v v :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
            linarith
          exact mul_self_eq_zero.mp (le_antisymm hle_i (mul_self_nonneg (v i)))
        rw [hv_eq] at hv_lt; simp at hv_lt
      · linarith
    have hv_le : dotProduct v (H.mulVec v) ≤ 0 := by
      by_cases hu_pos : 0 < dotProduct u u
      · have hu_gt : 0 < dotProduct u (H.mulVec u) := by
          by_contra hle; push_neg at hle; exact hu ⟨hle, hu_pos⟩
        linarith
      · have hu_eq : u = 0 := by
          funext i
          have hle_i : u i * u i ≤ 0 := by
            have hsum_ge : u i * u i ≤ dotProduct u u :=
              Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
            linarith
          exact mul_self_eq_zero.mp (le_antisymm hle_i (mul_self_nonneg (u i)))
        rw [hu_eq] at hw_le; simp at hw_le; exact hw_le
    exact ⟨v, hv_nz, hv_le⟩

end

end LadderSpin12.LadderHamiltonian
