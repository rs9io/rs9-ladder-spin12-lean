import LadderSpin12.LadderHamiltonian
import HaldaneD6Transport.Spin1D6Transfer
import PurityBootstrap.Spin1Transfer
import PurityBootstrap.Spin1Compactness
import Mathlib.Tactic

/-!
# 2-Leg Spin-1/2 Ladder Octahedral `O`-Group Transfer Compactness (`LadderOctahedralTransfer`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 3 December 2026

Pure-kernel (`zero sorry`, `zero native_decide`, strictly `[propext, Classical.choice, Quot.sound]`)
simultaneous octahedral `O ⊂ SO(3)` (`|O| = 24`) spatial transfer-operator compactness theorem for
the concrete 4-state RP-gauged 2-leg spin-1/2 Heisenberg ladder `H_RP_ladder n hn Jp Jl g` for ALL
real `Jp : ℝ`, ALL `Jl ≥ 0`, ALL `a : ℝ`, and ALL `b > 0`:

1. Constructs the finite-`M` no-collision real symmetric `7^M × 7^M` spatial transfer matrix
   `K_lad M Jp Jl a b` on `Word7 M := Fin M → Fin 7` (`0 = empty`, `1..3 = √(Jl τ / 2) G_lad`,
   `4..6 = √(Jl τ / 2) D_lad`), commuting with `U_lad M g = (1 ⊕ g ⊕ g)^{⊗ M}` for EVERY
   `IsSpin1Rot g` and EVERY `Jp : ℝ` (since `diagExp4 τ Jp a` is `SO(3)`-invariant!).
2. Proves the exact cycle contraction identity
   `Tr((K_lad M Jp Jl a b)^n * U_lad M g) = Tr((T_sliceLad n hn Jp Jl a (b / M) g)^M)`,
   the uniform Hilbert–Schmidt bound `Tr((K_lad M Jp Jl a b)^2) ≤ 16 * exp(2 * b * (|Jp| + |a| + 3 * Jl))`,
   and first-order Lie–Trotter convergence `Tr((K_lad M ...)^n * U_lad M g) → Z_ladder n hn Jp Jl a g b`.
3. Applies the exact 24-element integer octahedral group algebra `polyO` (`|O| = 24`) to decompose
   into all 5 `O`-irreps `[A1, A2, E, T1, T2]`, proves exact channel isospectrality and `SO(3)`
   conjugacy reduction onto the 4 `S^z`-conserving seams `{rotI, rotZ, rotF, rot6_2}`, eliminates
   `T2 = A2 + E` via `Z(C_2) = Z(C_2')`, and exports **`ladder_O_four_sector_moments`** with exact
   recombined weights `(1, 4, 5, 3)`.
-/

namespace LadderSpin12.LadderOctahedralTransfer

open scoped BigOperators Matrix
open Matrix Filter Topology
open PurityBootstrap.Spin1Hamiltonian PurityBootstrap.Spin1Compactness PurityBootstrap.LieTrotter
open HaldaneD6Transport.Spin1D6Transfer
open LadderSpin12.LadderHamiltonian

noncomputable section

/-! ## Section 1: 7-Label Local Slice Matrices (`diagExp4`, `PhiLad`, `lift7`, `sliceProd4`) -/

/-- Time-slice bond label word on `Fin 7` (`0 = empty`, `1..3 = G_lad`, `4..6 = D_lad`). -/
abbrev Word7 (M : ℕ) := Fin M → Fin 7

/-- Diagonal single-rung Boltzmann matrix `exp(-τ * (Jp * V_rung_mat + a * I_4))`. -/
def diagExp4 (τ Jp a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![
    Real.exp (-τ * (-(3 / 4 : ℝ) * Jp + a)),
    Real.exp (-τ * ((1 / 4 : ℝ) * Jp + a)),
    Real.exp (-τ * ((1 / 4 : ℝ) * Jp + a)),
    Real.exp (-τ * ((1 / 4 : ℝ) * Jp + a))]

lemma diagExp4_eq_lin (τ Jp a : ℝ) :
    diagExp4 τ Jp a =
      (Real.exp (-τ * ((1 / 4 : ℝ) * Jp + a)) - Real.exp (-τ * (-(3 / 4 : ℝ) * Jp + a))) • V_trip_mat +
        Real.exp (-τ * (-(3 / 4 : ℝ) * Jp + a)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagExp4, V_trip_mat]

lemma diagExp4_conj_rot {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (τ Jp a : ℝ) :
    liftRot g * diagExp4 τ Jp a * (liftRot g)ᵀ = diagExp4 τ Jp a := by
  rw [diagExp4_eq_lin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, liftRot_pres_V_trip hg, liftRot_orth_right hg]

/-- Local no-collision bond operator `A_lad : Fin 6 → Matrix (Fin 4) (Fin 4) ℝ`
(`0..2 = G_lad`, `3..5 = D_lad`). -/
def opLad (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℝ :=
  if h : k.val < 3 then G_lad ⟨k.val, h⟩ else D_lad ⟨k.val - 3, by omega⟩

/-- Local no-collision slice matrix `PhiLad τ_eff u v` on `Fin 7 × Fin 7 → M_4(ℝ)`. -/
def PhiLad (τ : ℝ) : Fin 7 → Fin 7 → Matrix (Fin 4) (Fin 4) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨j + 1, hj⟩ => Real.sqrt τ • opLad ⟨j, by omega⟩
  | ⟨i + 1, hi⟩, ⟨0, _⟩ => Real.sqrt τ • opLad ⟨i, by omega⟩
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => 0

lemma PhiLad_symm (τ : ℝ) (u v : Fin 7) : PhiLad τ u v = PhiLad τ v u := by
  fin_cases u <;> fin_cases v <;> rfl

lemma PhiLad_zero_zero (τ : ℝ) : PhiLad τ 0 0 = 1 := rfl
lemma PhiLad_zero_succ (τ : ℝ) (k : Fin 6) : PhiLad τ 0 k.succ = Real.sqrt τ • opLad k := rfl
lemma PhiLad_succ_zero (τ : ℝ) (k : Fin 6) : PhiLad τ k.succ 0 = Real.sqrt τ • opLad k := rfl
lemma PhiLad_succ_succ (τ : ℝ) (k l : Fin 6) : PhiLad τ k.succ l.succ = 0 := rfl

/-- Orthogonal lift `1 ⊕ g ⊕ g` on `Fin 7`. -/
def lift7 (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun u v =>
    if u.val = 0 ∧ v.val = 0 then 1
    else if hu : 1 ≤ u.val ∧ u.val ≤ 3 then
      if hv : 1 ≤ v.val ∧ v.val ≤ 3 then g ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ else 0
    else if hu' : 4 ≤ u.val ∧ u.val ≤ 6 then
      if hv' : 4 ≤ v.val ∧ v.val ≤ 6 then g ⟨u.val - 4, by omega⟩ ⟨v.val - 4, by omega⟩ else 0
    else 0

lemma lift7_one : lift7 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [lift7]

lemma lift7_transpose (g : Matrix (Fin 3) (Fin 3) ℝ) : (lift7 g)ᵀ = lift7 gᵀ := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [lift7]

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  ring

lemma lift7_mul (g h : Matrix (Fin 3) (Fin 3) ℝ) : lift7 (g * h) = lift7 g * lift7 h := by
  ext u v
  simp only [Matrix.mul_apply, sum_fin7]
  by_cases hu0 : u.val = 0
  · have hu : u = 0 := Fin.ext hu0; subst hu
    by_cases hv0 : v.val = 0
    · have hv : v = 0 := Fin.ext hv0; subst hv; simp [lift7]
    · fin_cases v <;> simp_all [lift7]
  · have hu_ne : u ≠ 0 := fun h => hu0 (congrArg Fin.val h)
    by_cases hu1 : u.val ≤ 3
    · have hu_r : 1 ≤ u.val ∧ u.val ≤ 3 := ⟨by omega, hu1⟩
      by_cases hv1 : 1 ≤ v.val ∧ v.val ≤ 3
      · simp [lift7, hu0, hu_ne, hu_r, hv1, show v.val ≠ 0 by omega, Matrix.mul_apply, Fin.sum_univ_three]
      · have hv_ne : ¬ (1 ≤ v.val ∧ v.val ≤ 3) := hv1
        have hv_cases : v.val = 0 ∨ (4 ≤ v.val ∧ v.val ≤ 6) := by omega
        rcases hv_cases with hv0 | hv4
        · simp [lift7, hu0, hu_ne, hu_r, hv0]
        · simp [lift7, hu0, hu_ne, hu_r, hv_ne, show v.val ≠ 0 by omega, hv4]
    · have hu_r : 4 ≤ u.val ∧ u.val ≤ 6 := ⟨by omega, by omega⟩
      have hu_n1 : ¬ (1 ≤ u.val ∧ u.val ≤ 3) := by omega
      by_cases hv4 : 4 ≤ v.val ∧ v.val ≤ 6
      · simp [lift7, hu0, hu_ne, hu_n1, hu_r, hv4, show v.val ≠ 0 by omega,
          show ¬ (1 ≤ v.val ∧ v.val ≤ 3) by omega, Matrix.mul_apply, Fin.sum_univ_three]
      · have hv_cases : v.val = 0 ∨ (1 ≤ v.val ∧ v.val ≤ 3) := by omega
        rcases hv_cases with hv0 | hv1
        · simp [lift7, hu0, hu_ne, hu_n1, hu_r, hv0]
        · simp [lift7, hu0, hu_ne, hu_n1, hu_r, hv1, hv4, show v.val ≠ 0 by omega]

lemma liftRot_cov_opLad {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (k : Fin 6) :
    liftRot g * opLad k * (liftRot g)ᵀ =
      ∑ k' : Fin 6, (lift7 g k'.succ k.succ) • opLad k' := by
  fin_cases k
  · simpa [opLad, lift7, Fin.sum_univ_three, Fin.sum_univ_succ] using liftRot_cov_G hg 0
  · simpa [opLad, lift7, Fin.sum_univ_three, Fin.sum_univ_succ] using liftRot_cov_G hg 1
  · simpa [opLad, lift7, Fin.sum_univ_three, Fin.sum_univ_succ] using liftRot_cov_G hg 2
  · simpa [opLad, lift7, Fin.sum_univ_three, Fin.sum_univ_succ] using liftRot_cov_D hg 0
  · simpa [opLad, lift7, Fin.sum_univ_three, Fin.sum_univ_succ] using liftRot_cov_D hg 1
  · simpa [opLad, lift7, Fin.sum_univ_three, Fin.sum_univ_succ] using liftRot_cov_D hg 2

lemma PhiLad_cov {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (τ : ℝ) (u v : Fin 7) :
    liftRot g * PhiLad τ u v * (liftRot g)ᵀ =
      ∑ u' : Fin 7, ∑ v' : Fin 7, (lift7 g u' u * lift7 g v' v) • PhiLad τ u' v' := by
  cases u using Fin.cases with
  | zero =>
    cases v using Fin.cases with
    | zero =>
      have h00 : lift7 g 0 0 = 1 := by simp [lift7]
      have h0s : ∀ k : Fin 6, lift7 g k.succ 0 = 0 := fun k => by fin_cases k <;> simp [lift7]
      simp [PhiLad, liftRot_orth_right hg, Fin.sum_univ_succ, h00, h0s]
    | succ k =>
      have h00 : lift7 g 0 0 = 1 := by simp [lift7]
      have h0s : ∀ j : Fin 6, lift7 g j.succ 0 = 0 := fun j => by fin_cases j <;> simp [lift7]
      have hs0 : lift7 g 0 k.succ = 0 := by fin_cases k <;> simp [lift7]
      change liftRot g * (Real.sqrt τ • opLad k) * (liftRot g)ᵀ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, liftRot_cov_opLad hg k, Finset.smul_sum]
      simp [Fin.sum_univ_succ, h00, h0s, hs0, PhiLad, smul_smul, mul_comm]
  | succ k =>
    cases v using Fin.cases with
    | zero =>
      have h00 : lift7 g 0 0 = 1 := by simp [lift7]
      have h0s : ∀ j : Fin 6, lift7 g j.succ 0 = 0 := fun j => by fin_cases j <;> simp [lift7]
      have hs0 : lift7 g 0 k.succ = 0 := by fin_cases k <;> simp [lift7]
      change liftRot g * (Real.sqrt τ • opLad k) * (liftRot g)ᵀ = _
      rw [Matrix.mul_smul, Matrix.smul_mul, liftRot_cov_opLad hg k, Finset.smul_sum]
      simp [Fin.sum_univ_succ, h00, h0s, hs0, PhiLad, smul_smul, mul_comm]
    | succ l =>
      have hs0k : lift7 g 0 k.succ = 0 := by fin_cases k <;> simp [lift7]
      have hs0l : lift7 g 0 l.succ = 0 := by fin_cases l <;> simp [lift7]
      change liftRot g * (0 : Matrix (Fin 4) (Fin 4) ℝ) * (liftRot g)ᵀ = _
      simp [Fin.sum_univ_succ, hs0k, hs0l, PhiLad]

/-- Ordered time-slice product of `4 × 4` real matrices. -/
def sliceProd4 : ∀ {M : ℕ}, (Fin M → Matrix (Fin 4) (Fin 4) ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  | 0, _ => 1
  | M + 1, f => sliceProd4 (fun t : Fin M => f t.castSucc) * f (Fin.last M)

lemma sliceProd4_conj {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQr : Q * Qᵀ = 1) (hQl : Qᵀ * Q = 1) :
    ∀ {M : ℕ} (f : Fin M → Matrix (Fin 4) (Fin 4) ℝ),
      Q * sliceProd4 f * Qᵀ = sliceProd4 (fun t => Q * f t * Qᵀ)
  | 0, _ => by simp [sliceProd4, hQr]
  | M + 1, f => by
      simp only [sliceProd4]
      rw [← sliceProd4_conj hQr hQl (fun t : Fin M => f t.castSucc)]
      calc Q * (sliceProd4 (fun t : Fin M => f t.castSucc) * f (Fin.last M)) * Qᵀ
          = Q * sliceProd4 (fun t : Fin M => f t.castSucc) * (1 * f (Fin.last M)) * Qᵀ := by
              simp [Matrix.mul_assoc]
        _ = Q * sliceProd4 (fun t : Fin M => f t.castSucc) * ((Qᵀ * Q) * f (Fin.last M)) * Qᵀ := by
              rw [hQl]
        _ = (Q * sliceProd4 (fun t : Fin M => f t.castSucc) * Qᵀ) * (Q * f (Fin.last M) * Qᵀ) := by
              simp [Matrix.mul_assoc]

lemma sliceProd4_smul : ∀ {M : ℕ} (c : Fin M → ℝ) (f : Fin M → Matrix (Fin 4) (Fin 4) ℝ),
    sliceProd4 (fun t => c t • f t) = (∏ t : Fin M, c t) • sliceProd4 f
  | 0, _, _ => by simp [sliceProd4]
  | M + 1, c, f => by
      simp only [sliceProd4, Fin.prod_univ_castSucc]
      rw [sliceProd4_smul (fun t : Fin M => c t.castSucc) (fun t : Fin M => f t.castSucc),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma sliceProd4_sum {α : Type*} [Fintype α] :
    ∀ {M : ℕ} (F : Fin M → α → Matrix (Fin 4) (Fin 4) ℝ),
      sliceProd4 (fun t => ∑ a : α, F t a) = ∑ x : Fin M → α, sliceProd4 (fun t => F t (x t))
  | 0, _ => by simp [sliceProd4]
  | M + 1, F => by
      simp only [sliceProd4]
      rw [sliceProd4_sum (fun t : Fin M => F t.castSucc), Matrix.sum_mul]
      simp_rw [Matrix.mul_sum]
      rw [← Fintype.sum_prod_type']
      let e : (Fin M → α) × α ≃ (Fin (M + 1) → α) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun x => (fun t : Fin M => x t.castSucc, x (Fin.last M))
          left_inv := fun ⟨x, a⟩ => by ext t <;> simp
          right_inv := fun x => by ext t; refine Fin.lastCases ?_ ?_ t <;> simp }
      refine Fintype.sum_equiv e _ _ fun ⟨x, a⟩ => ?_
      simp [e, sliceProd4]

/-! ## Section 2: Finite-`M` Ladder Transfer Matrix `K_lad`, Symmetry `U_lad`, and HS Bound -/

/-- **Finite-`M` no-collision real symmetric 4-state ladder transfer matrix** on `Word7 M` (`dim 7^M`). -/
def K_lad (M : ℕ) (Jp Jl a b : ℝ) : Matrix (Word7 M) (Word7 M) ℝ :=
  Matrix.of fun x y =>
    Matrix.trace (sliceProd4 (fun t : Fin M =>
      diagExp4 (b / (M : ℝ)) Jp a * PhiLad (Jl * (b / (M : ℝ)) / 2) (x t) (y t)))

lemma K_lad_transpose (M : ℕ) (Jp Jl a b : ℝ) : (K_lad M Jp Jl a b)ᵀ = K_lad M Jp Jl a b := by
  ext x y
  simp only [Matrix.transpose_apply, K_lad, Matrix.of_apply]
  congr 2; ext t; rw [PhiLad_symm]

/-- Orthogonal representation `U_lad M g = (1 ⊕ g ⊕ g)^{⊗ M}` on `Word7 M`. -/
def U_lad (M : ℕ) (g : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Word7 M) (Word7 M) ℝ :=
  Matrix.of fun x y => ∏ t : Fin M, lift7 g (x t) (y t)

lemma U_lad_one (M : ℕ) : U_lad M (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext x y
  simp only [U_lad, Matrix.of_apply, lift7_one, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hex : ∃ t : Fin M, x t ≠ y t := by
      by_contra hall; push_neg at hall; exact hxy (funext hall)
    rcases hex with ⟨t, ht⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma U_lad_transpose (M : ℕ) (g : Matrix (Fin 3) (Fin 3) ℝ) : (U_lad M g)ᵀ = U_lad M gᵀ := by
  ext x y
  simp only [Matrix.transpose_apply, U_lad, Matrix.of_apply]
  refine Finset.prod_congr rfl fun t _ => by rw [← lift7_transpose]; rfl

lemma U_lad_mul (M : ℕ) (g h : Matrix (Fin 3) (Fin 3) ℝ) :
    U_lad M (g * h) = U_lad M g * U_lad M h := by
  ext x y
  simp only [U_lad, Matrix.of_apply, lift7_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => by rw [Finset.prod_mul_distrib]

lemma U_lad_orth_right (M : ℕ) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g * gᵀ = 1) :
    U_lad M g * (U_lad M g)ᵀ = 1 := by
  rw [U_lad_transpose, ← U_lad_mul, hg, U_lad_one]

lemma U_lad_orth_left (M : ℕ) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) :
    (U_lad M g)ᵀ * U_lad M g = 1 := by
  rw [U_lad_transpose, ← U_lad_mul, hg, U_lad_one]

/-- Exact full `SO(3)` commutation `U_lad M g * K_lad = K_lad * U_lad M g` for ALL `Jp, Jl, a, b`! -/
theorem K_lad_comm_U (M : ℕ) (Jp Jl a b : ℝ) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    U_lad M g * K_lad M Jp Jl a b = K_lad M Jp Jl a b * U_lad M g := by
  suffices hconj : (U_lad M g)ᵀ * K_lad M Jp Jl a b * U_lad M g = K_lad M Jp Jl a b by
    calc U_lad M g * K_lad M Jp Jl a b
        = U_lad M g * ((U_lad M g)ᵀ * K_lad M Jp Jl a b * U_lad M g) := by rw [hconj]
      _ = (U_lad M g * (U_lad M g)ᵀ) * K_lad M Jp Jl a b * U_lad M g := by simp [Matrix.mul_assoc]
      _ = K_lad M Jp Jl a b * U_lad M g := by rw [U_lad_orth_right M hg.orth_right, Matrix.one_mul]
  ext x y
  have hL : ((U_lad M g)ᵀ * K_lad M Jp Jl a b * U_lad M g) x y =
      ∑ p : Word7 M × Word7 M,
        (∏ t : Fin M, lift7 g (p.1 t) (x t) * lift7 g (p.2 t) (y t)) * K_lad M Jp Jl a b p.1 p.2 := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [U_lad, Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    ring
  rw [hL]
  let Q := liftRot g
  have hQr : Q * Qᵀ = 1 := liftRot_orth_right hg
  have hQl : Qᵀ * Q = 1 := liftRot_orth_left hg
  let τ := b / (M : ℝ)
  let τe := Jl * τ / 2
  have hKeq : K_lad M Jp Jl a b x y =
      Matrix.trace (sliceProd4 (fun t : Fin M => Q * (diagExp4 τ Jp a * PhiLad τe (x t) (y t)) * Qᵀ)) := by
    simp only [K_lad, Matrix.of_apply]
    rw [← sliceProd4_conj hQr hQl, Matrix.trace_mul_cycle, hQl, Matrix.one_mul]
  rw [hKeq]
  have hfactor : ∀ t : Fin M,
      Q * (diagExp4 τ Jp a * PhiLad τe (x t) (y t)) * Qᵀ =
        ∑ p : Fin 7 × Fin 7,
          (lift7 g p.1 (x t) * lift7 g p.2 (y t)) • (diagExp4 τ Jp a * PhiLad τe p.1 p.2) := fun t => by
    calc Q * (diagExp4 τ Jp a * PhiLad τe (x t) (y t)) * Qᵀ
        = (Q * diagExp4 τ Jp a * Qᵀ) * (Q * PhiLad τe (x t) (y t) * Qᵀ) := by
            calc Q * (diagExp4 τ Jp a * PhiLad τe (x t) (y t)) * Qᵀ
                = Q * diagExp4 τ Jp a * (1 * PhiLad τe (x t) (y t)) * Qᵀ := by simp [Matrix.mul_assoc]
              _ = Q * diagExp4 τ Jp a * ((Qᵀ * Q) * PhiLad τe (x t) (y t)) * Qᵀ := by rw [hQl]
              _ = (Q * diagExp4 τ Jp a * Qᵀ) * (Q * PhiLad τe (x t) (y t) * Qᵀ) := by simp [Matrix.mul_assoc]
      _ = diagExp4 τ Jp a *
            (∑ u' : Fin 7, ∑ v' : Fin 7, (lift7 g u' (x t) * lift7 g v' (y t)) • PhiLad τe u' v') := by
            rw [diagExp4_conj_rot hg, PhiLad_cov hg]
      _ = ∑ p : Fin 7 × Fin 7,
            (lift7 g p.1 (x t) * lift7 g p.2 (y t)) • (diagExp4 τ Jp a * PhiLad τe p.1 p.2) := by
            rw [Fintype.sum_prod_type, Matrix.mul_sum]
            refine Finset.sum_congr rfl fun u' _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun v' _ => by rw [Matrix.mul_smul]
  simp_rw [hfactor]
  rw [sliceProd4_sum, Matrix.trace_sum]
  let e : Word7 M × Word7 M ≃ (Fin M → Fin 7 × Fin 7) :=
    { toFun := fun p t => (p.1 t, p.2 t)
      invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun ⟨u, v⟩ => ?_
  simp only [e, sliceProd4_smul, Matrix.trace_smul, smul_eq_mul, K_lad, Matrix.of_apply]
  rfl

section HSBound4
open scoped Matrix.Norms.Operator

private lemma norm_opLad_le_one (k : Fin 6) : ‖opLad k‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have h : Finset.univ.sup (fun i : Fin 4 => ∑ j : Fin 4, ‖(opLad k) i j‖₊) ≤ (1 : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    fin_cases k <;> fin_cases i <;> simp [opLad, G_lad, D_lad, Fin.sum_univ_four]
  exact_mod_cast h

private lemma norm_one4_le : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have h : Finset.univ.sup (fun i : Fin 4 => ∑ j : Fin 4, ‖(1 : Matrix (Fin 4) (Fin 4) ℝ) i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [Fin.sum_univ_four, Matrix.one_apply]
  exact_mod_cast h

private lemma norm_diagExp4_le {τ : ℝ} (hτ : 0 ≤ τ) (Jp a : ℝ) :
    ‖diagExp4 τ Jp a‖ ≤ Real.exp (τ * (|Jp| + |a|)) := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : Real.exp (-τ * (-(3 / 4 : ℝ) * Jp + a)) ≤ Real.exp (τ * (|Jp| + |a|)) := by
    refine Real.exp_le_exp.mpr ?_
    have hJp : Jp ≤ |Jp| := le_abs_self Jp
    have hJpn : -Jp ≤ |Jp| := neg_le_abs Jp
    have ha : -a ≤ |a| := neg_le_abs a
    nlinarith
  have h2 : Real.exp (-τ * ((1 / 4 : ℝ) * Jp + a)) ≤ Real.exp (τ * (|Jp| + |a|)) := by
    refine Real.exp_le_exp.mpr ?_
    have hJp : Jp ≤ |Jp| := le_abs_self Jp
    have hJpn : -Jp ≤ |Jp| := neg_le_abs Jp
    have ha : -a ≤ |a| := neg_le_abs a
    nlinarith
  have hsup : Finset.univ.sup (fun i : Fin 4 => ∑ j : Fin 4, ‖(diagExp4 τ Jp a) i j‖₊) ≤
      Real.toNNReal (Real.exp (τ * (|Jp| + |a|))) := by
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · simp only [diagExp4, Fin.sum_univ_four, Matrix.diagonal_apply]
      norm_num
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnNorm,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      convert h1 using 2; ring
    · simp only [diagExp4, Fin.sum_univ_four, Matrix.diagonal_apply]
      norm_num
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnNorm,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      convert h2 using 2; ring
    · simp only [diagExp4, Fin.sum_univ_four, Matrix.diagonal_apply]
      norm_num
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnNorm,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      convert h2 using 2; ring
    · simp only [diagExp4, Fin.sum_univ_four, Matrix.diagonal_apply]
      norm_num
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le, coe_nnNorm,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      convert h2 using 2; ring
  calc ((Finset.univ.sup (fun i : Fin 4 => ∑ j : Fin 4, ‖(diagExp4 τ Jp a) i j‖₊) : NNReal) : ℝ)
      ≤ (Real.toNNReal (Real.exp (τ * (|Jp| + |a|))) : ℝ) := by exact_mod_cast hsup
    _ = Real.exp (τ * (|Jp| + |a|)) := Real.coe_toNNReal _ (Real.exp_pos _).le

private def phiNormSq7 (τ : ℝ) : Fin 7 → Fin 7 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => τ
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => τ
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => 0

private lemma norm_PhiLad_le {τ : ℝ} (hτ : 0 ≤ τ) (u v : Fin 7) :
    ‖PhiLad τ u v‖ ≤ Real.sqrt (phiNormSq7 τ u v) := by
  cases u using Fin.cases with
  | zero =>
    cases v using Fin.cases with
    | zero => change ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ ≤ Real.sqrt 1; rw [Real.sqrt_one]; exact norm_one4_le
    | succ k =>
      change ‖Real.sqrt τ • opLad k‖ ≤ Real.sqrt τ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (norm_opLad_le_one k)
  | succ k =>
    cases v using Fin.cases with
    | zero =>
      change ‖Real.sqrt τ • opLad k‖ ≤ Real.sqrt τ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (norm_opLad_le_one k)
    | succ l => change ‖(0 : Matrix (Fin 4) (Fin 4) ℝ)‖ ≤ Real.sqrt 0; simp

private lemma norm_sliceProd4_le :
    ∀ {M : ℕ} (f : Fin M → Matrix (Fin 4) (Fin 4) ℝ), ‖sliceProd4 f‖ ≤ ∏ t : Fin M, ‖f t‖
  | 0, _ => by simp only [sliceProd4, Finset.univ_eq_empty, Finset.prod_empty]; exact norm_one4_le
  | M + 1, f => by
      simp only [sliceProd4, Fin.prod_univ_castSucc]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_sliceProd4_le (fun t : Fin M => f t.castSucc)) (norm_nonneg _))

private lemma finset_prod_le_prod4 {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

/-- Uniform Hilbert–Schmidt bound `Tr(K_lad^2) ≤ 16 * exp(2 * b * (|Jp| + |a| + 3 * Jl))`
for all `M ≥ 1`, `Jl ≥ 0`, `b > 0`! -/
theorem K_lad_hilbert_schmidt_le {M : ℕ} (hM : 1 ≤ M) (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Matrix.trace ((K_lad M Jp Jl a b) ^ 2) ≤ 16 * Real.exp (2 * b * (|Jp| + |a| + 3 * Jl)) := by
  rw [trace_sq_eq_sum_entries_sq (K_lad_transpose M Jp Jl a b)]
  let τ : ℝ := b / (M : ℝ)
  let τe : ℝ := Jl * τ / 2
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hτ_nn : 0 ≤ τ := div_nonneg hb.le hMpos.le
  have hτe_nn : 0 ≤ τe := by positivity
  have hentry : ∀ x y : Word7 M,
      (K_lad M Jp Jl a b x y) ^ 2 ≤
        16 * Real.exp (2 * b * (|Jp| + |a|)) * ∏ t : Fin M, phiNormSq7 τe (x t) (y t) := by
    intro x y
    have htr : |K_lad M Jp Jl a b x y| ≤
        4 * Real.exp (b * (|Jp| + |a|)) * ∏ t : Fin M, Real.sqrt (phiNormSq7 τe (x t) (y t)) := by
      simp only [K_lad, Matrix.of_apply]
      have h1 := abs_trace_le_card_mul_opNorm
        (sliceProd4 (fun t : Fin M => diagExp4 τ Jp a * PhiLad τe (x t) (y t)))
      simp only [Fintype.card_fin, Nat.cast_ofNat] at h1
      have h2 := norm_sliceProd4_le (fun t : Fin M => diagExp4 τ Jp a * PhiLad τe (x t) (y t))
      have h3 : ∏ t : Fin M, ‖diagExp4 τ Jp a * PhiLad τe (x t) (y t)‖ ≤
          ∏ t : Fin M, (Real.exp (τ * (|Jp| + |a|)) * Real.sqrt (phiNormSq7 τe (x t) (y t))) :=
        finset_prod_le_prod4 Finset.univ _ _ (fun _ _ => norm_nonneg _) fun t _ =>
          (norm_mul_le _ _).trans
            (mul_le_mul (norm_diagExp4_le hτ_nn Jp a) (norm_PhiLad_le hτe_nn (x t) (y t))
              (norm_nonneg _) (Real.exp_pos _).le)
      have h4 : ∏ t : Fin M, (Real.exp (τ * (|Jp| + |a|)) * Real.sqrt (phiNormSq7 τe (x t) (y t))) =
          Real.exp (b * (|Jp| + |a|)) * ∏ t : Fin M, Real.sqrt (phiNormSq7 τe (x t) (y t)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_nat_mul]
        congr 2; dsimp [τ]; field_simp [hMpos.ne']
      calc |Matrix.trace (sliceProd4 (fun t : Fin M => diagExp4 τ Jp a * PhiLad τe (x t) (y t)))|
          ≤ 4 * ‖sliceProd4 (fun t : Fin M => diagExp4 τ Jp a * PhiLad τe (x t) (y t))‖ := h1
        _ ≤ 4 * ∏ t : Fin M, ‖diagExp4 τ Jp a * PhiLad τe (x t) (y t)‖ :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 4 * (Real.exp (b * (|Jp| + |a|)) * ∏ t : Fin M, Real.sqrt (phiNormSq7 τe (x t) (y t))) := by
            rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = 4 * Real.exp (b * (|Jp| + |a|)) * ∏ t : Fin M, Real.sqrt (phiNormSq7 τe (x t) (y t)) := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htr 2
    rw [sq_abs, mul_pow, mul_pow, ← Finset.prod_pow] at hsq
    have hprod_sq : ∏ t : Fin M, Real.sqrt (phiNormSq7 τe (x t) (y t)) ^ 2 =
        ∏ t : Fin M, phiNormSq7 τe (x t) (y t) := by
      refine Finset.prod_congr rfl fun t _ => Real.sq_sqrt ?_
      generalize x t = u; generalize y t = v
      fin_cases u <;> fin_cases v <;> simp [phiNormSq7, hτe_nn]
    rw [hprod_sq, ← Real.exp_nat_mul] at hsq
    have h16 : (4 : ℝ) ^ 2 * Real.exp ((2 : ℕ) * (b * (|Jp| + |a|))) =
        16 * Real.exp (2 * b * (|Jp| + |a|)) := by
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num,
        show ((2 : ℕ) : ℝ) * (b * (|Jp| + |a|)) = 2 * b * (|Jp| + |a|) by push_cast; ring]
    rw [h16] at hsq
    exact hsq
  calc ∑ x : Word7 M, ∑ y : Word7 M, (K_lad M Jp Jl a b x y) ^ 2
      ≤ ∑ x : Word7 M, ∑ y : Word7 M,
          16 * Real.exp (2 * b * (|Jp| + |a|)) * ∏ t : Fin M, phiNormSq7 τe (x t) (y t) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hentry x y
    _ = 16 * Real.exp (2 * b * (|Jp| + |a|)) *
          ∑ x : Word7 M, ∑ y : Word7 M, ∏ t : Fin M, phiNormSq7 τe (x t) (y t) := by
        simp_rw [← Finset.mul_sum]
    _ = 16 * Real.exp (2 * b * (|Jp| + |a|)) * (1 + 12 * τe) ^ M := by
        congr 1
        rw [(Fintype.sum_prod_type (fun p : Word7 M × Word7 M => ∏ t : Fin M, phiNormSq7 τe (p.1 t) (p.2 t))).symm]
        let e : Word7 M × Word7 M ≃ (Fin M → Fin 7 × Fin 7) :=
          { toFun := fun p t => (p.1 t, p.2 t)
            invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.sum_equiv e (fun p => ∏ t : Fin M, phiNormSq7 τe (p.1 t) (p.2 t))
          (fun f => ∏ t : Fin M, phiNormSq7 τe (f t).1 (f t).2) (fun _ => rfl)]
        rw [show (∑ f : Fin M → Fin 7 × Fin 7, ∏ t : Fin M, phiNormSq7 τe (f t).1 (f t).2) =
            ∏ _t : Fin M, ∑ q : Fin 7 × Fin 7, phiNormSq7 τe q.1 q.2 from
          (Fintype.prod_sum (fun (_t : Fin M) (q : Fin 7 × Fin 7) => phiNormSq7 τe q.1 q.2)).symm]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [sum_fin7]
        change (1 + τe + τe + τe + τe + τe + τe) +
               (τe + 0 + 0 + 0 + 0 + 0 + 0) + (τe + 0 + 0 + 0 + 0 + 0 + 0) +
               (τe + 0 + 0 + 0 + 0 + 0 + 0) + (τe + 0 + 0 + 0 + 0 + 0 + 0) +
               (τe + 0 + 0 + 0 + 0 + 0 + 0) + (τe + 0 + 0 + 0 + 0 + 0 + 0) = 1 + 12 * τe
        ring
    _ ≤ 16 * Real.exp (2 * b * (|Jp| + |a|)) * Real.exp (6 * Jl * b) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : 1 + 12 * τe ≤ Real.exp (12 * τe) := by linarith [Real.add_one_le_exp (12 * τe)]
        calc (1 + 12 * τe) ^ M ≤ (Real.exp (12 * τe)) ^ M := pow_le_pow_left₀ (by positivity) h1 M
          _ = Real.exp (6 * Jl * b) := by
              rw [← Real.exp_nat_mul]; congr 1; dsimp [τe, τ]; field_simp [hMpos.ne']; ring
    _ = 16 * Real.exp (2 * b * (|Jp| + |a| + 3 * Jl)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end HSBound4

/-! ## Section 3: Exact Cycle Contraction `Tr(K_lad^n * U_lad g) = Tr(T_sliceLad^M)` & `M → ∞` Limit -/

def PhiTwistLad (τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 7) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ z : Fin 7, lift7 g z v • PhiLad τ u z

def sitePhiLad (n : ℕ) (hn : 3 ≤ n) (τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin n → Fin 7) (s : Fin n) : Matrix (Fin 4) (Fin 4) ℝ :=
  if s.val = 0 then
    PhiTwistLad τ g (c s) (c ⟨n - 1, by omega⟩)
  else
    PhiLad τ (c s) (c ⟨s.val - 1, by omega⟩)

def T_sliceLad (n : ℕ) (hn : 3 ≤ n) (Jp Jl a τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  Matrix.of fun σ σ' =>
    ∑ c : Fin n → Fin 7, ∏ s : Fin n,
      (diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g c s) (σ s) (σ' s)

private lemma K_lad_mul_U_entry (M : ℕ) (Jp Jl a b : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (x y : Word7 M) :
    (K_lad M Jp Jl a b * U_lad M g) x y =
      Matrix.trace (sliceProd4 (fun t : Fin M =>
        diagExp4 (b / (M : ℝ)) Jp a * PhiTwistLad (Jl * (b / (M : ℝ)) / 2) g (x t) (y t))) := by
  rw [Matrix.mul_apply]
  simp only [K_lad, U_lad, Matrix.of_apply, PhiTwistLad]
  have h1 : ∀ t : Fin M,
      diagExp4 (b / (M : ℝ)) Jp a * ∑ z : Fin 7, lift7 g z (y t) • PhiLad (Jl * (b / (M : ℝ)) / 2) (x t) z =
        ∑ z : Fin 7, lift7 g z (y t) • (diagExp4 (b / (M : ℝ)) Jp a * PhiLad (Jl * (b / (M : ℝ)) / 2) (x t) z) := fun t => by
    rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun z _ => Matrix.mul_smul _ _ _
  simp_rw [h1]
  rw [sliceProd4_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun z _ => by rw [sliceProd4_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

private lemma pow_entry_eq_sum4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) : ∀ (m : ℕ) (x y : ι),
      (K ^ (m + 1)) x y =
        ∑ w : Fin m → ι,
          ∏ j : Fin (m + 1),
            K (if h : j.val = 0 then x else w ⟨j.val - 1, by omega⟩)
              (if h : j.val < m then w ⟨j.val, h⟩ else y)
  | 0, x, y => by simp
  | m + 1, x, y => by
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [pow_entry_eq_sum4 K m, Finset.sum_mul]
      let F : ι × (Fin m → ι) → ℝ := fun p =>
        (∏ j : Fin (m + 1),
          K (if h : j.val = 0 then x else p.2 ⟨j.val - 1, by omega⟩)
            (if h : j.val < m then p.2 ⟨j.val, h⟩ else p.1)) * K p.1 y
      change (∑ z : ι, ∑ w : Fin m → ι, F (z, w)) = _
      rw [(Fintype.sum_prod_type F).symm]
      let e : ι × (Fin m → ι) ≃ (Fin (m + 1) → ι) :=
        { toFun := fun p => Fin.snoc p.2 p.1
          invFun := fun w => (w (Fin.last m), fun t : Fin m => w t.castSucc)
          left_inv := fun ⟨z, w⟩ => by ext <;> simp
          right_inv := fun w => by ext t; refine Fin.lastCases ?_ ?_ t <;> simp }
      refine Fintype.sum_equiv e F _ fun ⟨z, w⟩ => ?_
      dsimp only [F]
      conv_rhs => rw [Fin.prod_univ_castSucc]
      have hlast1 : (if h : (Fin.last (m + 1)).val = 0 then x else e (z, w) ⟨(Fin.last (m + 1)).val - 1, by omega⟩) = z := by
        have hne : (Fin.last (m + 1)).val ≠ 0 := by simp
        rw [dif_neg hne]
        have hidx : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
        rw [hidx]; simp [e]
      have hlast2 : (if h : (Fin.last (m + 1)).val < m + 1 then e (z, w) ⟨(Fin.last (m + 1)).val, h⟩ else y) = y := by simp
      rw [hlast1, hlast2]
      have he_val : ∀ (k : ℕ) (hk : k < m + 1), e (z, w) ⟨k, hk⟩ = if h : k < m then w ⟨k, h⟩ else z := by
        intro k hk
        change Fin.snoc (α := fun _ => ι) w z ⟨k, hk⟩ = _
        by_cases hkm : k < m
        · rw [dif_pos hkm]
          have hcast : (⟨k, hk⟩ : Fin (m + 1)) = (⟨k, hkm⟩ : Fin m).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        · rw [dif_neg hkm]; have hlast : (⟨k, hk⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by dsimp; omega)
          rw [hlast, Fin.snoc_last]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc]
      have hjlt : j.val < m + 1 := j.isLt
      by_cases hj0 : j.val = 0
      · by_cases hjm : j.val < m
        · rw [dif_pos hj0, dif_pos hjm, dif_pos hj0, dif_pos hjlt, he_val j.val hjlt, dif_pos hjm]
        · rw [dif_pos hj0, dif_neg hjm, dif_pos hj0, dif_pos hjlt, he_val j.val hjlt, dif_neg hjm]
      · have hprev : j.val - 1 < m := by omega
        have hprev1 : j.val - 1 < m + 1 := by omega
        by_cases hjm : j.val < m
        · rw [dif_neg hj0, dif_pos hjm, dif_neg hj0, dif_pos hjlt,
            he_val (j.val - 1) hprev1, dif_pos hprev, he_val j.val hjlt, dif_pos hjm]
        · rw [dif_neg hj0, dif_neg hjm, dif_neg hj0, dif_pos hjlt,
            he_val (j.val - 1) hprev1, dif_pos hprev, he_val j.val hjlt, dif_neg hjm]

private lemma trace_pow_mul_eq_cycle_sum4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K U : Matrix ι ι ℝ) {n : ℕ} (hn : 3 ≤ n) :
    Matrix.trace (K ^ n * U) =
      ∑ w : Fin n → ι,
        (K * U) (w ⟨0, by omega⟩) (w ⟨n - 1, by omega⟩) *
        ∏ j : Fin (n - 1), K (w ⟨j.val + 1, by omega⟩) (w ⟨j.val, by omega⟩) := by
  have hn_eq : n = (n - 2) + 2 := by omega
  have hKU : K ^ n * U = K ^ ((n - 2) + 1) * (K * U) := by
    conv_lhs => rw [hn_eq, pow_succ, Matrix.mul_assoc]
  rw [hKU, Matrix.trace]
  have hdiag : ∀ x : ι, Matrix.diag (K ^ ((n - 2) + 1) * (K * U)) x =
      ∑ y : ι, (K ^ ((n - 2) + 1)) x y * (K * U) y x := fun x => Matrix.mul_apply
  simp_rw [hdiag, pow_entry_eq_sum4 K (n - 2), Finset.sum_mul]
  let G : (ι × ι) × (Fin (n - 2) → ι) → ℝ := fun p =>
    (∏ j : Fin ((n - 2) + 1),
      K (if h : j.val = 0 then p.1.1 else p.2 ⟨j.val - 1, by omega⟩)
        (if h : j.val < n - 2 then p.2 ⟨j.val, h⟩ else p.1.2)) * (K * U) p.1.2 p.1.1
  change (∑ x : ι, ∑ y : ι, ∑ v : Fin (n - 2) → ι, G ((x, y), v)) = _
  rw [show (∑ x : ι, ∑ y : ι, ∑ v : Fin (n - 2) → ι, G ((x, y), v)) = ∑ p, G p by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]]
  let e : (ι × ι) × (Fin (n - 2) → ι) ≃ (Fin n → ι) :=
    { toFun := fun p s =>
        if hs0 : s.val = 0 then p.1.2
        else if hsn : s.val = n - 1 then p.1.1
        else p.2 ⟨n - 2 - s.val, by omega⟩
      invFun := fun w => ((w ⟨n - 1, by omega⟩, w ⟨0, by omega⟩), fun k => w ⟨n - 2 - k.val, by omega⟩)
      left_inv := fun ⟨⟨x, y⟩, v⟩ => by
        ext
        · simp [show n - 1 ≠ 0 by omega]
        · simp
        · rename_i k
          have h1 : n - 2 - k.val ≠ 0 := by omega
          have h2 : n - 2 - k.val ≠ n - 1 := by omega
          simp only [h1, dite_false, h2]; congr 1; ext; dsimp; omega
      right_inv := fun w => by
        funext s; dsimp only
        by_cases hs0 : s.val = 0
        · rw [dif_pos hs0]; exact congrArg w (Fin.ext (by dsimp; omega))
        · by_cases hsn : s.val = n - 1
          · rw [dif_neg hs0, dif_pos hsn]; exact congrArg w (Fin.ext (by dsimp; omega))
          · rw [dif_neg hs0, dif_neg hsn]; exact congrArg w (Fin.ext (by dsimp; omega)) }
  refine Fintype.sum_equiv e G _ fun ⟨⟨x, y⟩, v⟩ => ?_
  dsimp only [G]; rw [mul_comm]
  have hw0 : e ((x, y), v) ⟨0, by omega⟩ = y := by simp [e]
  have hwn1 : e ((x, y), v) ⟨n - 1, by omega⟩ = x := by simp [e, show n - 1 ≠ 0 by omega]
  rw [hw0, hwn1]; congr 1
  let rev : Fin ((n - 2) + 1) ≃ Fin (n - 1) :=
    { toFun := fun j => ⟨(n - 2) - j.val, by omega⟩
      invFun := fun j => ⟨(n - 2) - j.val, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  refine Fintype.prod_equiv rev _ _ fun j => ?_
  dsimp only [rev, e]
  have hjlt : j.val < (n - 2) + 1 := j.isLt
  have harg1 : (if h : j.val = 0 then x else v ⟨j.val - 1, by omega⟩) =
      (if hs0 : n - 2 - j.val + 1 = 0 then y
       else if hsn : n - 2 - j.val + 1 = n - 1 then x
       else v ⟨n - 2 - (n - 2 - j.val + 1), by omega⟩) := by
    by_cases hj0 : j.val = 0
    · rw [dif_pos hj0, dif_neg (by omega), dif_pos (by omega)]
    · rw [dif_neg hj0, dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
  have harg2 : (if h : j.val < n - 2 then v ⟨j.val, h⟩ else y) =
      (if hs0 : n - 2 - j.val = 0 then y
       else if hsn : n - 2 - j.val = n - 1 then x
       else v ⟨n - 2 - (n - 2 - j.val), by omega⟩) := by
    by_cases hjm : j.val < n - 2
    · rw [dif_pos hjm, dif_neg (by omega), dif_neg (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
    · rw [dif_neg hjm, dif_pos (by omega)]
  exact congrArg₂ K harg1 harg2

private lemma T_sliceLad_pow_entry (n : ℕ) (hn : 3 ≤ n) (Jp Jl a τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    ∀ (M : ℕ) (σ σ' : LadderCfg n),
      ((T_sliceLad n hn Jp Jl a τ g) ^ M) σ σ' =
        ∑ c : Fin M → Fin n → Fin 7,
          ∏ s : Fin n,
            (sliceProd4 (fun t : Fin M => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (c t) s)) (σ s) (σ' s)
  | 0, σ, σ' => by
      simp only [pow_zero, Matrix.one_apply, sliceProd4, Fintype.sum_unique]
      by_cases h : σ = σ'
      · subst h; rw [if_pos rfl]
        exact (Finset.prod_eq_one fun s _ => Matrix.one_apply_eq (σ s)).symm
      · rw [if_neg h]
        have hex : ∃ s : Fin n, σ s ≠ σ' s := by
          by_contra hall; push_neg at hall; exact h (funext hall)
        rcases hex with ⟨s, hs⟩; symm
        exact Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.one_apply_ne hs)
  | M + 1, σ, σ' => by
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [T_sliceLad_pow_entry n hn Jp Jl a τ g M, T_sliceLad, Matrix.of_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (LadderCfg n)))]
      let H : (Fin M → Fin n → Fin 7) × (Fin n → Fin 7) → ℝ := fun p =>
        ∑ μ : LadderCfg n,
          (∏ s : Fin n, sliceProd4 (fun t => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (p.1 t) s) (σ s) (μ s)) *
          (∏ s : Fin n, (diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g p.2 s) (μ s) (σ' s))
      change (∑ c1, ∑ c2, H (c1, c2)) = _
      rw [(Fintype.sum_prod_type H).symm]
      let e : (Fin M → Fin n → Fin 7) × (Fin n → Fin 7) ≃ (Fin (M + 1) → Fin n → Fin 7) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun c => (fun t : Fin M => c t.castSucc, c (Fin.last M))
          left_inv := fun ⟨c1, c2⟩ => by ext t s <;> simp
          right_inv := fun c => by ext t s; refine Fin.lastCases ?_ ?_ t <;> simp }
      refine Fintype.sum_equiv e H _ fun ⟨c1, c2⟩ => ?_
      dsimp only [H]
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (s : Fin n) (a4 : Fin 4) =>
        sliceProd4 (fun t => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (c1 t) s) (σ s) a4 *
        (diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g c2 s) a4 (σ' s))]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hcast : (fun t : Fin M => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (e (c1, c2) t.castSucc) s) =
          (fun t : Fin M => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (c1 t) s) :=
        funext fun t => by simp [e]
      have hlast : e (c1, c2) (Fin.last M) = c2 := by simp [e]
      change ∑ a4 : Fin 4, sliceProd4 (fun t => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (c1 t) s) (σ s) a4 *
          (diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g c2 s) a4 (σ' s) =
        (sliceProd4 (fun t : Fin M => diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (e (c1, c2) t.castSucc) s) *
          (diagExp4 τ Jp a * sitePhiLad n hn (Jl * τ / 2) g (e (c1, c2) (Fin.last M)) s)) (σ s) (σ' s)
      rw [hcast, hlast, Matrix.mul_apply]

theorem trace_K_lad_pow_mul_U_eq_trace_T_sliceLad_pow {n : ℕ} (hn : 3 ≤ n) (M : ℕ)
    (Jp Jl a b : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace ((K_lad M Jp Jl a b) ^ n * U_lad M g) =
      Matrix.trace ((T_sliceLad n hn Jp Jl a (b / (M : ℝ)) g) ^ M) := by
  rw [trace_pow_mul_eq_cycle_sum4 _ _ hn]
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, T_sliceLad_pow_entry n hn Jp Jl a (b / (M : ℝ)) g M]
  rw [Finset.sum_comm]
  let e : (Fin n → Word7 M) ≃ (Fin M → Fin n → Fin 7) :=
    { toFun := fun w t s => w s t
      invFun := fun c s t => c t s
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hsplit : ∀ f : Fin n → ℝ,
      (∏ s : Fin n, f s) = f ⟨0, by omega⟩ * ∏ j : Fin (n - 1), f ⟨j.val + 1, by omega⟩ := fun f => by
    let e' : Option (Fin (n - 1)) ≃ Fin n :=
      { toFun := fun o => match o with
          | none => ⟨0, by omega⟩
          | some j => ⟨j.val + 1, by omega⟩
        invFun := fun s => if h : s.val = 0 then none else some ⟨s.val - 1, by omega⟩
        left_inv := fun o => by cases o <;> simp
        right_inv := fun s => by
          by_cases h : s.val = 0
          · simp [h]; exact Fin.ext h.symm
          · simp [h]; ext; dsimp; omega }
    rw [← Fintype.prod_equiv e' (fun o => f (e' o)) f (fun _ => rfl), Fintype.prod_option]; rfl
  rw [← Fintype.prod_sum (fun (s : Fin n) (a4 : Fin 4) =>
    (sliceProd4 fun t => diagExp4 (b / (M : ℝ)) Jp a *
      sitePhiLad n hn (Jl * (b / (M : ℝ)) / 2) g (e w t) s) a4 a4), hsplit]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [K_lad_mul_U_entry]; unfold Matrix.trace
    refine Finset.sum_congr rfl fun a4 _ => by simp [Matrix.diag_apply, e, sitePhiLad]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [K_lad, Matrix.of_apply, Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun a4 _ => by simp [e, sitePhiLad]

section SliceLimit4
open scoped Matrix.Norms.Operator

private def tensorProd4 (n : ℕ) (A : Fin n → Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  Matrix.of fun σ σ' => ∏ s : Fin n, A s (σ s) (σ' s)

private def diagExpRing4 (n : ℕ) (Jp a τ : ℝ) : Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  Matrix.diagonal (fun σ : LadderCfg n => ∏ s : Fin n, diagExp4 τ Jp a (σ s) (σ s))

private def B_sliceLad (n : ℕ) (hn : 3 ≤ n) (τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LadderCfg n) (LadderCfg n) ℝ :=
  ∑ c : Fin n → Fin 7, tensorProd4 n (sitePhiLad n hn τ g c)

private lemma T_sliceLad_eq_mul (n : ℕ) (hn : 3 ≤ n) (Jp Jl a τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    T_sliceLad n hn Jp Jl a τ g = diagExpRing4 n Jp a τ * B_sliceLad n hn (Jl * τ / 2) g := by
  ext σ σ'
  simp only [T_sliceLad, B_sliceLad, diagExpRing4, tensorProd4, Matrix.of_apply, Matrix.diagonal_mul,
    Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => by simp only [diagExp4, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]

private lemma diagExpRing4_eq_exp (n : ℕ) (Jp a τ : ℝ) :
    diagExpRing4 n Jp a τ =
      NormedSpace.exp ((-τ) • (Jp • V_rung_op n + (a * (n : ℝ)) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ))) := by
  have hdiag : Jp • V_rung_op n + (a * (n : ℝ)) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) =
      Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) := by
    rw [V_rung_op_eq_diagonal]
    ext σ τ'; by_cases h : σ = τ'
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · simp [h]
  rw [hdiag]
  have hsmul : (-τ) • Matrix.diagonal (fun σ : LadderCfg n => ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) =
      Matrix.diagonal (fun σ : LadderCfg n => (-τ) * ∑ j : Fin n, (Jp * V_rung_mat (σ j) (σ j) + a)) := by
    ext σ σ'; by_cases h : σ = σ' <;> simp [h]
  rw [hsmul, exp_diagonal_real]
  ext σ σ'
  simp only [diagExpRing4, Matrix.diagonal_apply]
  split_ifs with h
  · rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    generalize σ j = u
    fin_cases u <;> (simp [-Real.exp_eq_exp, diagExp4, V_rung_mat]; congr 1; ring)
  · rfl

private lemma PhiTwistLad_zero_zero (τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) :
    PhiTwistLad τ g 0 0 = 1 := by
  have h00 : lift7 g 0 0 = 1 := by simp [lift7]
  have h0s : ∀ k : Fin 6, lift7 g k.succ 0 = 0 := fun k => by fin_cases k <;> simp [lift7]
  simp [PhiTwistLad, Fin.sum_univ_succ, h00, h0s, PhiLad_zero_zero]

private lemma PhiTwistLad_succ_zero (τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 6) :
    PhiTwistLad τ g k.succ 0 = Real.sqrt τ • opLad k := by
  have h00 : lift7 g 0 0 = 1 := by simp [lift7]
  have h0s : ∀ j : Fin 6, lift7 g j.succ 0 = 0 := fun j => by fin_cases j <;> simp [lift7]
  simp [PhiTwistLad, Fin.sum_univ_succ, h00, h0s, PhiLad_succ_zero]

private lemma PhiTwistLad_zero_succ {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g)
    (τ : ℝ) (k : Fin 6) :
    PhiTwistLad τ g 0 k.succ = Real.sqrt τ • (liftRot g * opLad k * (liftRot g)ᵀ) := by
  have hs0 : lift7 g 0 k.succ = 0 := by fin_cases k <;> simp [lift7]
  rw [liftRot_cov_opLad hg k, Finset.smul_sum]
  simp [PhiTwistLad, Fin.sum_univ_succ, hs0, PhiLad_zero_succ, smul_smul, mul_comm]

private lemma PhiTwistLad_succ_succ (τ : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (k l : Fin 6) :
    PhiTwistLad τ g k.succ l.succ = 0 := by
  have hs0 : lift7 g 0 l.succ = 0 := by fin_cases l <;> simp [lift7]
  simp [PhiTwistLad, Fin.sum_univ_succ, hs0, PhiLad_succ_succ]

private lemma tensorProd4_one (n : ℕ) : tensorProd4 n (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
  ext σ σ'; simp only [tensorProd4, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = σ'
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ s : Fin n, σ s ≠ σ' s := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    rcases hex with ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

private lemma tensorProd4_two_sites {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    tensorProd4 n (fun s => if s = j then A else if s = k then B else 1) =
      singleSite4 n j A * singleSite4 n k B := by
  ext σ σ'
  simp only [tensorProd4, Matrix.of_apply]
  rw [Matrix.mul_apply]
  let μ : LadderCfg n := Function.update σ j (σ' j)
  rw [Finset.sum_eq_single μ]
  · simp only [singleSite4, Matrix.of_apply]
    have h1 : ∀ m : Fin n, m ≠ j → σ m = μ m := fun m hm => by simp [μ, Function.update_of_ne hm]
    have hμj : μ j = σ' j := by simp [μ]
    have hμk : μ k = σ k := by simp [μ, Function.update_of_ne hjk.symm]
    have h2 : (∀ m : Fin n, m ≠ k → μ m = σ' m) ↔ (∀ m : Fin n, m ≠ j → m ≠ k → σ m = σ' m) := by
      constructor
      · intro h m hmj hmk; rw [h1 m hmj]; exact h m hmk
      · intro h m hmk
        by_cases hmj : m = j
        · rw [hmj]; exact hμj
        · rw [← h1 m hmj]; exact h m hmj hmk
    simp only [if_pos h1, h2, hμj, hμk]
    by_cases hall : ∀ m : Fin n, m ≠ j → m ≠ k → σ m = σ' m
    · rw [if_pos hall]
      have hsplit : (∏ s : Fin n, (if s = j then A else if s = k then B else 1) (σ s) (σ' s)) =
          A (σ j) (σ' j) * B (σ k) (σ' k) *
            ∏ s ∈ (Finset.univ.erase j).erase k, (1 : Matrix (Fin 4) (Fin 4) ℝ) (σ s) (σ' s) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hkmem]
        simp only [ite_true, hjk.symm, ite_false]
        rw [mul_assoc]; congr 2
        refine Finset.prod_congr rfl fun s hs => ?_
        have hsk : s ≠ k := (Finset.mem_erase.mp hs).1
        have hsj : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [hsj, hsk]
      rw [hsplit]
      have hone : ∏ s ∈ (Finset.univ.erase j).erase k, (1 : Matrix (Fin 4) (Fin 4) ℝ) (σ s) (σ' s) = 1 := by
        refine Finset.prod_eq_one fun s hs => ?_
        have hsk : s ≠ k := (Finset.mem_erase.mp hs).1
        have hsj : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [Matrix.one_apply, hall s hsj hsk]
      rw [hone, mul_one]
    · rw [if_neg hall, mul_zero]
      push_neg at hall
      rcases hall with ⟨m, hmj, hmk, hmne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hmj, hmk, Matrix.one_apply, hmne])
  · intro ρ _ hρ
    simp only [singleSite4, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; apply hρ; funext m
      by_cases hmj : m = j
      · rw [hmj]; simp [μ, h2 j hjk]
      · simp [μ, Function.update_of_ne hmj, (h1 m hmj).symm]
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ μ) h

private lemma sitePhiLad_single_bond {n : ℕ} (hn : 3 ≤ n) {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsSpin1Rot g) {τ : ℝ} (hτ : 0 ≤ τ) (j : Fin n) (u : Fin 6) :
    tensorProd4 n (sitePhiLad n hn τ g (Function.update (0 : Fin n → Fin 7) j u.succ)) =
      τ • (singleSite4 n j (opLad u) *
        singleSite4 n (nextSite hn j)
          (liftRot (if j.val + 1 = n then g else rotI) * opLad u *
            (liftRot (if j.val + 1 = n then g else rotI))ᵀ)) := by
  let c : Fin n → Fin 7 := Function.update (0 : Fin n → Fin 7) j u.succ
  let k : Fin n := nextSite hn j
  have hjk : j ≠ k := ne_nextSite hn j
  let g_eff : Matrix (Fin 3) (Fin 3) ℝ := if j.val + 1 = n then g else rotI
  have hsite : ∀ s : Fin n,
      sitePhiLad n hn τ g c s =
        if s = j then Real.sqrt τ • opLad u
        else if s = k then Real.sqrt τ • (liftRot g_eff * opLad u * (liftRot g_eff)ᵀ)
        else 1 := fun s => by
    unfold sitePhiLad
    by_cases hs0 : s.val = 0
    · rw [if_pos hs0]
      by_cases hj0 : j = s
      · subst hj0
        have hlast_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
          intro h; have h1 : n - 1 = j.val := congrArg Fin.val h; omega
        simp only [c, Function.update_self, Function.update_of_ne hlast_ne, Pi.zero_apply,
          PhiTwistLad_succ_zero, ite_true]
      · have hcs : c s = 0 := by simp [c, Function.update_of_ne (Ne.symm hj0)]
        by_cases hjlast : j.val + 1 = n
        · have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by omega)
          have hks : s = k := Fin.ext (by rw [hs0]; simp [k, nextSite, hjlast])
          have hclast : c ⟨n - 1, by omega⟩ = u.succ := by rw [← hjeq]; simp [c]
          rw [hcs, hclast, PhiTwistLad_zero_succ hg, if_neg (Ne.symm hj0), if_pos hks]
          simp [g_eff, hjlast]
        · have hne_last : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
            intro h; have h1 : n - 1 = j.val := congrArg Fin.val h; have hjlt := j.isLt; omega
          have hks : s ≠ k := by
            intro h; have h1 : s.val = (j.val + 1) % n := congrArg Fin.val h; have := j.isLt
            rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          simp [c, hcs, Function.update_of_ne hne_last, PhiTwistLad_zero_zero, Ne.symm hj0, hks]
    · rw [if_neg hs0]
      have hprev_eq : (⟨s.val - 1, by omega⟩ : Fin n) = j ↔ s = k := by
        constructor
        · intro h; have hv : s.val - 1 = j.val := congrArg Fin.val h; have := s.isLt
          ext; simp only [k, nextSite]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · intro h; have hv : s.val = (j.val + 1) % n := congrArg Fin.val h; have := j.isLt
          by_cases hjlast : j.val + 1 = n
          · rw [hjlast, Nat.mod_self] at hv; exact absurd hv hs0
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; ext; dsimp; omega
      by_cases hjs : s = j
      · have hne_prev : (⟨s.val - 1, by omega⟩ : Fin n) ≠ j := by
          intro h; have h1 : s.val - 1 = j.val := congrArg Fin.val h
          have h2 : s.val = j.val := congrArg Fin.val hjs; omega
        have hcp : c ⟨s.val - 1, by omega⟩ = 0 := by simp [c, Function.update_of_ne hne_prev]
        have hcs : c s = u.succ := by simp [c, hjs]
        rw [hcp, hcs, if_pos hjs]; rfl
      · have hcs : c s = 0 := by simp [c, Function.update_of_ne hjs]
        by_cases hsk : s = k
        · have hprev_j : (⟨s.val - 1, by omega⟩ : Fin n) = j := hprev_eq.mpr hsk
          have hjnotlast : j.val + 1 ≠ n := by
            intro hlast; have hv : s.val = (j.val + 1) % n := congrArg Fin.val hsk
            rw [hlast, Nat.mod_self] at hv; exact hs0 hv
          have hcp : c ⟨s.val - 1, by omega⟩ = u.succ := by simp [c, hprev_j]
          rw [hcs, hcp, if_neg hjs, if_pos hsk]
          simp only [g_eff, hjnotlast, ite_false, liftRot_rotI, Matrix.one_mul,
            Matrix.transpose_one, Matrix.mul_one]
          rfl
        · have hne_prev : (⟨s.val - 1, by omega⟩ : Fin n) ≠ j := fun h => hsk (hprev_eq.mp h)
          simp [c, hcs, Function.update_of_ne hne_prev, hjs, hsk, PhiLad]
  have htp : tensorProd4 n (sitePhiLad n hn τ g c) =
      tensorProd4 n (fun s => if s = j then Real.sqrt τ • opLad u
        else if s = k then Real.sqrt τ • (liftRot g_eff * opLad u * (liftRot g_eff)ᵀ) else 1) := by
    congr 1; funext s; exact hsite s
  rw [htp, tensorProd4_two_sites hjk]
  have hss1 : singleSite4 n j (Real.sqrt τ • opLad u) = Real.sqrt τ • singleSite4 n j (opLad u) := by
    ext σ σ'; simp only [singleSite4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hss2 : singleSite4 n k (Real.sqrt τ • (liftRot g_eff * opLad u * (liftRot g_eff)ᵀ)) =
      Real.sqrt τ • singleSite4 n k (liftRot g_eff * opLad u * (liftRot g_eff)ᵀ) := by
    ext σ σ'; simp only [singleSite4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hss1, hss2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hτ]

private def sitePhiLadUnit (n : ℕ) (hn : 3 ≤ n) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin n → Fin 7) (s : Fin n) : Matrix (Fin 4) (Fin 4) ℝ :=
  sitePhiLad n hn 1 g c s

private lemma sitePhiLad_eq_smul_unit (n : ℕ) (hn : 3 ≤ n) {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsSpin1Rot g) {τ : ℝ} (hτ : 0 ≤ τ) (c : Fin n → Fin 7) (s : Fin n) :
    sitePhiLad n hn τ g c s =
      ((if c s = 0 then 1 else Real.sqrt τ) *
       (if c (if s.val = 0 then ⟨n - 1, by omega⟩ else ⟨s.val - 1, by omega⟩) = 0 then 1 else Real.sqrt τ)) •
        sitePhiLadUnit n hn g c s := by
  unfold sitePhiLadUnit sitePhiLad
  by_cases hs0 : s.val = 0
  · simp only [hs0, ite_true]
    generalize c s = u; generalize c ⟨n - 1, by omega⟩ = v
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => simp [PhiTwistLad_zero_zero]
      | succ l => simp [PhiTwistLad_zero_succ hg, Real.sqrt_one, Fin.succ_ne_zero]
    | succ k =>
      cases v using Fin.cases with
      | zero => simp [PhiTwistLad_succ_zero, Real.sqrt_one, Fin.succ_ne_zero]
      | succ l => simp [PhiTwistLad_succ_succ]
  · simp only [hs0, ite_false]
    generalize c s = u; generalize c ⟨s.val - 1, by omega⟩ = v
    cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => simp [PhiLad]
      | succ l =>
        simp only [ite_true, Fin.succ_ne_zero, ite_false, one_mul]
        change Real.sqrt τ • opLad l = Real.sqrt τ • (Real.sqrt 1 • opLad l); simp [Real.sqrt_one]
    | succ k =>
      cases v using Fin.cases with
      | zero =>
        simp only [ite_true, Fin.succ_ne_zero, ite_false, mul_one]
        change Real.sqrt τ • opLad k = Real.sqrt τ • (Real.sqrt 1 • opLad k); simp [Real.sqrt_one]
      | succ l => change (0 : Matrix (Fin 4) (Fin 4) ℝ) = _ • (0 : Matrix (Fin 4) (Fin 4) ℝ); simp

private lemma tensorProd4_sitePhiLad_eq_pow_mul_unit (n : ℕ) (hn : 3 ≤ n)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) {τ : ℝ} (hτ : 0 ≤ τ) (c : Fin n → Fin 7) :
    tensorProd4 n (sitePhiLad n hn τ g c) =
      (τ ^ (Finset.univ.filter fun j : Fin n => c j ≠ 0).card) • tensorProd4 n (sitePhiLadUnit n hn g c) := by
  ext σ σ'
  simp only [tensorProd4, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hrew : ∀ s : Fin n,
      sitePhiLad n hn τ g c s (σ s) (σ' s) =
        ((if c s = 0 then 1 else Real.sqrt τ) *
         (if c (if s.val = 0 then ⟨n - 1, by omega⟩ else ⟨s.val - 1, by omega⟩) = 0 then 1 else Real.sqrt τ)) *
          sitePhiLadUnit n hn g c s (σ s) (σ' s) := fun s => by
    rw [sitePhiLad_eq_smul_unit n hn hg hτ c s]; rfl
  simp_rw [hrew, Finset.prod_mul_distrib]; congr 1
  let prev : Fin n ≃ Fin n :=
    { toFun := fun s => if s.val = 0 then ⟨n - 1, by omega⟩ else ⟨s.val - 1, by omega⟩
      invFun := fun s => nextSite hn s
      left_inv := fun s => by
        by_cases h : s.val = 0
        · simp only [h, ite_true, nextSite]; ext; dsimp
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; exact h.symm
        · simp only [h, ite_false, nextSite]; ext; dsimp
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt s.isLt]
      right_inv := fun s => by
        by_cases h : s.val + 1 = n
        · have hmod : (nextSite hn s).val = 0 := by simp [nextSite, h]
          simp only [hmod, ite_true]; ext; dsimp; omega
        · have hmod : (nextSite hn s).val = s.val + 1 := by simp only [nextSite]; exact Nat.mod_eq_of_lt (by omega)
          have hne0 : (nextSite hn s).val ≠ 0 := by omega
          simp only [hne0, ite_false]; ext; dsimp; omega }
  have hprev : (∏ s : Fin n, if c (prev s) = 0 then (1 : ℝ) else Real.sqrt τ) =
      ∏ s : Fin n, if c s = 0 then (1 : ℝ) else Real.sqrt τ :=
    Fintype.prod_equiv prev _ _ fun _ => rfl
  change (∏ s : Fin n, if c s = 0 then (1 : ℝ) else Real.sqrt τ) *
      (∏ s : Fin n, if c (prev s) = 0 then (1 : ℝ) else Real.sqrt τ) = _
  rw [hprev, ← Finset.prod_mul_distrib]
  have hpair : ∀ s : Fin n,
      (if c s = 0 then (1 : ℝ) else Real.sqrt τ) * (if c s = 0 then (1 : ℝ) else Real.sqrt τ) =
        if c s ≠ 0 then τ else 1 := fun s => by
    by_cases h : c s = 0 <;> simp [h, Real.mul_self_sqrt hτ]
  simp_rw [hpair, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- **First-order Lie–Trotter convergence for the 2-leg spin-1/2 ladder**:
for EVERY `n ≥ 3`, `Jp : ℝ`, `Jl ≥ 0`, `a : ℝ`, `b > 0`, and `IsSpin1Rot g`:
`Tr((K_lad M Jp Jl a b)^n * U_lad M g) → Z_ladder n hn Jp Jl a g b` as `M → ∞`! -/
theorem tendsto_trace_K_lad_pow_mul_U {n : ℕ} (hn : 3 ≤ n) (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl)
    (a : ℝ) {b : ℝ} (hb : 0 < b) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    Tendsto (fun M : ℕ => Matrix.trace ((K_lad M Jp Jl a b) ^ n * U_lad M g))
      atTop (nhds (Z_ladder n hn Jp Jl a g b)) := by
  simp_rw [trace_K_lad_pow_mul_U_eq_trace_T_sliceLad_pow hn]
  unfold Z_ladder
  let S_hi : Finset (Fin n → Fin 7) :=
    Finset.univ.filter fun c => 2 ≤ (Finset.univ.filter fun j : Fin n => c j ≠ 0).card
  let C_B : ℝ := ∑ c ∈ S_hi, ‖tensorProd4 n (sitePhiLadUnit n hn g c)‖
  have hCB_nn : 0 ≤ C_B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB_decomp : ∀ {τ : ℝ}, 0 ≤ τ → Jl * τ / 2 ≤ 1 →
      ‖B_sliceLad n hn (Jl * τ / 2) g - (1 + (-τ) • (Jl • H_leg_RP n hn g))‖ ≤
        C_B * (Jl / 2) ^ 2 * τ ^ 2 := by
    intro τ hτ0 hτe1
    let τe := Jl * τ / 2
    have hτe0 : 0 ≤ τe := by positivity
    let S_0 : Finset (Fin n → Fin 7) :=
      Finset.univ.filter fun c => (Finset.univ.filter fun j : Fin n => c j ≠ 0).card = 0
    let S_1 : Finset (Fin n → Fin 7) :=
      Finset.univ.filter fun c => (Finset.univ.filter fun j : Fin n => c j ≠ 0).card = 1
    have hpart : B_sliceLad n hn τe g =
        (∑ c ∈ S_0, tensorProd4 n (sitePhiLad n hn τe g c)) +
        (∑ c ∈ S_1, tensorProd4 n (sitePhiLad n hn τe g c)) +
        (∑ c ∈ S_hi, tensorProd4 n (sitePhiLad n hn τe g c)) := by
      unfold B_sliceLad
      have hdisj01 : Disjoint S_0 S_1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hdisj01hi : Disjoint (S_0 ∪ S_1) S_hi := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        simp only [Finset.mem_union, S_0, S_1, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2; omega
      have huniv : S_0 ∪ S_1 ∪ S_hi = Finset.univ := by
        ext c; simp only [Finset.mem_union, S_0, S_1, S_hi, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [← huniv, Finset.sum_union hdisj01hi, Finset.sum_union hdisj01]
    have hsum0 : ∑ c ∈ S_0, tensorProd4 n (sitePhiLad n hn τe g c) = 1 := by
      have hS0 : S_0 = {0} := by
        ext c
        simp only [S_0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        exact ⟨fun h => funext fun j => by simpa using h j, fun h j => by simp [h]⟩
      rw [hS0, Finset.sum_singleton]
      have hsite0 : sitePhiLad n hn τe g 0 = fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        funext s; unfold sitePhiLad; split_ifs <;> simp [PhiTwistLad_zero_zero, PhiLad]
      rw [hsite0, tensorProd4_one]
    have hsum1 : ∑ c ∈ S_1, tensorProd4 n (sitePhiLad n hn τe g c) = (-τ) • (Jl • H_leg_RP n hn g) := by
      let f1 : Fin n × Fin 6 → (Fin n → Fin 7) := fun p => Function.update 0 p.1 p.2.succ
      have hf1_bij : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin 6)), f1 p ∈ S_1 := fun ⟨j, u⟩ _ => by
        simp only [S_1, f1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfilt : (Finset.univ.filter fun m : Fin n => Function.update (0 : Fin n → Fin 7) j u.succ m ≠ 0) = {j} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hmj : m = j
          · subst hmj; simp
          · simp [Function.update_of_ne hmj, hmj]
        rw [hfilt, Finset.card_singleton]
      have hf1_inj : ∀ p₁ ∈ (Finset.univ : Finset (Fin n × Fin 6)),
          ∀ p₂ ∈ (Finset.univ : Finset (Fin n × Fin 6)), f1 p₁ = f1 p₂ → p₁ = p₂ := by
        intro ⟨j₁, u₁⟩ _ ⟨j₂, u₂⟩ _ h
        have hval := congrFun h j₁
        by_cases hj : j₁ = j₂
        · subst hj; simp only [f1, Function.update_self] at hval
          have : u₁ = u₂ := Fin.succ_inj.mp hval; subst this; rfl
        · simp only [f1, Function.update_self, Function.update_of_ne hj, Pi.zero_apply] at hval
          exact absurd hval (Fin.succ_ne_zero _)
      have hf1_surj : ∀ c ∈ S_1, ∃ p, ∃ _hp : p ∈ (Finset.univ : Finset (Fin n × Fin 6)), f1 p = c := by
        intro c hc
        simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hc
        rcases hc with ⟨j, hj⟩
        have hcj_ne : c j ≠ 0 := by
          have : j ∈ Finset.univ.filter (fun m : Fin n => c m ≠ 0) := by rw [hj]; exact Finset.mem_singleton_self j
          exact (Finset.mem_filter.mp this).2
        obtain ⟨u, hu⟩ := Fin.eq_succ_of_ne_zero hcj_ne
        refine ⟨(j, u), Finset.mem_univ _, ?_⟩
        funext m
        by_cases hmj : m = j
        · subst hmj; simp [f1, hu]
        · have hm0 : c m = 0 := by
            by_contra hne
            have : m ∈ Finset.univ.filter (fun m : Fin n => c m ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [hj, Finset.mem_singleton] at this; exact hmj this
          simp [f1, Function.update_of_ne hmj, hm0]
      rw [← Finset.sum_bij (fun p _ => f1 p) hf1_bij hf1_inj hf1_surj (fun _ _ => rfl)]
      rw [Fintype.sum_prod_type]
      unfold H_leg_RP bondOpRP
      rw [smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      have hsc : (-τ * Jl) * -(1 / 2 : ℝ) = τe := by dsimp [τe]; ring
      rw [hsc, Finset.smul_sum]
      dsimp only [f1]
      simp_rw [sitePhiLad_single_bond hn hg hτe0 j]
      let e6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
        { toFun := fun s => match s with
            | Sum.inl α => ⟨α.val, by omega⟩
            | Sum.inr α => ⟨α.val + 3, by omega⟩
          invFun := fun u => if h : u.val < 3 then Sum.inl ⟨u.val, h⟩ else Sum.inr ⟨u.val - 3, by omega⟩
          left_inv := fun s => by
            cases s with
            | inl α => simp [α.isLt]
            | inr α => simp [show ¬(α.val + 3 < 3) by omega]
          right_inv := fun u => by
            by_cases h : u.val < 3
            · simp [h]
            · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
      rw [← Fintype.sum_equiv e6 _ _ (fun _ => rfl), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : opLad (e6 (Sum.inl α)) = G_lad α := by simp [e6, opLad, α.isLt]
      have h2 : opLad (e6 (Sum.inr α)) = D_lad α := by
        simp [e6, opLad, show ¬(α.val + 3 < 3) by omega]
      rw [h1, h2, smul_add]
    rw [hpart, hsum0, hsum1, add_sub_cancel_left]
    calc ‖∑ c ∈ S_hi, tensorProd4 n (sitePhiLad n hn τe g c)‖
        ≤ ∑ c ∈ S_hi, ‖tensorProd4 n (sitePhiLad n hn τe g c)‖ := norm_sum_le _ _
      _ = ∑ c ∈ S_hi, τe ^ (Finset.univ.filter fun j : Fin n => c j ≠ 0).card *
            ‖tensorProd4 n (sitePhiLadUnit n hn g c)‖ := by
          refine Finset.sum_congr rfl fun c _ => by
            rw [tensorProd4_sitePhiLad_eq_pow_mul_unit n hn hg hτe0 c, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg hτe0 _)]
      _ ≤ ∑ c ∈ S_hi, τe ^ 2 * ‖tensorProd4 n (sitePhiLadUnit n hn g c)‖ := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcard : 2 ≤ (Finset.univ.filter fun j : Fin n => c j ≠ 0).card := (Finset.mem_filter.mp hc).2
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτe0 hτe1 hcard) (norm_nonneg _)
      _ = C_B * (Jl / 2) ^ 2 * τ ^ 2 := by rw [← Finset.mul_sum]; dsimp [τe, C_B]; ring
  let H_O : Matrix (LadderCfg n) (LadderCfg n) ℝ :=
    Jp • V_rung_op n + (a * (n : ℝ)) • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)
  let H_B : Matrix (LadderCfg n) (LadderCfg n) ℝ := Jl • H_leg_RP n hn g
  let C_B' : ℝ := C_B * (Jl / 2) ^ 2
  have hCB'_nn : 0 ≤ C_B' := by positivity
  let C_V : ℝ := ‖H_O‖ ^ 2 * Real.exp ‖H_O‖
  let C_tot : ℝ := C_V * (1 + ‖H_B‖ + C_B') + ‖H_O‖ * (‖H_B‖ + C_B') + C_B'
  have hCtot_nn : 0 ≤ C_tot := by positivity
  obtain ⟨M₀, hM₀_gt⟩ := exists_nat_gt (max (max b (Jl * b / 2)) 1)
  have hM₀_ge1 : 1 ≤ M₀ := by
    have : (1 : ℝ) < (M₀ : ℝ) := lt_of_le_of_lt (le_max_right _ 1) hM₀_gt
    exact_mod_cast this.le
  refine tendsto_trace_pow_of_first_order
    (X := fun M => T_sliceLad n hn Jp Jl a (b / (M : ℝ)) g)
    (A := (-b) • H_RP_shifted n hn Jp Jl a g)
    (C := C_tot * b ^ 2) (by positivity) hM₀_ge1 ?_
  intro M hM
  let τ : ℝ := b / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_trans hM₀_ge1 hM))
  have hτ0 : 0 ≤ τ := div_nonneg hb.le hMpos.le
  have hMM : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]; rw [div_le_one hMpos]
    have : b < (M₀ : ℝ) := lt_of_le_of_lt ((le_max_left b _).trans (le_max_left _ 1)) hM₀_gt
    linarith
  have hτe1 : Jl * τ / 2 ≤ 1 := by
    have : Jl * b / 2 < (M₀ : ℝ) := lt_of_le_of_lt ((le_max_right b _).trans (le_max_left _ 1)) hM₀_gt
    have heq : Jl * τ / 2 = (Jl * b / 2) / (M : ℝ) := by dsimp [τ]; ring
    rw [heq, div_le_one hMpos]; linarith
  have hA_eq : ((M : ℝ)⁻¹) • ((-b) • H_RP_shifted n hn Jp Jl a g) = (-τ) • H_B + (-τ) • H_O := by
    have hsplit : H_RP_shifted n hn Jp Jl a g = H_B + H_O := by
      unfold H_RP_shifted H_RP_ladder; dsimp [H_B, H_O]; abel
    have hτeq : (M : ℝ)⁻¹ * (-b) = -τ := by dsimp [τ]; ring
    rw [hsplit, smul_smul, hτeq, smul_add]
  rw [hA_eq, T_sliceLad_eq_mul, diagExpRing4_eq_exp]
  let EV := NormedSpace.exp ((-τ) • H_O)
  let rV := EV - 1 - (-τ) • H_O
  let rB := B_sliceLad n hn (Jl * τ / 2) g - (1 + (-τ) • H_B)
  have hrV : ‖rV‖ ≤ C_V * τ ^ 2 := by
    have h1 := PurityBootstrap.LieTrotter.norm_exp_sub_one_sub_le ((-τ) • H_O)
    have hn1 : ‖(-τ) • H_O‖ = τ * ‖H_O‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ0]
    have hexp : Real.exp (τ * ‖H_O‖) ≤ Real.exp ‖H_O‖ := Real.exp_le_exp.mpr (by nlinarith [norm_nonneg H_O])
    calc ‖rV‖ ≤ ‖(-τ) • H_O‖ ^ 2 * Real.exp ‖(-τ) • H_O‖ := h1
      _ = (τ * ‖H_O‖) ^ 2 * Real.exp (τ * ‖H_O‖) := by rw [hn1]
      _ ≤ (τ * ‖H_O‖) ^ 2 * Real.exp ‖H_O‖ := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = C_V * τ ^ 2 := by dsimp [C_V]; ring
  have hrB : ‖rB‖ ≤ C_B' * τ ^ 2 := hB_decomp hτ0 hτe1
  have hB_norm : ‖B_sliceLad n hn (Jl * τ / 2) g‖ ≤ 1 + ‖H_B‖ + C_B' := by
    have hdecomp : B_sliceLad n hn (Jl * τ / 2) g = (1 + (-τ) • H_B) + rB := by dsimp [rB]; abel
    rw [hdecomp]
    have h1 : ‖(1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      have h : Finset.univ.sup (fun i : LadderCfg n => ∑ j : LadderCfg n, ‖(1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) i j‖₊) ≤ 1 := by
        refine Finset.sup_le fun i _ => ?_
        have hs : ∑ j : LadderCfg n, ‖(1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) i j‖₊ = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        exact hs.le
      exact_mod_cast h
    have h2 : ‖(-τ) • H_B‖ ≤ ‖H_B‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ0]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ1
    have h3 : ‖rB‖ ≤ C_B' := hrB.trans (mul_le_of_le_one_right hCB'_nn (by nlinarith))
    calc ‖1 + (-τ) • H_B + rB‖ ≤ ‖1 + (-τ) • H_B‖ + ‖rB‖ := norm_add_le _ _
      _ ≤ (‖(1 : Matrix (LadderCfg n) (LadderCfg n) ℝ)‖ + ‖(-τ) • H_B‖) + ‖rB‖ := by linarith [norm_add_le (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) ((-τ) • H_B)]
      _ ≤ 1 + ‖H_B‖ + C_B' := by linarith
  have hdiff : EV * B_sliceLad n hn (Jl * τ / 2) g - (1 + ((-τ) • H_B + (-τ) • H_O)) =
      rV * B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * ((-τ) • H_B + rB) + rB := by
    have hEV : EV = 1 + (-τ) • H_O + rV := by dsimp [rV]; abel
    have hBB : B_sliceLad n hn (Jl * τ / 2) g = 1 + (-τ) • H_B + rB := by dsimp [rB]; abel
    have h12 : B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * B_sliceLad n hn (Jl * τ / 2) g =
        (1 + (-τ) • H_B + rB) + ((-τ) • H_O) * (1 + ((-τ) • H_B + rB)) := by
      rw [hBB]; congr 2; abel
    calc EV * B_sliceLad n hn (Jl * τ / 2) g - (1 + ((-τ) • H_B + (-τ) • H_O))
        = (1 + (-τ) • H_O + rV) * B_sliceLad n hn (Jl * τ / 2) g - (1 + ((-τ) • H_B + (-τ) • H_O)) := by rw [hEV]
      _ = B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * B_sliceLad n hn (Jl * τ / 2) g +
            rV * B_sliceLad n hn (Jl * τ / 2) g - (1 + ((-τ) • H_B + (-τ) • H_O)) := by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
      _ = (1 + (-τ) • H_B + rB) + ((-τ) • H_O) * (1 + ((-τ) • H_B + rB)) +
            rV * B_sliceLad n hn (Jl * τ / 2) g - (1 + ((-τ) • H_B + (-τ) • H_O)) := by
            rw [h12]
      _ = rV * B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * ((-τ) • H_B + rB) + rB := by
            rw [Matrix.mul_add, Matrix.mul_one]; abel
  rw [hdiff]
  have hterm1 : ‖rV * B_sliceLad n hn (Jl * τ / 2) g‖ ≤ C_V * (1 + ‖H_B‖ + C_B') * τ ^ 2 := by
    calc ‖rV * B_sliceLad n hn (Jl * τ / 2) g‖ ≤ ‖rV‖ * ‖B_sliceLad n hn (Jl * τ / 2) g‖ := norm_mul_le _ _
      _ ≤ (C_V * τ ^ 2) * (1 + ‖H_B‖ + C_B') := mul_le_mul hrV hB_norm (norm_nonneg _) (by positivity)
      _ = C_V * (1 + ‖H_B‖ + C_B') * τ ^ 2 := by ring
  have hterm2 : ‖((-τ) • H_O) * ((-τ) • H_B + rB)‖ ≤ ‖H_O‖ * (‖H_B‖ + C_B') * τ ^ 2 := by
    have hO : ‖(-τ) • H_O‖ = τ * ‖H_O‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ0]
    have hB1 : ‖(-τ) • H_B + rB‖ ≤ τ * (‖H_B‖ + C_B') := by
      calc ‖(-τ) • H_B + rB‖ ≤ ‖(-τ) • H_B‖ + ‖rB‖ := norm_add_le _ _
        _ ≤ τ * ‖H_B‖ + C_B' * τ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ0]; linarith
        _ ≤ τ * ‖H_B‖ + C_B' * τ := by
            have hsq : C_B' * τ ^ 2 ≤ C_B' * τ := mul_le_mul_of_nonneg_left (by nlinarith) hCB'_nn
            linarith
        _ = τ * (‖H_B‖ + C_B') := by ring
    calc ‖((-τ) • H_O) * ((-τ) • H_B + rB)‖ ≤ ‖(-τ) • H_O‖ * ‖(-τ) • H_B + rB‖ := norm_mul_le _ _
      _ ≤ (τ * ‖H_O‖) * (τ * (‖H_B‖ + C_B')) := by rw [hO]; exact mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = ‖H_O‖ * (‖H_B‖ + C_B') * τ ^ 2 := by ring
  have htotal : ‖rV * B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * ((-τ) • H_B + rB) + rB‖ ≤ C_tot * τ ^ 2 := by
    calc ‖rV * B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * ((-τ) • H_B + rB) + rB‖
        ≤ ‖rV * B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * ((-τ) • H_B + rB)‖ + ‖rB‖ := norm_add_le _ _
      _ ≤ ‖rV * B_sliceLad n hn (Jl * τ / 2) g‖ + ‖((-τ) • H_O) * ((-τ) • H_B + rB)‖ + ‖rB‖ := by
          linarith [norm_add_le (rV * B_sliceLad n hn (Jl * τ / 2) g) (((-τ) • H_O) * ((-τ) • H_B + rB))]
      _ ≤ C_V * (1 + ‖H_B‖ + C_B') * τ ^ 2 + ‖H_O‖ * (‖H_B‖ + C_B') * τ ^ 2 + C_B' * τ ^ 2 := by linarith
      _ = C_tot * τ ^ 2 := by dsimp [C_tot]; ring
  calc ‖rV * B_sliceLad n hn (Jl * τ / 2) g + ((-τ) • H_O) * ((-τ) • H_B + rB) + rB‖
      ≤ C_tot * τ ^ 2 := htotal
    _ = C_tot * b ^ 2 / ((M : ℝ) ^ 2) := by dsimp [τ]; ring

end SliceLimit4

/-! ## Section 4: Exact 24-Element Integer Octahedral Group `O ⊂ SO(3)` & Group-Algebra `polyO` -/

private def octMatFlat : Array (Array ℤ) := #[
  #[-1, 0, 0, 0, -1, 0, 0, 0, 1],
  #[-1, 0, 0, 0, 1, 0, 0, 0, -1],
  #[1, 0, 0, 0, -1, 0, 0, 0, -1],
  #[1, 0, 0, 0, 1, 0, 0, 0, 1],
  #[-1, 0, 0, 0, 0, -1, 0, -1, 0],
  #[-1, 0, 0, 0, 0, 1, 0, 1, 0],
  #[1, 0, 0, 0, 0, -1, 0, 1, 0],
  #[1, 0, 0, 0, 0, 1, 0, -1, 0],
  #[0, -1, 0, -1, 0, 0, 0, 0, -1],
  #[0, -1, 0, 1, 0, 0, 0, 0, 1],
  #[0, 1, 0, -1, 0, 0, 0, 0, 1],
  #[0, 1, 0, 1, 0, 0, 0, 0, -1],
  #[0, -1, 0, 0, 0, -1, 1, 0, 0],
  #[0, -1, 0, 0, 0, 1, -1, 0, 0],
  #[0, 1, 0, 0, 0, -1, -1, 0, 0],
  #[0, 1, 0, 0, 0, 1, 1, 0, 0],
  #[0, 0, -1, -1, 0, 0, 0, 1, 0],
  #[0, 0, -1, 1, 0, 0, 0, -1, 0],
  #[0, 0, 1, -1, 0, 0, 0, -1, 0],
  #[0, 0, 1, 1, 0, 0, 0, 1, 0],
  #[0, 0, -1, 0, -1, 0, -1, 0, 0],
  #[0, 0, -1, 0, 1, 0, 1, 0, 0],
  #[0, 0, 1, 0, -1, 0, 1, 0, 0],
  #[0, 0, 1, 0, 1, 0, -1, 0, 0]
]

private def octMulArr : Array (Array ℕ) := #[
  #[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12, 19, 18, 17, 16, 23, 22, 21, 20],
  #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13, 18, 19, 16, 17, 22, 23, 20, 21],
  #[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #[6, 7, 5, 4, 3, 2, 0, 1, 15, 14, 12, 13, 10, 11, 9, 8, 22, 23, 21, 20, 19, 18, 16, 17],
  #[7, 6, 4, 5, 2, 3, 1, 0, 14, 15, 13, 12, 11, 10, 8, 9, 23, 22, 20, 21, 18, 19, 17, 16],
  #[4, 5, 7, 6, 1, 0, 2, 3, 13, 12, 14, 15, 8, 9, 11, 10, 20, 21, 23, 22, 17, 16, 18, 19],
  #[5, 4, 6, 7, 0, 1, 3, 2, 12, 13, 15, 14, 9, 8, 10, 11, 21, 20, 22, 23, 16, 17, 19, 18],
  #[11, 9, 10, 8, 19, 17, 18, 16, 3, 1, 2, 0, 23, 21, 22, 20, 7, 5, 6, 4, 15, 13, 14, 12],
  #[10, 8, 11, 9, 18, 16, 19, 17, 2, 0, 3, 1, 22, 20, 23, 21, 6, 4, 7, 5, 14, 12, 15, 13],
  #[9, 11, 8, 10, 17, 19, 16, 18, 1, 3, 0, 2, 21, 23, 20, 22, 5, 7, 4, 6, 13, 15, 12, 14],
  #[8, 10, 9, 11, 16, 18, 17, 19, 0, 2, 1, 3, 20, 22, 21, 23, 4, 6, 5, 7, 12, 14, 13, 15],
  #[14, 13, 15, 12, 23, 20, 22, 21, 7, 4, 6, 5, 18, 17, 19, 16, 2, 1, 3, 0, 11, 8, 10, 9],
  #[15, 12, 14, 13, 22, 21, 23, 20, 6, 5, 7, 4, 19, 16, 18, 17, 3, 0, 2, 1, 10, 9, 11, 8],
  #[12, 15, 13, 14, 21, 22, 20, 23, 5, 6, 4, 7, 16, 19, 17, 18, 0, 3, 1, 2, 9, 10, 8, 11],
  #[13, 14, 12, 15, 20, 23, 21, 22, 4, 7, 5, 6, 17, 18, 16, 19, 1, 2, 0, 3, 8, 11, 9, 10],
  #[17, 19, 18, 16, 11, 9, 8, 10, 23, 21, 20, 22, 1, 3, 2, 0, 13, 15, 14, 12, 7, 5, 4, 6],
  #[16, 18, 19, 17, 10, 8, 9, 11, 22, 20, 21, 23, 0, 2, 3, 1, 12, 14, 15, 13, 6, 4, 5, 7],
  #[19, 17, 16, 18, 9, 11, 10, 8, 21, 23, 22, 20, 3, 1, 0, 2, 15, 13, 12, 14, 5, 7, 6, 4],
  #[18, 16, 17, 19, 8, 10, 11, 9, 20, 22, 23, 21, 2, 0, 1, 3, 14, 12, 13, 15, 4, 6, 7, 5],
  #[21, 22, 23, 20, 15, 12, 13, 14, 19, 16, 17, 18, 5, 6, 7, 4, 9, 10, 11, 8, 3, 0, 1, 2],
  #[20, 23, 22, 21, 14, 13, 12, 15, 18, 17, 16, 19, 4, 7, 6, 5, 8, 11, 10, 9, 2, 1, 0, 3],
  #[23, 20, 21, 22, 13, 14, 15, 12, 17, 18, 19, 16, 7, 4, 5, 6, 11, 8, 9, 10, 1, 2, 3, 0],
  #[22, 21, 20, 23, 12, 15, 14, 13, 16, 19, 18, 17, 6, 5, 4, 7, 10, 9, 8, 11, 0, 3, 2, 1]
]

private def octInvArr : Array ℕ := #[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11, 18, 16, 17, 19, 13, 14, 12, 15, 20, 23, 22, 21]
private def octRepArr : Array ℕ := #[0, 0, 0, 3, 8, 8, 9, 9, 8, 9, 9, 8, 19, 19, 19, 19, 19, 19, 19, 19, 8, 9, 8, 9]
private def octConjArr : Array ℕ := #[0, 4, 16, 0, 18, 16, 18, 16, 0, 0, 1, 1, 6, 5, 7, 4, 2, 0, 1, 3, 4, 4, 5, 5]

private def octMatInt (g : Fin 24) (i j : Fin 3) : ℤ := (octMatFlat.getD g.val #[]).getD (3 * i.val + j.val) 0
private def octMul (g h : Fin 24) : Fin 24 := ⟨((octMulArr.getD g.val #[]).getD h.val 0) % 24, Nat.mod_lt _ (by decide)⟩
private def octInv (g : Fin 24) : Fin 24 := ⟨(octInvArr.getD g.val 0) % 24, Nat.mod_lt _ (by decide)⟩
private def octRep (g : Fin 24) : Fin 24 := ⟨(octRepArr.getD g.val 0) % 24, Nat.mod_lt _ (by decide)⟩
private def octConj (g : Fin 24) : Fin 24 := ⟨(octConjArr.getD g.val 0) % 24, Nat.mod_lt _ (by decide)⟩

private def gMatInt (α i j : Fin 3) : ℤ :=
  match α.val, i.val, j.val with
  | 0, 1, 2 => 1  | 0, 2, 1 => -1
  | 1, 0, 2 => -1 | 1, 2, 0 => 1
  | 2, 0, 1 => 1  | 2, 1, 0 => -1
  | _, _, _ => 0

private lemma octMatInt_mul : ∀ (g h : Fin 24) (i j : Fin 3), (∑ k : Fin 3, octMatInt g i k * octMatInt h k j) = octMatInt (octMul g h) i j := by decide
private lemma octMatInt_T : ∀ (g : Fin 24) (i j : Fin 3), octMatInt g j i = octMatInt (octInv g) i j := by decide
private lemma octMatInt_orth_right : ∀ (g : Fin 24) (i j : Fin 3), (∑ k : Fin 3, octMatInt g i k * octMatInt g j k) = if i = j then 1 else 0 := by decide
private lemma octMatInt_orth_left : ∀ (g : Fin 24) (i j : Fin 3), (∑ k : Fin 3, octMatInt g k i * octMatInt g k j) = if i = j then 1 else 0 := by decide
private lemma octMatInt_cov : ∀ (g : Fin 24) (α i j : Fin 3),
    (∑ k : Fin 3, ∑ l : Fin 3, octMatInt g i k * gMatInt α k l * octMatInt g j l) =
    (∑ β : Fin 3, octMatInt g β α * gMatInt β i j) := by decide
private lemma octMul_conj_rep : ∀ g : Fin 24, octMul (octMul (octConj g) (octRep g)) (octInv (octConj g)) = g := by decide
private lemma octInv_inv : ∀ g : Fin 24, octInv (octInv g) = g := by decide
private lemma octMul_cancel_left (i j : Fin 24) : octMul (octInv i) (octMul i j) = j := by revert i j; decide
private lemma octMul_cancel_left2 (i k : Fin 24) : octMul i (octMul (octInv i) k) = k := by revert i k; decide

def octMat (g : Fin 24) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (octMatInt g i j : ℝ)

private lemma gMatInt_cast (α i j : Fin 3) : (gMatInt α i j : ℝ) = G_mat α i j := by
  fin_cases α <;> fin_cases i <;> fin_cases j <;> simp [gMatInt, G_mat]
private lemma octMat_mul (g h : Fin 24) : octMat g * octMat h = octMat (octMul g h) := by
  ext i j; simp only [octMat, Matrix.mul_apply, Matrix.of_apply]; exact_mod_cast octMatInt_mul g h i j
private lemma octMat_transpose (g : Fin 24) : (octMat g)ᵀ = octMat (octInv g) := by
  ext i j; simp only [octMat, Matrix.transpose_apply, Matrix.of_apply]; exact_mod_cast octMatInt_T g i j

private lemma isSpin1Rot_octMat (g : Fin 24) : IsSpin1Rot (octMat g) where
  orth_right := by
    ext i j; simp only [octMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [Int.cast_sum, Int.cast_mul] using congrArg (Int.cast (R := ℝ)) (octMatInt_orth_right g i j)
  orth_left := by
    ext i j; simp only [octMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [Int.cast_sum, Int.cast_mul] using congrArg (Int.cast (R := ℝ)) (octMatInt_orth_left g i j)
  cov α := by
    ext i j; simp only [octMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h := congrArg (Int.cast (R := ℝ)) (octMatInt_cov g α i j)
    simpa only [Int.cast_sum, Int.cast_mul, gMatInt_cast] using h

private lemma octMat_gI : octMat (3 : Fin 24) = rotI := by ext i j; fin_cases i <;> fin_cases j <;> simp [octMat, octMatInt, octMatFlat, rotI]
private lemma octMat_gZ : octMat (0 : Fin 24) = rotZ := by ext i j; fin_cases i <;> fin_cases j <;> simp [octMat, octMatInt, octMatFlat, rotZ]
private lemma octMat_gF : octMat (9 : Fin 24) = rotF := by ext i j; fin_cases i <;> fin_cases j <;> simp [octMat, octMatInt, octMatFlat, rotF]
private lemma octMat_gC : octMat (19 : Fin 24) = rotC := by ext i j; fin_cases i <;> fin_cases j <;> simp [octMat, octMatInt, octMatFlat, rotC]

private lemma sqrt2_half_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num); linarith
private lemma sqrt3_third_sq : (Real.sqrt 3 / 3) * (Real.sqrt 3 / 3) = 1 / 3 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); linarith
private lemma sqrt6_sixth_sq : (Real.sqrt 6 / 6) * (Real.sqrt 6 / 6) = 1 / 6 := by
  have h : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num); linarith
private lemma sqrt2_mul_sqrt3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma sqrt2_mul_sqrt6 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← sqrt2_mul_sqrt3, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
private lemma sqrt3_mul_sqrt6 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
  rw [← sqrt2_mul_sqrt3]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination Real.sqrt 2 * h3

private lemma rotRT_conj_rotX : rotRᵀ * rotX * rotR = octMat (8 : Fin 24) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotR, rotX, octMat, octMatInt, octMatFlat, Fin.sum_univ_three] <;>
    linarith [sqrt2_half_sq]

private def rotQ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(Real.sqrt 2 / 2), Real.sqrt 2 / 2, 0;
     Real.sqrt 6 / 6, Real.sqrt 6 / 6, -(2 * (Real.sqrt 6 / 6));
     -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3)]

private lemma isSpin1Rot_rotQ3 : IsSpin1Rot rotQ3 where
  orth_right := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rotQ3, Fin.sum_univ_three] <;>
      linarith [sqrt2_half_sq, sqrt3_third_sq, sqrt6_sixth_sq]
  orth_left := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rotQ3, Fin.sum_univ_three] <;>
      linarith [sqrt2_half_sq, sqrt3_third_sq, sqrt6_sixth_sq]
  cov α := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, rotQ3, G_mat, Fin.sum_univ_three] <;>
      linarith [h2, h3, h6, sqrt2_mul_sqrt3, sqrt2_mul_sqrt6, sqrt3_mul_sqrt6]

private lemma rotQ3_conj_rotC : rotQ3 * rotC * rotQ3ᵀ = rot6_2ᵀ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, rotQ3, rotC, rot6_2, Fin.sum_univ_three] <;>
    linarith [h2, h3, h6, sqrt2_mul_sqrt3, sqrt2_mul_sqrt6, sqrt3_mul_sqrt6]

private def convRawO (a b : Fin 24 → ℤ) : Fin 24 → ℤ := fun k => ∑ i : Fin 24, a i * b (octMul (octInv i) k)
private def polyO_raw {n : Type*} [Fintype n] [DecidableEq n] (U : Fin 24 → Matrix n n ℝ) (c : Fin 24 → ℤ) : Matrix n n ℝ :=
  ∑ g : Fin 24, (c g : ℝ) • U g
private def polyO {n : Type*} [Fintype n] [DecidableEq n] (U : Fin 24 → Matrix n n ℝ) (c : Fin 24 → ℤ) : Matrix n n ℝ :=
  (1 / 24 : ℝ) • polyO_raw U c

private lemma polyO_raw_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U : Fin 24 → Matrix n n ℝ} (hUmul : ∀ g h, U g * U h = U (octMul g h)) (a b : Fin 24 → ℤ) :
    polyO_raw U a * polyO_raw U b = polyO_raw U (convRawO a b) := by
  unfold polyO_raw convRawO
  rw [Matrix.sum_mul]; simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUmul]
  have hbij : ∀ i : Fin 24,
      ∑ j : Fin 24, ((a i : ℝ) * (b j : ℝ)) • U (octMul i j) =
      ∑ k : Fin 24, ((a i : ℝ) * (b (octMul (octInv i) k) : ℝ)) • U k := fun i => by
    let e : Fin 24 ≃ Fin 24 := ⟨fun j => octMul i j, fun k => octMul (octInv i) k, octMul_cancel_left i, octMul_cancel_left2 i⟩
    refine Fintype.sum_equiv e _ _ fun j => by simp only [e, Equiv.coe_fn_mk, octMul_cancel_left]
  simp_rw [hbij]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul]; congr 1; push_cast; rfl

private lemma polyO_raw_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {U : Fin 24 → Matrix n n ℝ} (hUT : ∀ g, (U g)ᵀ = U (octInv g)) (a : Fin 24 → ℤ) :
    (polyO_raw U a)ᵀ = polyO_raw U (fun g => a (octInv g)) := by
  unfold polyO_raw; rw [Matrix.transpose_sum]; simp_rw [Matrix.transpose_smul, hUT]
  let e : Fin 24 ≃ Fin 24 := ⟨octInv, octInv, octInv_inv, octInv_inv⟩
  refine Fintype.sum_equiv e _ _ fun g => by simp only [e, Equiv.coe_fn_mk, octInv_inv]

private lemma polyO_comm_mat {n : Type*} [Fintype n] [DecidableEq n]
    {U : Fin 24 → Matrix n n ℝ} {K : Matrix n n ℝ} (hcomm : ∀ g, U g * K = K * U g) (c : Fin 24 → ℤ) :
    polyO U c * K = K * polyO U c := by
  unfold polyO polyO_raw
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun g _ => by rw [Matrix.smul_mul, Matrix.mul_smul, hcomm g]

private lemma polyO_idem_of_check {n : Type*} [Fintype n] [DecidableEq n]
    {U : Fin 24 → Matrix n n ℝ} (hUmul : ∀ g h, U g * U h = U (octMul g h))
    {c : Fin 24 → ℤ} (hchk : ∀ g : Fin 24, convRawO c c g = 24 * c g) :
    polyO U c * polyO U c = polyO U c := by
  unfold polyO; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, polyO_raw_mul hUmul]
  have heq : polyO_raw U (convRawO c c) = (24 : ℝ) • polyO_raw U c := by
    unfold polyO_raw; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => by rw [hchk g, Int.cast_mul, Int.cast_ofNat, smul_smul]
  rw [heq, smul_smul]; norm_num

private lemma polyO_symm_of_check {n : Type*} [Fintype n] [DecidableEq n]
    {U : Fin 24 → Matrix n n ℝ} (hUT : ∀ g, (U g)ᵀ = U (octInv g))
    {c : Fin 24 → ℤ} (hchk : ∀ g : Fin 24, c (octInv g) = c g) :
    (polyO U c)ᵀ = polyO U c := by
  unfold polyO; rw [Matrix.transpose_smul, polyO_raw_transpose hUT]; congr 2; funext g; exact hchk g

private def ofArr24 (arr : Array ℤ) : Fin 24 → ℤ := fun g => arr.getD g.val 0
private def cA1  : Fin 24 → ℤ := ofArr24 #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def cA2  : Fin 24 → ℤ := ofArr24 #[1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1]
private def cEp  : Fin 24 → ℤ := ofArr24 #[2, 2, 2, 2, -1, -1, -1, -1, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]
private def cEm  : Fin 24 → ℤ := ofArr24 #[2, 2, 2, 2, 1, 1, 1, 1, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1]
private def cT1x : Fin 24 → ℤ := ofArr24 #[-3, -3, 3, 3, -3, -3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cT1y : Fin 24 → ℤ := ofArr24 #[-3, 3, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 3, -3, 3]
private def cT1z : Fin 24 → ℤ := ofArr24 #[3, -3, -3, 3, 0, 0, 0, 0, -3, 3, 3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cT2x : Fin 24 → ℤ := ofArr24 #[-3, -3, 3, 3, 3, 3, -3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cT2y : Fin 24 → ℤ := ofArr24 #[-3, 3, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3, 3, -3]
private def cT2z : Fin 24 → ℤ := ofArr24 #[3, -3, -3, 3, 0, 0, 0, 0, 3, -3, -3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cC   : Fin 24 → ℤ := fun g => if g.val == 19 then 1 else 0
private def cC2  : Fin 24 → ℤ := fun g => if g.val == 15 then 1 else 0
private def cDE  : Fin 24 → ℤ := fun g => if g.val == 19 then 1 else if g.val == 15 then -1 else 0
private def cClsI   : Fin 24 → ℤ := ofArr24 #[0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cClsC2  : Fin 24 → ℤ := ofArr24 #[8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def cClsC2p : Fin 24 → ℤ := ofArr24 #[0, 0, 0, 0, 4, 4, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0]
private def cClsC4  : Fin 24 → ℤ := ofArr24 #[0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4]
private def cClsC3  : Fin 24 → ℤ := ofArr24 #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0]

private lemma cA1_symm  : ∀ g : Fin 24, cA1  (octInv g) = cA1  g := by decide
private lemma cA2_symm  : ∀ g : Fin 24, cA2  (octInv g) = cA2  g := by decide
private lemma cEp_symm  : ∀ g : Fin 24, cEp  (octInv g) = cEp  g := by decide
private lemma cT1z_symm : ∀ g : Fin 24, cT1z (octInv g) = cT1z g := by decide
private lemma cT2z_symm : ∀ g : Fin 24, cT2z (octInv g) = cT2z g := by decide
private lemma cA1_idem  : ∀ g : Fin 24, convRawO cA1  cA1  g = 24 * cA1  g := by decide
private lemma cA2_idem  : ∀ g : Fin 24, convRawO cA2  cA2  g = 24 * cA2  g := by decide
private lemma cEp_idem  : ∀ g : Fin 24, convRawO cEp  cEp  g = 24 * cEp  g := by decide
private lemma cT1z_idem : ∀ g : Fin 24, convRawO cT1z cT1z g = 24 * cT1z g := by decide
private lemma cT2z_idem : ∀ g : Fin 24, convRawO cT2z cT2z g = 24 * cT2z g := by decide
private lemma cDE_conj_Ep : ∀ g : Fin 24, convRawO (convRawO cDE cEp) cDE g = -3 * cEm g := by decide
private lemma cDE_sq_Ep   : ∀ g : Fin 24, convRawO (convRawO cDE cDE) cEp g = -3 * cEp g := by decide
private lemma cC_T1z_x    : ∀ g : Fin 24, convRawO (convRawO cC cT1z) cC2 g = cT1x g := by decide
private lemma cC_T1x_y    : ∀ g : Fin 24, convRawO (convRawO cC cT1x) cC2 g = cT1y g := by decide
private lemma cC_T2z_x    : ∀ g : Fin 24, convRawO (convRawO cC cT2z) cC2 g = cT2x g := by decide
private lemma cC_T2x_y    : ∀ g : Fin 24, convRawO (convRawO cC cT2x) cC2 g = cT2y g := by decide
private lemma c_rec_I : ∀ g : Fin 24,
    cA1 g + cA2 g + cEp g + cEm g + cT1x g + cT1y g + cT1z g + cT2x g + cT2y g + cT2z g = cClsI g := by decide
private lemma c_rec_C2 : ∀ g : Fin 24,
    3 * (cA1 g + cA2 g + cEp g + cEm g) - (cT1x g + cT1y g + cT1z g) - (cT2x g + cT2y g + cT2z g) = 3 * cClsC2 g := by decide
private lemma c_rec_C2p : ∀ g : Fin 24,
    3 * (cA1 g - cA2 g) - (cT1x g + cT1y g + cT1z g) + (cT2x g + cT2y g + cT2z g) = 3 * cClsC2p g := by decide
private lemma c_rec_C4 : ∀ g : Fin 24,
    3 * (cA1 g - cA2 g) + (cT1x g + cT1y g + cT1z g) - (cT2x g + cT2y g + cT2z g) = 3 * cClsC4 g := by decide
private lemma c_rec_C3 : ∀ g : Fin 24,
    2 * (cA1 g + cA2 g) - (cEp g + cEm g) = 2 * cClsC3 g := by decide

/-! ## Section 5: Ladder `O`-Transfer Simultaneous Compactness & 4-Sector Reduction -/

private lemma tr_K_lad_pow_U_conj (Jp Jl a b : ℝ) (m n : ℕ)
    {q g : Matrix (Fin 3) (Fin 3) ℝ} (hq : IsSpin1Rot q) :
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) (q * g * qᵀ)) =
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) g) := by
  set K := (K_lad (m + 1) Jp Jl a b) ^ n
  set Uq := U_lad (m + 1) q
  set Ug := U_lad (m + 1) g
  have hUq_K : Uq * K = K * Uq := (Commute.pow_right (K_lad_comm_U (m + 1) Jp Jl a b hq) n).eq
  have hUq_L : Uqᵀ * Uq = 1 := U_lad_orth_left (m + 1) hq.orth_left
  calc Matrix.trace (K * U_lad (m + 1) (q * g * qᵀ))
      = Matrix.trace (K * (Uq * Ug * Uqᵀ)) := by rw [U_lad_mul, U_lad_mul, U_lad_transpose]
    _ = Matrix.trace ((K * Uq) * (Ug * Uqᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Uq * K) * (Ug * Uqᵀ)) := by rw [← hUq_K]
    _ = Matrix.trace (Uq * (K * Ug * Uqᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((K * Ug * Uqᵀ) * Uq) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((K * Ug) * (Uqᵀ * Uq)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (K * Ug) := by rw [hUq_L, Matrix.mul_one]

private lemma tr_K_lad_pow_U_transpose (Jp Jl a b : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (m n : ℕ) :
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) gᵀ) =
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) g) := by
  have hKnT : ((K_lad (m + 1) Jp Jl a b) ^ n)ᵀ = (K_lad (m + 1) Jp Jl a b) ^ n := by
    rw [Matrix.transpose_pow, K_lad_transpose]
  calc Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) gᵀ)
      = Matrix.trace (((K_lad (m + 1) Jp Jl a b) ^ n * (U_lad (m + 1) g)ᵀ)ᵀ) := by
          rw [U_lad_transpose, Matrix.trace_transpose]
    _ = Matrix.trace (U_lad (m + 1) g * (K_lad (m + 1) Jp Jl a b) ^ n) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, hKnT]
    _ = Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) g) := Matrix.trace_mul_comm _ _

private def octULad (m : ℕ) (g : Fin 24) : Matrix (Word7 (m + 1)) (Word7 (m + 1)) ℝ :=
  U_lad (m + 1) (octMat g)

private lemma octULad_mul (m : ℕ) (g h : Fin 24) : octULad m g * octULad m h = octULad m (octMul g h) := by
  dsimp [octULad]; rw [← U_lad_mul, octMat_mul]
private lemma octULad_transpose (m : ℕ) (g : Fin 24) : (octULad m g)ᵀ = octULad m (octInv g) := by
  dsimp [octULad]; rw [U_lad_transpose, octMat_transpose]
private lemma octULad_comm_K (Jp Jl a b : ℝ) (m : ℕ) (g : Fin 24) :
    octULad m g * K_lad (m + 1) Jp Jl a b = K_lad (m + 1) Jp Jl a b * octULad m g :=
  K_lad_comm_U (m + 1) Jp Jl a b (isSpin1Rot_octMat g)

private def octPLad (m : ℕ) : Fin 5 → Matrix (Word7 (m + 1)) (Word7 (m + 1)) ℝ
  | ⟨0, _⟩ => polyO (octULad m) cA1
  | ⟨1, _⟩ => polyO (octULad m) cA2
  | ⟨2, _⟩ => polyO (octULad m) cEp
  | ⟨3, _⟩ => polyO (octULad m) cT1z
  | ⟨4, _⟩ => polyO (octULad m) cT2z

private lemma octPLad_props (Jp Jl a b : ℝ) (m : ℕ) (s : Fin 5) :
    (octPLad m s)ᵀ = octPLad m s ∧ octPLad m s * octPLad m s = octPLad m s ∧
    octPLad m s * K_lad (m + 1) Jp Jl a b = K_lad (m + 1) Jp Jl a b * octPLad m s := by
  fin_cases s
  · exact ⟨polyO_symm_of_check (octULad_transpose m) cA1_symm,
      polyO_idem_of_check (octULad_mul m) cA1_idem, polyO_comm_mat (octULad_comm_K Jp Jl a b m) cA1⟩
  · exact ⟨polyO_symm_of_check (octULad_transpose m) cA2_symm,
      polyO_idem_of_check (octULad_mul m) cA2_idem, polyO_comm_mat (octULad_comm_K Jp Jl a b m) cA2⟩
  · exact ⟨polyO_symm_of_check (octULad_transpose m) cEp_symm,
      polyO_idem_of_check (octULad_mul m) cEp_idem, polyO_comm_mat (octULad_comm_K Jp Jl a b m) cEp⟩
  · exact ⟨polyO_symm_of_check (octULad_transpose m) cT1z_symm,
      polyO_idem_of_check (octULad_mul m) cT1z_idem, polyO_comm_mat (octULad_comm_K Jp Jl a b m) cT1z⟩
  · exact ⟨polyO_symm_of_check (octULad_transpose m) cT2z_symm,
      polyO_idem_of_check (octULad_mul m) cT2z_idem, polyO_comm_mat (octULad_comm_K Jp Jl a b m) cT2z⟩

private lemma octLad_tr_E (Jp Jl a b : ℝ) (m n : ℕ) :
    Matrix.trace (polyO (octULad m) cEm * (K_lad (m + 1) Jp Jl a b) ^ n) =
    Matrix.trace (polyO (octULad m) cEp * (K_lad (m + 1) Jp Jl a b) ^ n) := by
  set D := polyO_raw (octULad m) cDE
  set Kn := (K_lad (m + 1) Jp Jl a b) ^ n
  have hD_K : D * Kn = Kn * D := by
    have h1 : D * K_lad (m + 1) Jp Jl a b = K_lad (m + 1) Jp Jl a b * D := by
      unfold D polyO_raw; rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by rw [Matrix.smul_mul, Matrix.mul_smul, octULad_comm_K Jp Jl a b m g]
    exact (Commute.pow_right h1 n).eq
  have h1 : D * polyO (octULad m) cEp * D = (-3 : ℝ) • polyO (octULad m) cEm := by
    unfold D polyO; rw [Matrix.mul_smul, Matrix.smul_mul, polyO_raw_mul (octULad_mul m), polyO_raw_mul (octULad_mul m), smul_comm]
    congr 1; unfold polyO_raw; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => by rw [cDE_conj_Ep g, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, smul_smul]
  have h2 : (D * D) * polyO (octULad m) cEp = (-3 : ℝ) • polyO (octULad m) cEp := by
    unfold D polyO; rw [Matrix.mul_smul, polyO_raw_mul (octULad_mul m), polyO_raw_mul (octULad_mul m), smul_comm]
    congr 1; unfold polyO_raw; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => by rw [cDE_sq_Ep g, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, smul_smul]
  have htr : (-3 : ℝ) * Matrix.trace (polyO (octULad m) cEm * Kn) = (-3 : ℝ) * Matrix.trace (polyO (octULad m) cEp * Kn) := by
    calc (-3 : ℝ) * Matrix.trace (polyO (octULad m) cEm * Kn)
        = Matrix.trace (((-3 : ℝ) • polyO (octULad m) cEm) * Kn) := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace ((D * polyO (octULad m) cEp * D) * Kn) := by rw [h1]
      _ = Matrix.trace (D * (polyO (octULad m) cEp * D * Kn)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((polyO (octULad m) cEp * D * Kn) * D) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (polyO (octULad m) cEp * (D * Kn * D)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (polyO (octULad m) cEp * (Kn * (D * D))) := by rw [hD_K]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((D * D) * polyO (octULad m) cEp) * Kn) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (polyO (octULad m) cEp * Kn) (D * D)]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((-3 : ℝ) • polyO (octULad m) cEp) * Kn) := by rw [h2]
      _ = (-3 : ℝ) * Matrix.trace (polyO (octULad m) cEp * Kn) := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linarith

private lemma octLad_tr_cyc (Jp Jl a b : ℝ) (m n : ℕ) (c1 c2 : Fin 24 → ℤ)
    (hconj : ∀ g : Fin 24, convRawO (convRawO cC c1) cC2 g = c2 g) :
    Matrix.trace (polyO (octULad m) c2 * (K_lad (m + 1) Jp Jl a b) ^ n) =
    Matrix.trace (polyO (octULad m) c1 * (K_lad (m + 1) Jp Jl a b) ^ n) := by
  set Uc := octULad m ⟨19, by decide⟩
  set Uc2 := octULad m ⟨15, by decide⟩
  set Kn := (K_lad (m + 1) Jp Jl a b) ^ n
  have hUc_eq : polyO_raw (octULad m) cC = Uc := by
    unfold polyO_raw cC; rw [Finset.sum_eq_single ⟨19, by decide⟩]
    · simp [Uc]
    · intro g _ hne; have hf : (g.val == 19) = false := beq_false_of_ne (fun h => hne (Fin.ext h)); simp [hf]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUc2_eq : polyO_raw (octULad m) cC2 = Uc2 := by
    unfold polyO_raw cC2; rw [Finset.sum_eq_single ⟨15, by decide⟩]
    · simp [Uc2]
    · intro g _ hne; have hf : (g.val == 15) = false := beq_false_of_ne (fun h => hne (Fin.ext h)); simp [hf]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU_conj : Uc * polyO (octULad m) c1 * Uc2 = polyO (octULad m) c2 := by
    rw [← hUc_eq, ← hUc2_eq]; unfold polyO
    rw [Matrix.mul_smul, Matrix.smul_mul, polyO_raw_mul (octULad_mul m), polyO_raw_mul (octULad_mul m)]
    congr 1; unfold polyO_raw; exact Finset.sum_congr rfl fun g _ => by rw [hconj g]
  have hUc2_Uc : Uc2 * Uc = 1 := by
    dsimp [Uc, Uc2]; rw [octULad_mul]
    have h1 : octMul (15 : Fin 24) (19 : Fin 24) = (3 : Fin 24) := by decide
    change octULad m (octMul (15 : Fin 24) (19 : Fin 24)) = 1
    rw [h1]; dsimp [octULad]; rw [octMat_gI, rotI, U_lad_one]
  have hUc_K : Uc * Kn = Kn * Uc := (Commute.pow_right (octULad_comm_K Jp Jl a b m ⟨19, by decide⟩) n).eq
  calc Matrix.trace (polyO (octULad m) c2 * Kn)
      = Matrix.trace ((Uc * polyO (octULad m) c1 * Uc2) * Kn) := by rw [hU_conj]
    _ = Matrix.trace (Uc * (polyO (octULad m) c1 * Uc2 * Kn)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((polyO (octULad m) c1 * Uc2 * Kn) * Uc) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (polyO (octULad m) c1 * (Uc2 * (Kn * Uc))) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (polyO (octULad m) c1 * ((Uc2 * Uc) * Kn)) := by rw [← hUc_K]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (polyO (octULad m) c1 * Kn) := by rw [hUc2_Uc, Matrix.one_mul]

private lemma octLad_Ksec_herm (Jp Jl a b : ℝ) (m : ℕ) (s : Fin 5) :
    (octPLad m s * K_lad (m + 1) Jp Jl a b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    K_lad_transpose, (octPLad_props Jp Jl a b m s).1, (octPLad_props Jp Jl a b m s).2.2]

private def octLadEigs (Jp Jl a b : ℝ) (m : ℕ) (s : Fin 5) : Word7 (m + 1) → ℝ :=
  (octLad_Ksec_herm Jp Jl a b m s).eigenvalues

private lemma octLad_eigs_pow (Jp Jl a b : ℝ) (m : ℕ) (s : Fin 5) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i : Word7 (m + 1), (octLadEigs Jp Jl a b m s i) ^ n =
    Matrix.trace (octPLad m s * (K_lad (m + 1) Jp Jl a b) ^ n) := by
  unfold octLadEigs
  rw [← PurityBootstrap.Spin1Compactness.trace_pow_eq_sum_eigenvalues (octPLad m s * K_lad (m + 1) Jp Jl a b) (octLad_Ksec_herm Jp Jl a b m s) n]
  have hcomm : Commute (octPLad m s) (K_lad (m + 1) Jp Jl a b) := (octPLad_props Jp Jl a b m s).2.2
  rw [hcomm.mul_pow]
  have hPn : (octPLad m s) ^ n = octPLad m s := by
    cases n with
    | zero => omega
    | succ k =>
      clear hn; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, (octPLad_props Jp Jl a b m s).2.1]
  rw [hPn]

private lemma octLad_l2_bound (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (m : ℕ) (s : Fin 5) :
    ∑ i : Word7 (m + 1), (octLadEigs Jp Jl a b m s i) ^ 2 ≤
      16 * Real.exp (2 * b * (|Jp| + |a| + 3 * Jl)) := by
  unfold octLadEigs
  rw [← PurityBootstrap.Spin1Compactness.trace_pow_eq_sum_eigenvalues (octPLad m s * K_lad (m + 1) Jp Jl a b) (octLad_Ksec_herm Jp Jl a b m s) 2]
  have hPKP : octPLad m s * K_lad (m + 1) Jp Jl a b = octPLad m s * K_lad (m + 1) Jp Jl a b * octPLad m s := by
    rw [Matrix.mul_assoc, ← (octPLad_props Jp Jl a b m s).2.2, ← Matrix.mul_assoc, (octPLad_props Jp Jl a b m s).2.1]
  rw [hPKP]
  have h1 := trace_proj_sq_le (K_lad_transpose (m + 1) Jp Jl a b) (octPLad_props Jp Jl a b m s).1
    (octPLad_props Jp Jl a b m s).2.1 (octPLad_props Jp Jl a b m s).2.2
  exact h1.trans (K_lad_hilbert_schmidt_le (Nat.succ_pos m) Jp hJl a hb)

private lemma tr_octULad_eq_rep (Jp Jl a b : ℝ) (m n : ℕ) (g : Fin 24) :
    Matrix.trace (octULad m g * (K_lad (m + 1) Jp Jl a b) ^ n) =
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * octULad m (octRep g)) := by
  rw [Matrix.trace_mul_comm]; dsimp [octULad]
  have hg : octMat g = octMat (octConj g) * octMat (octRep g) * (octMat (octConj g))ᵀ := by
    rw [octMat_transpose, octMat_mul, octMat_mul, octMul_conj_rep g]
  rw [hg]; exact tr_K_lad_pow_U_conj Jp Jl a b m n (isSpin1Rot_octMat (octConj g))

private lemma tr_polyO_lad_cls (Jp Jl a b : ℝ) (m n : ℕ) (cCls : Fin 24 → ℤ) (r : Fin 24)
    (hrep : ∀ g : Fin 24, cCls g = 0 ∨ octRep g = r) (hsum : (∑ g : Fin 24, cCls g) = 24) :
    Matrix.trace (polyO (octULad m) cCls * (K_lad (m + 1) Jp Jl a b) ^ n) =
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * octULad m r) := by
  unfold polyO polyO_raw
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hterm : ∀ g : Fin 24,
      Matrix.trace (((cCls g : ℝ) • octULad m g) * (K_lad (m + 1) Jp Jl a b) ^ n) =
      (cCls g : ℝ) * Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * octULad m r) := fun g => by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rcases hrep g with h0 | hr
    · simp [h0]
    · rw [tr_octULad_eq_rep Jp Jl a b m n g, hr]
  simp_rw [hterm, ← Finset.sum_mul]
  have hs : (∑ g : Fin 24, (cCls g : ℝ)) = 24 := by exact_mod_cast hsum
  rw [hs]; ring

private lemma octLad_tr_gX2_eq_rotZ (Jp Jl a b : ℝ) (m n : ℕ) :
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * octULad m (8 : Fin 24)) =
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotZ) := by
  dsimp [octULad]; rw [← rotRT_conj_rotX]
  have h1 : Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) (rotRᵀ * rotX * rotR)) =
      Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotX) := by
    have hRT : IsSpin1Rot rotRᵀ :=
      ⟨by simpa using isAxialRot_rotR.orth_left, by simpa using isAxialRot_rotR.orth_right, fun α => by
        fin_cases α <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, rotR, G_mat, Fin.sum_univ_three] <;> linarith [sqrt2_half_sq]⟩
    simpa [Matrix.transpose_transpose] using tr_K_lad_pow_U_conj Jp Jl a b m n hRT (g := rotX)
  rw [h1, ← rotC_mul_rotZ_mul_rotCT]
  exact tr_K_lad_pow_U_conj Jp Jl a b m n isSpin1Rot_rotC (g := rotZ)

private lemma octLad_tr_gC_eq_rot6_2 (Jp Jl a b : ℝ) (m n : ℕ) :
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * octULad m (19 : Fin 24)) =
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rot6_2) := by
  dsimp [octULad]; rw [octMat_gC]
  calc Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotC)
      = Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) (rotQ3 * rotC * rotQ3ᵀ)) :=
        (tr_K_lad_pow_U_conj Jp Jl a b m n isSpin1Rot_rotQ3 (g := rotC)).symm
    _ = Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rot6_2ᵀ) := by rw [rotQ3_conj_rotC]
    _ = Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rot6_2) := tr_K_lad_pow_U_transpose Jp Jl a b rot6_2 m n

private lemma polyO_lin_tr {n : Type*} [Fintype n] [DecidableEq n]
    (U : Fin 24 → Matrix n n ℝ) (K : Matrix n n ℝ) (c : Fin 24 → ℤ) :
    Matrix.trace (polyO U c * K) = (1 / 24 : ℝ) * ∑ g : Fin 24, (c g : ℝ) * Matrix.trace (U g * K) := by
  unfold polyO polyO_raw
  rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun g _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma octLad_dec_all (Jp Jl a b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    let s0 := ∑ i, octLadEigs Jp Jl a b m 0 i ^ n
    let s1 := ∑ i, octLadEigs Jp Jl a b m 1 i ^ n
    let s2 := ∑ i, octLadEigs Jp Jl a b m 2 i ^ n
    let s3 := ∑ i, octLadEigs Jp Jl a b m 3 i ^ n
    let s4 := ∑ i, octLadEigs Jp Jl a b m 4 i ^ n
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotI) = s0 + s1 + 2 * s2 + 3 * s3 + 3 * s4 ∧
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotZ) = s0 + s1 + 2 * s2 - s3 - s4 ∧
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotZ) = s0 - s1 - s3 + s4 ∧
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rotF) = s0 - s1 + s3 - s4 ∧
    Matrix.trace ((K_lad (m + 1) Jp Jl a b) ^ n * U_lad (m + 1) rot6_2) = s0 + s1 - s2 := by
  intro s0 s1 s2 s3 s4
  set Kn := (K_lad (m + 1) Jp Jl a b) ^ n
  have h0 : s0 = Matrix.trace (polyO (octULad m) cA1 * Kn) := octLad_eigs_pow Jp Jl a b m 0 n hn
  have h1 : s1 = Matrix.trace (polyO (octULad m) cA2 * Kn) := octLad_eigs_pow Jp Jl a b m 1 n hn
  have h2 : s2 = Matrix.trace (polyO (octULad m) cEp * Kn) := octLad_eigs_pow Jp Jl a b m 2 n hn
  have h3 : s3 = Matrix.trace (polyO (octULad m) cT1z * Kn) := octLad_eigs_pow Jp Jl a b m 3 n hn
  have h4 : s4 = Matrix.trace (polyO (octULad m) cT2z * Kn) := octLad_eigs_pow Jp Jl a b m 4 n hn
  have hEm : Matrix.trace (polyO (octULad m) cEm * Kn) = s2 := (octLad_tr_E Jp Jl a b m n).trans h2.symm
  have hT1x : Matrix.trace (polyO (octULad m) cT1x * Kn) = s3 := (octLad_tr_cyc Jp Jl a b m n cT1z cT1x cC_T1z_x).trans h3.symm
  have hT1y : Matrix.trace (polyO (octULad m) cT1y * Kn) = s3 := (octLad_tr_cyc Jp Jl a b m n cT1x cT1y cC_T1x_y).trans hT1x
  have hT2x : Matrix.trace (polyO (octULad m) cT2x * Kn) = s4 := (octLad_tr_cyc Jp Jl a b m n cT2z cT2x cC_T2z_x).trans h4.symm
  have hT2y : Matrix.trace (polyO (octULad m) cT2y * Kn) = s4 := (octLad_tr_cyc Jp Jl a b m n cT2x cT2y cC_T2x_y).trans hT2x
  have hs2_2 : 2 * s2 = Matrix.trace (polyO (octULad m) cEp * Kn) + Matrix.trace (polyO (octULad m) cEm * Kn) := by linarith [h2, hEm]
  have hs3_3 : 3 * s3 = Matrix.trace (polyO (octULad m) cT1x * Kn) + Matrix.trace (polyO (octULad m) cT1y * Kn) + Matrix.trace (polyO (octULad m) cT1z * Kn) := by linarith [h3, hT1x, hT1y]
  have hs4_3 : 3 * s4 = Matrix.trace (polyO (octULad m) cT2x * Kn) + Matrix.trace (polyO (octULad m) cT2y * Kn) + Matrix.trace (polyO (octULad m) cT2z * Kn) := by linarith [h4, hT2x, hT2y]
  have htrI : Matrix.trace (polyO (octULad m) cClsI * Kn) = Matrix.trace (Kn * U_lad (m + 1) rotI) := by
    rw [tr_polyO_lad_cls Jp Jl a b m n cClsI (3 : Fin 24) (by decide) (by decide)]; dsimp [octULad]; rw [octMat_gI]
  have htrC2 : Matrix.trace (polyO (octULad m) cClsC2 * Kn) = Matrix.trace (Kn * U_lad (m + 1) rotZ) := by
    rw [tr_polyO_lad_cls Jp Jl a b m n cClsC2 (0 : Fin 24) (by decide) (by decide)]; dsimp [octULad]; rw [octMat_gZ]
  have htrC2p : Matrix.trace (polyO (octULad m) cClsC2p * Kn) = Matrix.trace (Kn * U_lad (m + 1) rotZ) := by
    rw [tr_polyO_lad_cls Jp Jl a b m n cClsC2p (8 : Fin 24) (by decide) (by decide), octLad_tr_gX2_eq_rotZ]
  have htrC4 : Matrix.trace (polyO (octULad m) cClsC4 * Kn) = Matrix.trace (Kn * U_lad (m + 1) rotF) := by
    rw [tr_polyO_lad_cls Jp Jl a b m n cClsC4 (9 : Fin 24) (by decide) (by decide)]; dsimp [octULad]; rw [octMat_gF]
  have htrC3 : Matrix.trace (polyO (octULad m) cClsC3 * Kn) = Matrix.trace (Kn * U_lad (m + 1) rot6_2) := by
    rw [tr_polyO_lad_cls Jp Jl a b m n cClsC3 (19 : Fin 24) (by decide) (by decide), octLad_tr_gC_eq_rot6_2]
  have hsum_lin : ∀ (f : Fin 24 → ℤ),
      Matrix.trace (polyO (octULad m) f * Kn) = (1 / 24 : ℝ) * ∑ g : Fin 24, (f g : ℝ) * Matrix.trace (octULad m g * Kn) :=
    fun f => polyO_lin_tr (octULad m) Kn f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← htrI, h0, h1, hs2_2, hs3_3, hs4_3]; simp only [hsum_lin]
    have hc : ∀ g : Fin 24, (cClsI g : ℝ) = (cA1 g : ℝ) + (cA2 g : ℝ) + (cEp g : ℝ) + (cEm g : ℝ) +
        (cT1x g : ℝ) + (cT1y g : ℝ) + (cT1z g : ℝ) + (cT2x g : ℝ) + (cT2y g : ℝ) + (cT2z g : ℝ) := fun g => by
      exact_mod_cast (c_rec_I g).symm
    simp_rw [hc, add_mul, Finset.sum_add_distrib]; ring
  · rw [← htrC2]
    have heq : 3 * Matrix.trace (polyO (octULad m) cClsC2 * Kn) = 3 * (s0 + s1 + 2 * s2 - s3 - s4) := by
      have hrhs : 3 * (s0 + s1 + 2 * s2 - s3 - s4) =
          3 * (Matrix.trace (polyO (octULad m) cA1 * Kn) + Matrix.trace (polyO (octULad m) cA2 * Kn) +
               Matrix.trace (polyO (octULad m) cEp * Kn) + Matrix.trace (polyO (octULad m) cEm * Kn)) -
          (Matrix.trace (polyO (octULad m) cT1x * Kn) + Matrix.trace (polyO (octULad m) cT1y * Kn) + Matrix.trace (polyO (octULad m) cT1z * Kn)) -
          (Matrix.trace (polyO (octULad m) cT2x * Kn) + Matrix.trace (polyO (octULad m) cT2y * Kn) + Matrix.trace (polyO (octULad m) cT2z * Kn)) := by
        linarith [h0, h1, hs2_2, hs3_3, hs4_3]
      rw [hrhs]; simp only [hsum_lin]
      have hc : ∀ g : Fin 24, 3 * (cClsC2 g : ℝ) =
          3 * ((cA1 g : ℝ) + (cA2 g : ℝ) + (cEp g : ℝ) + (cEm g : ℝ)) -
          ((cT1x g : ℝ) + (cT1y g : ℝ) + (cT1z g : ℝ)) - ((cT2x g : ℝ) + (cT2y g : ℝ) + (cT2z g : ℝ)) := fun g => by
        exact_mod_cast (c_rec_C2 g).symm
      calc 3 * ((1 / 24 : ℝ) * ∑ g : Fin 24, (cClsC2 g : ℝ) * Matrix.trace (octULad m g * Kn))
          = (1 / 24 : ℝ) * ∑ g : Fin 24, (3 * (cClsC2 g : ℝ)) * Matrix.trace (octULad m g * Kn) := by
              rw [← mul_assoc, mul_comm 3 (1 / 24 : ℝ), mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun g _ => by ring
        _ = _ := by simp only [hc, sub_mul, add_mul, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith
  · rw [← htrC2p]
    have heq : 3 * Matrix.trace (polyO (octULad m) cClsC2p * Kn) = 3 * (s0 - s1 - s3 + s4) := by
      have hrhs : 3 * (s0 - s1 - s3 + s4) =
          3 * (Matrix.trace (polyO (octULad m) cA1 * Kn) - Matrix.trace (polyO (octULad m) cA2 * Kn)) -
          (Matrix.trace (polyO (octULad m) cT1x * Kn) + Matrix.trace (polyO (octULad m) cT1y * Kn) + Matrix.trace (polyO (octULad m) cT1z * Kn)) +
          (Matrix.trace (polyO (octULad m) cT2x * Kn) + Matrix.trace (polyO (octULad m) cT2y * Kn) + Matrix.trace (polyO (octULad m) cT2z * Kn)) := by
        linarith [h0, h1, hs3_3, hs4_3]
      rw [hrhs]; simp only [hsum_lin]
      have hc : ∀ g : Fin 24, 3 * (cClsC2p g : ℝ) =
          3 * ((cA1 g : ℝ) - (cA2 g : ℝ)) - ((cT1x g : ℝ) + (cT1y g : ℝ) + (cT1z g : ℝ)) +
          ((cT2x g : ℝ) + (cT2y g : ℝ) + (cT2z g : ℝ)) := fun g => by exact_mod_cast (c_rec_C2p g).symm
      calc 3 * ((1 / 24 : ℝ) * ∑ g : Fin 24, (cClsC2p g : ℝ) * Matrix.trace (octULad m g * Kn))
          = (1 / 24 : ℝ) * ∑ g : Fin 24, (3 * (cClsC2p g : ℝ)) * Matrix.trace (octULad m g * Kn) := by
              rw [← mul_assoc, mul_comm 3 (1 / 24 : ℝ), mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun g _ => by ring
        _ = _ := by simp only [hc, sub_mul, add_mul, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith
  · rw [← htrC4]
    have heq : 3 * Matrix.trace (polyO (octULad m) cClsC4 * Kn) = 3 * (s0 - s1 + s3 - s4) := by
      have hrhs : 3 * (s0 - s1 + s3 - s4) =
          3 * (Matrix.trace (polyO (octULad m) cA1 * Kn) - Matrix.trace (polyO (octULad m) cA2 * Kn)) +
          (Matrix.trace (polyO (octULad m) cT1x * Kn) + Matrix.trace (polyO (octULad m) cT1y * Kn) + Matrix.trace (polyO (octULad m) cT1z * Kn)) -
          (Matrix.trace (polyO (octULad m) cT2x * Kn) + Matrix.trace (polyO (octULad m) cT2y * Kn) + Matrix.trace (polyO (octULad m) cT2z * Kn)) := by
        linarith [h0, h1, hs3_3, hs4_3]
      rw [hrhs]; simp only [hsum_lin]
      have hc : ∀ g : Fin 24, 3 * (cClsC4 g : ℝ) =
          3 * ((cA1 g : ℝ) - (cA2 g : ℝ)) + ((cT1x g : ℝ) + (cT1y g : ℝ) + (cT1z g : ℝ)) -
          ((cT2x g : ℝ) + (cT2y g : ℝ) + (cT2z g : ℝ)) := fun g => by exact_mod_cast (c_rec_C4 g).symm
      calc 3 * ((1 / 24 : ℝ) * ∑ g : Fin 24, (cClsC4 g : ℝ) * Matrix.trace (octULad m g * Kn))
          = (1 / 24 : ℝ) * ∑ g : Fin 24, (3 * (cClsC4 g : ℝ)) * Matrix.trace (octULad m g * Kn) := by
              rw [← mul_assoc, mul_comm 3 (1 / 24 : ℝ), mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun g _ => by ring
        _ = _ := by simp only [hc, sub_mul, add_mul, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith
  · rw [← htrC3]
    have heq : 2 * Matrix.trace (polyO (octULad m) cClsC3 * Kn) = 2 * (s0 + s1 - s2) := by
      have hrhs : 2 * (s0 + s1 - s2) =
          2 * (Matrix.trace (polyO (octULad m) cA1 * Kn) + Matrix.trace (polyO (octULad m) cA2 * Kn)) -
          (Matrix.trace (polyO (octULad m) cEp * Kn) + Matrix.trace (polyO (octULad m) cEm * Kn)) := by
        linarith [h0, h1, hs2_2]
      rw [hrhs]; simp only [hsum_lin]
      have hc : ∀ g : Fin 24, 2 * (cClsC3 g : ℝ) =
          2 * ((cA1 g : ℝ) + (cA2 g : ℝ)) - ((cEp g : ℝ) + (cEm g : ℝ)) := fun g => by exact_mod_cast (c_rec_C3 g).symm
      calc 2 * ((1 / 24 : ℝ) * ∑ g : Fin 24, (cClsC3 g : ℝ) * Matrix.trace (octULad m g * Kn))
          = (1 / 24 : ℝ) * ∑ g : Fin 24, (2 * (cClsC3 g : ℝ)) * Matrix.trace (octULad m g * Kn) := by
              rw [← mul_assoc, mul_comm 2 (1 / 24 : ℝ), mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun g _ => by ring
        _ = _ := by simp only [hc, sub_mul, add_mul, mul_add, mul_sub, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    linarith

/-- **2-Leg Spin-1/2 Ladder Octahedral 5-Sector Simultaneous Compactness Theorem**:
for ALL `Jp : ℝ`, `Jl ≥ 0`, `a : ℝ`, and `b > 0`, constructs 5 summable real eigenvalue families
`[A1, A2, E, T1, T2]` reproducing all 4 octahedral twisted partition functions `Z_ladder` for EVERY `n ≥ 4`. -/
theorem ladder_O_five_sector_moments (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ lam : Fin 5 → ℕ → ℝ,
      (∀ s : Fin 5, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotI b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) +
          3 * (∑' i, lam 3 i ^ n) + 3 * (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotZ b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) -
          (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotZ b =
          (∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n) - (∑' i, lam 3 i ^ n) + (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotF b =
          (∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n) + (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rot6_2 b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - (∑' i, lam 2 i ^ n)) := by
  rcases l2_seq_compact_moments (octLadEigs Jp Jl a b) (by positivity) (octLad_l2_bound Jp hJl a hb) with
    ⟨φ, lam, hφ_mono, hlam_summ, hlam_lim⟩
  have hφ_atTop : Tendsto (fun j => φ j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
  refine ⟨lam, fun s n hn => hlam_summ s n (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hL := (tendsto_trace_K_lad_pow_mul_U (by omega : 3 ≤ n) Jp hJl a hb isAxialRot_rotI.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_lad (φ j + 1) Jp Jl a b) ^ n * U_lad (φ j + 1) rotI)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) +
          3 * (∑' i, lam 3 i ^ n) + 3 * (∑' i, lam 4 i ^ n))) := by
      simp_rw [(octLad_dec_all Jp Jl a b _ n (by omega)).1]
      exact (((((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).add
        ((hlam_lim 2 n (by omega)).const_mul 2)).add ((hlam_lim 3 n (by omega)).const_mul 3)).add
        ((hlam_lim 4 n (by omega)).const_mul 3))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_lad_pow_mul_U (by omega : 3 ≤ n) Jp hJl a hb isAxialRot_rotZ.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_lad (φ j + 1) Jp Jl a b) ^ n * U_lad (φ j + 1) rotZ)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) + 2 * (∑' i, lam 2 i ^ n) -
          (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n))) := by
      simp_rw [(octLad_dec_all Jp Jl a b _ n (by omega)).2.1]
      exact (((((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).add
        ((hlam_lim 2 n (by omega)).const_mul 2)).sub (hlam_lim 3 n (by omega))).sub
        (hlam_lim 4 n (by omega)))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_lad_pow_mul_U (by omega : 3 ≤ n) Jp hJl a hb isAxialRot_rotZ.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_lad (φ j + 1) Jp Jl a b) ^ n * U_lad (φ j + 1) rotZ)) atTop
        (nhds ((∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n) - (∑' i, lam 3 i ^ n) + (∑' i, lam 4 i ^ n))) := by
      simp_rw [(octLad_dec_all Jp Jl a b _ n (by omega)).2.2.1]
      exact ((((hlam_lim 0 n (by omega)).sub (hlam_lim 1 n (by omega))).sub
        (hlam_lim 3 n (by omega))).add (hlam_lim 4 n (by omega)))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_lad_pow_mul_U (by omega : 3 ≤ n) Jp hJl a hb isAxialRot_rotF.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_lad (φ j + 1) Jp Jl a b) ^ n * U_lad (φ j + 1) rotF)) atTop
        (nhds ((∑' i, lam 0 i ^ n) - (∑' i, lam 1 i ^ n) + (∑' i, lam 3 i ^ n) - (∑' i, lam 4 i ^ n))) := by
      simp_rw [(octLad_dec_all Jp Jl a b _ n (by omega)).2.2.2.1]
      exact ((((hlam_lim 0 n (by omega)).sub (hlam_lim 1 n (by omega))).add
        (hlam_lim 3 n (by omega))).sub (hlam_lim 4 n (by omega)))
    exact tendsto_nhds_unique hL hR
  · intro n hn
    have hL := (tendsto_trace_K_lad_pow_mul_U (by omega : 3 ≤ n) Jp hJl a hb isAxialRot_rot6_2.toIsSpin1Rot).comp hφ_atTop
    have hR : Tendsto (fun j => Matrix.trace ((K_lad (φ j + 1) Jp Jl a b) ^ n * U_lad (φ j + 1) rot6_2)) atTop
        (nhds ((∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - (∑' i, lam 2 i ^ n))) := by
      simp_rw [(octLad_dec_all Jp Jl a b _ n (by omega)).2.2.2.2]
      exact (((hlam_lim 0 n (by omega)).add (hlam_lim 1 n (by omega))).sub (hlam_lim 2 n (by omega)))
    exact tendsto_nhds_unique hL hR

/-- **2-Leg Spin-1/2 Ladder Octahedral 4-Sector Reduced Simultaneous Compactness Theorem**:
eliminates `T2 = A2 + E` via `Z(C_2) = Z(C_2')`, yielding 4 summable real eigenvalue families
`[0: A1, 1: A2, 2: E, 3: T1]` with exact recombined multiplicities `(1, 4, 5, 3)` reproducing ALL 4
`S^z`-conserving octahedral traces `{rotI, rotZ, rotF, rot6_2}` for EVERY `n ≥ 4`, EVERY `Jp : ℝ`,
EVERY `Jl ≥ 0`, EVERY `a : ℝ`, and EVERY `b > 0`! -/
theorem ladder_O_four_sector_moments (Jp : ℝ) {Jl : ℝ} (hJl : 0 ≤ Jl) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ lam : Fin 4 → ℕ → ℝ,
      (∀ s : Fin 4, ∀ n : ℕ, 4 ≤ n → Summable (fun i => |lam s i| ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotI b =
          (∑' i, lam 0 i ^ n) + 4 * (∑' i, lam 1 i ^ n) +
          5 * (∑' i, lam 2 i ^ n) + 3 * (∑' i, lam 3 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotZ b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 2 i ^ n) - (∑' i, lam 3 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rotF b =
          (∑' i, lam 0 i ^ n) - 2 * (∑' i, lam 1 i ^ n) -
          (∑' i, lam 2 i ^ n) + (∑' i, lam 3 i ^ n)) ∧
      (∀ n : ℕ, ∀ hn : 4 ≤ n,
        Z_ladder n (by omega) Jp Jl a rot6_2 b =
          (∑' i, lam 0 i ^ n) + (∑' i, lam 1 i ^ n) - (∑' i, lam 2 i ^ n)) := by
  rcases ladder_O_five_sector_moments Jp hJl a hb with ⟨lam5, hsumm, hI, hZ1, hZ2, hF, hC⟩
  let lam4 : Fin 4 → ℕ → ℝ := fun s => lam5 ⟨s.val, by omega⟩
  refine ⟨lam4, fun s n hn => hsumm ⟨s.val, by omega⟩ n hn, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hT2 : (∑' i, lam5 4 i ^ n) = (∑' i, lam5 1 i ^ n) + (∑' i, lam5 2 i ^ n) := by
      linarith [hZ1 n hn, hZ2 n hn]
    have hi := hI n hn
    change Z_ladder n (by omega) Jp Jl a rotI b =
      (∑' i, lam5 0 i ^ n) + 4 * (∑' i, lam5 1 i ^ n) + 5 * (∑' i, lam5 2 i ^ n) + 3 * (∑' i, lam5 3 i ^ n)
    linarith
  · intro n hn
    have hT2 : (∑' i, lam5 4 i ^ n) = (∑' i, lam5 1 i ^ n) + (∑' i, lam5 2 i ^ n) := by
      linarith [hZ1 n hn, hZ2 n hn]
    have hz := hZ1 n hn
    change Z_ladder n (by omega) Jp Jl a rotZ b =
      (∑' i, lam5 0 i ^ n) + (∑' i, lam5 2 i ^ n) - (∑' i, lam5 3 i ^ n)
    linarith
  · intro n hn
    have hT2 : (∑' i, lam5 4 i ^ n) = (∑' i, lam5 1 i ^ n) + (∑' i, lam5 2 i ^ n) := by
      linarith [hZ1 n hn, hZ2 n hn]
    have hf := hF n hn
    change Z_ladder n (by omega) Jp Jl a rotF b =
      (∑' i, lam5 0 i ^ n) - 2 * (∑' i, lam5 1 i ^ n) - (∑' i, lam5 2 i ^ n) + (∑' i, lam5 3 i ^ n)
    linarith
  · intro n hn; exact hC n hn

end

end LadderSpin12.LadderOctahedralTransfer
