import Mathlib.Tactic
import LadderSpin12.LadderHamiltonian
import LadderSpin12.LadderConvexEnv
import LadderSpin12.LadderAnchorData
import LadderSpin12.Chords.Chord_00
import LadderSpin12.Chords.Chord_01
import LadderSpin12.Chords.Chord_02
import LadderSpin12.Chords.Chord_03
import LadderSpin12.Chords.Chord_04
import LadderSpin12.Chords.Chord_05
import LadderSpin12.Chords.Chord_06
import LadderSpin12.Chords.Chord_07
import LadderSpin12.Chords.Chord_08
import LadderSpin12.Chords.Chord_09
import LadderSpin12.Chords.Chord_10
import LadderSpin12.Chords.Chord_11
import LadderSpin12.Chords.Chord_12
import LadderSpin12.Chords.Chord_13
import LadderSpin12.Chords.Chord_14
import LadderSpin12.Chords.Chord_15
import LadderSpin12.Chords.Chord_16
import LadderSpin12.Chords.Chord_17
import LadderSpin12.Chords.Chord_18
import LadderSpin12.Chords.Chord_19
import LadderSpin12.Chords.Chord_20
import LadderSpin12.Chords.Chord_21
import LadderSpin12.Chords.Chord_22
import LadderSpin12.Chords.Chord_23

/-!
# Master 2-Leg Spin-1/2 Heisenberg Ladder Uniform Spectral Gap Certificate

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 3 December 2026

Exports the headline pure-kernel (`0 sorry`, `0 native_decide`, standard Lean axioms
only) uniform spectral gap theorems for BOTH the real RP-gauged 4-state Hamiltonian
`H_RP_ladder` and the concrete textbook `2^(2L) × 2^(2L)` complex Pauli spin-1/2
ladder `H_ladder_phys`:

1. **Isotropic Dagotto–Rice point (`Jp = Jl = 1`)**:
   `isotropic_ladder_spectral_gap` & `isotropic_ladder_phys_spectral_gap`
   (unique ground state, uniform gap `> Real.log 20 / 60 > 0.0499`, all even `L ≥ 80`).
2. **Entire unbroken semi-infinite ray (`Jl > 0, Jp ≥ (3/4) * Jl`)**:
   `ladder_semi_infinite_ray_spectral_gap` & `ladder_semi_infinite_ray_phys_spectral_gap`
   (unique ground state, uniform gap `> (Real.log 20 / 336) * Jl`, all even `L ≥ 480`).
3. **Unconditional decoupled rung-singlet limit (`Jl = 0, Jp > 0`)**:
   `decoupled_ladder_phys_exact_gap`
   (NO `LadderRayEnclosures` assumption: unique ground state, exact gap `≥ Jp`, all even `L ≥ 4`).
-/

namespace LadderSpin12.LadderRayCertificate

open scoped BigOperators Matrix
open Matrix PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderConvexEnv LadderSpin12.LadderAnchorData
open LadderSpin12.Chords.Chord_00
open LadderSpin12.Chords.Chord_01
open LadderSpin12.Chords.Chord_02
open LadderSpin12.Chords.Chord_03
open LadderSpin12.Chords.Chord_04
open LadderSpin12.Chords.Chord_05
open LadderSpin12.Chords.Chord_06
open LadderSpin12.Chords.Chord_07
open LadderSpin12.Chords.Chord_08
open LadderSpin12.Chords.Chord_09
open LadderSpin12.Chords.Chord_10
open LadderSpin12.Chords.Chord_11
open LadderSpin12.Chords.Chord_12
open LadderSpin12.Chords.Chord_13
open LadderSpin12.Chords.Chord_14
open LadderSpin12.Chords.Chord_15
open LadderSpin12.Chords.Chord_16
open LadderSpin12.Chords.Chord_17
open LadderSpin12.Chords.Chord_18
open LadderSpin12.Chords.Chord_19
open LadderSpin12.Chords.Chord_20
open LadderSpin12.Chords.Chord_21
open LadderSpin12.Chords.Chord_22
open LadderSpin12.Chords.Chord_23

/-! ## Section 1: Exact Spectral Transport to Textbook Complex Pauli Ladder `H_ladder_phys` -/

/-- Hermiticity of the concrete textbook `2^(2L) × 2^(2L)` complex Pauli ladder on even rings. -/
theorem H_ladder_phys_isHermitian_even {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (Jp Jl : ℝ) :
    (H_ladder_phys L hL Jp Jl).IsHermitian := by
  have hU := H_ladder_phys_even_unitary_RP hL hLeven Jp Jl
  have hP_eq : H_ladder_phys L hL Jp Jl =
      U_full L * ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal) * (U_full L)ᴴ := by
    calc H_ladder_phys L hL Jp Jl
        = (U_full L * (U_full L)ᴴ) * H_ladder_phys L hL Jp Jl * (U_full L * (U_full L)ᴴ) := by
            rw [U_full_unitary_right, Matrix.one_mul, Matrix.mul_one]
      _ = U_full L * ((U_full L)ᴴ * H_ladder_phys L hL Jp Jl * U_full L) * (U_full L)ᴴ := by
            simp [Matrix.mul_assoc]
      _ = U_full L * ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal) * (U_full L)ᴴ := by rw [hU]
  have hR_herm : ((H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal)ᴴ =
      (H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal := by
    have hR := H_RP_ladder_isHermitian L hL Jp Jl rotI
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hR
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hR a) b)
  rw [Matrix.IsHermitian, hP_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR_herm, Matrix.mul_assoc]

private lemma complex_hermitian_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) :
    M.charpoly.roots = Finset.univ.val.map (fun k => (hM.eigenvalues k : ℂ)) := by
  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary.1
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) * Uᴴ := by
    have h := hM.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using h
  have hcp : M.charpoly = (Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ))).charpoly := by
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]
  rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    induction (Finset.univ : Finset ι).val using Multiset.induction_on with
    | empty => simp
    | cons a s _ => simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

private lemma real_symm_map_charpoly_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.IsHermitian) :
    (M.map Complex.ofReal).charpoly.roots = Finset.univ.val.map (fun k => (hM.eigenvalues k : ℂ)) := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary.1
  have hUl : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have h := hM.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hmap_mul : ∀ A B : Matrix ι ι ℝ, (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hUlC : (Uᵀ).map Complex.ofReal * U.map Complex.ofReal = 1 := by
    rw [← hmap_mul, hUl]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdiagC : (Matrix.diagonal hM.eigenvalues).map Complex.ofReal =
      Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hspecC : M.map Complex.ofReal =
      U.map Complex.ofReal * Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) * (Uᵀ).map Complex.ofReal := by
    conv_lhs => rw [hspec]
    rw [hmap_mul, hmap_mul, hdiagC]
  have hcp : (M.map Complex.ofReal).charpoly =
      (Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ))).charpoly := by
    conv_lhs => rw [hspecC]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUlC, Matrix.one_mul]
  rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    induction (Finset.univ : Finset ι).val using Multiset.induction_on with
    | empty => simp
    | cons a s _ => simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

private lemma phys_eigenvalues_multiset_eq {L : ℕ} (hL : 3 ≤ L) (hLeven : Even L) (Jp Jl : ℝ) :
    Finset.univ.val.map (H_ladder_phys_isHermitian_even hL hLeven Jp Jl).eigenvalues =
      Finset.univ.val.map (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues := by
  have hC : Finset.univ.val.map (fun k => ((H_ladder_phys_isHermitian_even hL hLeven Jp Jl).eigenvalues k : ℂ)) =
      Finset.univ.val.map (fun k => ((H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k : ℂ)) := by
    rw [← complex_hermitian_charpoly_roots _ (H_ladder_phys_isHermitian_even hL hLeven Jp Jl),
        ← real_symm_map_charpoly_roots _ (H_RP_ladder_isHermitian L hL Jp Jl rotI),
        H_ladder_phys_charpoly_eq_RP hL hLeven Jp Jl]
  have hre := congrArg (Multiset.map Complex.re) hC
  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using hre

private lemma transport_gap_lt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → ℝ) (g : β → ℝ) (hmult : Finset.univ.val.map f = Finset.univ.val.map g)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∃ k₀ : β, (∀ k, g k₀ ≤ g k) ∧ (∀ k, k ≠ k₀ → γ < g k - g k₀)) :
    ∃ j₀ : α, (∀ j, f j₀ ≤ f j) ∧ (∀ j, j ≠ j₀ → γ < f j - f j₀) := by
  rcases hgap with ⟨k₀, hmin, hsep⟩
  let e0 : ℝ := g k₀
  have hmem0 : e0 ∈ Finset.univ.val.map f := by
    rw [hmult]; exact Multiset.mem_map_of_mem g (Finset.mem_univ k₀)
  rcases Multiset.mem_map.mp hmem0 with ⟨j₀, _, hj₀⟩
  refine ⟨j₀, ?_, ?_⟩
  · intro j
    have hm : f j ∈ Finset.univ.val.map g := by
      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩
    rw [hj₀, ← hk]; exact hmin k
  · intro j hne
    have hcount_g : Multiset.count e0 (Finset.univ.val.map g) = 1 := by
      have hf : (Finset.univ.filter fun k : β => e0 = g k) = {k₀} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; by_contra hk; have := hsep k hk; dsimp [e0] at h; linarith
        · intro h; rw [h]
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      change (Finset.univ.filter fun k : β => e0 = g k).card = 1; rw [hf]; simp
    have hjne : f j ≠ e0 := by
      intro heq
      have hpair : {j₀, j} ⊆ Finset.univ.filter (fun x : α => e0 = f x) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> [exact hj₀.symm; exact heq.symm]
      have h2 : 2 ≤ (Finset.univ.filter (fun x : α => e0 = f x)).card :=
        (Finset.card_pair hne.symm).symm.le.trans (Finset.card_le_card hpair)
      have h1 : (Finset.univ.filter (fun x : α => e0 = f x)).card = 1 := by
        have hm : (Finset.univ.filter (fun x : α => e0 = f x)).card =
            Multiset.count e0 (Finset.univ.val.map f) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl
        rw [hm, hmult, hcount_g]
      omega
    have hm : f j ∈ Finset.univ.val.map g := by
      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩
    have hkne : k ≠ k₀ := fun h => hjne (by rw [← hk, h])
    rw [hj₀, ← hk]; exact hsep k hkne

private lemma transport_gap_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → ℝ) (g : β → ℝ) (hmult : Finset.univ.val.map f = Finset.univ.val.map g)
    {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∃ k₀ : β, (∀ k, g k₀ ≤ g k) ∧ (∀ k, k ≠ k₀ → γ ≤ g k - g k₀)) :
    ∃ j₀ : α, (∀ j, f j₀ ≤ f j) ∧ (∀ j, j ≠ j₀ → γ ≤ f j - f j₀) := by
  rcases hgap with ⟨k₀, hmin, hsep⟩
  let e0 : ℝ := g k₀
  have hmem0 : e0 ∈ Finset.univ.val.map f := by
    rw [hmult]; exact Multiset.mem_map_of_mem g (Finset.mem_univ k₀)
  rcases Multiset.mem_map.mp hmem0 with ⟨j₀, _, hj₀⟩
  refine ⟨j₀, ?_, ?_⟩
  · intro j
    have hm : f j ∈ Finset.univ.val.map g := by
      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩
    rw [hj₀, ← hk]; exact hmin k
  · intro j hne
    have hcount_g : Multiset.count e0 (Finset.univ.val.map g) = 1 := by
      have hf : (Finset.univ.filter fun k : β => e0 = g k) = {k₀} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; by_contra hk; have := hsep k hk; dsimp [e0] at h; linarith
        · intro h; rw [h]
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      change (Finset.univ.filter fun k : β => e0 = g k).card = 1; rw [hf]; simp
    have hjne : f j ≠ e0 := by
      intro heq
      have hpair : {j₀, j} ⊆ Finset.univ.filter (fun x : α => e0 = f x) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl <;> [exact hj₀.symm; exact heq.symm]
      have h2 : 2 ≤ (Finset.univ.filter (fun x : α => e0 = f x)).card :=
        (Finset.card_pair hne.symm).symm.le.trans (Finset.card_le_card hpair)
      have h1 : (Finset.univ.filter (fun x : α => e0 = f x)).card = 1 := by
        have hm : (Finset.univ.filter (fun x : α => e0 = f x)).card =
            Multiset.count e0 (Finset.univ.val.map f) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl
        rw [hm, hmult, hcount_g]
      omega
    have hm : f j ∈ Finset.univ.val.map g := by
      rw [← hmult]; exact Multiset.mem_map_of_mem f (Finset.mem_univ j)
    rcases Multiset.mem_map.mp hm with ⟨k, _, hk⟩
    have hkne : k ≠ k₀ := fun h => hjne (by rw [← hk, h])
    rw [hj₀, ← hk]; exact hsep k hkne

/-! ## Section 2: Sub-Band Stitches (`A`, `B1`, `B2`) -/

private theorem subband_A_gap (enc : LadderRayEnclosures)
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ (1 / 2 : ℝ))
    (L : ℕ) (hLeven : Even L) (hL : 96 ≤ L) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        Real.log 20 / (88 : ℝ) <
          (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) 1 lam rotI).eigenvalues k₀) := by
  by_cases hc0 : lam ≤ ((1 / 16) : ℝ)
  · rcases chord_00_gap enc lam (by linarith) hc0 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc1 : lam ≤ ((1 / 8) : ℝ)
  · rcases chord_01_gap enc lam (by linarith) hc1 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc2 : lam ≤ ((3 / 16) : ℝ)
  · rcases chord_02_gap enc lam (by linarith) hc2 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc3 : lam ≤ ((1 / 4) : ℝ)
  · rcases chord_03_gap enc lam (by linarith) hc3 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc4 : lam ≤ ((5 / 16) : ℝ)
  · rcases chord_04_gap enc lam (by linarith) hc4 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc5 : lam ≤ ((3 / 8) : ℝ)
  · rcases chord_05_gap enc lam (by linarith) hc5 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc6 : lam ≤ ((7 / 16) : ℝ)
  · rcases chord_06_gap enc lam (by linarith) hc6 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  · rcases chord_07_gap enc lam (by linarith) (by linarith) L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)

private theorem subband_B_gap (enc : LadderRayEnclosures)
    (Jp : ℝ) (h0 : (3 / 4 : ℝ) ≤ Jp) (h1 : Jp ≤ 2)
    (L : ℕ) (hLeven : Even L) (hL : 480 ≤ L) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        Real.log 20 / (336 : ℝ) <
          (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) Jp 1 rotI).eigenvalues k₀) := by
  by_cases hc0 : Jp ≤ ((31 / 40) : ℝ)
  · rcases chord_16_gap enc Jp (by linarith) hc0 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc1 : Jp ≤ ((4 / 5) : ℝ)
  · rcases chord_17_gap enc Jp (by linarith) hc1 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc2 : Jp ≤ ((33 / 40) : ℝ)
  · rcases chord_18_gap enc Jp (by linarith) hc2 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc3 : Jp ≤ ((17 / 20) : ℝ)
  · rcases chord_19_gap enc Jp (by linarith) hc3 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc4 : Jp ≤ ((7 / 8) : ℝ)
  · rcases chord_20_gap enc Jp (by linarith) hc4 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc5 : Jp ≤ ((9 / 10) : ℝ)
  · rcases chord_21_gap enc Jp (by linarith) hc5 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc6 : Jp ≤ ((19 / 20) : ℝ)
  · rcases chord_22_gap enc Jp (by linarith) hc6 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc7 : Jp ≤ (1 : ℝ)
  · rcases chord_23_gap enc Jp (by linarith) hc7 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc8 : Jp ≤ ((21 / 20) : ℝ)
  · rcases chord_08_gap enc Jp (by linarith) hc8 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc9 : Jp ≤ ((11 / 10) : ℝ)
  · rcases chord_09_gap enc Jp (by linarith) hc9 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc10 : Jp ≤ ((6 / 5) : ℝ)
  · rcases chord_10_gap enc Jp (by linarith) hc10 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc11 : Jp ≤ ((13 / 10) : ℝ)
  · rcases chord_11_gap enc Jp (by linarith) hc11 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc12 : Jp ≤ ((29 / 20) : ℝ)
  · rcases chord_12_gap enc Jp (by linarith) hc12 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc13 : Jp ≤ ((8 / 5) : ℝ)
  · rcases chord_13_gap enc Jp (by linarith) hc13 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  by_cases hc14 : Jp ≤ ((9 / 5) : ℝ)
  · rcases chord_14_gap enc Jp (by linarith) hc14 L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
  · rcases chord_15_gap enc Jp (by linarith) (by linarith) L hLeven (by omega) with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)

private lemma H_RP_ladder_gap_smul {L : ℕ} (hL : 3 ≤ L) {c Jp Jl γ : ℝ}
    (hc : 0 < c) (hγ : 0 ≤ γ)
    (hgap : ∃ k₀ : LadderCfg L,
      (∀ k, (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k) ∧
      (∀ k, k ≠ k₀ → γ < (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k -
        (H_RP_ladder_isHermitian L hL Jp Jl rotI).eigenvalues k₀)) :
    ∃ k₀ : LadderCfg L,
      (∀ k, (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k) ∧
      (∀ k, k ≠ k₀ → c * γ < (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k -
        (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues k₀) := by
  have hsm := hermitian_gap_smul_pos (H_RP_ladder_isHermitian L hL Jp Jl rotI) hc hγ hgap
  have heq : H_RP_ladder L hL (c * Jp) (c * Jl) rotI = c • H_RP_ladder L hL Jp Jl rotI :=
    H_RP_ladder_smul L hL c Jp Jl rotI
  have hmult : Finset.univ.val.map (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI).eigenvalues =
      Finset.univ.val.map (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
        exact congrArg (c • ·) (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H_RP_ladder_isHermitian L hL Jp Jl rotI) : (c • H_RP_ladder L hL Jp Jl rotI).IsHermitian).eigenvalues := by
    have h1 := PurityBootstrap.Spin1PhysicalGap.charpoly_roots_eq_eigenvalues _ (H_RP_ladder_isHermitian L hL (c * Jp) (c * Jl) rotI)
    have h2 := PurityBootstrap.Spin1PhysicalGap.charpoly_roots_eq_eigenvalues _ (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
      exact congrArg (c • ·) (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using H_RP_ladder_isHermitian L hL Jp Jl rotI) : (c • H_RP_ladder L hL Jp Jl rotI).IsHermitian)
    rw [← h1, ← h2, heq]
  exact transport_gap_lt _ _ hmult (mul_nonneg hc.le hγ) hsm

/-! ## Section 3: Master Headline Theorems -/

/-- **Headline Theorem 1A (Isotropic Dagotto–Rice Point, RP-gauged 4-state ladder)**:
At `Jp = Jl = 1`, for every even ring `L ≥ 80`, `H_RP_ladder L _ 1 1 rotI` has a unique
ground state and uniform spectral gap `> Real.log 20 / 60 > 0.0499`. -/
theorem isotropic_ladder_spectral_gap (enc : LadderRayEnclosures)
    {L : ℕ} (hLeven : Even L) (hL : 80 ≤ L) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        Real.log 20 / (60 : ℝ) <
          (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k₀) :=
  chord_23_gap enc 1 (by norm_num) (by norm_num) L hLeven hL

/-- **Headline Theorem 1B (Isotropic Dagotto–Rice Point, Concrete Textbook Pauli Spin-1/2 Ladder)**:
At `Jp = Jl = 1`, for every even ring `L ≥ 80`, the concrete `2^(2L) × 2^(2L)` complex
Pauli spin-1/2 Heisenberg ladder `H_ladder_phys L _ 1 1` has a unique ground state and
uniform spectral gap `> Real.log 20 / 60 > 0.0499`. -/
theorem isotropic_ladder_phys_spectral_gap (enc : LadderRayEnclosures)
    {L : ℕ} (hLeven : Even L) (hL : 80 ≤ L) :
    ∃ k₀ : LadderPhysCfg L,
      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k₀ ≤
        (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k) ∧
      (∀ k : LadderPhysCfg L, k ≠ k₀ →
        Real.log 20 / (60 : ℝ) <
          (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k -
          (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k₀) :=
  transport_gap_lt _ _ (phys_eigenvalues_multiset_eq (by omega) hLeven 1 1)
    (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))
    (isotropic_ladder_spectral_gap enc hLeven hL)

/-- **Headline Theorem 2A (Unbroken Semi-Infinite Ray `Jp/Jl ∈ [3/4, +∞)`, RP-gauged ladder)**:
For ALL real `Jl > 0` and `Jp ≥ (3/4) * Jl`, and EVERY even ring `L ≥ 480`,
`H_RP_ladder L _ Jp Jl rotI` has a unique ground state and uniform spectral gap
`> (Real.log 20 / 336) * Jl > 0.0089 * Jl`. -/
theorem ladder_semi_infinite_ray_spectral_gap (enc : LadderRayEnclosures)
    {Jp Jl : ℝ} (hJl : 0 < Jl) (hray : (3 / 4 : ℝ) * Jl ≤ Jp)
    {L : ℕ} (hLeven : Even L) (hL : 480 ≤ L) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        (Real.log 20 / (336 : ℝ)) * Jl <
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀) := by
  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num)
  by_cases hsplit : Jp ≤ 2 * Jl
  · set r : ℝ := Jp / Jl
    have hr0 : (3 / 4 : ℝ) ≤ r := (le_div_iff₀ hJl).mpr hray
    have hr1 : r ≤ 2 := (div_le_iff₀ hJl).mpr hsplit
    have hbase := subband_B_gap enc r hr0 hr1 L hLeven hL
    have hsc := H_RP_ladder_gap_smul (by omega) hJl (div_nonneg hlog.le (by norm_num)) hbase
    have hJp : Jl * r = Jp := mul_div_cancel₀ Jp hJl.ne'
    have hJl1 : Jl * 1 = Jl := mul_one Jl
    have hgam : Jl * (Real.log 20 / (336 : ℝ)) = (Real.log 20 / (336 : ℝ)) * Jl := by ring
    simpa only [hJp, hJl1, hgam] using hsc
  · have hJp_pos : 0 < Jp := by linarith
    set lam : ℝ := Jl / Jp
    have hlam0 : 0 ≤ lam := div_nonneg hJl.le hJp_pos.le
    have hlam1 : lam ≤ (1 / 2 : ℝ) := (div_le_iff₀ hJp_pos).mpr (by linarith)
    have hbase := subband_A_gap enc lam hlam0 hlam1 L hLeven (by omega)
    have hsc := H_RP_ladder_gap_smul (by omega) hJp_pos (div_nonneg hlog.le (by norm_num)) hbase
    have hJp1 : Jp * 1 = Jp := mul_one Jp
    have hJl_eq : Jp * lam = Jl := mul_div_cancel₀ Jl hJp_pos.ne'
    have hsc' : ∃ k₀ : LadderCfg L,
        (∀ k, (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀ ≤
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k) ∧
        (∀ k, k ≠ k₀ → Jp * (Real.log 20 / (88 : ℝ)) <
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀) := by
      simpa only [hJp1, hJl_eq] using hsc
    rcases hsc' with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, hmin, fun k hne => lt_of_le_of_lt ?_ (hgap k hne)⟩
    nlinarith

/-- **Headline Theorem 2B (Unbroken Semi-Infinite Ray `Jp/Jl ∈ [3/4, +∞)`, Concrete Textbook Pauli Ladder)**:
For ALL real `Jl > 0` and `Jp ≥ (3/4) * Jl`, and EVERY even ring `L ≥ 480`,
the concrete `2^(2L) × 2^(2L)` complex Pauli spin-1/2 Heisenberg ladder
`H_ladder_phys L _ Jp Jl` has a unique ground state and uniform spectral gap
`> (Real.log 20 / 336) * Jl > 0.0089 * Jl`. -/
theorem ladder_semi_infinite_ray_phys_spectral_gap (enc : LadderRayEnclosures)
    {Jp Jl : ℝ} (hJl : 0 < Jl) (hray : (3 / 4 : ℝ) * Jl ≤ Jp)
    {L : ℕ} (hLeven : Even L) (hL : 480 ≤ L) :
    ∃ k₀ : LadderPhysCfg L,
      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k₀ ≤
        (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k) ∧
      (∀ k : LadderPhysCfg L, k ≠ k₀ →
        (Real.log 20 / (336 : ℝ)) * Jl <
          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k -
          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k₀) :=
  transport_gap_lt _ _ (phys_eigenvalues_multiset_eq (by omega) hLeven Jp Jl)
    (mul_nonneg (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num)) hJl.le)
    (ladder_semi_infinite_ray_spectral_gap enc hJl hray hLeven hL)

/-- **Headline Theorem 3 (UNCONDITIONAL Decoupled Rung-Singlet Limit, Concrete Textbook Pauli Ladder)**:
Takes NO `LadderRayEnclosures` hypothesis! For ALL `Jp > 0` (`Jl = 0`) and ALL even rings
`L ≥ 4`, the concrete `2^(2L) × 2^(2L)` complex Pauli spin-1/2 ladder `H_ladder_phys L _ Jp 0`
has a unique ground state and exact uniform spectral gap `≥ Jp`. -/
theorem decoupled_ladder_phys_exact_gap {Jp : ℝ} (hJp : 0 < Jp)
    {L : ℕ} (hLeven : Even L) (hL : 4 ≤ L) :
    ∃ k₀ : LadderPhysCfg L,
      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k₀ ≤
        (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k) ∧
      (∀ k : LadderPhysCfg L, k ≠ k₀ →
        Jp ≤ (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k -
          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k₀) :=
  transport_gap_le _ _ (phys_eigenvalues_multiset_eq (by omega) hLeven Jp 0) hJp
    (decoupled_ladder_exact_gap (by omega) hJp)

end LadderSpin12.LadderRayCertificate
