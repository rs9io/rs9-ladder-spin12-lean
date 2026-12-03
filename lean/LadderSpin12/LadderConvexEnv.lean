import Mathlib.Tactic
import LadderSpin12.LadderHamiltonian
import HaldaneD6Transport.MatrixCalculus

/-!
# Exact Direct-Convexity Envelopes, Fixed-Tensor Interpolation, & Scale Stitching (`LadderConvexEnv`)

Author: Dale Richards-Smith, RS9 Systems (`lab@rs9.com.au`)
Date: 3 December 2026

Pure-kernel (zero `sorry`, zero `native_decide`) continuous-ray convexity and stitching primitives:
1. Exact quadratic bounds on both `V_trip_op` (`0 ≤ V_trip ≤ n`) and `H_leg_RP` (`|H_leg_RP| ≤ (3/2) n`,
   proved via the exact Casimir identity `∑_α (G_αᵀ G_α + D_αᵀ D_α) = 3 • I` + AM-GM!).
2. Exact Direct-Convexity chord upper bounds and lower-tangent bounds (zero `Real.log` / `Real.exp`
   needed inside kernel filter checkers!) for BOTH:
   - **Sub-band B** (`J_perp` varying, `J_para = 1`, using diagonal `Z_V_trip` and `a1_eff = a1 - 3/4`),
   - **Sub-band A** (`λ = J_para` varying, `J_perp = 1`, using signed `Z_H_leg` and `a1_eff = a1`).
3. Fixed-tensor two-endpoint variational Rayleigh interpolation for both sub-bands.
4. Exact positive scale-covariance gap transport (`c > 0`) stitching Sub-band A (`λ ∈ [0, 1/2]`)
   and Sub-band B (`J_perp ∈ [3/4, 2]`) seamlessly at `J_perp / J_para = 2 ↔ λ = 1/2`.
-/

namespace LadderSpin12.LadderConvexEnv

open scoped BigOperators Matrix
open Matrix PurityBootstrap.MatrixTools PurityBootstrap.Spin1Hamiltonian
open HaldaneD6Transport.MatrixCalculus
open LadderSpin12.LadderHamiltonian

noncomputable section

/-! ## Section 1: Exact Shift Scaling, Positivity, and Quadratic Bounds -/

lemma Z_ladder_shift_add (n : ℕ) (hn : 3 ≤ n) (Jp Jl a₁ a₂ : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_ladder n hn Jp Jl a₂ g b = Real.exp (-b * (n : ℝ) * (a₂ - a₁)) * Z_ladder n hn Jp Jl a₁ g b := by
  rw [Z_ladder_eq_sum_exp, Z_ladder_eq_sum_exp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.exp_add]; congr 1; ring

lemma Z_ladder_pos (n : ℕ) (hn : 3 ≤ n) (Jp Jl a : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    0 < Z_ladder n hn Jp Jl a g b := by
  rw [Z_ladder_eq_sum_exp]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma V_trip_op_quad_bounds (n : ℕ) (v : LadderCfg n → ℝ) :
    0 ≤ dotProduct v ((V_trip_op n) *ᵥ v) ∧
      dotProduct v ((V_trip_op n) *ᵥ v) ≤ (n : ℝ) * dotProduct v v := by
  rw [V_trip_op_eq_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hterm : ∀ σ : LadderCfg n,
      0 ≤ (∑ j : Fin n, V_trip_mat (σ j) (σ j)) ∧
      (∑ j : Fin n, V_trip_mat (σ j) (σ j)) ≤ (n : ℝ) := by
    intro σ; constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      generalize σ j = c; fin_cases c <;> simp [V_trip_mat]
    · calc ∑ j : Fin n, V_trip_mat (σ j) (σ j)
          ≤ ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            generalize σ j = c; fin_cases c <;> simp [V_trip_mat]
        _ = (n : ℝ) := by simp
  constructor
  · refine Finset.sum_nonneg fun σ _ => ?_
    have h0 := (hterm σ).1; have hsq := mul_self_nonneg (v σ); nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h1 := (hterm σ).2; have hsq := mul_self_nonneg (v σ); nlinarith

/-- Exact single-rung Casimir identity `∑_α (G_αᵀ G_α + D_αᵀ D_α) = 3 • I_4`! -/
lemma casimir_G_D_eq_three :
    ∑ α : Fin 3, ((G_lad α)ᵀ * G_lad α + (D_lad α)ᵀ * D_lad α) =
      (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G_lad, D_lad, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    norm_num

lemma casimir_G_D_rot {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) :
    ∑ α : Fin 3, ((liftRot g * G_lad α * (liftRot g)ᵀ)ᵀ * (liftRot g * G_lad α * (liftRot g)ᵀ) +
      (liftRot g * D_lad α * (liftRot g)ᵀ)ᵀ * (liftRot g * D_lad α * (liftRot g)ᵀ)) =
      (3 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hterm : ∀ α : Fin 3,
      (liftRot g * G_lad α * (liftRot g)ᵀ)ᵀ * (liftRot g * G_lad α * (liftRot g)ᵀ) +
      (liftRot g * D_lad α * (liftRot g)ᵀ)ᵀ * (liftRot g * D_lad α * (liftRot g)ᵀ) =
      liftRot g * ((G_lad α)ᵀ * G_lad α + (D_lad α)ᵀ * D_lad α) * (liftRot g)ᵀ := fun α => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have h1 : (liftRot g * (G_lad α)ᵀ * (liftRot g)ᵀ) * (liftRot g * G_lad α * (liftRot g)ᵀ) =
        liftRot g * ((G_lad α)ᵀ * G_lad α) * (liftRot g)ᵀ := by
      calc (liftRot g * (G_lad α)ᵀ * (liftRot g)ᵀ) * (liftRot g * G_lad α * (liftRot g)ᵀ)
          = liftRot g * (G_lad α)ᵀ * ((liftRot g)ᵀ * liftRot g) * G_lad α * (liftRot g)ᵀ := by
              simp [Matrix.mul_assoc]
        _ = liftRot g * ((G_lad α)ᵀ * G_lad α) * (liftRot g)ᵀ := by
              rw [liftRot_orth_left hg, Matrix.mul_one]; simp [Matrix.mul_assoc]
    have h2 : (liftRot g * (D_lad α)ᵀ * (liftRot g)ᵀ) * (liftRot g * D_lad α * (liftRot g)ᵀ) =
        liftRot g * ((D_lad α)ᵀ * D_lad α) * (liftRot g)ᵀ := by
      calc (liftRot g * (D_lad α)ᵀ * (liftRot g)ᵀ) * (liftRot g * D_lad α * (liftRot g)ᵀ)
          = liftRot g * (D_lad α)ᵀ * ((liftRot g)ᵀ * liftRot g) * D_lad α * (liftRot g)ᵀ := by
              simp [Matrix.mul_assoc]
        _ = liftRot g * ((D_lad α)ᵀ * D_lad α) * (liftRot g)ᵀ := by
              rw [liftRot_orth_left hg, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftRot g) (G_lad α)ᵀ (liftRot g)ᵀ,
      ← Matrix.mul_assoc (liftRot g) (D_lad α)ᵀ (liftRot g)ᵀ,
      h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
  rw [Finset.sum_congr rfl fun α _ => hterm α, ← Matrix.sum_mul, ← Matrix.mul_sum,
    casimir_G_D_eq_three, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, liftRot_orth_right hg]

private lemma singleSite4_sum (n : ℕ) (j : Fin n) {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ i ∈ s, singleSite4 n j (f i) = singleSite4 n j (∑ i ∈ s, f i) := by
  ext σ τ; simp only [Matrix.sum_apply, singleSite4, Matrix.of_apply]; split_ifs <;> simp

private lemma singleSite4_smul_one (n : ℕ) (j : Fin n) (c : ℝ) :
    singleSite4 n j (c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = c • (1 : Matrix (LadderCfg n) (LadderCfg n) ℝ) := by
  ext σ τ; simp only [singleSite4, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [if_neg hστ, mul_zero]
    split_ifs with hother hEq
    · exact absurd (funext fun m => if hmj : m = j then hmj ▸ hEq else hother m hmj) hστ
    · simp
    · rfl

lemma bondOpRP_quad_abs_le {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (v : LadderCfg n → ℝ) :
    |dotProduct v ((bondOpRP n j k g) *ᵥ v)| ≤ (3 / 2 : ℝ) * dotProduct v v := by
  have hamgm : ∀ (A B : Matrix (LadderCfg n) (LadderCfg n) ℝ),
      |dotProduct v ((A * B) *ᵥ v)| ≤
        (1 / 2 : ℝ) * (dotProduct (Aᵀ *ᵥ v) (Aᵀ *ᵥ v) + dotProduct (B *ᵥ v) (B *ᵥ v)) := by
    intro A B
    have hdot : dotProduct v ((A * B) *ᵥ v) = dotProduct (Aᵀ *ᵥ v) (B *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hdot]
    have h1 : 0 ≤ dotProduct (Aᵀ *ᵥ v - B *ᵥ v) (Aᵀ *ᵥ v - B *ᵥ v) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h2 : 0 ≤ dotProduct (Aᵀ *ᵥ v + B *ᵥ v) (Aᵀ *ᵥ v + B *ᵥ v) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct] at h1 h2
    have hcomm : dotProduct (B *ᵥ v) (Aᵀ *ᵥ v) = dotProduct (Aᵀ *ᵥ v) (B *ᵥ v) := dotProduct_comm _ _
    rw [abs_le]; constructor <;> linarith
  have hnorm_sq : ∀ (M : Matrix (LadderCfg n) (LadderCfg n) ℝ),
      dotProduct (M *ᵥ v) (M *ᵥ v) = dotProduct v ((Mᵀ * M) *ᵥ v) := fun M => by
    symm
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  unfold bondOpRP
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
    show |(-(1 / 2 : ℝ))| = (1 / 2 : ℝ) by norm_num]
  have hsum_le : |dotProduct v ((∑ α : Fin 3,
        (singleSite4 n j (G_lad α) * singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ) +
         singleSite4 n j (D_lad α) * singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ))) *ᵥ v)| ≤
      3 * dotProduct v v := by
    have hexp : dotProduct v ((∑ α : Fin 3,
          (singleSite4 n j (G_lad α) * singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ) +
           singleSite4 n j (D_lad α) * singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ))) *ᵥ v) =
        ∑ α : Fin 3,
          (dotProduct v ((singleSite4 n j (G_lad α) * singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ)) *ᵥ v) +
           dotProduct v ((singleSite4 n j (D_lad α) * singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ)) *ᵥ v)) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec, dotProduct_add]
    rw [hexp]
    calc |∑ α : Fin 3, _|
        ≤ ∑ α : Fin 3, (|dotProduct v ((singleSite4 n j (G_lad α) * singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ)) *ᵥ v)| +
            |dotProduct v ((singleSite4 n j (D_lad α) * singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ)) *ᵥ v)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => abs_add_le _ _)
      _ ≤ ∑ α : Fin 3,
            ((1 / 2 : ℝ) * (dotProduct ((singleSite4 n j (G_lad α))ᵀ *ᵥ v) ((singleSite4 n j (G_lad α))ᵀ *ᵥ v) +
                            dotProduct ((singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ)) *ᵥ v)
                                       ((singleSite4 n k (liftRot g * G_lad α * (liftRot g)ᵀ)) *ᵥ v)) +
             (1 / 2 : ℝ) * (dotProduct ((singleSite4 n j (D_lad α))ᵀ *ᵥ v) ((singleSite4 n j (D_lad α))ᵀ *ᵥ v) +
                            dotProduct ((singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ)) *ᵥ v)
                                       ((singleSite4 n k (liftRot g * D_lad α * (liftRot g)ᵀ)) *ᵥ v))) := by
          refine Finset.sum_le_sum fun α _ => add_le_add (hamgm _ _) (hamgm _ _)
      _ = (1 / 2 : ℝ) * (dotProduct v ((∑ α : Fin 3,
            (singleSite4 n j ((G_lad α)ᵀ * G_lad α) + singleSite4 n j ((D_lad α)ᵀ * D_lad α))) *ᵥ v) +
          dotProduct v ((∑ α : Fin 3,
            (singleSite4 n k ((liftRot g * G_lad α * (liftRot g)ᵀ)ᵀ * (liftRot g * G_lad α * (liftRot g)ᵀ)) +
             singleSite4 n k ((liftRot g * D_lad α * (liftRot g)ᵀ)ᵀ * (liftRot g * D_lad α * (liftRot g)ᵀ)))) *ᵥ v)) := by
          simp_rw [hnorm_sq, Matrix.transpose_transpose, singleSite4_transpose, singleSite4_mul_same,
            Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec, dotProduct_add]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hGT : (G_lad α) * (G_lad α)ᵀ = (G_lad α)ᵀ * G_lad α := by
            rw [G_lad_transpose, Matrix.mul_neg, Matrix.neg_mul]
          have hDT : (D_lad α) * (D_lad α)ᵀ = (D_lad α)ᵀ * D_lad α := by
            rw [D_lad_transpose]
          rw [hGT, hDT]; ring
      _ = 3 * dotProduct v v := by
          have hadd_s : ∀ (p : Fin n) (X Y : Matrix (Fin 4) (Fin 4) ℝ),
              singleSite4 n p X + singleSite4 n p Y = singleSite4 n p (X + Y) := by
            intro p X Y; ext σ τ; simp only [singleSite4, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring
          simp_rw [hadd_s, singleSite4_sum, casimir_G_D_eq_three, casimir_G_D_rot hg,
            singleSite4_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          ring
  nlinarith

lemma H_leg_RP_quad_bounds {n : ℕ} (hn : 3 ≤ n) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g)
    (v : LadderCfg n → ℝ) :
    (-(3 / 2 : ℝ) * (n : ℝ)) * dotProduct v v ≤ dotProduct v ((H_leg_RP n hn g) *ᵥ v) ∧
      dotProduct v ((H_leg_RP n hn g) *ᵥ v) ≤ ((3 / 2 : ℝ) * (n : ℝ)) * dotProduct v v := by
  have habs : |dotProduct v ((H_leg_RP n hn g) *ᵥ v)| ≤ ((3 / 2 : ℝ) * (n : ℝ)) * dotProduct v v := by
    unfold H_leg_RP
    rw [Matrix.sum_mulVec, dotProduct_sum]
    calc |∑ j : Fin n, dotProduct v ((bondOpRP n j (nextSite hn j) (if j.val + 1 = n then g else rotI)) *ᵥ v)|
        ≤ ∑ j : Fin n, |dotProduct v ((bondOpRP n j (nextSite hn j) (if j.val + 1 = n then g else rotI)) *ᵥ v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (3 / 2 : ℝ) * dotProduct v v := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hrot : IsSpin1Rot (if j.val + 1 = n then g else rotI) := by
            split_ifs
            · exact hg
            · exact isAxialRot_rotI.toIsSpin1Rot
          exact bondOpRP_quad_abs_le (ne_nextSite hn j) hrot v
      _ = ((3 / 2 : ℝ) * (n : ℝ)) * dotProduct v v := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rcases abs_le.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, h2⟩

/-! ## Section 2: Sub-band B (`J_perp` varying, `Jl = 1`) Direct-Convexity Envelopes -/

theorem log_Z_ladder_Jp_lower_tangent (n : ℕ) (hn : 3 ≤ n) (a0 a1 Jp0 Jp : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Real.log (Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b)
      - b * (Jp - Jp0) *
          (Z_V_trip n hn Jp0 1 (a0 + a1 * Jp0) g b / Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b
            + (a1 - (3 / 4 : ℝ)) * (n : ℝ))
      ≤ Real.log (Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b) := by
  have h1 := (log_matZ_tangent_and_quad_bounds
    (H₀ := H_RP_shifted n hn Jp0 1 (a0 + a1 * Jp0) g)
    (V := V_trip_op n)
    (H_RP_shifted_isHermitian n hn Jp0 1 (a0 + a1 * Jp0) g)
    (V_trip_op_isHermitian n)
    b (R := (n : ℝ))
    (fun v => (V_trip_op_quad_bounds n v).1)
    (fun v => (V_trip_op_quad_bounds n v).2)).1
  have heq : H_RP_shifted n hn Jp0 1 (a0 + a1 * Jp0) g + (Jp - Jp0) • V_trip_op n =
      H_RP_shifted n hn Jp 1 (a0 + a1 * Jp0 + (3 / 4 : ℝ) * (Jp - Jp0)) g := by
    unfold H_RP_shifted H_RP_ladder
    rw [V_rung_op_eq_trip_sub]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hHδ : (H_RP_shifted n hn Jp0 1 (a0 + a1 * Jp0) g + (Jp - Jp0) • V_trip_op n).IsHermitian := by
    rw [heq]; exact H_RP_shifted_isHermitian n hn Jp 1 _ g
  have hδ := h1 (Jp - Jp0) hHδ
  have hmat_D : matZ (H_RP_shifted n hn Jp0 1 (a0 + a1 * Jp0) g + (Jp - Jp0) • V_trip_op n) hHδ b =
      Z_ladder n hn Jp 1 (a0 + a1 * Jp0 + (3 / 4 : ℝ) * (Jp - Jp0)) g b := by
    rw [Z_ladder_eq_matZ]; congr 1
  have hmat_0 : matZ (H_RP_shifted n hn Jp0 1 (a0 + a1 * Jp0) g)
      (H_RP_shifted_isHermitian n hn Jp0 1 (a0 + a1 * Jp0) g) b =
      Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b := (Z_ladder_eq_matZ n hn Jp0 1 (a0 + a1 * Jp0) g b).symm
  rw [hmat_D, hmat_0] at hδ
  have hshift := Z_ladder_shift_add n hn Jp 1 (a0 + a1 * Jp0 + (3 / 4 : ℝ) * (Jp - Jp0)) (a0 + a1 * Jp) g b
  have hZpos := Z_ladder_pos n hn Jp 1 (a0 + a1 * Jp0 + (3 / 4 : ℝ) * (Jp - Jp0)) g b
  have hlog_sh : Real.log (Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b) =
      -b * (n : ℝ) * ((a1 - (3 / 4 : ℝ)) * (Jp - Jp0)) +
        Real.log (Z_ladder n hn Jp 1 (a0 + a1 * Jp0 + (3 / 4 : ℝ) * (Jp - Jp0)) g b) := by
    rw [hshift, Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]; congr 1; ring
  rw [hlog_sh]; unfold Z_V_trip; linarith

theorem Z_ladder_Jp_chord_le (n : ℕ) (hn : 3 ≤ n) (a0 a1 Jp0 Jp1 t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    let Jp := (1 - t) * Jp0 + t * Jp1
    Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b ≤
      (1 - t) * Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b
        + t * Z_ladder n hn Jp1 1 (a0 + a1 * Jp1) g b := by
  intro Jp
  have hL := log_Z_ladder_Jp_lower_tangent n hn a0 a1 Jp Jp0 g b
  have hR := log_Z_ladder_Jp_lower_tangent n hn a0 a1 Jp Jp1 g b
  have h1t : 0 ≤ 1 - t := by linarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hL h1t) (mul_le_mul_of_nonneg_left hR ht0)
  have hcancel : (1 - t) * (Jp0 - Jp) + t * (Jp1 - Jp) = 0 := by dsimp [Jp]; ring
  have hlog : Real.log (Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b) ≤
      (1 - t) * Real.log (Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b)
        + t * Real.log (Z_ladder n hn Jp1 1 (a0 + a1 * Jp1) g b) := by nlinarith
  have hZp := Z_ladder_pos n hn Jp 1 (a0 + a1 * Jp) g b
  have hZ0 := Z_ladder_pos n hn Jp0 1 (a0 + a1 * Jp0) g b
  have hZ1 := Z_ladder_pos n hn Jp1 1 (a0 + a1 * Jp1) g b
  have hexp : Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b ≤
      Real.exp ((1 - t) * Real.log (Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b)
        + t * Real.log (Z_ladder n hn Jp1 1 (a0 + a1 * Jp1) g b)) := by
    calc Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b
        = Real.exp (Real.log (Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b)) := (Real.exp_log hZp).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log (Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b)))
    (Set.mem_univ (Real.log (Z_ladder n hn Jp1 1 (a0 + a1 * Jp1) g b))) h1t ht0 (by ring)
  simp only [smul_eq_mul, Real.exp_log hZ0, Real.exp_log hZ1] at hconv
  exact le_trans hexp hconv

theorem Z_ladder_Jp_lower_tangent (n : ℕ) (hn : 3 ≤ n) (a0 a1 Jp0 Jp : ℝ)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) :
    Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b
      - b * (Jp - Jp0) *
          (Z_V_trip n hn Jp0 1 (a0 + a1 * Jp0) g b
            + (a1 - (3 / 4 : ℝ)) * (n : ℝ) * Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b)
      ≤ Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b := by
  have hlog := log_Z_ladder_Jp_lower_tangent n hn a0 a1 Jp0 Jp g b
  have hZ0 := Z_ladder_pos n hn Jp0 1 (a0 + a1 * Jp0) g b
  have hZ := Z_ladder_pos n hn Jp 1 (a0 + a1 * Jp) g b
  set Z0 := Z_ladder n hn Jp0 1 (a0 + a1 * Jp0) g b
  set ZV0 := Z_V_trip n hn Jp0 1 (a0 + a1 * Jp0) g b
  set x := -b * (Jp - Jp0) * (ZV0 / Z0 + (a1 - (3 / 4 : ℝ)) * (n : ℝ))
  have h1 : Real.exp (Real.log Z0 + x) ≤ Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b := by
    calc Real.exp (Real.log Z0 + x)
        ≤ Real.exp (Real.log (Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b)) := by
          apply Real.exp_le_exp.mpr; dsimp [x, Z0, ZV0]; linarith
      _ = Z_ladder n hn Jp 1 (a0 + a1 * Jp) g b := Real.exp_log hZ
  rw [Real.exp_add, Real.exp_log hZ0] at h1
  have hlin : Z0 * (1 + x) ≤ Z0 * Real.exp x :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hZ0.le
  have hsimp : Z0 * (1 + x) = Z0 - b * (Jp - Jp0) * (ZV0 + (a1 - (3 / 4 : ℝ)) * (n : ℝ) * Z0) := by
    dsimp [x]; field_simp [hZ0.ne']; ring
  linarith

/-! ## Section 3: Sub-band A (`λ = Jl` varying, `Jp = 1`) Direct-Convexity Envelopes -/

theorem log_Z_ladder_lam_lower_tangent (n : ℕ) (hn : 3 ≤ n) (a0 a1 lam0 lam : ℝ)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (b : ℝ) :
    Real.log (Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b)
      - b * (lam - lam0) *
          (Z_H_leg n hn 1 lam0 (a0 + a1 * lam0) g b / Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b
            + a1 * (n : ℝ))
      ≤ Real.log (Z_ladder n hn 1 lam (a0 + a1 * lam) g b) := by
  -- Shift perturbation to PSD operator V^+ = H_leg_RP + (3/2) n I ∈ [0, 3n]!
  let Vp : Matrix (LadderCfg n) (LadderCfg n) ℝ :=
    H_leg_RP n hn g + ((3 / 2 : ℝ) * (n : ℝ)) • 1
  have hVp_H : Vp.IsHermitian := by
    refine (H_leg_RP_isHermitian n hn g).add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
  have hVp_lo : ∀ v : LadderCfg n → ℝ, 0 ≤ dotProduct v (Vp *ᵥ v) := fun v => by
    dsimp [Vp]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [(H_leg_RP_quad_bounds hn hg v).1]
  have hVp_hi : ∀ v : LadderCfg n → ℝ, dotProduct v (Vp *ᵥ v) ≤ (3 * (n : ℝ)) * dotProduct v v := fun v => by
    dsimp [Vp]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [(H_leg_RP_quad_bounds hn hg v).2]
  have h1 := (log_matZ_tangent_and_quad_bounds
    (H₀ := H_RP_shifted n hn 1 lam0 (a0 + a1 * lam0) g)
    (V := Vp)
    (H_RP_shifted_isHermitian n hn 1 lam0 (a0 + a1 * lam0) g)
    hVp_H b (R := 3 * (n : ℝ)) hVp_lo hVp_hi).1
  have heq : H_RP_shifted n hn 1 lam0 (a0 + a1 * lam0) g + (lam - lam0) • Vp =
      H_RP_shifted n hn 1 lam (a0 + a1 * lam0 + (3 / 2 : ℝ) * (lam - lam0)) g := by
    dsimp [Vp]; unfold H_RP_shifted H_RP_ladder
    ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hHδ : (H_RP_shifted n hn 1 lam0 (a0 + a1 * lam0) g + (lam - lam0) • Vp).IsHermitian := by
    rw [heq]; exact H_RP_shifted_isHermitian n hn 1 lam _ g
  have hδ := h1 (lam - lam0) hHδ
  have hmat_D : matZ (H_RP_shifted n hn 1 lam0 (a0 + a1 * lam0) g + (lam - lam0) • Vp) hHδ b =
      Z_ladder n hn 1 lam (a0 + a1 * lam0 + (3 / 2 : ℝ) * (lam - lam0)) g b := by
    rw [Z_ladder_eq_matZ]; congr 1
  have hmat_0 : matZ (H_RP_shifted n hn 1 lam0 (a0 + a1 * lam0) g)
      (H_RP_shifted_isHermitian n hn 1 lam0 (a0 + a1 * lam0) g) b =
      Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b := (Z_ladder_eq_matZ n hn 1 lam0 (a0 + a1 * lam0) g b).symm
  rw [hmat_D, hmat_0] at hδ
  have htr_Vp : Matrix.trace (NormedSpace.exp ((-b) • H_RP_shifted n hn 1 lam0 (a0 + a1 * lam0) g) * Vp) =
      Z_H_leg n hn 1 lam0 (a0 + a1 * lam0) g b +
        ((3 / 2 : ℝ) * (n : ℝ)) * Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b := by
    dsimp [Vp]; unfold Z_H_leg Z_ladder
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [htr_Vp] at hδ
  have hZ0pos := Z_ladder_pos n hn 1 lam0 (a0 + a1 * lam0) g b
  have hdiv : (Z_H_leg n hn 1 lam0 (a0 + a1 * lam0) g b +
        ((3 / 2 : ℝ) * (n : ℝ)) * Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b) /
        Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b =
      Z_H_leg n hn 1 lam0 (a0 + a1 * lam0) g b / Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b +
        (3 / 2 : ℝ) * (n : ℝ) := by
    field_simp [hZ0pos.ne']
  rw [hdiv] at hδ
  have hshift := Z_ladder_shift_add n hn 1 lam (a0 + a1 * lam0 + (3 / 2 : ℝ) * (lam - lam0)) (a0 + a1 * lam) g b
  have hZpos := Z_ladder_pos n hn 1 lam (a0 + a1 * lam0 + (3 / 2 : ℝ) * (lam - lam0)) g b
  have hlog_sh : Real.log (Z_ladder n hn 1 lam (a0 + a1 * lam) g b) =
      -b * (n : ℝ) * ((a1 - (3 / 2 : ℝ)) * (lam - lam0)) +
        Real.log (Z_ladder n hn 1 lam (a0 + a1 * lam0 + (3 / 2 : ℝ) * (lam - lam0)) g b) := by
    rw [hshift, Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]; congr 1; ring
  rw [hlog_sh]; linarith

theorem Z_ladder_lam_chord_le (n : ℕ) (hn : 3 ≤ n) (a0 a1 lam0 lam1 t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (b : ℝ) :
    let lam := (1 - t) * lam0 + t * lam1
    Z_ladder n hn 1 lam (a0 + a1 * lam) g b ≤
      (1 - t) * Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b
        + t * Z_ladder n hn 1 lam1 (a0 + a1 * lam1) g b := by
  intro lam
  have hL := log_Z_ladder_lam_lower_tangent n hn a0 a1 lam lam0 hg b
  have hR := log_Z_ladder_lam_lower_tangent n hn a0 a1 lam lam1 hg b
  have h1t : 0 ≤ 1 - t := by linarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hL h1t) (mul_le_mul_of_nonneg_left hR ht0)
  have hcancel : (1 - t) * (lam0 - lam) + t * (lam1 - lam) = 0 := by dsimp [lam]; ring
  have hlog : Real.log (Z_ladder n hn 1 lam (a0 + a1 * lam) g b) ≤
      (1 - t) * Real.log (Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b)
        + t * Real.log (Z_ladder n hn 1 lam1 (a0 + a1 * lam1) g b) := by nlinarith
  have hZp := Z_ladder_pos n hn 1 lam (a0 + a1 * lam) g b
  have hZ0 := Z_ladder_pos n hn 1 lam0 (a0 + a1 * lam0) g b
  have hZ1 := Z_ladder_pos n hn 1 lam1 (a0 + a1 * lam1) g b
  have hexp : Z_ladder n hn 1 lam (a0 + a1 * lam) g b ≤
      Real.exp ((1 - t) * Real.log (Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b)
        + t * Real.log (Z_ladder n hn 1 lam1 (a0 + a1 * lam1) g b)) := by
    calc Z_ladder n hn 1 lam (a0 + a1 * lam) g b
        = Real.exp (Real.log (Z_ladder n hn 1 lam (a0 + a1 * lam) g b)) := (Real.exp_log hZp).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hconv := convexOn_exp.2 (Set.mem_univ (Real.log (Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b)))
    (Set.mem_univ (Real.log (Z_ladder n hn 1 lam1 (a0 + a1 * lam1) g b))) h1t ht0 (by ring)
  simp only [smul_eq_mul, Real.exp_log hZ0, Real.exp_log hZ1] at hconv
  exact le_trans hexp hconv

theorem Z_ladder_lam_lower_tangent (n : ℕ) (hn : 3 ≤ n) (a0 a1 lam0 lam : ℝ)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsSpin1Rot g) (b : ℝ) :
    Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b
      - b * (lam - lam0) *
          (Z_H_leg n hn 1 lam0 (a0 + a1 * lam0) g b
            + a1 * (n : ℝ) * Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b)
      ≤ Z_ladder n hn 1 lam (a0 + a1 * lam) g b := by
  have hlog := log_Z_ladder_lam_lower_tangent n hn a0 a1 lam0 lam hg b
  have hZ0 := Z_ladder_pos n hn 1 lam0 (a0 + a1 * lam0) g b
  have hZ := Z_ladder_pos n hn 1 lam (a0 + a1 * lam) g b
  set Z0 := Z_ladder n hn 1 lam0 (a0 + a1 * lam0) g b
  set ZL0 := Z_H_leg n hn 1 lam0 (a0 + a1 * lam0) g b
  set x := -b * (lam - lam0) * (ZL0 / Z0 + a1 * (n : ℝ))
  have h1 : Real.exp (Real.log Z0 + x) ≤ Z_ladder n hn 1 lam (a0 + a1 * lam) g b := by
    calc Real.exp (Real.log Z0 + x)
        ≤ Real.exp (Real.log (Z_ladder n hn 1 lam (a0 + a1 * lam) g b)) := by
          apply Real.exp_le_exp.mpr; dsimp [x, Z0, ZL0]; linarith
      _ = Z_ladder n hn 1 lam (a0 + a1 * lam) g b := Real.exp_log hZ
  rw [Real.exp_add, Real.exp_log hZ0] at h1
  have hlin : Z0 * (1 + x) ≤ Z0 * Real.exp x :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hZ0.le
  have hsimp : Z0 * (1 + x) = Z0 - b * (lam - lam0) * (ZL0 + a1 * (n : ℝ) * Z0) := by
    dsimp [x]; field_simp [hZ0.ne']; ring
  linarith

/-! ## Section 4: Two-Endpoint Variational Interpolation & Positive Scale-Covariance Gap Transport -/

theorem rayleigh_interp_Jp {L : ℕ} (hL : 3 ≤ L) (a0 a1 Jp0 Jp1 : ℝ) (h01 : Jp0 ≤ Jp1)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (ψ : LadderCfg L → ℝ)
    (h0 : dotProduct ψ (H_RP_shifted L hL Jp0 1 (a0 + a1 * Jp0) g *ᵥ ψ) ≤ 0)
    (h1 : dotProduct ψ (H_RP_shifted L hL Jp1 1 (a0 + a1 * Jp1) g *ᵥ ψ) ≤ 0)
    {Jp : ℝ} (hlo : Jp0 ≤ Jp) (hhi : Jp ≤ Jp1) :
    dotProduct ψ (H_RP_shifted L hL Jp 1 (a0 + a1 * Jp) g *ᵥ ψ) ≤ 0 := by
  by_cases heq : Jp0 = Jp1
  · have : Jp = Jp0 := by linarith
    subst this; exact h0
  · have hpos : 0 < Jp1 - Jp0 := sub_pos.mpr (lt_of_le_of_ne h01 heq)
    set t := (Jp - Jp0) / (Jp1 - Jp0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := by linarith
    have hrepr : Jp = (1 - t) * Jp0 + t * Jp1 := by dsimp [t]; field_simp [hpos.ne']; ring
    have hM : H_RP_shifted L hL Jp 1 (a0 + a1 * Jp) g =
        (1 - t) • H_RP_shifted L hL Jp0 1 (a0 + a1 * Jp0) g
          + t • H_RP_shifted L hL Jp1 1 (a0 + a1 * Jp1) g := by
      unfold H_RP_shifted H_RP_ladder; ext σ τ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rw [hrepr]; ring
    rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith

theorem rayleigh_interp_lam {L : ℕ} (hL : 3 ≤ L) (a0 a1 lam0 lam1 : ℝ) (h01 : lam0 ≤ lam1)
    (g : Matrix (Fin 3) (Fin 3) ℝ) (ψ : LadderCfg L → ℝ)
    (h0 : dotProduct ψ (H_RP_shifted L hL 1 lam0 (a0 + a1 * lam0) g *ᵥ ψ) ≤ 0)
    (h1 : dotProduct ψ (H_RP_shifted L hL 1 lam1 (a0 + a1 * lam1) g *ᵥ ψ) ≤ 0)
    {lam : ℝ} (hlo : lam0 ≤ lam) (hhi : lam ≤ lam1) :
    dotProduct ψ (H_RP_shifted L hL 1 lam (a0 + a1 * lam) g *ᵥ ψ) ≤ 0 := by
  by_cases heq : lam0 = lam1
  · have : lam = lam0 := by linarith
    subst this; exact h0
  · have hpos : 0 < lam1 - lam0 := sub_pos.mpr (lt_of_le_of_ne h01 heq)
    set t := (lam - lam0) / (lam1 - lam0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := by linarith
    have hrepr : lam = (1 - t) * lam0 + t * lam1 := by dsimp [t]; field_simp [hpos.ne']; ring
    have hM : H_RP_shifted L hL 1 lam (a0 + a1 * lam) g =
        (1 - t) • H_RP_shifted L hL 1 lam0 (a0 + a1 * lam0) g
          + t • H_RP_shifted L hL 1 lam1 (a0 + a1 * lam1) g := by
      unfold H_RP_shifted H_RP_ladder; ext σ τ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rw [hrepr]; ring
    rw [hM, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith

/-- **Positive scale-covariance spectral gap transport**:
if `H` is real symmetric with unique ground state and spectral gap `> γ`, then for ANY `c > 0`,
`c • H` has unique ground state and spectral gap `> c * γ`! -/
theorem hermitian_gap_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    (hgap : ∃ k₀ : ι, (∀ k : ι, hH.eigenvalues k₀ ≤ hH.eigenvalues k) ∧
      (∀ k : ι, k ≠ k₀ → γ < hH.eigenvalues k - hH.eigenvalues k₀)) :
    let hHc : (c • H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
      exact congrArg (c • ·) (by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH)
    ∃ k₀ : ι, (∀ k : ι, hHc.eigenvalues k₀ ≤ hHc.eigenvalues k) ∧
      (∀ k : ι, k ≠ k₀ → c * γ < hHc.eigenvalues k - hHc.eigenvalues k₀) := by
  intro hHc
  rcases hgap with ⟨k₀, hmin, hsep⟩
  have hroots : Finset.univ.val.map hHc.eigenvalues =
      Finset.univ.val.map (fun k => c * hH.eigenvalues k) := by
    have h1 := PurityBootstrap.Spin1PhysicalGap.charpoly_roots_eq_eigenvalues (c • H) hHc
    rw [← h1]
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary.1
    have hUl : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hspec : c • H = U * Matrix.diagonal (fun k => c * hH.eigenvalues k) * Uᵀ := by
      have h := hH.spectral_theorem
      have h' : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.mul_assoc] using h
      conv_lhs => rw [h']
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hcp : (c • H).charpoly = (Matrix.diagonal (fun k => c * hH.eigenvalues k)).charpoly := by
      conv_lhs => rw [hspec]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      induction (Finset.univ : Finset ι).val using Multiset.induction_on with
      | empty => simp
      | cons a s _ => simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  let e0 : ℝ := c * hH.eigenvalues k₀
  have hmem0 : e0 ∈ Finset.univ.val.map hHc.eigenvalues := by
    rw [hroots]; exact Multiset.mem_map_of_mem (fun k => c * hH.eigenvalues k) (Finset.mem_univ k₀)
  rcases Multiset.mem_map.mp hmem0 with ⟨j₀, _, hj₀⟩
  refine ⟨j₀, ?_, ?_⟩
  · intro k
    have hm : hHc.eigenvalues k ∈ Finset.univ.val.map (fun i => c * hH.eigenvalues i) := by
      rw [← hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_map.mp hm with ⟨i, _, hi⟩
    rw [hj₀, ← hi]; exact mul_le_mul_of_nonneg_left (hmin i) hc.le
  · intro k hne
    have hcount_orig : Multiset.count e0 (Finset.univ.val.map (fun i => c * hH.eigenvalues i)) = 1 := by
      have hf : (Finset.univ.filter fun i : ι => e0 = c * hH.eigenvalues i) = {k₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; by_contra hi
          have hlt := hsep i hi
          have : c * hH.eigenvalues k₀ < c * hH.eigenvalues i := by nlinarith
          dsimp [e0] at h; linarith
        · intro h; rw [h]
      rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
      change (Finset.univ.filter fun i : ι => e0 = c * hH.eigenvalues i).card = 1
      rw [hf]; simp
    have hcount_new : Multiset.count e0 (Finset.univ.val.map hHc.eigenvalues) = 1 := by
      rw [hroots, hcount_orig]
    have hkne : hHc.eigenvalues k ≠ e0 := by
      intro heq
      have hpair : {j₀, k} ⊆ Finset.univ.filter (fun x => e0 = hHc.eigenvalues x) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hj₀.symm
        · exact heq.symm
      have h2 : 2 ≤ (Finset.univ.filter (fun x => e0 = hHc.eigenvalues x)).card := by
        calc 2 = ({j₀, k} : Finset ι).card := (Finset.card_pair hne.symm).symm
          _ ≤ _ := Finset.card_le_card hpair
      have h1 : (Finset.univ.filter (fun x => e0 = hHc.eigenvalues x)).card = 1 := by
        have hm : (Finset.univ.filter (fun x => e0 = hHc.eigenvalues x)).card =
            Multiset.count e0 (Finset.univ.val.map hHc.eigenvalues) := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]; rfl
        linarith
      omega
    have hm : hHc.eigenvalues k ∈ Finset.univ.val.map (fun i => c * hH.eigenvalues i) := by
      rw [← hroots]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_map.mp hm with ⟨i, _, hi⟩
    have hine : i ≠ k₀ := by intro h; rw [h] at hi; exact hkne hi.symm
    rw [hj₀, ← hi]
    have hlt := hsep i hine
    dsimp [e0]
    nlinarith

end

end LadderSpin12.LadderConvexEnv
