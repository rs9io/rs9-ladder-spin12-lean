import LadderSpin12.LadderHamiltonian
import Mathlib.Tactic

/-!
# Concrete 2-Site Reflection-Positive PSD MPS & Spectral Envelope (`LadderPSDMPS`)

Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)
Date: 3 December 2026

Zero-`native_decide`, zero-`sorry` foundational library for 2-site reflection-positive integer MPS
variational certification on the 2-leg spin-1/2 Heisenberg ladder:

1. **Fast Pure-Kernel Combinators & Cholesky + Gershgorin (`checkCholFn` → `psd_of_checkCholFn`):**
   Tail-recursive `allBelow`, `sumIntBelow`, `dotList`, `roundDiv`, and `O(d^3)` PSD verification
   plus orthogonal signed-involution splitting (`quad_split_signed_involution`).
2. **Concrete 2-Site Reflection-Positive MPS (`mpsVec`) & Exact Contractions:**
   With `B_i = ε_i A_{τ(i)}ᵀ`, proves `E_B = E_Aᵀ`, so BOTH `T_2 = E_A E_Aᵀ` and `T_2' = E_Aᵀ E_A`
   are real symmetric PSD (`r_neg = 0`), with exact norm `Tr(T_2^m)` and exact even/odd bond
   expectations `Tr(B_even(h) T_2^{m-1})` and `Tr(B_odd(h) (T_2')^{m-1})`.
3. **Exact Unitary Bridge `H_RP_sz_ring` ↔ `H_RP_ladder`:**
   Transports any real `S^z`-basis Rayleigh upper bound via `U_sz2cart^{⊗ L}` and
   `real_rayleigh_of_complex_rayleigh` directly into a real Cartesian `H_RP_ladder` trial witness.
4. **PSD Spectral Transfer (`T_2 → T_2'`) & `O(χ^3)` Frobenius Spectral Envelope:**
   Proves `λ_2(T_2') ≤ lam2_hi` and `λ_1(T_2') = λ_1(T_2)` in 5 lines of Cauchy–Schwarz,
   bounds `|xᵀ B_even(h) y| ≤ ‖h‖_F · F_e · ‖x‖ · ‖y‖` (and `B_odd`), and proves the exact
   Davis–Kahan + PSD trace-tail upper bound `psd_trace_upper_bound`.
-/

namespace LadderSpin12.LadderPSDMPS

open scoped BigOperators Matrix Kronecker
open Matrix PurityBootstrap.Spin1Hamiltonian LadderSpin12.LadderHamiltonian

/-! ## Section 1: Fast Pure-Kernel Integer Combinators & `checkCholFn` -/

def allBelowGo : ℕ → (ℕ → Bool) → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, p, i => if p i then allBelowGo rem p (i + 1) else false

@[inline] def allBelow (n : ℕ) (p : ℕ → Bool) : Bool :=
  allBelowGo n p 0

lemma allBelowGo_eq_true (p : ℕ → Bool) :
    ∀ (rem k : ℕ), allBelowGo rem p k = true ↔ ∀ i : ℕ, k ≤ i → i < k + rem → p i = true := by
  intro rem
  induction rem with
  | zero =>
    intro k; simp only [allBelowGo, true_iff]; intro i hki hin; omega
  | succ m ih =>
    intro k; simp only [allBelowGo]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨k, le_refl k, by omega, by simp [hp]⟩
    · simp only [↓reduceIte]; rw [ih (k + 1)]
      constructor
      · intro hrest i hki hin
        by_cases hik : i = k
        · subst hik; exact hp
        · exact hrest i (by omega) (by omega)
      · intro hall i hk1 hin; exact hall i (by omega) (by omega)

lemma allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i : Fin n, p i.1 = true := by
  unfold allBelow; rw [allBelowGo_eq_true p n 0]
  constructor
  · intro h i; exact h i.1 (Nat.zero_le _) (by omega)
  · intro h i _ hin; exact h ⟨i, by omega⟩

def sumIntBelowGo : ℕ → (ℕ → ℤ) → ℕ → ℤ → ℤ
  | 0, _, _, acc => acc
  | rem + 1, f, i, acc => sumIntBelowGo rem f (i + 1) (acc + f i)

@[inline] def sumIntBelow (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  sumIntBelowGo n f 0 0

lemma sumIntBelowGo_eq (f : ℕ → ℤ) :
    ∀ (rem k : ℕ) (acc : ℤ),
      sumIntBelowGo rem f k acc = acc + ∑ i ∈ Finset.Ico k (k + rem), f i := by
  intro rem
  induction rem with
  | zero => intro k acc; simp [sumIntBelowGo]
  | succ m ih =>
    intro k acc; simp only [sumIntBelowGo]
    rw [ih (k + 1) (acc + f k), add_assoc]
    have hlt : k < k + (m + 1) := by omega
    have heq : k + 1 + m = k + (m + 1) := by omega
    rw [heq, ← Finset.sum_eq_sum_Ico_succ_bot hlt]

lemma sumIntBelow_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    sumIntBelow n f = ∑ i : Fin n, f i.1 := by
  unfold sumIntBelow; rw [sumIntBelowGo_eq f n 0 0, zero_add, zero_add]
  rw [Nat.Ico_zero_eq_range, Fin.sum_univ_eq_sum_range]

lemma sumIntBelow_cast_real (n : ℕ) (f : ℕ → ℤ) :
    ((sumIntBelow n f : ℤ) : ℝ) = ∑ i : Fin n, (f i.1 : ℝ) := by
  rw [sumIntBelow_eq_finset_sum, Int.cast_sum]

lemma cast_natAbs_real (z : ℤ) : (((Int.natAbs z : ℤ) : ℝ)) = |(z : ℝ)| := by
  rw [Int.natCast_natAbs, Int.cast_abs]

@[inline] def get1 (a : Array ℤ) (i : ℕ) : ℤ := a.getD i 0
@[inline] def get2 (a : Array (Array ℤ)) (i j : ℕ) : ℤ := (a.getD i #[]).getD j 0
@[inline] def get3 (a : Array (Array (Array ℤ))) (s i j : ℕ) : ℤ := get2 (a.getD s #[]) i j
@[inline] def getNat (a : Array ℕ) (i : ℕ) : ℕ := a.getD i 0

@[inline] def roundDiv (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

lemma abs_sub_roundDiv_le_one {a b : ℤ} (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) - (roundDiv a b : ℝ)| ≤ 1 := by
  have h2b : (0 : ℤ) < 2 * b := by omega
  have hmod_nn : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ h2b.ne'
  have hmod_lt : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have hdiv : (2 * b) * roundDiv a b + (2 * a + b) % (2 * b) = 2 * a + b := by
    unfold roundDiv; exact Int.mul_ediv_add_emod _ _
  have h1 : -b ≤ 2 * (a - b * roundDiv a b) := by linarith
  have h2 : 2 * (a - b * roundDiv a b) ≤ b := by linarith
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1_r : -(b : ℝ) ≤ 2 * ((a : ℝ) - (b : ℝ) * (roundDiv a b : ℝ)) := by exact_mod_cast h1
  have h2_r : 2 * ((a : ℝ) - (b : ℝ) * (roundDiv a b : ℝ)) ≤ (b : ℝ) := by exact_mod_cast h2
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hb_r]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hb_r]; nlinarith

def dotListGo : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => dotListGo as bs (acc + a * b)
  | _, _, acc => acc

@[inline] def dotList (xs ys : List ℤ) : ℤ := dotListGo xs ys 0

lemma dotListGo_eq (xs ys : List ℤ) (acc : ℤ) :
    dotListGo xs ys acc = acc + ∑ k : Fin (min xs.length ys.length), xs.getD k.1 0 * ys.getD k.1 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotListGo]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotListGo]
    | cons b bs =>
      simp only [dotListGo, List.length_cons]
      have hmin : min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 := by omega
      rw [ih bs (acc + a * b)]
      have hsum : ∑ k : Fin (min (as.length + 1) (bs.length + 1)), (a :: as).getD k.1 0 * (b :: bs).getD k.1 0 =
          a * b + ∑ k : Fin (min as.length bs.length), as.getD k.1 0 * bs.getD k.1 0 := by
        let e : Fin (min as.length bs.length + 1) ≃ Fin (min (as.length + 1) (bs.length + 1)) := finCongr hmin.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_succ,
          List.getD_cons_zero, List.getD_cons_succ]
      rw [hsum]; ring

lemma dotList_array_eq (x y : Array ℤ) :
    dotList x.toList y.toList = sumIntBelow (min x.size y.size) (fun k => x.getD k 0 * y.getD k 0) := by
  unfold dotList; rw [dotListGo_eq, zero_add, sumIntBelow_eq_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hxk : k.1 < x.size := lt_of_lt_of_le k.2 (Nat.min_le_left _ _)
  have hyk : k.1 < y.size := lt_of_lt_of_le k.2 (Nat.min_le_right _ _)
  simp [Array.getD, List.getD_eq_getElem?_getD, hxk, hyk]

def checkCholFn (d : ℕ) (aFn : ℕ → ℕ → ℤ) (L : Array (Array ℤ)) (margin : ℤ) : Bool :=
  allBelow d (fun i => decide ((L.getD i #[]).size == i + 1)) &&
  allBelow d fun i =>
    let rowL := (L.getD i #[]).toList
    let diag := aFn i i - dotList rowL rowL
    let off := sumIntBelow d fun j =>
      if j == i then 0 else
        let colL := (L.getD j #[]).toList
        (Int.natAbs (aFn i j - dotList rowL colL) : ℤ)
    decide (off + margin ≤ diag)

lemma diagDom_psd {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : Rᵀ = R)
    (hdom : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i) (x : Fin d → ℝ) :
    0 ≤ dotProduct x (R.mulVec x) := by
  have hquad : dotProduct x (R.mulVec x) =
      ∑ i : Fin d, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2 +
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (|R i j| * (x i) ^ 2 + R i j * x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.sum_add_distrib]
    have hsplit : ∀ i : Fin d, ∑ j : Fin d, x i * (R i j * x j) =
        R i i * (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, R i j * x i * x j := fun i => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]; ring
  rw [hquad]
  have h1 : 0 ≤ ∑ i : Fin d, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hdom i)) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (|R i j| * (x i) ^ 2 + R i j * x i * x j) := by
    have h2' : 2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (|R i j| * (x i) ^ 2 + R i j * x i * x j) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
          (|R i j| * (x i) ^ 2 + 2 * R i j * x i * x j + |R i j| * (x j) ^ 2) := by
      have hsym_sum : ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x j) ^ 2 =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2 := by
        have hrew : ∀ f : Fin d → Fin d → ℝ,
            (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, f i j) =
              ∑ i : Fin d, ∑ j : Fin d, if j = i then 0 else f i j := fun f => by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), if_pos rfl, add_zero]
          refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hrew, hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · simp [hji]
        · have hij : i ≠ j := Ne.symm hji
          have hRij : R j i = R i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hR i) j
          simp [hji, hij, hRij]
      have hmul2 : 2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (|R i j| * (x i) ^ 2 + R i j * x i * x j) =
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) +
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) +
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * R i j * x i * x j) := by
        simp_rw [Finset.sum_add_distrib]
        have h2r : 2 * ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, R i j * x i * x j =
            ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * R i j * x i * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hrew : (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) +
            (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) +
            (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * R i j * x i * x j) =
          (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i) ^ 2) +
            (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, 2 * R i j * x i * x j) +
            (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| * (x j) ^ 2) := by
        linarith [hsym_sum]
      rw [hmul2, hrew]
      simp_rw [Finset.sum_add_distrib]
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
        (|R i j| * (x i) ^ 2 + 2 * R i j * x i * x j + |R i j| * (x j) ^ 2) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have hsq : 0 ≤ |R i j| * (|x i| - |x j|) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
      have habs : -(2 * |R i j| * |x i| * |x j|) ≤ 2 * R i j * x i * x j := by
        have hle : |R i j * x i * x j| ≤ |R i j| * |x i| * |x j| := by rw [abs_mul, abs_mul]
        linarith [(abs_le.mp hle).1]
      have hsq_exp : |R i j| * (|x i| - |x j|) ^ 2 =
          |R i j| * (x i) ^ 2 - 2 * |R i j| * |x i| * |x j| + |R i j| * (x j) ^ 2 := by
        rw [sub_sq, sq_abs, sq_abs]; ring
      linarith
    linarith
  linarith

theorem psd_of_checkCholFn {d : ℕ} {aFn : ℕ → ℕ → ℤ} {L : Array (Array ℤ)} {margin : ℤ}
    (hchk : checkCholFn d aFn L margin = true)
    (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M)
    {scale err : ℝ} (hscale : 0 < scale) (_herr_nn : 0 ≤ err)
    (happrox : ∀ i j : Fin d, |scale * M i j - (aFn i.1 j.1 : ℝ)| ≤ err)
    (hmargin : (d : ℝ) * err ≤ (margin : ℝ))
    (x : Fin d → ℝ) :
    0 ≤ dotProduct x (M.mulVec x) := by
  unfold checkCholFn at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hsizes, hrows⟩
  have hsz : ∀ i : Fin d, (L.getD i.1 #[]).size = i.1 + 1 := fun i => by
    have := allBelow_eq_true.mp hsizes i
    simp only [decide_eq_true_eq, beq_iff_eq] at this; exact this
  let Lr : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i k => if k.1 ≤ i.1 then ((L.getD i.1 #[]).getD k.1 0 : ℝ) else 0
  have hdot : ∀ i j : Fin d,
      (∑ k : Fin d, Lr i k * Lr j k) =
        ((dotList (L.getD i.1 #[]).toList (L.getD j.1 #[]).toList : ℤ) : ℝ) := by
    intro i j
    rw [dotList_array_eq, hsz i, hsz j,
      show min (i.1 + 1) (j.1 + 1) = if i.1 ≤ j.1 then i.1 + 1 else j.1 + 1 by split_ifs <;> omega]
    set m : ℕ := if i.1 ≤ j.1 then i.1 + 1 else j.1 + 1
    have hm_le : m ≤ d := by dsimp [m]; split_ifs <;> omega
    rw [sumIntBelow_cast_real]
    have hsplit : (∑ k : Fin d, Lr i k * Lr j k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d => k.1 < m), Lr i k * Lr j k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d => k.1 < m)]
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin d => ¬(k.1 < m)), Lr i k * Lr j k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnot : ¬(k.1 < m) := (Finset.mem_filter.mp hk).2
        simp only [Lr, Matrix.of_apply]
        by_cases hki : k.1 ≤ i.1
        · have hkj : ¬(k.1 ≤ j.1) := by dsimp [m] at hnot; split_ifs at hnot <;> omega
          simp [hkj]
        · simp [hki]
      linarith
    rw [hsplit]
    refine Finset.sum_bij (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
      (fun k hk => ?_)
    have hlt : k.1 < m := (Finset.mem_filter.mp hk).2
    have hki : k.1 ≤ i.1 := by dsimp [m] at hlt; split_ifs at hlt <;> omega
    have hkj : k.1 ≤ j.1 := by dsimp [m] at hlt; split_ifs at hlt <;> omega
    simp only [Lr, Matrix.of_apply, hki, hkj, ↓reduceIte, Int.cast_mul]
  let R : Matrix (Fin d) (Fin d) ℝ := scale • M - Lr * Lrᵀ
  have hR_symm : Rᵀ = R := by
    dsimp [R]; rw [Matrix.transpose_sub, Matrix.transpose_smul, hM, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hR_entry : ∀ i j : Fin d, R i j = scale * M i j - ∑ k : Fin d, Lr i k * Lr j k := fun i j => by
    simp [R, Matrix.mul_apply, Matrix.transpose_apply]
  have hR_dom : ∀ i : Fin d, ∑ j ∈ Finset.univ.erase i, |R i j| ≤ R i i := by
    intro i
    have hi_chk := allBelow_eq_true.mp hrows i
    simp only [decide_eq_true_eq] at hi_chk
    have hi_r :
        ((sumIntBelow d (fun j =>
          if j == i.1 then (0 : ℤ) else
            (Int.natAbs (aFn i.1 j -
              dotList (L.getD i.1 #[]).toList (L.getD j #[]).toList) : ℤ)) : ℤ) : ℝ) +
          (margin : ℝ) ≤
        (aFn i.1 i.1 : ℝ) -
          ((dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList : ℤ) : ℝ) := by
      have hcast : (((sumIntBelow d (fun j =>
          if j == i.1 then (0 : ℤ) else
            (Int.natAbs (aFn i.1 j -
              dotList (L.getD i.1 #[]).toList (L.getD j #[]).toList) : ℤ)) + margin : ℤ) : ℝ)) ≤
        ((aFn i.1 i.1 - dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList : ℤ) : ℝ) := by
        exact_mod_cast hi_chk
      simpa only [Int.cast_add, Int.cast_sub] using hcast
    have hdiag_ge : (aFn i.1 i.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr i k - err ≤ R i i := by
      rw [hR_entry i i]; linarith [(abs_le.mp (happrox i i)).1]
    have hoff_eq :
        ((sumIntBelow d (fun j =>
          if j == i.1 then (0 : ℤ) else
            (Int.natAbs (aFn i.1 j -
              dotList (L.getD i.1 #[]).toList (L.getD j #[]).toList) : ℤ)) : ℤ) : ℝ) =
        ∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| := by
      rw [sumIntBelow_cast_real, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : ((if i.1 == i.1 then (0 : ℤ) else
          (Int.natAbs (aFn i.1 i.1 -
            dotList (L.getD i.1 #[]).toList (L.getD i.1 #[]).toList) : ℤ) : ℤ) : ℝ) = 0 := by simp
      rw [hself, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hbeq : (j.1 == i.1) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [cast_natAbs_real, Int.cast_sub, hdot i j]
    have hoff_le : ∑ j ∈ Finset.univ.erase i, |R i j| ≤
        (∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k|) +
          ((d : ℝ) - 1) * err := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          |R i j| ≤ |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| + err := fun j _ => by
        rw [hR_entry i j]
        have htri := abs_add_le (scale * M i j - (aFn i.1 j.1 : ℝ)) ((aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k)
        have hsum : (scale * M i j - (aFn i.1 j.1 : ℝ)) + ((aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k) =
            scale * M i j - ∑ k : Fin d, Lr i k * Lr j k := by ring
        rw [hsum] at htri; linarith [happrox i j]
      have hcard : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hd1 : 1 ≤ d := by have := i.2; omega
        rw [Nat.cast_sub hd1, Nat.cast_one]
      calc ∑ j ∈ Finset.univ.erase i, |R i j|
          ≤ ∑ j ∈ Finset.univ.erase i, (|(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k| + err) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.univ.erase i, |(aFn i.1 j.1 : ℝ) - ∑ k : Fin d, Lr i k * Lr j k|) +
              ((Finset.univ.erase i).card : ℝ) * err := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = _ := by rw [hcard]
    rw [hdot i i] at hdiag_ge
    rw [← hoff_eq] at hoff_le
    linarith
  have hR_psd : 0 ≤ dotProduct x (R.mulVec x) := diagDom_psd R hR_symm hR_dom x
  have hL_psd : 0 ≤ dotProduct x ((Lr * Lrᵀ).mulVec x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hscale_quad : scale * dotProduct x (M.mulVec x) =
      dotProduct x (R.mulVec x) + dotProduct x ((Lr * Lrᵀ).mulVec x) := by
    have hsplit : scale • M = R + Lr * Lrᵀ := by dsimp [R]; abel
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hsplit, Matrix.add_mulVec, dotProduct_add]
  nlinarith

theorem quad_split_signed_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : Sᵀ = S)
    (P : ι → ι) (σ : ι → ℝ)
    (hPP : ∀ p, P (P p) = p) (hσ2 : ∀ p, (σ p) ^ 2 = 1) (hσP : ∀ p, σ (P p) = σ p)
    (hSP : ∀ p q, S (P p) (P q) = σ p * σ q * S p q)
    (x : ι → ℝ) :
    let xp : ι → ℝ := fun p => (x p + σ p * x (P p)) / 2
    let xm : ι → ℝ := fun p => (x p - σ p * x (P p)) / 2
    (∀ p, xp (P p) = σ p * xp p) ∧
    (∀ p, xm (P p) = -(σ p * xm p)) ∧
    dotProduct x x = dotProduct xp xp + dotProduct xm xm ∧
    dotProduct x (S.mulVec x) = dotProduct xp (S.mulVec xp) + dotProduct xm (S.mulVec xm) := by
  intro xp xm
  have hxp_eig : ∀ p, xp (P p) = σ p * xp p := fun p => by
    dsimp only [xp]; rw [hPP p, hσP p]
    have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
    calc (x (P p) + σ p * x p) / 2 = (σ p * σ p * x (P p) + σ p * x p) / 2 := by rw [h1, one_mul]
      _ = σ p * ((x p + σ p * x (P p)) / 2) := by ring
  have hxm_eig : ∀ p, xm (P p) = -(σ p * xm p) := fun p => by
    dsimp only [xm]; rw [hPP p, hσP p]
    have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
    calc (x (P p) - σ p * x p) / 2 = (σ p * σ p * x (P p) - σ p * x p) / 2 := by rw [h1, one_mul]
      _ = -(σ p * ((x p - σ p * x (P p)) / 2)) := by ring
  have hsum_x : x = xp + xm := by funext p; simp only [Pi.add_apply, xp, xm]; ring
  let eP : ι ≃ ι := ⟨P, P, hPP, hPP⟩
  have hnorm_orth : dotProduct xp xm = 0 := by
    have hneg : dotProduct xp xm = -dotProduct xp xm := by
      calc dotProduct xp xm = ∑ p : ι, xp (P p) * xm (P p) := (Equiv.sum_comp eP (fun p => xp p * xm p)).symm
        _ = ∑ p : ι, (σ p * xp p) * (-(σ p * xm p)) :=
            Finset.sum_congr rfl fun p _ => by rw [hxp_eig p, hxm_eig p]
        _ = -∑ p : ι, xp p * xm p := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
            have h1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
            linear_combination -(xp p * xm p) * h1
        _ = -dotProduct xp xm := rfl
    linarith
  have hS_orth : dotProduct xp (S.mulVec xm) = 0 := by
    have hneg : dotProduct xp (S.mulVec xm) = -dotProduct xp (S.mulVec xm) := by
      calc dotProduct xp (S.mulVec xm)
          = ∑ p : ι, ∑ q : ι, xp p * S p q * xm q := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        _ = ∑ p : ι, ∑ q : ι, xp (P p) * S (P p) (P q) * xm (P q) := by
            rw [← Equiv.sum_comp eP (fun p => ∑ q : ι, xp p * S p q * xm q)]
            refine Finset.sum_congr rfl fun p _ =>
              (Equiv.sum_comp eP (fun q => xp (P p) * S (P p) q * xm q)).symm
        _ = ∑ p : ι, ∑ q : ι, (σ p * xp p) * (σ p * σ q * S p q) * (-(σ q * xm q)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              rw [hxp_eig p, hxm_eig q, hSP p q]
        _ = -∑ p : ι, ∑ q : ι, xp p * S p q * xm q := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
            have hp1 : σ p * σ p = 1 := by rw [← sq, hσ2 p]
            have hq1 : σ q * σ q = 1 := by rw [← sq, hσ2 q]
            linear_combination -(xp p * S p q * xm q * (σ q * σ q)) * hp1 - (xp p * S p q * xm q) * hq1
        _ = -dotProduct xp (S.mulVec xm) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    linarith
  have hS_orth2 : dotProduct xm (S.mulVec xp) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm, hS_orth]
  refine ⟨hxp_eig, hxm_eig, ?_, ?_⟩
  · conv_lhs => rw [hsum_x]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, hnorm_orth, dotProduct_comm xm xp, hnorm_orth]; ring
  · conv_lhs => rw [hsum_x]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hS_orth, hS_orth2]; ring

/-! ## Section 2: Concrete 2-Site Reflection-Positive MPS & Exact Transfer-Matrix Contractions -/

def tauLad : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩

def epsLad : Fin 4 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

lemma tauLad_invol (s : Fin 4) : tauLad (tauLad s) = s := by fin_cases s <;> rfl
lemma epsLad_sq (s : Fin 4) : (epsLad s : ℝ) * (epsLad s : ℝ) = 1 := by fin_cases s <;> norm_num [epsLad]

def oddTensor {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (s : Fin 4) :
    Matrix (Fin χ) (Fin χ) ℝ :=
  (epsLad s : ℝ) • (A (tauLad s))ᵀ

def transferSingle {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  Matrix.of fun p q => ∑ s : Fin 4, A s p.1 q.1 * A s p.2 q.2

lemma transferSingle_oddTensor {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    transferSingle (oddTensor A) = (transferSingle A)ᵀ := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [transferSingle, Matrix.of_apply, Matrix.transpose_apply, oddTensor, Matrix.smul_apply, smul_eq_mul]
  let e : Fin 4 ≃ Fin 4 := ⟨tauLad, tauLad, tauLad_invol, tauLad_invol⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp [e]; rw [tauLad_invol]
  have hsq := epsLad_sq (tauLad s)
  linear_combination (A s b a * A s d c) * hsq

def T2Mat {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  transferSingle A * (transferSingle A)ᵀ

def T2pMat {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  (transferSingle A)ᵀ * transferSingle A

lemma T2Mat_transpose {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) : (T2Mat A)ᵀ = T2Mat A := by
  unfold T2Mat; rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma T2pMat_transpose {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) : (T2pMat A)ᵀ = T2pMat A := by
  unfold T2pMat; rw [Matrix.transpose_mul, Matrix.transpose_transpose]

lemma T2Mat_isHerm {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) : (T2Mat A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact T2Mat_transpose A

lemma T2pMat_isHerm {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) : (T2pMat A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact T2pMat_transpose A

lemma T2Mat_psd {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (x : Fin χ × Fin χ → ℝ) :
    0 ≤ dotProduct x ((T2Mat A).mulVec x) := by
  unfold T2Mat; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma T2pMat_psd {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (x : Fin χ × Fin χ → ℝ) :
    0 ≤ dotProduct x ((T2pMat A).mulVec x) := by
  unfold T2pMat
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma trace_T2_eq_trace_T2p {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix.trace (T2Mat A) = Matrix.trace (T2pMat A) :=
  Matrix.trace_mul_comm (transferSingle A) (transferSingle A)ᵀ

/-- Fast `O(χ^2)` trace identity: `Tr(T_2) = ∑_{s, t < 4} (∑_{a, b} A_s[a,b] A_t[a,b])^2`. -/
lemma trace_T2_eq_sum_frob_sq {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix.trace (T2Mat A) =
      ∑ s : Fin 4, ∑ t : Fin 4, (∑ a : Fin χ, ∑ b : Fin χ, A s a b * A t a b) ^ 2 := by
  unfold T2Mat Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, transferSingle, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  have hre : ∀ a c b d : Fin χ,
      (∑ s : Fin 4, ∑ t : Fin 4, (A s a b * A s c d) * (A t a b * A t c d)) =
        ∑ s : Fin 4, ∑ t : Fin 4, (A s a b * A t a b) * (A s c d * A t c d) := fun a c b d =>
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  simp_rw [hre]
  calc ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, ∑ s : Fin 4, ∑ t : Fin 4,
        (A s a b * A t a b) * (A s c d * A t c d)
      = ∑ s : Fin 4, ∑ t : Fin 4, ∑ a : Fin χ, ∑ b : Fin χ, ∑ c : Fin χ, ∑ d : Fin χ,
          (A s a b * A t a b) * (A s c d * A t c d) := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin χ))) (t := (Finset.univ : Finset (Fin 4)))]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ s : Fin 4, ∑ t : Fin 4, (∑ a : Fin χ, ∑ b : Fin χ, A s a b * A t a b) ^ 2 := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]

def matProd {χ : ℕ} : List (Matrix (Fin χ) (Fin χ) ℝ) → Matrix (Fin χ) (Fin χ) ℝ
  | [] => 1
  | M :: Ms => M * matProd Ms

lemma matProd_append {χ : ℕ} (xs ys : List (Matrix (Fin χ) (Fin χ) ℝ)) :
    matProd (xs ++ ys) = matProd xs * matProd ys := by
  induction xs with
  | nil => simp [matProd]
  | cons x xs ih => simp [matProd, ih, Matrix.mul_assoc]

lemma trace_matProd_rotate {χ : ℕ} (xs ys : List (Matrix (Fin χ) (Fin χ) ℝ)) :
    Matrix.trace (matProd (xs ++ ys)) = Matrix.trace (matProd (ys ++ xs)) := by
  rw [matProd_append, matProd_append, Matrix.trace_mul_comm]

/-- List cyclic rotation by `r₀` positions preserves `trace (matProd ...)`. -/
lemma trace_matProd_ofFn_shift {χ : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (F : Fin m → Matrix (Fin χ) (Fin χ) ℝ) (r₀ : Fin m) :
    Matrix.trace (matProd (List.ofFn F)) =
      Matrix.trace (F r₀ * matProd (List.ofFn fun k : Fin (m - 1) => F ⟨(r₀.1 + 1 + k.1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  let L1 : List (Matrix (Fin χ) (Fin χ) ℝ) := List.ofFn fun i : Fin r₀.1 => F ⟨i.1, by omega⟩
  let L2 : List (Matrix (Fin χ) (Fin χ) ℝ) := List.ofFn fun j : Fin (m - r₀.1 - 1) => F ⟨r₀.1 + 1 + j.1, by omega⟩
  have horig : List.ofFn F = L1 ++ [F r₀] ++ L2 := by
    refine List.ext_getElem ?_ ?_
    · simp [L1, L2]; omega
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn, List.append_assoc]
      by_cases h1 : i < r₀.1
      · rw [List.getElem_append_left (by simp [L1]; omega)]
        simp [L1]
      · rw [List.getElem_append_right (by simp [L1]; omega)]
        simp only [L1, List.length_ofFn, List.singleton_append]
        by_cases h2 : i = r₀.1
        · subst h2; simp
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, i - r₀.1 = k + 1 := ⟨i - r₀.1 - 1, by omega⟩
          have hget : (F r₀ :: L2)[i - r₀.1]'(by simp [L2]; omega) =
              (F r₀ :: L2)[k + 1]'(by simp [L2]; omega) := by congr 1
          rw [hget]
          simp only [List.getElem_cons_succ, L2, List.getElem_ofFn]
          congr 1; ext; dsimp; omega
  have hrot : F r₀ :: (L2 ++ L1) = F r₀ :: List.ofFn fun k : Fin (m - 1) => F ⟨(r₀.1 + 1 + k.1) % m, Nat.mod_lt _ (by omega)⟩ := by
    congr 1
    refine List.ext_getElem ?_ ?_
    · simp [L1, L2]; omega
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi2
      simp only [List.getElem_ofFn]
      by_cases h1 : i < m - r₀.1 - 1
      · rw [List.getElem_append_left (by simp [L2]; omega)]
        simp only [L2, List.getElem_ofFn]
        congr 1; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
      · rw [List.getElem_append_right (by simp [L2]; omega)]
        simp only [L2, L1, List.length_ofFn, List.getElem_ofFn]
        congr 1; ext; dsimp
        have hlt : r₀.1 + 1 + i - m < m := by omega
        have hge : m ≤ r₀.1 + 1 + i := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]; omega
  calc Matrix.trace (matProd (List.ofFn F))
      = Matrix.trace (matProd (L1 ++ (F r₀ :: L2))) := by rw [horig]; simp
    _ = Matrix.trace (matProd ((F r₀ :: L2) ++ L1)) := trace_matProd_rotate L1 (F r₀ :: L2)
    _ = Matrix.trace (matProd (F r₀ :: (L2 ++ L1))) := by simp
    _ = Matrix.trace (F r₀ * matProd (List.ofFn fun k : Fin (m - 1) => F ⟨(r₀.1 + 1 + k.1) % m, Nat.mod_lt _ (by omega)⟩)) := by
        rw [hrot]; rfl

/-- Interleaving pairs `X r * Y r` shifts cyclically to `Y r * X ((r+1) % m)` inside `trace`. -/
lemma trace_matProd_interleave {χ : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (X Y : Fin m → Matrix (Fin χ) (Fin χ) ℝ) :
    Matrix.trace (matProd (List.ofFn fun r : Fin m => X r * Y r)) =
      Matrix.trace (matProd (List.ofFn fun r : Fin m => Y r * X ⟨(r.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) := by
  cases m with
  | zero => omega
  | succ n =>
    have hfactor : ∀ (t : ℕ) (P Q : Fin (t + 1) → Matrix (Fin χ) (Fin χ) ℝ),
        matProd (List.ofFn fun r : Fin (t + 1) => P r * Q r) =
          P 0 * matProd (List.ofFn fun r : Fin t => Q r.castSucc * P r.succ) * Q (Fin.last t) := by
      intro t
      induction t with
      | zero => intro P Q; simp [matProd]
      | succ t' ih =>
        intro P Q
        rw [List.ofFn_succ, matProd, ih (fun r => P r.succ) (fun r => Q r.succ)]
        rw [List.ofFn_succ, matProd]
        simp [Matrix.mul_assoc]
    have htail : matProd (List.ofFn fun r : Fin (n + 1) => Y r * X ⟨(r.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩) =
        matProd (List.ofFn fun r : Fin n => Y r.castSucc * X r.succ) * (Y (Fin.last n) * X 0) := by
      rw [List.ofFn_succ', List.concat_eq_append, matProd_append]
      congr 1
      · refine congrArg matProd (congrArg List.ofFn (funext fun r => ?_))
        have hlt : r.1 + 1 < n + 1 := by omega
        simp [Nat.mod_eq_of_lt hlt, Fin.succ]
      · simp [matProd, show (n + 1) % (n + 1) = 0 by simp]
    rw [hfactor n X Y, htail]
    calc Matrix.trace (X 0 * matProd (List.ofFn fun r : Fin n => Y r.castSucc * X r.succ) * Y (Fin.last n))
        = Matrix.trace ((X 0 * (matProd (List.ofFn fun r : Fin n => Y r.castSucc * X r.succ) * Y (Fin.last n)))) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.trace ((matProd (List.ofFn fun r : Fin n => Y r.castSucc * X r.succ) * Y (Fin.last n)) * X 0) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (matProd (List.ofFn fun r : Fin n => Y r.castSucc * X r.succ) * (Y (Fin.last n) * X 0)) := by
          simp [Matrix.mul_assoc]

def mpsVec {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (m : ℕ) (σ : LadderCfg (2 * m)) : ℝ :=
  Matrix.trace (matProd (List.ofFn fun r : Fin m =>
    A (σ ⟨2 * r.1, by omega⟩) * oddTensor A (σ ⟨2 * r.1 + 1, by omega⟩)))

def MeMat {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (p : Fin 4 × Fin 4) :
    Matrix (Fin χ) (Fin χ) ℝ :=
  A p.1 * oddTensor A p.2

def MoMat {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (p : Fin 4 × Fin 4) :
    Matrix (Fin χ) (Fin χ) ℝ :=
  oddTensor A p.1 * A p.2

def Beven {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ)
    (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  Matrix.of fun r s =>
    ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      h p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2

def Bodd {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ)
    (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) :
    Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ :=
  Matrix.of fun r s =>
    ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      h p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2

lemma Beven_one {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Beven A 1 = T2Mat A := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Beven, T2Mat, Matrix.of_apply, Matrix.mul_apply, ← transferSingle_oddTensor]
  have hdiag : ∀ p : Fin 4 × Fin 4,
      (∑ q : Fin 4 × Fin 4, (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q * MeMat A p a b * MeMat A q c d) =
        MeMat A p a b * MeMat A p c d := fun p => by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [hdiag]
  simp only [transferSingle, Matrix.of_apply, MeMat, Matrix.mul_apply, Fintype.sum_prod_type]
  calc ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin χ, A i a k * oddTensor A j k b) * (∑ l : Fin χ, A i c l * oddTensor A j l d)
      = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin χ, ∑ l : Fin χ,
          (A i a k * A i c l) * (oddTensor A j k b * oddTensor A j l d) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i : Fin 4, ∑ k : Fin χ, ∑ j : Fin 4, ∑ l : Fin χ,
          (A i a k * A i c l) * (oddTensor A j k b * oddTensor A j l d) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin χ,
          (A i a k * A i c l) * (oddTensor A j k b * oddTensor A j l d) := Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ i : Fin 4, ∑ l : Fin χ, ∑ j : Fin 4,
          (A i a k * A i c l) * (oddTensor A j k b * oddTensor A j l d) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ l : Fin χ, ∑ i : Fin 4, ∑ j : Fin 4,
          (A i a k * A i c l) * (oddTensor A j k b * oddTensor A j l d) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ l : Fin χ,
          (∑ i : Fin 4, A i a k * A i c l) * (∑ j : Fin 4, oddTensor A j k b * oddTensor A j l d) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

lemma Bodd_one {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) :
    Bodd A 1 = T2pMat A := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Bodd, T2pMat, Matrix.of_apply, Matrix.mul_apply, ← transferSingle_oddTensor]
  have hdiag : ∀ p : Fin 4 × Fin 4,
      (∑ q : Fin 4 × Fin 4, (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q * MoMat A p a b * MoMat A q c d) =
        MoMat A p a b * MoMat A p c d := fun p => by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Ne.symm hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [hdiag]
  simp only [transferSingle, Matrix.of_apply, MoMat, Matrix.mul_apply, Fintype.sum_prod_type]
  calc ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin χ, oddTensor A i a k * A j k b) * (∑ l : Fin χ, oddTensor A i c l * A j l d)
      = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin χ, ∑ l : Fin χ,
          (oddTensor A i a k * oddTensor A i c l) * (A j k b * A j l d) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ i : Fin 4, ∑ k : Fin χ, ∑ j : Fin 4, ∑ l : Fin χ,
          (oddTensor A i a k * oddTensor A i c l) * (A j k b * A j l d) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin χ,
          (oddTensor A i a k * oddTensor A i c l) * (A j k b * A j l d) := Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ i : Fin 4, ∑ l : Fin χ, ∑ j : Fin 4,
          (oddTensor A i a k * oddTensor A i c l) * (A j k b * A j l d) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ l : Fin χ, ∑ i : Fin 4, ∑ j : Fin 4,
          (oddTensor A i a k * oddTensor A i c l) * (A j k b * A j l d) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin χ, ∑ l : Fin χ,
          (∑ i : Fin 4, oddTensor A i a k * oddTensor A i c l) * (∑ j : Fin 4, A j k b * A j l d) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

private lemma mps_prod_pow {χ : ℕ} {α : Type*} [Fintype α]
    (M : α → Matrix (Fin χ) (Fin χ) ℝ) (T : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ)
    (hT : ∀ p q : Fin χ × Fin χ, T p q = ∑ s : α, M s p.1 q.1 * M s p.2 q.2) :
    ∀ (m : ℕ) (a b c d : Fin χ),
      ∑ f : Fin m → α,
        (matProd (List.ofFn fun r : Fin m => M (f r))) a b *
        (matProd (List.ofFn fun r : Fin m => M (f r))) c d =
      (T ^ m) (a, c) (b, d)
  | 0, a, b, c, d => by
      simp [matProd, Matrix.one_apply, Prod.mk.injEq]
      by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [hab, hcd]
  | m + 1, a, b, c, d => by
      rw [pow_succ', Matrix.mul_apply]
      let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun r => f r.succ)
          left_inv := fun ⟨s, g⟩ => by ext <;> simp
          right_inv := fun f => by ext r; refine Fin.cases ?_ ?_ r <;> simp }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hstep : ∀ (s : α) (g : Fin m → α),
          matProd (List.ofFn fun r : Fin (m + 1) => M (e (s, g) r)) =
            M s * matProd (List.ofFn fun r : Fin m => M (g r)) := fun s g => by
        rw [List.ofFn_succ]; simp [e, matProd]
      simp_rw [hstep, Matrix.mul_apply]
      calc ∑ s : α, ∑ g : Fin m → α,
            (∑ k : Fin χ, M s a k * matProd (List.ofFn fun r : Fin m => M (g r)) k b) *
            (∑ l : Fin χ, M s c l * matProd (List.ofFn fun r : Fin m => M (g r)) l d)
          = ∑ s : α, ∑ g : Fin m → α, ∑ k : Fin χ, ∑ l : Fin χ,
              (M s a k * M s c l) *
              (matProd (List.ofFn fun r : Fin m => M (g r)) k b *
               matProd (List.ofFn fun r : Fin m => M (g r)) l d) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ k : Fin χ, ∑ l : Fin χ,
              (∑ s : α, M s a k * M s c l) *
              (∑ g : Fin m → α,
                matProd (List.ofFn fun r : Fin m => M (g r)) k b *
                matProd (List.ofFn fun r : Fin m => M (g r)) l d) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → α)))]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
        _ = ∑ p : Fin χ × Fin χ, T (a, c) p * (T ^ m) p (b, d) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
              rw [hT (a, c) (k, l), mps_prod_pow M T hT m k b l d]

private lemma T2_entry_eq_Me {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (p q : Fin χ × Fin χ) :
    T2Mat A p q = ∑ s : Fin 4 × Fin 4, MeMat A s p.1 q.1 * MeMat A s p.2 q.2 := by
  have h := congrFun (congrFun (Beven_one A).symm p) q
  rw [h]; simp only [Beven, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts; simp [Matrix.one_apply, Ne.symm hts]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private lemma T2p_entry_eq_Mo {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (p q : Fin χ × Fin χ) :
    T2pMat A p q = ∑ s : Fin 4 × Fin 4, MoMat A s p.1 q.1 * MoMat A s p.2 q.2 := by
  have h := congrFun (congrFun (Bodd_one A).symm p) q
  rw [h]; simp only [Bodd, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts; simp [Matrix.one_apply, Ne.symm hts]
  · intro hs; exact absurd (Finset.mem_univ s) hs

theorem mpsVec_dot_self {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) (m : ℕ) :
    dotProduct (mpsVec A m) (mpsVec A m) = Matrix.trace ((T2Mat A) ^ m) := by
  let e : (Fin m → Fin 4 × Fin 4) ≃ LadderCfg (2 * m) :=
    { toFun := fun f i => if i.1 % 2 = 0 then (f ⟨i.1 / 2, by omega⟩).1 else (f ⟨i.1 / 2, by omega⟩).2
      invFun := fun σ r => (σ ⟨2 * r.1, by omega⟩, σ ⟨2 * r.1 + 1, by omega⟩)
      left_inv := fun f => by
        funext r; ext <;> simp [show (2 * r.1) % 2 = 0 by omega, show (2 * r.1 + 1) % 2 ≠ 0 by omega,
          show (2 * r.1) / 2 = r.1 by omega, show (2 * r.1 + 1) / 2 = r.1 by omega]
      right_inv := fun σ => by
        funext i; dsimp only
        split_ifs with h
        · exact congrArg σ (Fin.ext (by dsimp; omega))
        · exact congrArg σ (Fin.ext (by dsimp; omega)) }
  unfold dotProduct mpsVec
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  have hrew : ∀ f : Fin m → Fin 4 × Fin 4,
      (List.ofFn fun r : Fin m => A (e f ⟨2 * r.1, by omega⟩) * oddTensor A (e f ⟨2 * r.1 + 1, by omega⟩)) =
        List.ofFn fun r : Fin m => MeMat A (f r) := fun f => by
    congr 1; funext r
    simp [e, MeMat, show (2 * r.1) % 2 = 0 by omega, show (2 * r.1 + 1) % 2 ≠ 0 by omega,
      show (2 * r.1) / 2 = r.1 by omega, show (2 * r.1 + 1) / 2 = r.1 by omega]
  simp_rw [hrew, Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m → Fin 4 × Fin 4)))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    mps_prod_pow (MeMat A) (T2Mat A) (T2_entry_eq_Me A) m a a c c

/-- Generic 1-slot MPS expectation identity on a ring of `m ≥ 1` composite sites. -/
private lemma mps_one_slot_expect {χ : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (M : α → Matrix (Fin χ) (Fin χ) ℝ) (T : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℝ)
    (hT : ∀ p q : Fin χ × Fin χ, T p q = ∑ s : α, M s p.1 q.1 * M s p.2 q.2)
    (h : Matrix α α ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (∑ p : α, ∑ q : α, ∑ g : Fin (m - 1) → α,
      h p q *
        Matrix.trace (M p * matProd (List.ofFn fun k : Fin (m - 1) => M (g k))) *
        Matrix.trace (M q * matProd (List.ofFn fun k : Fin (m - 1) => M (g k)))) =
    Matrix.trace ((Matrix.of fun r s => ∑ p : α, ∑ q : α, h p q * M p r.1 s.1 * M q r.2 s.2) * T ^ (m - 1)) := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  have hlhs :
      (∑ p : α, ∑ q : α, ∑ g : Fin (m - 1) → α,
        h p q * (∑ a : Fin χ, ∑ b : Fin χ, M p a b * matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) b a) *
          (∑ c : Fin χ, ∑ d : Fin χ, M q c d * matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) d c)) =
      ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
        (∑ p : α, ∑ q : α, h p q * M p a b * M q c d) *
        (∑ g : Fin (m - 1) → α,
          matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) b a *
          matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) d c) := by
    calc ∑ p : α, ∑ q : α, ∑ g : Fin (m - 1) → α,
          h p q * (∑ a : Fin χ, ∑ b : Fin χ, M p a b * matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) b a) *
            (∑ c : Fin χ, ∑ d : Fin χ, M q c d * matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) d c)
        = ∑ p : α, ∑ q : α, ∑ g : Fin (m - 1) → α, ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ,
            (h p q * M p a b * M q c d) *
            (matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) b a *
             matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) d c) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g _ => ?_
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, ∑ p : α, ∑ q : α, ∑ g : Fin (m - 1) → α,
            (h p q * M p a b * M q c d) *
            (matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) b a *
             matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) d c) := by
          have h2g : ∀ (u : (Fin (m - 1) → α) → Fin χ → Fin χ → Fin χ → Fin χ → ℝ),
              (∑ x : Fin (m - 1) → α, ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, u x a c b d) =
              ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, ∑ x : Fin (m - 1) → α, u x a c b d := fun u => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          have h2a : ∀ (u : α → Fin χ → Fin χ → Fin χ → Fin χ → ℝ),
              (∑ x : α, ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, u x a c b d) =
              ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, ∑ x : α, u x a c b d := fun u => by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          let f : α → α → (Fin (m - 1) → α) → Fin χ → Fin χ → Fin χ → Fin χ → ℝ := fun p q g a c b d =>
            (h p q * M p a b * M q c d) *
            (matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) b a *
             matProd (List.ofFn fun k : Fin (m - 1) => M (g k)) d c)
          change (∑ p, ∑ q, ∑ g, ∑ a, ∑ c, ∑ b, ∑ d, f p q g a c b d) =
              ∑ a, ∑ c, ∑ b, ∑ d, ∑ p, ∑ q, ∑ g, f p q g a c b d
          calc ∑ p, ∑ q, ∑ g, ∑ a, ∑ c, ∑ b, ∑ d, f p q g a c b d
              = ∑ p, ∑ q, ∑ a, ∑ c, ∑ b, ∑ d, ∑ g, f p q g a c b d :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => h2g (f p q)
            _ = ∑ p, ∑ a, ∑ c, ∑ b, ∑ d, ∑ q, ∑ g, f p q g a c b d :=
                  Finset.sum_congr rfl fun p _ => h2a (fun q a c b d => ∑ g, f p q g a c b d)
            _ = ∑ a, ∑ c, ∑ b, ∑ d, ∑ p, ∑ q, ∑ g, f p q g a c b d :=
                  h2a (fun p a c b d => ∑ q, ∑ g, f p q g a c b d)
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
  rw [hlhs, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  rw [mps_prod_pow M T hT (m - 1) b a d c]

def twoSiteOp4 (L : ℕ) (j k : Fin L) (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) :
    Matrix (LadderCfg L) (LadderCfg L) ℝ :=
  Matrix.of fun σ τ =>
    if ∀ m : Fin L, m ≠ j → m ≠ k → σ m = τ m then h (σ j, σ k) (τ j, τ k) else 0

/-- Generic decomposition of `dotProduct ψ (twoSiteOp4 L j k h *ᵥ ψ)` into `(p, q)` at `(j, k)` plus rest. -/
private lemma dotProduct_twoSiteOp4_eq {L : ℕ} {j k : Fin L} (hjk : j ≠ k)
    (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) (ψ : LadderCfg L → ℝ)
    {β : Type*} [Fintype β] (e : (Fin 4 × Fin 4) × β ≃ LadderCfg L)
    (hej : ∀ p b, e (p, b) j = p.1) (hek : ∀ p b, e (p, b) k = p.2)
    (he_other : ∀ p q b1 b2, (∀ m : Fin L, m ≠ j → m ≠ k → e (p, b1) m = e (q, b2) m) ↔ b1 = b2) :
    dotProduct ψ ((twoSiteOp4 L j k h).mulVec ψ) =
      ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, ∑ b : β,
        h p q * ψ (e (p, b)) * ψ (e (q, b)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ p b1,
      (∑ τ : LadderCfg L, ψ (e (p, b1)) * (twoSiteOp4 L j k h (e (p, b1)) τ * ψ τ)) =
      ∑ q : Fin 4 × Fin 4, h p q * ψ (e (p, b1)) * ψ (e (q, b1)) := fun p b1 => by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single b1]
    · simp only [twoSiteOp4, Matrix.of_apply, hej, hek, he_other, ↓reduceIte]; ring
    · intro b2 _ hb2; simp [twoSiteOp4, he_other, Ne.symm hb2]
    · intro hmem; exact absurd (Finset.mem_univ b1) hmem
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem mpsVec_even_bond {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) {m : ℕ} (hm : 1 ≤ m)
    (r₀ : Fin m) (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) :
    dotProduct (mpsVec A m) ((twoSiteOp4 (2 * m) ⟨2 * r₀.1, by omega⟩ ⟨2 * r₀.1 + 1, by omega⟩ h).mulVec (mpsVec A m)) =
      Matrix.trace (Beven A h * (T2Mat A) ^ (m - 1)) := by
  let j : Fin (2 * m) := ⟨2 * r₀.1, by omega⟩
  let k : Fin (2 * m) := ⟨2 * r₀.1 + 1, by omega⟩
  have hjk : j ≠ k := by intro heq; have h1 : 2 * r₀.1 = 2 * r₀.1 + 1 := congrArg Fin.val heq; omega
  -- Equivalence matching pair `(r₀, k)` in rotated order!
  let rotPair : Fin (m - 1) → Fin m := fun t => ⟨(r₀.1 + 1 + t.1) % m, Nat.mod_lt _ (by omega)⟩
  have hrot_ne : ∀ t : Fin (m - 1), rotPair t ≠ r₀ := fun t heq => by
    have h1 : (r₀.1 + 1 + t.1) % m = r₀.1 := congrArg Fin.val heq
    have ht : t.1 < m - 1 := t.2
    by_cases hlt : r₀.1 + 1 + t.1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hlt2 : r₀.1 + 1 + t.1 - m < m := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h1; omega
  let e : (Fin 4 × Fin 4) × (Fin (m - 1) → Fin 4 × Fin 4) ≃ LadderCfg (2 * m) :=
    { toFun := fun ⟨p, g⟩ idx =>
        let r := idx.1 / 2
        let slot := if hr_eq : r = r₀.1 then p else g ⟨(r + m - r₀.1 - 1) % m, by
          have hr : r < m := by omega
          by_cases hlt : r < r₀.1
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hgt : r₀.1 < r := by omega
            rw [show r + m - r₀.1 - 1 = m + (r - r₀.1 - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]; omega⟩
        if idx.1 % 2 = 0 then slot.1 else slot.2
      invFun := fun σ =>
        ((σ j, σ k), fun t => (σ ⟨2 * (rotPair t).1, by omega⟩, σ ⟨2 * (rotPair t).1 + 1, by omega⟩))
      left_inv := fun ⟨p, g⟩ => by
        ext
        · simp [j, show (2 * r₀.1) / 2 = r₀.1 by omega, show (2 * r₀.1) % 2 = 0 by omega]
        · simp [k, show (2 * r₀.1 + 1) / 2 = r₀.1 by omega]
        · rename_i t
          have hne : (rotPair t).1 ≠ r₀.1 := fun h1 => hrot_ne t (Fin.ext h1)
          have hinv : ((rotPair t).1 + m - r₀.1 - 1) % m = t.1 := by
            dsimp [rotPair]
            by_cases hlt : r₀.1 + 1 + t.1 < m
            · rw [Nat.mod_eq_of_lt hlt, show r₀.1 + 1 + t.1 + m - r₀.1 - 1 = m + t.1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · have hge : m ≤ r₀.1 + 1 + t.1 := by omega
              have hlt2 : r₀.1 + 1 + t.1 - m < m := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
                show r₀.1 + 1 + t.1 - m + m - r₀.1 - 1 = t.1 by omega, Nat.mod_eq_of_lt (by omega)]
          simp [show (2 * (rotPair t).1) / 2 = (rotPair t).1 by omega, hne,
            show (2 * (rotPair t).1) % 2 = 0 by omega, hinv]
        · rename_i t
          have hne : (rotPair t).1 ≠ r₀.1 := fun h1 => hrot_ne t (Fin.ext h1)
          have hinv : ((rotPair t).1 + m - r₀.1 - 1) % m = t.1 := by
            dsimp [rotPair]
            by_cases hlt : r₀.1 + 1 + t.1 < m
            · rw [Nat.mod_eq_of_lt hlt, show r₀.1 + 1 + t.1 + m - r₀.1 - 1 = m + t.1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · have hge : m ≤ r₀.1 + 1 + t.1 := by omega
              have hlt2 : r₀.1 + 1 + t.1 - m < m := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
                show r₀.1 + 1 + t.1 - m + m - r₀.1 - 1 = t.1 by omega, Nat.mod_eq_of_lt (by omega)]
          simp [show (2 * (rotPair t).1 + 1) / 2 = (rotPair t).1 by omega, hne, hinv]
      right_inv := fun σ => by
        funext idx; dsimp only
        by_cases hr : idx.1 / 2 = r₀.1
        · simp only [hr, ↓reduceDIte]
          split_ifs with hmod
          · exact congrArg σ (Fin.ext (by dsimp [j]; omega))
          · exact congrArg σ (Fin.ext (by dsimp [k]; omega))
        · simp only [hr, ↓reduceDIte]
          have hback : (r₀.1 + 1 + ((idx.1 / 2 + m - r₀.1 - 1) % m)) % m = idx.1 / 2 := by
            have hlt_m : idx.1 / 2 < m := by omega
            by_cases hlt : idx.1 / 2 < r₀.1
            · have hsmall : idx.1 / 2 + m - r₀.1 - 1 < m := by omega
              rw [Nat.mod_eq_of_lt hsmall, show r₀.1 + 1 + (idx.1 / 2 + m - r₀.1 - 1) = m + idx.1 / 2 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hlt_m]
            · have hgt : r₀.1 < idx.1 / 2 := by omega
              have hsmall : idx.1 / 2 - r₀.1 - 1 < m := by omega
              rw [show idx.1 / 2 + m - r₀.1 - 1 = m + (idx.1 / 2 - r₀.1 - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt hsmall, show r₀.1 + 1 + (idx.1 / 2 - r₀.1 - 1) = idx.1 / 2 by omega,
                Nat.mod_eq_of_lt hlt_m]
          by_cases hmod : idx.1 % 2 = 0
          · simp only [hmod, ↓reduceIte]; exact congrArg σ (Fin.ext (by dsimp [rotPair]; rw [hback]; omega))
          · simp only [hmod, ↓reduceIte]; exact congrArg σ (Fin.ext (by dsimp [rotPair]; rw [hback]; omega)) }
  have hej : ∀ p g, e (p, g) j = p.1 := fun p g => by
    simp [e, j, show (2 * r₀.1) / 2 = r₀.1 by omega, show (2 * r₀.1) % 2 = 0 by omega]
  have hek : ∀ p g, e (p, g) k = p.2 := fun p g => by
    simp [e, k, show (2 * r₀.1 + 1) / 2 = r₀.1 by omega]
  have he_other : ∀ p q g1 g2, (∀ i : Fin (2 * m), i ≠ j → i ≠ k → e (p, g1) i = e (q, g2) i) ↔ g1 = g2 := by
    intro p q g1 g2; constructor
    · intro hall; funext t
      have hne : (rotPair t).1 ≠ r₀.1 := fun h1 => hrot_ne t (Fin.ext h1)
      have h1 := hall ⟨2 * (rotPair t).1, by omega⟩
        (fun heq => hne (by have := congrArg Fin.val heq; dsimp [j] at this; omega))
        (fun heq => hne (by have := congrArg Fin.val heq; dsimp [k] at this; omega))
      have h2 := hall ⟨2 * (rotPair t).1 + 1, by omega⟩
        (fun heq => hne (by have := congrArg Fin.val heq; dsimp [j] at this; omega))
        (fun heq => hne (by have := congrArg Fin.val heq; dsimp [k] at this; omega))
      have hg1 : e.symm (e (p, g1)) = (p, g1) := e.left_inv _
      have hg2 : e.symm (e (q, g2)) = (q, g2) := e.left_inv _
      have h1' : (g1 t).1 = (g2 t).1 := by
        have a1 := congrArg (fun x => (x.2 t).1) hg1
        have a2 := congrArg (fun x => (x.2 t).1) hg2
        dsimp [e] at a1 a2; exact a1.symm.trans (h1.trans a2)
      have h2' : (g1 t).2 = (g2 t).2 := by
        have a1 := congrArg (fun x => (x.2 t).2) hg1
        have a2 := congrArg (fun x => (x.2 t).2) hg2
        dsimp [e] at a1 a2; exact a1.symm.trans (h2.trans a2)
      exact Prod.ext h1' h2'
    · intro hgg; subst hgg; intro i hij hik
      have hne : i.1 / 2 ≠ r₀.1 := by
        intro hr
        by_cases hmod : i.1 % 2 = 0
        · exact hij (Fin.ext (by dsimp [j]; omega))
        · exact hik (Fin.ext (by dsimp [k]; omega))
      simp [e, hne]
  rw [dotProduct_twoSiteOp4_eq hjk h (mpsVec A m) e hej hek he_other]
  have hmps_e : ∀ p g, mpsVec A m (e (p, g)) =
      Matrix.trace (MeMat A p * matProd (List.ofFn fun t : Fin (m - 1) => MeMat A (g t))) := fun p g => by
    unfold mpsVec
    rw [trace_matProd_ofFn_shift hm _ r₀]
    have hfirst : A (e (p, g) ⟨2 * r₀.1, by omega⟩) * oddTensor A (e (p, g) ⟨2 * r₀.1 + 1, by omega⟩) = MeMat A p := by
      have hj1 : e (p, g) ⟨2 * r₀.1, by omega⟩ = p.1 := hej p g
      have hk1 : e (p, g) ⟨2 * r₀.1 + 1, by omega⟩ = p.2 := hek p g
      simp [MeMat, hj1, hk1]
    have hrest : ∀ t : Fin (m - 1),
        A (e (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m), by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩) *
          oddTensor A (e (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m) + 1, by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩) = MeMat A (g t) := fun t => by
      have hg := congrArg (fun x => x.2 t) (e.left_inv (p, g))
      dsimp [e, rotPair] at hg
      have h1 : e (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m), by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩ = (g t).1 := congrArg Prod.fst hg
      have h2 : e (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m) + 1, by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩ = (g t).2 := congrArg Prod.snd hg
      simp [MeMat, h1, h2]
    rw [hfirst]
    exact congrArg Matrix.trace (congrArg (MeMat A p * ·) (congrArg matProd (congrArg List.ofFn (funext hrest))))
  simp_rw [hmps_e]
  exact mps_one_slot_expect (MeMat A) (T2Mat A) (T2_entry_eq_Me A) h m hm

theorem mpsVec_odd_bond {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) {m : ℕ} (hm : 2 ≤ m)
    (r₀ : Fin m) (h : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) :
    dotProduct (mpsVec A m)
      ((twoSiteOp4 (2 * m) ⟨2 * r₀.1 + 1, by omega⟩ ⟨(2 * r₀.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ h).mulVec (mpsVec A m)) =
      Matrix.trace (Bodd A h * (T2pMat A) ^ (m - 1)) := by
  let j : Fin (2 * m) := ⟨2 * r₀.1 + 1, by omega⟩
  let k : Fin (2 * m) := ⟨(2 * r₀.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩
  have hjk : j ≠ k := by
    intro heq; have h1 : 2 * r₀.1 + 1 = (2 * r₀.1 + 2) % (2 * m) := congrArg Fin.val heq
    by_cases hlast : 2 * r₀.1 + 2 = 2 * m
    · rw [hlast, Nat.mod_self] at h1; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  -- Cyclic site shift by +1 maps odd bonds `(2r+1, (2r+2)%2m)` directly to even bonds `(2r, 2r+1)`!
  let rotSite : LadderCfg (2 * m) ≃ LadderCfg (2 * m) :=
    { toFun := fun σ i => σ ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
      invFun := fun σ i => σ ⟨(i.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
      left_inv := fun σ => by
        funext i; apply congrArg σ; ext; dsimp
        by_cases h0 : i.1 = 0
        · rw [h0]; simp [show 2 * m - 1 + 1 = 2 * m by omega]
        · have hlt : i.1 - 1 < 2 * m := by omega
          rw [show i.1 + 2 * m - 1 = 2 * m + (i.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
      right_inv := fun σ => by
        funext i; apply congrArg σ; ext; dsimp
        by_cases hlast : i.1 + 1 = 2 * m
        · rw [hlast, Nat.mod_self]; simp [show (2 * m - 1) % (2 * m) = 2 * m - 1 by exact Nat.mod_eq_of_lt (by omega)]; omega
        · have hlt : i.1 + 1 < 2 * m := by omega
          rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + 2 * m - 1 = 2 * m + i.1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt i.2] }
  let rotPair : Fin (m - 1) → Fin m := fun t => ⟨(r₀.1 + 1 + t.1) % m, Nat.mod_lt _ (by omega)⟩
  have hrot_ne : ∀ t : Fin (m - 1), rotPair t ≠ r₀ := fun t heq => by
    have h1 : (r₀.1 + 1 + t.1) % m = r₀.1 := congrArg Fin.val heq
    have ht : t.1 < m - 1 := t.2
    by_cases hlt : r₀.1 + 1 + t.1 < m
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hlt2 : r₀.1 + 1 + t.1 - m < m := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at h1; omega
  let e_even : (Fin 4 × Fin 4) × (Fin (m - 1) → Fin 4 × Fin 4) ≃ LadderCfg (2 * m) :=
    { toFun := fun ⟨p, g⟩ idx =>
        let r := idx.1 / 2
        let slot := if hr_eq : r = r₀.1 then p else g ⟨(r + m - r₀.1 - 1) % m, by
          have hr : r < m := by omega
          by_cases hlt : r < r₀.1
          · have hsub : r + m - r₀.1 - 1 < m := by omega
            rw [Nat.mod_eq_of_lt hsub]; omega
          · have hsub : r - r₀.1 - 1 < m := by omega
            rw [show r + m - r₀.1 - 1 = m + (r - r₀.1 - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt hsub]; omega⟩
        if idx.1 % 2 = 0 then slot.1 else slot.2
      invFun := fun σ =>
        ((σ ⟨2 * r₀.1, by omega⟩, σ ⟨2 * r₀.1 + 1, by omega⟩),
         fun t => (σ ⟨2 * (rotPair t).1, by omega⟩, σ ⟨2 * (rotPair t).1 + 1, by omega⟩))
      left_inv := fun ⟨p, g⟩ => by
        ext
        · simp [show (2 * r₀.1) / 2 = r₀.1 by omega, show (2 * r₀.1) % 2 = 0 by omega]
        · simp [show (2 * r₀.1 + 1) / 2 = r₀.1 by omega, show (2 * r₀.1 + 1) % 2 ≠ 0 by omega]
        · rename_i t
          have hne : (rotPair t).1 ≠ r₀.1 := fun h1 => hrot_ne t (Fin.ext h1)
          have hinv : ((rotPair t).1 + m - r₀.1 - 1) % m = t.1 := by
            dsimp [rotPair]
            by_cases hlt : r₀.1 + 1 + t.1 < m
            · have hsub : t.1 < m := by omega
              rw [Nat.mod_eq_of_lt hlt, show r₀.1 + 1 + t.1 + m - r₀.1 - 1 = m + t.1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
            · have hge : m ≤ r₀.1 + 1 + t.1 := by omega
              have hlt2 : r₀.1 + 1 + t.1 - m < m := by omega
              have hsub : t.1 < m := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
                show r₀.1 + 1 + t.1 - m + m - r₀.1 - 1 = t.1 by omega, Nat.mod_eq_of_lt hsub]
          simp [show (2 * (rotPair t).1) / 2 = (rotPair t).1 by omega, hne,
            show (2 * (rotPair t).1) % 2 = 0 by omega, hinv]
        · rename_i t
          have hne : (rotPair t).1 ≠ r₀.1 := fun h1 => hrot_ne t (Fin.ext h1)
          have hinv : ((rotPair t).1 + m - r₀.1 - 1) % m = t.1 := by
            dsimp [rotPair]
            by_cases hlt : r₀.1 + 1 + t.1 < m
            · have hsub : t.1 < m := by omega
              rw [Nat.mod_eq_of_lt hlt, show r₀.1 + 1 + t.1 + m - r₀.1 - 1 = m + t.1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
            · have hge : m ≤ r₀.1 + 1 + t.1 := by omega
              have hlt2 : r₀.1 + 1 + t.1 - m < m := by omega
              have hsub : t.1 < m := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
                show r₀.1 + 1 + t.1 - m + m - r₀.1 - 1 = t.1 by omega, Nat.mod_eq_of_lt hsub]
          simp [show (2 * (rotPair t).1 + 1) / 2 = (rotPair t).1 by omega, hne,
            show (2 * (rotPair t).1 + 1) % 2 ≠ 0 by omega, hinv]
      right_inv := fun σ => by
        funext idx; dsimp only
        by_cases hr : idx.1 / 2 = r₀.1
        · simp only [hr, ↓reduceDIte]
          split_ifs with hmod
          · exact congrArg σ (Fin.ext (by dsimp; omega))
          · exact congrArg σ (Fin.ext (by dsimp; omega))
        · simp only [hr, ↓reduceDIte]
          have hback : (r₀.1 + 1 + ((idx.1 / 2 + m - r₀.1 - 1) % m)) % m = idx.1 / 2 := by
            have hlt_m : idx.1 / 2 < m := by omega
            by_cases hlt : idx.1 / 2 < r₀.1
            · have hsub : idx.1 / 2 + m - r₀.1 - 1 < m := by omega
              rw [Nat.mod_eq_of_lt hsub, show r₀.1 + 1 + (idx.1 / 2 + m - r₀.1 - 1) = m + idx.1 / 2 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hlt_m]
            · have hsub : idx.1 / 2 - r₀.1 - 1 < m := by omega
              rw [show idx.1 / 2 + m - r₀.1 - 1 = m + (idx.1 / 2 - r₀.1 - 1) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt hsub, show r₀.1 + 1 + (idx.1 / 2 - r₀.1 - 1) = idx.1 / 2 by omega,
                Nat.mod_eq_of_lt hlt_m]
          by_cases hmod : idx.1 % 2 = 0
          · simp only [hmod, ↓reduceIte]; exact congrArg σ (Fin.ext (by dsimp [rotPair]; rw [hback]; omega))
          · simp only [hmod, ↓reduceIte]; exact congrArg σ (Fin.ext (by dsimp [rotPair]; rw [hback]; omega)) }
  let e := e_even.trans rotSite.symm
  have he_rot : ∀ p g i, e (p, g) ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ = e_even (p, g) i := fun p g i => by
    change rotSite (rotSite.symm (e_even (p, g))) i = e_even (p, g) i
    rw [rotSite.apply_symm_apply]
  have hej : ∀ p g, e (p, g) j = p.1 := fun p g => by
    have hj_eq : j = ⟨(2 * r₀.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [j]; rw [Nat.mod_eq_of_lt (by omega)])
    rw [hj_eq, he_rot p g ⟨2 * r₀.1, by omega⟩]
    simp [e_even, show (2 * r₀.1) / 2 = r₀.1 by omega, show (2 * r₀.1) % 2 = 0 by omega]
  have hek : ∀ p g, e (p, g) k = p.2 := fun p g => by
    have hk_eq : k = ⟨((2 * r₀.1 + 1) + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := rfl
    rw [hk_eq, he_rot p g ⟨2 * r₀.1 + 1, by omega⟩]
    simp [e_even, show (2 * r₀.1 + 1) / 2 = r₀.1 by omega, show (2 * r₀.1 + 1) % 2 ≠ 0 by omega]
  have he_other : ∀ p q g1 g2, (∀ i : Fin (2 * m), i ≠ j → i ≠ k → e (p, g1) i = e (q, g2) i) ↔ g1 = g2 := by
    intro p q g1 g2; constructor
    · intro hall; funext t
      have hne : (rotPair t).1 ≠ r₀.1 := fun h1 => hrot_ne t (Fin.ext h1)
      have hi1 : (⟨(2 * (rotPair t).1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ≠ j := by
        intro heq; have h1 : (2 * (rotPair t).1 + 1) % (2 * m) = 2 * r₀.1 + 1 := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt (by omega)] at h1; exact hne (by omega)
      have hi2 : (⟨(2 * (rotPair t).1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ≠ k := by
        intro heq; have h1 : (2 * (rotPair t).1 + 1) % (2 * m) = (2 * r₀.1 + 2) % (2 * m) := congrArg Fin.val heq
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        have hpar : ((2 * r₀.1 + 2) % (2 * m)) % 2 = 0 := by
          by_cases hlast : 2 * r₀.1 + 2 = 2 * m
          · rw [hlast, Nat.mod_self]
          · have hlt : 2 * r₀.1 + 2 < 2 * m := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        omega
      have hi3 : (⟨(2 * (rotPair t).1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ≠ j := by
        intro heq; have h1 : (2 * (rotPair t).1 + 2) % (2 * m) = 2 * r₀.1 + 1 := congrArg Fin.val heq
        have hpar : ((2 * (rotPair t).1 + 2) % (2 * m)) % 2 = 0 := by
          by_cases hlast : 2 * (rotPair t).1 + 2 = 2 * m
          · rw [hlast, Nat.mod_self]
          · have hlt : 2 * (rotPair t).1 + 2 < 2 * m := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        omega
      have hi4 : (⟨(2 * (rotPair t).1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ≠ k := by
        intro heq; have h1 : (2 * (rotPair t).1 + 2) % (2 * m) = (2 * r₀.1 + 2) % (2 * m) := congrArg Fin.val heq
        by_cases h1l : 2 * (rotPair t).1 + 2 = 2 * m <;> by_cases h2l : 2 * r₀.1 + 2 = 2 * m
        · exact hne (by omega)
        · rw [h1l, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [h2l, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact hne (by omega)
      have ha := hall _ hi1 hi2
      have hb := hall _ hi3 hi4
      rw [he_rot p g1 ⟨2 * (rotPair t).1, by omega⟩, he_rot q g2 ⟨2 * (rotPair t).1, by omega⟩] at ha
      rw [show (⟨(2 * (rotPair t).1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
            ⟨((2 * (rotPair t).1 + 1) + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ from rfl,
          he_rot p g1 ⟨2 * (rotPair t).1 + 1, by omega⟩, he_rot q g2 ⟨2 * (rotPair t).1 + 1, by omega⟩] at hb
      have hg1 : (e_even (p, g1) ⟨2 * (rotPair t).1, by omega⟩, e_even (p, g1) ⟨2 * (rotPair t).1 + 1, by omega⟩) = g1 t :=
        congrArg (fun x => x.2 t) (e_even.left_inv (p, g1))
      have hg2 : (e_even (q, g2) ⟨2 * (rotPair t).1, by omega⟩, e_even (q, g2) ⟨2 * (rotPair t).1 + 1, by omega⟩) = g2 t :=
        congrArg (fun x => x.2 t) (e_even.left_inv (q, g2))
      rw [← hg1, ← hg2, ha, hb]
    · intro hgg; subst hgg; intro i hij hik
      have hidx : i = ⟨(((i.1 + 2 * m - 1) % (2 * m)) + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp
        by_cases h0 : i.1 = 0
        · rw [h0]; simp [show (2 * m - 1) % (2 * m) = 2 * m - 1 by exact Nat.mod_eq_of_lt (by omega),
            show 2 * m - 1 + 1 = 2 * m by omega]
        · have hlt : i.1 - 1 < 2 * m := by omega
          rw [show i.1 + 2 * m - 1 = 2 * m + (i.1 - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
      let i' : Fin (2 * m) := ⟨(i.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
      rw [hidx, he_rot p g1 i', he_rot q g1 i']
      have hne : i'.1 / 2 ≠ r₀.1 := by
        intro hr
        by_cases hmod : i'.1 % 2 = 0
        · apply hij; rw [hidx]; ext; dsimp [j]
          have hi'eq : i'.1 = 2 * r₀.1 := by omega
          dsimp only [i'] at hi'eq
          rw [hi'eq, Nat.mod_eq_of_lt (by omega)]
        · apply hik; rw [hidx]; ext; dsimp [k]
          have hi'eq : i'.1 = 2 * r₀.1 + 1 := by omega
          dsimp only [i'] at hi'eq
          rw [hi'eq]
      simp [e_even, hne]
  rw [dotProduct_twoSiteOp4_eq hjk h (mpsVec A m) e hej hek he_other]
  have hmps_e : ∀ p g, mpsVec A m (e (p, g)) =
      Matrix.trace (MoMat A p * matProd (List.ofFn fun t : Fin (m - 1) => MoMat A (g t))) := fun p g => by
    unfold mpsVec
    rw [trace_matProd_interleave (by omega)]
    rw [trace_matProd_ofFn_shift (by omega) _ r₀]
    have hpair : ∀ r : Fin m,
        oddTensor A (e (p, g) ⟨2 * r.1 + 1, by omega⟩) *
          A (e (p, g) ⟨2 * ((r.1 + 1) % m), by have := Nat.mod_lt (r.1 + 1) (by omega : 0 < m); omega⟩) =
          MoMat A (e_even (p, g) ⟨2 * r.1, by omega⟩, e_even (p, g) ⟨2 * r.1 + 1, by omega⟩) := fun r => by
      have h1 : e (p, g) ⟨2 * r.1 + 1, by omega⟩ = e_even (p, g) ⟨2 * r.1, by omega⟩ := by
        simpa [Nat.mod_eq_of_lt (show 2 * r.1 + 1 < 2 * m by omega)] using he_rot p g ⟨2 * r.1, by omega⟩
      have h2 : e (p, g) ⟨2 * ((r.1 + 1) % m), by have := Nat.mod_lt (r.1 + 1) (by omega : 0 < m); omega⟩ =
          e_even (p, g) ⟨2 * r.1 + 1, by omega⟩ := by
        have hmod : 2 * ((r.1 + 1) % m) = (2 * r.1 + 1 + 1) % (2 * m) := by
          by_cases hlast : r.1 + 1 = m
          · rw [hlast, Nat.mod_self, mul_zero, show 2 * r.1 + 1 + 1 = 2 * m by omega, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
        have hidx : (⟨2 * ((r.1 + 1) % m), by have := Nat.mod_lt (r.1 + 1) (by omega : 0 < m); omega⟩ : Fin (2 * m)) =
            ⟨(2 * r.1 + 1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext hmod
        rw [hidx]; exact he_rot p g ⟨2 * r.1 + 1, by omega⟩
      simp [MoMat, h1, h2]
    rw [hpair r₀]
    have hfirst : (e_even (p, g) ⟨2 * r₀.1, by omega⟩, e_even (p, g) ⟨2 * r₀.1 + 1, by omega⟩) = p := by
      have := congrArg Prod.fst (e_even.left_inv (p, g)); simpa [e_even] using this
    rw [hfirst]
    have hrest : ∀ t : Fin (m - 1),
        oddTensor A (e (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m) + 1, by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩) *
          A (e (p, g) ⟨2 * ((((r₀.1 + 1 + t.1) % m) + 1) % m), by have := Nat.mod_lt (((r₀.1 + 1 + t.1) % m) + 1) (by omega : 0 < m); omega⟩) =
          MoMat A (g t) := fun t => by
      rw [hpair ⟨(r₀.1 + 1 + t.1) % m, Nat.mod_lt _ (by omega)⟩]
      have ht : (e_even (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m), by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩,
          e_even (p, g) ⟨2 * ((r₀.1 + 1 + t.1) % m) + 1, by have := Nat.mod_lt (r₀.1 + 1 + t.1) (by omega : 0 < m); omega⟩) = g t :=
        congrArg (fun x => x.2 t) (e_even.left_inv (p, g))
      rw [ht]
    exact congrArg Matrix.trace (congrArg (MoMat A p * ·) (congrArg matProd (congrArg List.ofFn (funext hrest))))
  simp_rw [hmps_e]
  exact mps_one_slot_expect (MoMat A) (T2pMat A) (T2p_entry_eq_Mo A) h m (by omega)

/-! ## Section 3: Exact Unitary Bridge `H_RP_sz_ring` ↔ `H_RP_ladder` -/

/-- Exact integer `8 * h2_V_rung` diagonal entry `v4(a1) + v4(a2)` (`v4 = [-3, 1, 1, 1]`). -/
def v4Int (a : Fin 4) : ℤ := if a.1 = 0 then -3 else 1

noncomputable section

def h2_V_rung : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  Matrix.of fun p q => if p = q then (V_rung_mat p.1 p.1 + V_rung_mat p.2 p.2) / 2 else 0

lemma h2_V_rung_eq_v4 (p q : Fin 4 × Fin 4) :
    h2_V_rung p q = if p = q then ((v4Int p.1 + v4Int p.2 : ℤ) : ℝ) / 8 else 0 := by
  simp only [h2_V_rung, Matrix.of_apply]
  split_ifs with h
  · rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> (simp [V_rung_mat, v4Int]; norm_num)
  · rfl

/-- Total 2-site `S^z`-basis shifted bond operator `h_tot = (Jl/2) * h2_RP_sz + Jp * h2_V_rung + a * 1`. -/
def hTotSz (Jp Jl a : ℝ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  (Jl / 2) • h2_RP_sz + Jp • h2_V_rung + a • 1

/-- Periodic `S^z`-basis RP-gauged ladder Hamiltonian on a ring of `L ≥ 3` rungs. -/
def H_RP_sz_ring (L : ℕ) (hL : 3 ≤ L) (Jp Jl : ℝ) : Matrix (LadderCfg L) (LadderCfg L) ℝ :=
  ∑ j : Fin L, twoSiteOp4 L j (nextSite hL j) ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung)

/-- Even-ring exact MPS shifted energy identity:
`⟨ψ, H_RP_sz_ring ψ⟩ + (a * 2m) ⟨ψ, ψ⟩ = m * (Tr(B_even(h_tot) T_2^{m-1}) + Tr(B_odd(h_tot) (T_2')^{m-1}))`. -/
theorem mpsVec_H_RP_sz_shifted {χ : ℕ} (A : Fin 4 → Matrix (Fin χ) (Fin χ) ℝ) {m : ℕ} (hm : 2 ≤ m)
    (Jp Jl a : ℝ) :
    dotProduct (mpsVec A m) ((H_RP_sz_ring (2 * m) (by omega) Jp Jl).mulVec (mpsVec A m)) +
      (a * ((2 * m : ℕ) : ℝ)) * dotProduct (mpsVec A m) (mpsVec A m) =
    (m : ℝ) * (Matrix.trace (Beven A (hTotSz Jp Jl a) * (T2Mat A) ^ (m - 1)) +
               Matrix.trace (Bodd A (hTotSz Jp Jl a) * (T2pMat A) ^ (m - 1))) := by
  have hent : ∀ p q : Fin 4 × Fin 4, hTotSz Jp Jl a p q =
      ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) p q + a * (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q :=
    fun p q => by simp [hTotSz]
  have h1 : Matrix.trace (Beven A (hTotSz Jp Jl a) * (T2Mat A) ^ (m - 1)) =
      Matrix.trace (Beven A ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) * (T2Mat A) ^ (m - 1)) +
      a * Matrix.trace ((T2Mat A) ^ m) := by
    have hsplit : Beven A (hTotSz Jp Jl a) =
        Beven A ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) + a • T2Mat A := by
      rw [← Beven_one A]
      ext r s
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Beven, Matrix.of_apply]
      calc ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, hTotSz Jp Jl a p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2
          = ∑ p, ∑ q, (((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2 +
              a * ((1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q * MeMat A p r.1 s.1 * MeMat A q r.2 s.2)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hent]; ring
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 2; rw [← pow_succ', show m - 1 + 1 = m by omega]
  have h2 : Matrix.trace (Bodd A (hTotSz Jp Jl a) * (T2pMat A) ^ (m - 1)) =
      Matrix.trace (Bodd A ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) * (T2pMat A) ^ (m - 1)) +
      a * Matrix.trace ((T2Mat A) ^ m) := by
    have hsplit : Bodd A (hTotSz Jp Jl a) =
        Bodd A ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) + a • T2pMat A := by
      rw [← Bodd_one A]
      ext r s
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Bodd, Matrix.of_apply]
      calc ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4, hTotSz Jp Jl a p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2
          = ∑ p, ∑ q, (((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2 +
              a * ((1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q * MoMat A p r.1 s.1 * MoMat A q r.2 s.2)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hent]; ring
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htr_pow : Matrix.trace ((T2pMat A) ^ m) = Matrix.trace ((T2Mat A) ^ m) := by
      cases m with
      | zero => omega
      | succ k =>
        have hstep : ∀ t : ℕ, (T2pMat A) ^ (t + 1) = (transferSingle A)ᵀ * ((T2Mat A) ^ t * transferSingle A) := by
          intro t; induction t with
          | zero => simp [T2pMat]
          | succ t' ih =>
            rw [pow_succ, ih]; simp [T2Mat, T2pMat, pow_succ, Matrix.mul_assoc]
        rw [hstep k, Matrix.trace_mul_comm, Matrix.mul_assoc, ← T2Mat, ← pow_succ]
    rw [hsplit, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      ← pow_succ', show m - 1 + 1 = m by omega, htr_pow]
  rw [h1, h2, mpsVec_dot_self]
  -- Split `∑ j : Fin (2*m)` into `m` even indices `2*r` and `m` odd indices `2*r + 1`!
  let ePar : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    { toFun := fun s => match s with
        | Sum.inl r => ⟨2 * r.1, by omega⟩
        | Sum.inr r => ⟨2 * r.1 + 1, by omega⟩
      invFun := fun j => if j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by omega⟩ else Sum.inr ⟨j.1 / 2, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl r => simp [show (2 * r.1) % 2 = 0 by omega, show (2 * r.1) / 2 = r.1 by omega]
        | inr r => simp [show (2 * r.1 + 1) % 2 ≠ 0 by omega, show (2 * r.1 + 1) / 2 = r.1 by omega]
      right_inv := fun j => by
        dsimp only; split_ifs with h <;> (ext; dsimp; omega) }
  unfold H_RP_sz_ring
  rw [Matrix.sum_mulVec, dotProduct_sum, ← Fintype.sum_equiv ePar _ _ (fun _ => rfl), Fintype.sum_sum_type]
  have heven : ∀ r : Fin m,
      dotProduct (mpsVec A m)
        ((twoSiteOp4 (2 * m) ⟨2 * r.1, by omega⟩ (nextSite (by omega) ⟨2 * r.1, by omega⟩)
          ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung)).mulVec (mpsVec A m)) =
      Matrix.trace (Beven A ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) * (T2Mat A) ^ (m - 1)) := fun r => by
    have hnxt : nextSite (by omega : 3 ≤ 2 * m) ⟨2 * r.1, by omega⟩ = ⟨2 * r.1 + 1, by omega⟩ := by
      ext; simp [nextSite, Nat.mod_eq_of_lt (show 2 * r.1 + 1 < 2 * m by omega)]
    rw [hnxt]; exact mpsVec_even_bond A (by omega) r _
  have hodd : ∀ r : Fin m,
      dotProduct (mpsVec A m)
        ((twoSiteOp4 (2 * m) ⟨2 * r.1 + 1, by omega⟩ (nextSite (by omega) ⟨2 * r.1 + 1, by omega⟩)
          ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung)).mulVec (mpsVec A m)) =
      Matrix.trace (Bodd A ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) * (T2pMat A) ^ (m - 1)) := fun r => by
    exact mpsVec_odd_bond A hm r _
  dsimp [ePar]
  simp_rw [heven, hodd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- Global tensor-product unitary `W_ring L = U_sz2cart^{⊗ L}` on `LadderCfg L`. -/
def W_ring (L : ℕ) : Matrix (LadderCfg L) (LadderCfg L) ℂ :=
  Matrix.of fun σ τ => ∏ s : Fin L, U_sz2cart (σ s) (τ s)

lemma W_ring_unitary_left (L : ℕ) : (W_ring L)ᴴ * W_ring L = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_ring, Matrix.of_apply, Matrix.one_apply]
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin L) (a : Fin 4) => star (U_sz2cart a (σ s)) * U_sz2cart a (τ s))]
  have h1 : ∀ s : Fin L, (∑ a : Fin 4, star (U_sz2cart a (σ s)) * U_sz2cart a (τ s)) = if σ s = τ s then 1 else 0 := fun s => by
    have := congrFun (congrFun U_sz2cart_unitary_left (σ s)) (τ s)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [h1]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ s : Fin L, σ s ≠ τ s := by by_contra hall; push_neg at hall; exact h (funext hall)
    rcases hex with ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

lemma W_ring_unitary_right (L : ℕ) : W_ring L * (W_ring L)ᴴ = 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_ring, Matrix.of_apply, Matrix.one_apply]
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (s : Fin L) (a : Fin 4) => U_sz2cart (σ s) a * star (U_sz2cart (τ s) a))]
  have h1 : ∀ s : Fin L, (∑ a : Fin 4, U_sz2cart (σ s) a * star (U_sz2cart (τ s) a)) = if σ s = τ s then 1 else 0 := fun s => by
    have := congrFun (congrFun U_sz2cart_unitary_right (σ s)) (τ s)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  simp_rw [h1]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ s : Fin L, σ s ≠ τ s := by by_contra hall; push_neg at hall; exact h (funext hall)
    rcases hex with ⟨s, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])

/-- Conjugation of a single-site operator on `LadderCfg L` by `W_ring L`. -/
private lemma W_ring_conj_singleSite {L : ℕ} (j : Fin L) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (W_ring L)ᴴ * (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ j → σ m = τ m then A (σ j) (τ j) else 0) * W_ring L =
      Matrix.of fun σ τ : LadderCfg L =>
        if ∀ m : Fin L, m ≠ j → σ m = τ m then (U_sz2cartᴴ * A * U_sz2cart) (σ j) (τ j) else 0 := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W_ring, Matrix.of_apply]
  have hmid : ∀ μ : LadderCfg L,
      (∑ ρ : LadderCfg L, star (∏ s : Fin L, U_sz2cart (ρ s) (σ s)) *
        (if ∀ m : Fin L, m ≠ j → ρ m = μ m then A (ρ j) (μ j) else 0)) =
      (∏ s ∈ Finset.univ.erase j, star (U_sz2cart (μ s) (σ s))) *
        (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a (μ j)) := fun μ => by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun a : Fin 4 => Function.update μ j a)) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h => by have := congrFun h j; simpa using this)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hoth : ∀ m : Fin L, m ≠ j → Function.update μ j a m = μ m := fun m hm => Function.update_of_ne hm _ _
      rw [if_pos hoth, Function.update_self, star_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Function.update_self]
      have hprod : ∏ s ∈ Finset.univ.erase j, star (U_sz2cart (Function.update μ j a s) (σ s)) =
          ∏ s ∈ Finset.univ.erase j, star (U_sz2cart (μ s) (σ s)) :=
        Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.mem_erase.mp hs).1]
      rw [hprod]; ring
    · intro ρ _ hnot
      by_cases hoth : ∀ m : Fin L, m ≠ j → ρ m = μ m
      · exfalso; apply hnot; refine Finset.mem_image.mpr ⟨ρ j, Finset.mem_univ _, ?_⟩
        funext m; by_cases hm : m = j
        · subst hm; simp
        · simp [Function.update_of_ne hm, hoth m hm]
      · simp [hoth]
  simp_rw [hmid]
  have hfac : ∀ μ : LadderCfg L,
      ((∏ s ∈ Finset.univ.erase j, star (U_sz2cart (μ s) (σ s))) *
        (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a (μ j))) *
        (∏ s : Fin L, U_sz2cart (μ s) (τ s)) =
      ∏ s : Fin L, if s = j then (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a (μ s)) * U_sz2cart (μ s) (τ j)
        else star (U_sz2cart (μ s) (σ s)) * U_sz2cart (μ s) (τ s) := fun μ => by
    rw [← Finset.mul_prod_erase Finset.univ (fun s => U_sz2cart (μ s) (τ s)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun s => if s = j then _ else _) (Finset.mem_univ j), if_pos rfl]
    have hpe : ∏ s ∈ Finset.univ.erase j, (if s = j then (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a (μ s)) * U_sz2cart (μ s) (τ j)
          else star (U_sz2cart (μ s) (σ s)) * U_sz2cart (μ s) (τ s)) =
        (∏ s ∈ Finset.univ.erase j, star (U_sz2cart (μ s) (σ s))) * (∏ s ∈ Finset.univ.erase j, U_sz2cart (μ s) (τ s)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s hs => by rw [if_neg (Finset.mem_erase.mp hs).1]
    rw [hpe]; ring
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (s : Fin L) (b : Fin 4) =>
    if s = j then (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a b) * U_sz2cart b (τ j)
    else star (U_sz2cart b (σ s)) * U_sz2cart b (τ s))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj_term : (∑ b : Fin 4, (if j = j then (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a b) * U_sz2cart b (τ j)
      else star (U_sz2cart b (σ j)) * U_sz2cart b (τ j))) = (U_sz2cartᴴ * A * U_sz2cart) (σ j) (τ j) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hoth_prod : ∏ s ∈ Finset.univ.erase j,
      (∑ b : Fin 4, if s = j then (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a b) * U_sz2cart b (τ j)
        else star (U_sz2cart b (σ s)) * U_sz2cart b (τ s)) =
      if ∀ m : Fin L, m ≠ j → σ m = τ m then 1 else 0 := by
    have hsite : ∀ s ∈ Finset.univ.erase j,
        (∑ b : Fin 4, if s = j then (∑ a : Fin 4, star (U_sz2cart a (σ j)) * A a b) * U_sz2cart b (τ j)
          else star (U_sz2cart b (σ s)) * U_sz2cart b (τ s)) = if σ s = τ s then 1 else 0 := fun s hs => by
      simp only [if_neg (Finset.mem_erase.mp hs).1]
      have := congrFun (congrFun U_sz2cart_unitary_left (σ s)) (τ s)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    rw [Finset.prod_congr rfl hsite]
    by_cases h : ∀ m : Fin L, m ≠ j → σ m = τ m
    · rw [if_pos h]; exact Finset.prod_eq_one fun s hs => by rw [if_pos (h s (Finset.mem_erase.mp hs).1)]
    · rw [if_neg h]; push_neg at h; rcases h with ⟨s, hsj, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsj, Finset.mem_univ s⟩) (by simp [hne])
  rw [hj_term, hoth_prod]; split_ifs <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Exact unitary conjugation `(W_ring L)ᴴ * H_RP_sz_ring * W_ring L = H_RP_ladder`. -/
theorem W_ring_conj_H_RP_sz {L : ℕ} (hL : 3 ≤ L) (Jp Jl : ℝ) :
    (W_ring L)ᴴ * (H_RP_sz_ring L hL Jp Jl).map Complex.ofReal * W_ring L =
      (H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal := by
  have hmap_add : ∀ A B : Matrix (LadderCfg L) (LadderCfg L) ℝ,
      (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := fun _ _ => by ext; simp
  have hmap_smul : ∀ (c : ℝ) (M : Matrix (LadderCfg L) (LadderCfg L) ℝ),
      (c • M).map Complex.ofReal = (c : ℂ) • M.map Complex.ofReal := fun _ _ => by ext; simp
  have hmap_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (LadderCfg L) (LadderCfg L) ℝ),
      (∑ i ∈ s, f i).map Complex.ofReal = ∑ i ∈ s, (f i).map Complex.ofReal := fun _ _ => by ext; simp
  have hconj_mul : ∀ X Y : Matrix (LadderCfg L) (LadderCfg L) ℂ,
      (W_ring L)ᴴ * (X * Y) * W_ring L = ((W_ring L)ᴴ * X * W_ring L) * ((W_ring L)ᴴ * Y * W_ring L) := fun X Y => by
    calc (W_ring L)ᴴ * (X * Y) * W_ring L
        = (W_ring L)ᴴ * X * (W_ring L * (W_ring L)ᴴ) * Y * W_ring L := by
          rw [W_ring_unitary_right, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc]
  have htwo_prod : ∀ (j k : Fin L) (hjk : j ≠ k) (A B : Matrix (Fin 4) (Fin 4) ℂ),
      (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ j → σ m = τ m then A (σ j) (τ j) else 0) *
      (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ k → σ m = τ m then B (σ k) (τ k) else 0) =
      Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ j → m ≠ k → σ m = τ m then A (σ j) (τ j) * B (σ k) (τ k) else 0 := by
    intro j k hjk A B; ext σ τ
    rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
    let μ : LadderCfg L := Function.update σ j (τ j)
    rw [Finset.sum_eq_single μ]
    · have h1 : ∀ m : Fin L, m ≠ j → σ m = μ m := fun m hm => by simp [μ, Function.update_of_ne hm]
      have hμj : μ j = τ j := by simp [μ]
      have hμk : μ k = σ k := by simp [μ, Function.update_of_ne hjk.symm]
      have h2 : (∀ m : Fin L, m ≠ k → μ m = τ m) ↔ (∀ m : Fin L, m ≠ j → m ≠ k → σ m = τ m) := by
        constructor
        · intro h m hmj hmk; rw [h1 m hmj]; exact h m hmk
        · intro h m hmk; by_cases hmj : m = j
          · rw [hmj]; exact hμj
          · rw [← h1 m hmj]; exact h m hmj hmk
      simp only [if_pos h1, h2, hμj, hμk]; split_ifs <;> ring
    · intro ρ _ hρ; split_ifs with h1 h2
      · exfalso; apply hρ; funext m; by_cases hmj : m = j
        · rw [hmj]; simp [μ, h2 j hjk]
        · simp [μ, Function.update_of_ne hmj, (h1 m hmj).symm]
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ μ) hmem
  have hsingle_map : ∀ (j : Fin L) (M : Matrix (Fin 4) (Fin 4) ℝ),
      (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ j → σ m = τ m then (M.map Complex.ofReal) (σ j) (τ j) else 0) =
        (singleSite4 L j M).map Complex.ofReal := fun j M => by
    ext σ τ; simp [singleSite4]; split_ifs <;> simp
  have hbond_sz : ∀ j : Fin L,
      (W_ring L)ᴴ * (twoSiteOp4 L j (nextSite hL j) h2_RP_sz).map Complex.ofReal * W_ring L =
      -(∑ α : Fin 3,
        ((singleSite4 L j (G_lad α) * singleSite4 L (nextSite hL j) (G_lad α) +
          singleSite4 L j (D_lad α) * singleSite4 L (nextSite hL j) (D_lad α)).map Complex.ofReal)) := by
    intro j
    have hjk : j ≠ nextSite hL j := ne_nextSite hL j
    have hdecomp : (twoSiteOp4 L j (nextSite hL j) h2_RP_sz).map Complex.ofReal =
        -(∑ α : Fin 3,
          ((Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ j → σ m = τ m then G_sz α (σ j) (τ j) else 0) *
           (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ nextSite hL j → σ m = τ m then G_sz α (σ (nextSite hL j)) (τ (nextSite hL j)) else 0) +
           (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ j → σ m = τ m then D_sz α (σ j) (τ j) else 0) *
           (Matrix.of fun σ τ : LadderCfg L => if ∀ m : Fin L, m ≠ nextSite hL j → σ m = τ m then D_sz α (σ (nextSite hL j)) (τ (nextSite hL j)) else 0))) := by
      simp_rw [htwo_prod j (nextSite hL j) hjk]
      ext σ τ
      simp only [Matrix.map_apply, twoSiteOp4, Matrix.of_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.add_apply]
      split_ifs with h
      · have heq := h2_RP_sz_eq_sum (σ j, σ (nextSite hL j)) (τ j, τ (nextSite hL j))
        simpa [Matrix.map_apply] using heq
      · simp
    rw [hdecomp, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul, hconj_mul, hconj_mul,
      W_ring_conj_singleSite, W_ring_conj_singleSite, W_ring_conj_singleSite, W_ring_conj_singleSite,
      U_sz2cart_conj_G, U_sz2cart_conj_D, hsingle_map, hsingle_map, hsingle_map, hsingle_map,
      hmap_add]
    have hmul_map : ∀ X Y : Matrix (LadderCfg L) (LadderCfg L) ℝ,
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := fun X Y => by
      ext a b; simp [Matrix.mul_apply]
    rw [hmul_map, hmul_map]
  have hbond_v : ∀ j : Fin L,
      (W_ring L)ᴴ * (twoSiteOp4 L j (nextSite hL j) h2_V_rung).map Complex.ofReal * W_ring L =
      (1 / 2 : ℂ) • ((singleSite4 L j V_rung_mat).map Complex.ofReal +
                      (singleSite4 L (nextSite hL j) V_rung_mat).map Complex.ofReal) := by
    intro j
    have hdecomp : (twoSiteOp4 L j (nextSite hL j) h2_V_rung).map Complex.ofReal =
        (1 / 2 : ℂ) • ((singleSite4 L j V_rung_mat).map Complex.ofReal +
                        (singleSite4 L (nextSite hL j) V_rung_mat).map Complex.ofReal) := by
      ext σ τ
      simp only [Matrix.map_apply, twoSiteOp4, h2_V_rung, singleSite4, Matrix.of_apply,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      by_cases hst : σ = τ
      · subst hst; simp; push_cast; ring
      · have hne_j_or : ¬ (∀ m : Fin L, m ≠ j → σ m = τ m) ∨ σ j ≠ τ j := by
          by_contra h; push_neg at h; apply hst; funext m
          by_cases hm : m = j
          · subst hm; exact h.2
          · exact h.1 m hm
        have hdiagV : ∀ a b : Fin 4, a ≠ b → V_rung_mat a b = 0 := fun a b hab => by
          fin_cases a <;> fin_cases b <;> simp_all [V_rung_mat]
        have h1 : (if ∀ m : Fin L, m ≠ j → σ m = τ m then V_rung_mat (σ j) (τ j) else 0) = 0 := by
          rcases hne_j_or with h1 | h2
          · simp [h1]
          · have h0 := hdiagV _ _ h2; split_ifs <;> simp [h0]
        have hne_k_or : ¬ (∀ m : Fin L, m ≠ nextSite hL j → σ m = τ m) ∨ σ (nextSite hL j) ≠ τ (nextSite hL j) := by
          by_contra h; push_neg at h; apply hst; funext m
          by_cases hm : m = nextSite hL j
          · subst hm; exact h.2
          · exact h.1 m hm
        have h2 : (if ∀ m : Fin L, m ≠ nextSite hL j → σ m = τ m then V_rung_mat (σ (nextSite hL j)) (τ (nextSite hL j)) else 0) = 0 := by
          rcases hne_k_or with h1 | h2
          · simp [h1]
          · have h0 := hdiagV _ _ h2; split_ifs <;> simp [h0]
        have h3 : (if ∀ m : Fin L, m ≠ j → m ≠ nextSite hL j → σ m = τ m then
            if (σ j, σ (nextSite hL j)) = (τ j, τ (nextSite hL j)) then
              (V_rung_mat (σ j) (σ j) + V_rung_mat (σ (nextSite hL j)) (σ (nextSite hL j))) / 2 else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; apply hst; funext m
            by_cases hmj : m = j
            · subst hmj; exact (Prod.mk.inj hb).1
            · by_cases hmk : m = nextSite hL j
              · subst hmk; exact (Prod.mk.inj hb).2
              · exact ha m hmj hmk
          · rfl
          · rfl
        rw [h1, h2, h3]; simp
    rw [hdecomp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      ← hsingle_map j V_rung_mat, ← hsingle_map (nextSite hL j) V_rung_mat,
      W_ring_conj_singleSite, W_ring_conj_singleSite, U_sz2cart_pres_V_rung,
      hsingle_map, hsingle_map]
  unfold H_RP_sz_ring H_RP_ladder H_leg_RP V_rung_op
  have htwo_lin : ∀ j : Fin L,
      twoSiteOp4 L j (nextSite hL j) ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung) =
      (Jl / 2) • twoSiteOp4 L j (nextSite hL j) h2_RP_sz + Jp • twoSiteOp4 L j (nextSite hL j) h2_V_rung := fun j => by
    ext σ τ; simp only [twoSiteOp4, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hLmap : (∑ j : Fin L, twoSiteOp4 L j (nextSite hL j) ((Jl / 2) • h2_RP_sz + Jp • h2_V_rung)).map Complex.ofReal =
      ∑ j : Fin L, (((Jl / 2 : ℝ) : ℂ) • (twoSiteOp4 L j (nextSite hL j) h2_RP_sz).map Complex.ofReal +
        (Jp : ℂ) • (twoSiteOp4 L j (nextSite hL j) h2_V_rung).map Complex.ofReal) := by
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [htwo_lin j, hmap_add, hmap_smul, hmap_smul]
  rw [hLmap, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbond_sz, hbond_v]
  rw [Finset.sum_add_distrib, hmap_add, hmap_smul, hmap_smul, hmap_sum, hmap_sum]
  congr 1
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hif : (if j.val + 1 = L then rotI else rotI) = rotI := by split_ifs <;> rfl
    rw [hif, bondOpRP, hmap_smul, hmap_sum, smul_smul]
    simp only [liftRot_rotI, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      smul_neg, ← neg_smul]
    congr 1; push_cast; ring
  · rw [← Finset.smul_sum]
    congr 1
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.smul_sum]
    let eNext : Fin L ≃ Fin L :=
      { toFun := nextSite hL
        invFun := fun j => if j.1 = 0 then ⟨L - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
        left_inv := fun j => by
          by_cases h : (nextSite hL j).1 = 0
          · simp only [h, ↓reduceIte]; ext; dsimp [nextSite] at h ⊢
            by_cases hlast : j.1 + 1 = L
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · simp only [h, ↓reduceIte]; ext; dsimp [nextSite] at h ⊢
            by_cases hlast : j.1 + 1 = L
            · rw [hlast, Nat.mod_self] at h; exact absurd rfl h
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
        right_inv := fun j => by
          ext; dsimp [nextSite]
          by_cases h : j.1 = 0
          · simp [h, show L - 1 + 1 = L by omega]
          · simp [h, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2] }
    have hrot : ∑ j : Fin L, (singleSite4 L (nextSite hL j) V_rung_mat).map Complex.ofReal =
        ∑ j : Fin L, (singleSite4 L j V_rung_mat).map Complex.ofReal :=
      Fintype.sum_equiv eNext _ _ (fun _ => rfl)
    rw [hrot, ← add_smul, show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by ring, one_smul]

/-- Transport any real `S^z`-basis Rayleigh witness directly into a real Cartesian `H_RP_ladder` witness! -/
theorem real_rayleigh_of_sz_rayleigh {L : ℕ} (hL : 3 ≤ L) (Jp Jl a : ℝ)
    (ψ : LadderCfg L → ℝ) (hψ_pos : 0 < dotProduct ψ ψ)
    (hψ_le : dotProduct ψ ((H_RP_sz_ring L hL Jp Jl).mulVec ψ) + (a * (L : ℝ)) * dotProduct ψ ψ ≤ 0) :
    ∃ φ : LadderCfg L → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder L hL Jp Jl rotI).mulVec φ) + (a * (L : ℝ)) * dotProduct φ φ ≤ 0 := by
  let ψC : LadderCfg L → ℂ := fun σ => (ψ σ : ℂ)
  let w : LadderCfg L → ℂ := (W_ring L)ᴴ.mulVec ψC
  have hw_norm : ∑ i : LadderCfg L, ((w i).re ^ 2 + (w i).im ^ 2) = dotProduct ψ ψ := by
    have hC : dotProduct (star w) w = ((dotProduct ψ ψ : ℝ) : ℂ) := by
      have hstar : star w = ψC ᵥ* W_ring L := by
        ext i; simp only [w, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star, ψC]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hstar]; dsimp only [w]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, W_ring_unitary_right, Matrix.vecMul_one]
      simp [dotProduct, ψC]
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  let Htot : Matrix (LadderCfg L) (LadderCfg L) ℝ := H_RP_ladder L hL Jp Jl rotI + (a * (L : ℝ)) • 1
  have hw_le : (dotProduct (star w) ((Htot.map Complex.ofReal).mulVec w)).re ≤ 0 := by
    have hHmap : Htot.map Complex.ofReal =
        (H_RP_ladder L hL Jp Jl rotI).map Complex.ofReal + ((a * (L : ℝ) : ℝ) : ℂ) • 1 := by
      ext σ τ; simp [Htot, Matrix.one_apply]; split_ifs <;> simp
    have hquadC : dotProduct (star w) ((Htot.map Complex.ofReal).mulVec w) =
        ((dotProduct ψ ((H_RP_sz_ring L hL Jp Jl).mulVec ψ) + (a * (L : ℝ)) * dotProduct ψ ψ : ℝ) : ℂ) := by
      have hstar : star w = ψC ᵥ* W_ring L := by
        ext i; simp only [w, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star, ψC]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      have hconj : W_ring L * Htot.map Complex.ofReal * (W_ring L)ᴴ =
          (H_RP_sz_ring L hL Jp Jl).map Complex.ofReal + ((a * (L : ℝ) : ℝ) : ℂ) • 1 := by
        rw [hHmap, ← W_ring_conj_H_RP_sz hL Jp Jl]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          W_ring_unitary_right]
        simp only [← Matrix.mul_assoc, W_ring_unitary_right, Matrix.one_mul]
        simp only [Matrix.mul_assoc, W_ring_unitary_right, Matrix.mul_one]
      rw [hstar]; dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
        hconj, ← Matrix.dotProduct_mulVec]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      simp [dotProduct, Matrix.mulVec, ψC]
    rw [hquadC, Complex.ofReal_re]; exact hψ_le
  rcases real_rayleigh_of_complex_rayleigh Htot w (by rw [hw_norm]; exact hψ_pos) hw_le with ⟨φ, hφ_pos, hφ_le⟩
  refine ⟨φ, hφ_pos, ?_⟩
  simpa [Htot, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] using hφ_le

/-! ## Section 4: PSD Spectral Transfer (`T_2 → T_2'`) & Frobenius Spectral Envelope -/

/-- Exact 5-line Cauchy–Schwarz spectral transfer from `T_2 = E Eᵀ` to `T_2' = Eᵀ E`:
if `x ⊥ v₀ ⇒ xᵀ T_2 x ≤ lam2 * ‖x‖^2`, then `y ⊥ (Eᵀ v₀) ⇒ yᵀ T_2' y ≤ lam2 * ‖y‖^2`! -/
theorem T2p_sub_le_of_T2_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) (v₀ : ι → ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2)
    (hT2 : ∀ x : ι → ℝ, dotProduct v₀ x = 0 → dotProduct x ((E * Eᵀ).mulVec x) ≤ lam2 * dotProduct x x) :
    ∀ y : ι → ℝ, dotProduct (Eᵀ.mulVec v₀) y = 0 →
      dotProduct y ((Eᵀ * E).mulVec y) ≤ lam2 * dotProduct y y := by
  intro y hy_orth
  let x : ι → ℝ := E.mulVec y
  have hx_orth : dotProduct v₀ x = 0 := by
    dsimp [x]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; exact hy_orth
  have hx_norm : dotProduct x x = dotProduct y ((Eᵀ * E).mulVec y) := by
    dsimp [x]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have hbound : dotProduct (Eᵀ.mulVec x) (Eᵀ.mulVec x) ≤ lam2 * dotProduct y ((Eᵀ * E).mulVec y) := by
    have h1 := hT2 x hx_orth
    rw [hx_norm] at h1
    have h2 : dotProduct x ((E * Eᵀ).mulVec x) = dotProduct (Eᵀ.mulVec x) (Eᵀ.mulVec x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    linarith
  have hcs : (dotProduct y ((Eᵀ * E).mulVec y)) ^ 2 ≤ dotProduct y y * dotProduct (Eᵀ.mulVec x) (Eᵀ.mulVec x) := by
    have heq : dotProduct y ((Eᵀ * E).mulVec y) = dotProduct y (Eᵀ.mulVec x) := by
      dsimp [x]; rw [Matrix.mulVec_mulVec]
    rw [heq]; simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (Eᵀ.mulVec x)
  have hnn : 0 ≤ dotProduct y ((Eᵀ * E).mulVec y) := by
    rw [← hx_norm]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases h0 : dotProduct y ((Eᵀ * E).mulVec y) = 0
  · rw [h0]; exact mul_nonneg hlam2 (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · have hpos : 0 < dotProduct y ((Eᵀ * E).mulVec y) := lt_of_le_of_ne hnn (Ne.symm h0)
    have hsq : (dotProduct y ((Eᵀ * E).mulVec y)) ^ 2 ≤ (lam2 * dotProduct y y) * dotProduct y ((Eᵀ * E).mulVec y) := by
      have hyn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith
    nlinarith

/-- Symmetric `T_2 = E Eᵀ` and `T_2' = Eᵀ E` share identical top Rayleigh quotient `λ_1`. -/
lemma quad_T2_le_of_T2p_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hT2p : ∀ y : ι → ℝ, dotProduct y ((Eᵀ * E).mulVec y) ≤ M * dotProduct y y) :
    ∀ x : ι → ℝ, dotProduct x ((E * Eᵀ).mulVec x) ≤ M * dotProduct x x := by
  intro x
  let y : ι → ℝ := Eᵀ.mulVec x
  have hy_norm : dotProduct y y = dotProduct x ((E * Eᵀ).mulVec x) := by
    dsimp [y]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm]
  have hcs : (dotProduct x ((E * Eᵀ).mulVec x)) ^ 2 ≤ dotProduct x x * dotProduct (E.mulVec y) (E.mulVec y) := by
    have heq : dotProduct x ((E * Eᵀ).mulVec x) = dotProduct x (E.mulVec y) := by
      dsimp [y]; rw [Matrix.mulVec_mulVec]
    rw [heq]; simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (E.mulVec y)
  have hbound : dotProduct (E.mulVec y) (E.mulVec y) ≤ M * dotProduct x ((E * Eᵀ).mulVec x) := by
    have h1 := hT2p y
    have h2 : dotProduct y ((Eᵀ * E).mulVec y) = dotProduct (E.mulVec y) (E.mulVec y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hy_norm, h2] at h1; exact h1
  have hnn : 0 ≤ dotProduct x ((E * Eᵀ).mulVec x) := by
    rw [← hy_norm]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases h0 : dotProduct x ((E * Eᵀ).mulVec x) = 0
  · rw [h0]; exact mul_nonneg hM (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · have hpos : 0 < dotProduct x ((E * Eᵀ).mulVec x) := lt_of_le_of_ne hnn (Ne.symm h0)
    have hxn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith

/-- `O(χ^3)` Frobenius bilinear operator-norm bound:
`|xᵀ (∑_{p,q} h_{p,q} M_p ⊗ M_q) y| ≤ √(∑_{p,q} h_{p,q}^2) · (∑_p ‖M_p‖_F^2) · √(xᵀ x) · √(yᵀ y)`. -/
theorem bilin_kron_sum_le_frobenius {χ : ℕ} {α : Type*} [Fintype α]
    (M : α → Matrix (Fin χ) (Fin χ) ℝ) (h : Matrix α α ℝ)
    {hF_hi : ℝ} (hhF_nn : 0 ≤ hF_hi)
    (hhF : ∑ p : α, ∑ q : α, (h p q) ^ 2 ≤ hF_hi ^ 2)
    (x y : Fin χ × Fin χ → ℝ) :
    |dotProduct x ((Matrix.of fun r s => ∑ p : α, ∑ q : α, h p q * M p r.1 s.1 * M q r.2 s.2).mulVec y)| ≤
      hF_hi * (∑ p : α, ∑ a : Fin χ, ∑ b : Fin χ, (M p a b) ^ 2) *
        Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  let F : ℝ := ∑ p : α, ∑ a : Fin χ, ∑ b : Fin χ, (M p a b) ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hyy : 0 ≤ dotProduct y y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hexp : dotProduct x ((Matrix.of fun r s => ∑ p : α, ∑ q : α, h p q * M p r.1 s.1 * M q r.2 s.2).mulVec y) =
      ∑ p : α, ∑ q : α, h p q *
        (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M p r.1 s.1 * M q r.2 s.2) * (x r * y s)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    calc ∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, ∑ p : α, ∑ q : α,
            x r * (h p q * M p r.1 s.1 * M q r.2 s.2 * y s)
        = ∑ r : Fin χ × Fin χ, ∑ p : α, ∑ s : Fin χ × Fin χ, ∑ q : α,
            x r * (h p q * M p r.1 s.1 * M q r.2 s.2 * y s) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ p : α, ∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, ∑ q : α,
            x r * (h p q * M p r.1 s.1 * M q r.2 s.2 * y s) := Finset.sum_comm
      _ = ∑ p : α, ∑ r : Fin χ × Fin χ, ∑ q : α, ∑ s : Fin χ × Fin χ,
            x r * (h p q * M p r.1 s.1 * M q r.2 s.2 * y s) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ p : α, ∑ q : α, ∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ,
            x r * (h p q * M p r.1 s.1 * M q r.2 s.2 * y s) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hterm_sq : ∀ p q : α,
      (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M p r.1 s.1 * M q r.2 s.2) * (x r * y s)) ^ 2 ≤
        (∑ a : Fin χ, ∑ b : Fin χ, (M p a b) ^ 2) * (∑ c : Fin χ, ∑ d : Fin χ, (M q c d) ^ 2) *
          dotProduct x x * dotProduct y y := fun p q => by
    have hpair : (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M p r.1 s.1 * M q r.2 s.2) * (x r * y s)) =
        ∑ rs : (Fin χ × Fin χ) × (Fin χ × Fin χ), (M p rs.1.1 rs.2.1 * M q rs.1.2 rs.2.2) * (x rs.1 * y rs.2) :=
      (Fintype.sum_prod_type (fun rs : (Fin χ × Fin χ) × (Fin χ × Fin χ) =>
        (M p rs.1.1 rs.2.1 * M q rs.1.2 rs.2.2) * (x rs.1 * y rs.2))).symm
    rw [hpair]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun rs : (Fin χ × Fin χ) × (Fin χ × Fin χ) => M p rs.1.1 rs.2.1 * M q rs.1.2 rs.2.2)
      (fun rs : (Fin χ × Fin χ) × (Fin χ × Fin χ) => x rs.1 * y rs.2)
    have h1 : ∑ rs : (Fin χ × Fin χ) × (Fin χ × Fin χ), (M p rs.1.1 rs.2.1 * M q rs.1.2 rs.2.2) ^ 2 =
        (∑ a : Fin χ, ∑ b : Fin χ, (M p a b) ^ 2) * (∑ c : Fin χ, ∑ d : Fin χ, (M q c d) ^ 2) := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_pow]
      calc ∑ a : Fin χ, ∑ c : Fin χ, ∑ b : Fin χ, ∑ d : Fin χ, (M p a b) ^ 2 * (M q c d) ^ 2
          = ∑ a : Fin χ, ∑ b : Fin χ, ∑ c : Fin χ, ∑ d : Fin χ, (M p a b) ^ 2 * (M q c d) ^ 2 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = (∑ a : Fin χ, ∑ b : Fin χ, (M p a b) ^ 2) * (∑ c : Fin χ, ∑ d : Fin χ, (M q c d) ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    have h2 : ∑ rs : (Fin χ × Fin χ) × (Fin χ × Fin χ), (x rs.1 * y rs.2) ^ 2 =
        dotProduct x x * dotProduct y y := by
      rw [Fintype.sum_prod_type]; simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      simp [dotProduct, sq]
    rw [h1, h2] at hcs; linarith
  have hsq : (dotProduct x ((Matrix.of fun r s => ∑ p : α, ∑ q : α, h p q * M p r.1 s.1 * M q r.2 s.2).mulVec y)) ^ 2 ≤
      (hF_hi * F * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 := by
    have hpair : (∑ p : α, ∑ q : α, h p q *
          (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M p r.1 s.1 * M q r.2 s.2) * (x r * y s))) =
        ∑ pq : α × α, h pq.1 pq.2 *
          (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M pq.1 r.1 s.1 * M pq.2 r.2 s.2) * (x r * y s)) :=
      (Fintype.sum_prod_type (fun pq : α × α => h pq.1 pq.2 *
        (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M pq.1 r.1 s.1 * M pq.2 r.2 s.2) * (x r * y s)))).symm
    rw [hexp, hpair]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun pq : α × α => h pq.1 pq.2)
      (fun pq : α × α => ∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M pq.1 r.1 s.1 * M pq.2 r.2 s.2) * (x r * y s))
    have hsum1 : ∑ pq : α × α, (h pq.1 pq.2) ^ 2 ≤ hF_hi ^ 2 := by
      rw [Fintype.sum_prod_type]; exact hhF
    have hsum2 : ∑ pq : α × α,
        (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M pq.1 r.1 s.1 * M pq.2 r.2 s.2) * (x r * y s)) ^ 2 ≤
        F ^ 2 * dotProduct x x * dotProduct y y := by
      rw [Fintype.sum_prod_type]
      calc ∑ p : α, ∑ q : α,
            (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M p r.1 s.1 * M q r.2 s.2) * (x r * y s)) ^ 2
          ≤ ∑ p : α, ∑ q : α,
              (∑ a : Fin χ, ∑ b : Fin χ, (M p a b) ^ 2) * (∑ c : Fin χ, ∑ d : Fin χ, (M q c d) ^ 2) *
                dotProduct x x * dotProduct y y :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm_sq p q
        _ = F ^ 2 * dotProduct x x * dotProduct y y := by
            dsimp [F]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hsum2_nn : 0 ≤ ∑ pq : α × α,
        (∑ r : Fin χ × Fin χ, ∑ s : Fin χ × Fin χ, (M pq.1 r.1 s.1 * M pq.2 r.2 s.2) * (x r * y s)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrhs_eq : (hF_hi * F * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 =
        hF_hi ^ 2 * (F ^ 2 * dotProduct x x * dotProduct y y) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hxx, Real.sq_sqrt hyy]; ring
    rw [hrhs_eq]
    exact hcs.trans (mul_le_mul hsum1 hsum2 hsum2_nn (sq_nonneg hF_hi))
  have hrhs_nn : 0 ≤ hF_hi * F * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by positivity
  exact abs_le_of_sq_le_sq hsq hrhs_nn

set_option maxHeartbeats 600000 in
/-- **Master PSD Transfer-Matrix Spectral Envelope Theorem (ZERO `r_neg`!):**
For ANY real symmetric PSD matrix `T` with `λ_1 ≥ μ > lam2_hi = q * μ_min ≥ 0` (`0 ≤ q < 1`),
rank-1 orthogonal cap `∀ x ⊥ w, xᵀ T x ≤ lam2_hi * ‖x‖^2`, trial vector `v` with residual
`‖T v - μ v‖^2 ≤ η^2 * (vᵀ v) * (μ - lam2_hi)^2`, and ANY matrix `B` with bilinear bound
`|xᵀ B y| ≤ M_B * √(xᵀ x) * √(yᵀ y)`:
for EVERY `m ≥ m₀ ≥ 2` and the unique top eigenvalue `λ₁ ≥ μ`:
  `Tr(B * T^(m-1)) / λ₁^(m-1) ≤ (vᵀ B v)/(vᵀ v) + 2*(η + η^2)*M_B + q^(m₀-2)*((Tr T - μ_min)/μ_min)*M_B`. -/
theorem psd_trace_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (T B : Matrix ι ι ℝ) (hT_herm : T.IsHermitian)
    (hT_psd : ∀ x : ι → ℝ, 0 ≤ dotProduct x (T.mulVec x))
    (w v : ι → ℝ) {μ μ_min lam2_hi q η M_B : ℝ}
    (hμ_min_pos : 0 < μ_min) (hμ_ge : μ_min ≤ μ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hlam2_eq : lam2_hi = q * μ_min)
    (hcap : ∀ x : ι → ℝ, dotProduct w x = 0 → dotProduct x (T.mulVec x) ≤ lam2_hi * dotProduct x x)
    (hv_pos : 0 < dotProduct v v)
    (hμ_eq : dotProduct v (T.mulVec v) = μ * dotProduct v v)
    (hη0 : 0 ≤ η)
    (hres : dotProduct (T.mulVec v - μ • v) (T.mulVec v - μ • v) ≤ η ^ 2 * dotProduct v v * (μ - lam2_hi) ^ 2)
    (hMB0 : 0 ≤ M_B)
    (hB_bound : ∀ x y : ι → ℝ, |dotProduct x (B.mulVec y)| ≤ M_B * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y))
    {m₀ m : ℕ} (hm₀ : 2 ≤ m₀) (hm : m₀ ≤ m) :
    ∃ lam1 : ℝ, μ ≤ lam1 ∧
      (∀ i : ι, hT_herm.eigenvalues i ≤ lam1) ∧
      (∃ i₁ : ι, hT_herm.eigenvalues i₁ = lam1) ∧
      Matrix.trace (B * T ^ (m - 1)) / lam1 ^ (m - 1) ≤
        dotProduct v (B.mulVec v) / dotProduct v v +
        2 * (η + η ^ 2) * M_B +
        q ^ (m₀ - 2) * ((Matrix.trace T - μ_min) / μ_min) * M_B := by
  have hlam2_lt_μ : lam2_hi < μ := by nlinarith
  have hlam2_nn : 0 ≤ lam2_hi := by rw [hlam2_eq]; positivity
  -- Orthonormal eigenbasis `u i` of `T` with eigenvalues `lam i = hT_herm.eigenvalues i`
  let U := (hT_herm.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam := hT_herm.eigenvalues
  let u : ι → (ι → ℝ) := fun i j => U j i
  have hU_orth : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hT_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_orthR : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hT_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : T = U * Matrix.diagonal lam * Uᵀ := by
    have h := hT_herm.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hu_orth : ∀ i j : ι, dotProduct (u i) (u j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hU_orth i) j
    simpa [dotProduct, u, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hu_eig : ∀ i : ι, T.mulVec (u i) = lam i • u i := fun i => by
    ext k
    have h1 : T * U = U * Matrix.diagonal lam := by
      rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU_orth, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 k) i
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at h2
    simpa [Matrix.mulVec, dotProduct, u, Pi.smul_apply, smul_eq_mul, mul_comm] using h2
  have hlam_nn : ∀ i : ι, 0 ≤ lam i := fun i => by
    have h1 := hT_psd (u i)
    rw [hu_eig i, dotProduct_smul, hu_orth i i, if_pos rfl, smul_eq_mul, mul_one] at h1; exact h1
  -- Pick maximum eigenvalue index `i₁`
  rcases Finset.exists_max_image Finset.univ lam Finset.univ_nonempty with ⟨i₁, _, hi₁_max⟩
  let lam1 : ℝ := lam i₁
  -- Express any vector `x` in eigenbasis: `c x i := u i ⬝ᵥ x`
  let coeff : (ι → ℝ) → ι → ℝ := fun x i => dotProduct (u i) x
  have hrecon : ∀ x : ι → ℝ, x = ∑ i : ι, coeff x i • u i := fun x => by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, dotProduct, u]
    have h1 : (U * Uᵀ).mulVec x = x := by rw [hU_orthR, Matrix.one_mulVec]
    have hUUT : ∀ k j : ι, (U * Uᵀ) k j = ∑ i : ι, U k i * U j i := fun k j => by
      rw [Matrix.mul_apply]; rfl
    have h2 : ∑ j : ι, (∑ i : ι, U k i * U j i) * x j = x k := by
      have h2' := congrFun h1 k
      rw [Matrix.mulVec, dotProduct] at h2'
      rw [Finset.sum_congr rfl fun j _ => congrArg (· * x j) (hUUT k j)] at h2'
      exact h2'
    symm
    calc ∑ i : ι, (∑ j : ι, U j i * x j) * U k i
        = ∑ i : ι, ∑ j : ι, (U k i * U j i) * x j :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : ι, ∑ i : ι, (U k i * U j i) * x j := Finset.sum_comm
      _ = ∑ j : ι, (∑ i : ι, U k i * U j i) * x j :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = x k := h2
  have hparseval : ∀ x : ι → ℝ, dotProduct x x = ∑ i : ι, (coeff x i) ^ 2 := fun x => by
    have h1 : dotProduct (Uᵀ.mulVec x) (Uᵀ.mulVec x) = dotProduct x x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU_orthR, Matrix.one_mulVec]
    have hcoord : ∀ i : ι, Uᵀ.mulVec x i = coeff x i := fun i => by
      simp only [Matrix.mulVec, dotProduct, coeff, u, Matrix.transpose_apply]
    rw [← h1]
    simp only [dotProduct, hcoord, sq]
  have hquad_eig : ∀ x : ι → ℝ, dotProduct x (T.mulVec x) = ∑ i : ι, lam i * (coeff x i) ^ 2 := fun x => by
    have h1 : T.mulVec x = ∑ i : ι, (lam i * coeff x i) • u i := by
      conv_lhs => rw [hrecon x]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, hu_eig i, smul_smul]; ring_nf
    rw [h1]
    conv_lhs => arg 1; rw [hrecon x]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [smul_dotProduct, dotProduct_smul, hu_orth i i, if_pos rfl]; simp [sq]; ring
    · intro j _ hji; rw [smul_dotProduct, dotProduct_smul, hu_orth i j, if_neg (Ne.symm hji)]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Show `μ ≤ lam1`
  have hμ_le_lam1 : μ ≤ lam1 := by
    have h1 : μ * dotProduct v v = ∑ i : ι, lam i * (coeff v i) ^ 2 := by rw [← hμ_eq, hquad_eig]
    have h2 : ∑ i : ι, lam i * (coeff v i) ^ 2 ≤ lam1 * ∑ i : ι, (coeff v i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₁_max i (Finset.mem_univ i)) (sq_nonneg _)
    rw [← hparseval v] at h2; nlinarith
  have hlam1_pos : 0 < lam1 := lt_of_lt_of_le (lt_of_lt_of_le hμ_min_pos hμ_ge) hμ_le_lam1
  -- Courant–Fischer: EVERY `i ≠ i₁` satisfies `lam i ≤ lam2_hi`!
  have hsub_le : ∀ i : ι, i ≠ i₁ → lam i ≤ lam2_hi := by
    intro i hi
    by_contra hgt; push_neg at hgt
    let a1 := dotProduct w (u i₁)
    let a2 := dotProduct w (u i)
    let x : ι → ℝ := a2 • u i₁ - a1 • u i
    have hx_orth : dotProduct w x = 0 := by
      dsimp [x]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul]; dsimp [a1, a2]; ring
    have hx_norm : dotProduct x x = a2 ^ 2 + a1 ^ 2 := by
      dsimp [x]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        hu_orth i₁ i₁, hu_orth i i, hu_orth i₁ i, hu_orth i i₁, if_pos rfl, if_pos rfl,
        if_neg hi.symm, if_neg hi]
      simp [sq]
    have hx_quad : dotProduct x (T.mulVec x) = lam i₁ * a2 ^ 2 + lam i * a1 ^ 2 := by
      dsimp [x]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu_eig i₁, hu_eig i]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hu_orth i₁ i₁, hu_orth i i, hu_orth i₁ i, hu_orth i i₁, if_pos rfl, if_pos rfl,
        if_neg hi.symm, if_neg hi]
      simp [sq]; ring
    have hle := hcap x hx_orth
    rw [hx_norm, hx_quad] at hle
    have h1 : lam2_hi < lam i₁ := lt_of_lt_of_le hlam2_lt_μ hμ_le_lam1
    by_cases hzero : a1 = 0 ∧ a2 = 0
    · have hu_orth_w : dotProduct w (u i) = 0 := hzero.2
      have hcap_i := hcap (u i) hu_orth_w
      rw [hu_eig i, dotProduct_smul, hu_orth i i, if_pos rfl, smul_eq_mul, mul_one, mul_one] at hcap_i
      linarith
    · rcases not_and_or.mp hzero with ha1 | ha2
      · have hpos1 : 0 < a1 ^ 2 := sq_pos_of_ne_zero ha1
        nlinarith [sq_nonneg a2]
      · have hpos2 : 0 < a2 ^ 2 := sq_pos_of_ne_zero ha2
        nlinarith [sq_nonneg a1]
  -- Exact trace formula: `Tr(B * T^(m-1)) = ∑ i, lam i^(m-1) * (u i ⬝ᵥ B *ᵥ u i)`!
  have htr_B : Matrix.trace (B * T ^ (m - 1)) = ∑ i : ι, lam i ^ (m - 1) * dotProduct (u i) (B.mulVec (u i)) := by
    have hTpow : T ^ (m - 1) = U * Matrix.diagonal (fun i => lam i ^ (m - 1)) * Uᵀ := by
      have hpow : ∀ k : ℕ, T ^ k = U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ := by
        intro k; induction k with
        | zero => simp [hU_orthR]
        | succ k ih =>
          rw [pow_succ, ih, hspec]
          calc U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)
              = U * Matrix.diagonal (fun i => lam i ^ k) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
                simp [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal (fun i => lam i ^ k) * Matrix.diagonal lam) * Uᵀ := by
                rw [hU_orth, Matrix.mul_one]; simp [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                have hfun : (fun i : ι => lam i ^ k * lam i) = (fun i : ι => lam i ^ (k + 1)) :=
                  funext fun i => (pow_succ (lam i) k).symm
                rw [hfun]
      exact hpow (m - 1)
    have hUD : ∀ k i : ι, (U * Matrix.diagonal (fun t => lam t ^ (m - 1))) k i = U k i * lam i ^ (m - 1) :=
      fun k i => by rw [Matrix.mul_diagonal]
    rw [hTpow, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    calc ∑ j : ι, Uᵀ i j * (B * (U * Matrix.diagonal fun t => lam t ^ (m - 1))) j i
        = ∑ j : ι, ∑ k : ι, U j i * (B j k * (U k i * lam i ^ (m - 1))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [hUD, Matrix.transpose_apply]
      _ = lam i ^ (m - 1) * dotProduct (u i) (B.mulVec (u i)) := by
            simp only [dotProduct, Matrix.mulVec, u, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  -- Davis–Kahan overlap bound on unit vector `v̂ = (1 / √(v ⬝ᵥ v)) • v`:
  let sgn : ℝ := if 0 ≤ coeff v i₁ then 1 else -1
  let w₁ : ι → ℝ := sgn • u i₁
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hw₁_norm : dotProduct w₁ w₁ = 1 := by
    dsimp [w₁]; rw [smul_dotProduct, dotProduct_smul, hu_orth i₁ i₁, if_pos rfl, smul_eq_mul, smul_eq_mul]; nlinarith
  have hw₁_B : dotProduct w₁ (B.mulVec w₁) = dotProduct (u i₁) (B.mulVec (u i₁)) := by
    dsimp [w₁]; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc sgn * (sgn * dotProduct (u i₁) (B.mulVec (u i₁)))
        = sgn ^ 2 * dotProduct (u i₁) (B.mulVec (u i₁)) := by ring
      _ = dotProduct (u i₁) (B.mulVec (u i₁)) := by rw [hsgn2, one_mul]
  let nv := Real.sqrt (dotProduct v v)
  have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hv_pos
  let vhat : ι → ℝ := nv⁻¹ • v
  let c_v : ℝ := |coeff v i₁| / nv
  let v_perp : ι → ℝ := vhat - c_v • w₁
  have hc_v_nn : 0 ≤ c_v := div_nonneg (abs_nonneg _) hnv_pos.le
  have hc_v_le1 : c_v ≤ 1 := by
    rw [div_le_one hnv_pos]
    have hsq1 : (coeff v i₁) ^ 2 ≤ dotProduct v v := by
      rw [hparseval v]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (coeff v i)) (Finset.mem_univ i₁)
    rw [← sq_abs] at hsq1
    exact Real.le_sqrt_of_sq_le hsq1
  have hv_perp_norm : dotProduct v_perp v_perp = (∑ i ∈ Finset.univ.erase i₁, (coeff v i) ^ 2) / dotProduct v v := by
    have hdot_vhat_w1 : dotProduct vhat w₁ = c_v := by
      change dotProduct (nv⁻¹ • v) (sgn • u i₁) = |coeff v i₁| / nv
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm]
      change nv⁻¹ * ((if 0 ≤ coeff v i₁ then 1 else -1) * coeff v i₁) = |coeff v i₁| / nv
      split_ifs with h
      · rw [abs_of_nonneg h]; field_simp [hnv_pos.ne']
      · rw [abs_of_neg (not_le.mp h)]; field_simp [hnv_pos.ne']
    have hdot_w1_vhat : dotProduct w₁ vhat = c_v := by rw [dotProduct_comm, hdot_vhat_w1]
    have hvhat_norm : dotProduct vhat vhat = 1 := by
      dsimp [vhat]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsq : nv * nv = dotProduct v v := Real.mul_self_sqrt hv_pos.le
      field_simp [hnv_pos.ne']; linarith
    dsimp [v_perp]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hvhat_norm, dotProduct_smul c_v,
      smul_dotProduct c_v, smul_dotProduct c_v, dotProduct_smul c_v,
      hw₁_norm, hdot_vhat_w1, hdot_w1_vhat]
    simp only [smul_eq_mul]
    have hsum_split : dotProduct v v - (coeff v i₁) ^ 2 = ∑ i ∈ Finset.univ.erase i₁, (coeff v i) ^ 2 := by
      rw [hparseval v, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]; ring
    have hsq : nv * nv = dotProduct v v := Real.mul_self_sqrt hv_pos.le
    have habs : |coeff v i₁| * |coeff v i₁| = (coeff v i₁) ^ 2 := by rw [← sq, sq_abs]
    dsimp [c_v]
    field_simp [hnv_pos.ne', hv_pos.ne']
    nlinarith only [hsq, habs, hsum_split]
  -- Residual expansion in eigenbasis gives `‖v_perp‖^2 ≤ η^2`!
  have hv_perp_le_η : Real.sqrt (dotProduct v_perp v_perp) ≤ η := by
    have hres_eig : dotProduct (T.mulVec v - μ • v) (T.mulVec v - μ • v) =
        ∑ i : ι, (lam i - μ) ^ 2 * (coeff v i) ^ 2 := by
      rw [hparseval (T.mulVec v - μ • v)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc_res : coeff (T.mulVec v - μ • v) i = (lam i - μ) * coeff v i := by
        dsimp [coeff]
        rw [dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          show Tᵀ = T by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hT_herm,
          hu_eig i, smul_dotProduct]; ring
      rw [hc_res, mul_pow]
    have htail_le : (μ - lam2_hi) ^ 2 * ∑ i ∈ Finset.univ.erase i₁, (coeff v i) ^ 2 ≤
        dotProduct (T.mulVec v - μ • v) (T.mulVec v - μ • v) := by
      rw [hres_eig, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
      have h0 : 0 ≤ (lam i₁ - μ) ^ 2 * (coeff v i₁) ^ 2 := by positivity
      have hsum : ∑ i ∈ Finset.univ.erase i₁, (μ - lam2_hi) ^ 2 * (coeff v i) ^ 2 ≤
          ∑ i ∈ Finset.univ.erase i₁, (lam i - μ) ^ 2 * (coeff v i) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hli : lam i ≤ lam2_hi := hsub_le i (Finset.mem_erase.mp hi).1
        have hsq_le : (μ - lam2_hi) ^ 2 ≤ (lam i - μ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      linarith
    have hsq_le : dotProduct v_perp v_perp ≤ η ^ 2 := by
      rw [hv_perp_norm, div_le_iff₀ hv_pos]
      have hgap_pos : 0 < (μ - lam2_hi) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨hη0, hsq_le⟩
  -- Top-mode expectation difference `u_{i₁}ᵀ B u_{i₁} - vᵀ B v / vᵀ v ≤ 2*(η + η^2)*M_B`
  have htop_diff : dotProduct (u i₁) (B.mulVec (u i₁)) ≤
      dotProduct v (B.mulVec v) / dotProduct v v + 2 * (η + η ^ 2) * M_B := by
    have hvhat_B : dotProduct vhat (B.mulVec vhat) = dotProduct v (B.mulVec v) / dotProduct v v := by
      dsimp [vhat]; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsq : nv ^ 2 = dotProduct v v := Real.sq_sqrt hv_pos.le
      field_simp [hnv_pos.ne', hv_pos.ne']; rw [hsq]; ring
    have hvhat_eq : vhat = c_v • w₁ + v_perp := by dsimp [v_perp]; abel
    have hdiff_eq : dotProduct w₁ (B.mulVec w₁) - dotProduct vhat (B.mulVec vhat) =
        (1 - c_v ^ 2) * dotProduct w₁ (B.mulVec w₁) -
        c_v * dotProduct w₁ (B.mulVec v_perp) -
        c_v * dotProduct v_perp (B.mulVec w₁) -
        dotProduct v_perp (B.mulVec v_perp) := by
      have hexp : ∀ (a : ℝ) (p q : ι → ℝ),
          dotProduct (a • p + q) (B.mulVec (a • p + q)) =
            a ^ 2 * dotProduct p (B.mulVec p) + a * dotProduct p (B.mulVec q) +
            a * dotProduct q (B.mulVec p) + dotProduct q (B.mulVec q) := fun a p q => by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul]; ring
      rw [hvhat_eq, hexp c_v w₁ v_perp]; ring
    have h1mc : 1 - c_v ^ 2 = dotProduct v_perp v_perp := by
      rw [hv_perp_norm]; dsimp [c_v]; rw [div_pow, sq_abs, Real.sq_sqrt hv_pos.le]
      have hsum_split : dotProduct v v - (coeff v i₁) ^ 2 = ∑ i ∈ Finset.univ.erase i₁, (coeff v i) ^ 2 := by
        rw [hparseval v, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]; ring
      field_simp [hv_pos.ne']; linarith
    have hnn_p : 0 ≤ dotProduct v_perp v_perp := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hvp_le : dotProduct v_perp v_perp ≤ η ^ 2 := by
      have hsq_p := Real.sq_sqrt hnn_p
      have hsqrt_nn := Real.sqrt_nonneg (dotProduct v_perp v_perp)
      nlinarith only [hv_perp_le_η, hsqrt_nn, hsq_p]
    have hb1 : dotProduct w₁ (B.mulVec w₁) ≤ M_B := by
      have := (abs_le.mp (hB_bound w₁ w₁)).2; rw [hw₁_norm, Real.sqrt_one, mul_one, mul_one] at this; exact this
    have hb2 : -(M_B * η) ≤ dotProduct w₁ (B.mulVec v_perp) := by
      have := (abs_le.mp (hB_bound w₁ v_perp)).1; rw [hw₁_norm, Real.sqrt_one, mul_one] at this
      have h2 := mul_le_mul_of_nonneg_left hv_perp_le_η hMB0
      linarith only [this, h2]
    have hb3 : -(M_B * η) ≤ dotProduct v_perp (B.mulVec w₁) := by
      have := (abs_le.mp (hB_bound v_perp w₁)).1; rw [hw₁_norm, Real.sqrt_one, mul_one] at this
      have h3 := mul_le_mul_of_nonneg_left hv_perp_le_η hMB0
      linarith only [this, h3]
    have hb4 : -(M_B * η ^ 2) ≤ dotProduct v_perp (B.mulVec v_perp) := by
      have := (abs_le.mp (hB_bound v_perp v_perp)).1
      rw [mul_assoc, Real.mul_self_sqrt hnn_p] at this
      have h4 := mul_le_mul_of_nonneg_left hvp_le hMB0
      linarith only [this, h4]
    have ht1 : (1 - c_v ^ 2) * dotProduct w₁ (B.mulVec w₁) ≤ η ^ 2 * M_B := by
      rw [h1mc]
      exact (mul_le_mul_of_nonneg_left hb1 hnn_p).trans (mul_le_mul_of_nonneg_right hvp_le hMB0)
    have ht2 : -(c_v * dotProduct w₁ (B.mulVec v_perp)) ≤ M_B * η := by
      have h1 : -(c_v * dotProduct w₁ (B.mulVec v_perp)) ≤ c_v * (M_B * η) := by nlinarith only [hb2, hc_v_nn]
      have h2 : c_v * (M_B * η) ≤ 1 * (M_B * η) := mul_le_mul_of_nonneg_right hc_v_le1 (mul_nonneg hMB0 hη0)
      linarith only [h1, h2]
    have ht3 : -(c_v * dotProduct v_perp (B.mulVec w₁)) ≤ M_B * η := by
      have h1 : -(c_v * dotProduct v_perp (B.mulVec w₁)) ≤ c_v * (M_B * η) := by nlinarith only [hb3, hc_v_nn]
      have h2 : c_v * (M_B * η) ≤ 1 * (M_B * η) := mul_le_mul_of_nonneg_right hc_v_le1 (mul_nonneg hMB0 hη0)
      linarith only [h1, h2]
    rw [← hw₁_B, ← hvhat_B]
    linarith only [hdiff_eq, ht1, ht2, ht3, hb4]
  -- PSD Trace-Tail Bound for ALL `i ≠ i₁`:
  have htr_T : Matrix.trace T = ∑ i : ι, lam i := by
    rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_orth, Matrix.one_mul, Matrix.trace_diagonal]
  have htail_sum : ∑ i ∈ Finset.univ.erase i₁, lam i ≤ Matrix.trace T - μ_min := by
    have h1 : Matrix.trace T = lam1 + ∑ i ∈ Finset.univ.erase i₁, lam i := by
      rw [htr_T, ← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₁)]
    linarith
  have htail_bound : (∑ i ∈ Finset.univ.erase i₁, lam i ^ (m - 1) * dotProduct (u i) (B.mulVec (u i))) / lam1 ^ (m - 1) ≤
      q ^ (m₀ - 2) * ((Matrix.trace T - μ_min) / μ_min) * M_B := by
    have hpow_pos : 0 < lam1 ^ (m - 1) := pow_pos hlam1_pos _
    rw [div_le_iff₀ hpow_pos]
    have hterm : ∀ i ∈ Finset.univ.erase i₁,
        lam i ^ (m - 1) * dotProduct (u i) (B.mulVec (u i)) ≤
          M_B * (q * lam1) ^ (m - 2) * lam i := fun i hi => by
      have hli_nn : 0 ≤ lam i := hlam_nn i
      have hli_le : lam i ≤ q * lam1 := by
        have h1 : lam i ≤ lam2_hi := hsub_le i (Finset.mem_erase.mp hi).1
        rw [hlam2_eq] at h1; nlinarith
      have hBi : dotProduct (u i) (B.mulVec (u i)) ≤ M_B := by
        have h1 := (abs_le.mp (hB_bound (u i) (u i))).2
        rw [hu_orth i i, if_pos rfl, Real.sqrt_one, mul_one, mul_one] at h1; exact h1
      have hpow_split : lam i ^ (m - 1) = lam i ^ (m - 2) * lam i := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      calc lam i ^ (m - 1) * dotProduct (u i) (B.mulVec (u i))
          ≤ lam i ^ (m - 1) * M_B := mul_le_mul_of_nonneg_left hBi (pow_nonneg hli_nn _)
        _ = M_B * lam i ^ (m - 2) * lam i := by rw [hpow_split]; ring
        _ ≤ M_B * (q * lam1) ^ (m - 2) * lam i := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hMB0) hli_nn
            exact pow_le_pow_left₀ hli_nn hli_le (m - 2)
    have hq_mono : q ^ (m - 2) ≤ q ^ (m₀ - 2) :=
      pow_le_pow_of_le_one hq0 hq1.le (by omega)
    have htr_nn : 0 ≤ Matrix.trace T - μ_min :=
      le_trans (Finset.sum_nonneg fun i _ => hlam_nn i) htail_sum
    calc ∑ i ∈ Finset.univ.erase i₁, lam i ^ (m - 1) * dotProduct (u i) (B.mulVec (u i))
        ≤ ∑ i ∈ Finset.univ.erase i₁, M_B * (q * lam1) ^ (m - 2) * lam i := Finset.sum_le_sum hterm
      _ = M_B * (q * lam1) ^ (m - 2) * ∑ i ∈ Finset.univ.erase i₁, lam i := by rw [← Finset.mul_sum]
      _ ≤ M_B * (q * lam1) ^ (m - 2) * (Matrix.trace T - μ_min) :=
          mul_le_mul_of_nonneg_left htail_sum (by positivity)
      _ = q ^ (m - 2) * (Matrix.trace T - μ_min) * M_B * lam1 ^ (m - 2) := by rw [mul_pow]; ring
      _ ≤ q ^ (m₀ - 2) * (Matrix.trace T - μ_min) * M_B * lam1 ^ (m - 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam1_pos.le _)
          refine mul_le_mul_of_nonneg_right ?_ hMB0
          exact mul_le_mul_of_nonneg_right hq_mono htr_nn
      _ ≤ q ^ (m₀ - 2) * ((Matrix.trace T - μ_min) / μ_min) * M_B * lam1 ^ (m - 1) := by
          have hpow_split : lam1 ^ (m - 1) = lam1 ^ (m - 2) * lam1 := by
            rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
          rw [hpow_split]
          have hrat : 1 ≤ lam1 / μ_min := (one_le_div hμ_min_pos).mpr (le_trans hμ_ge hμ_le_lam1)
          have hrew : q ^ (m₀ - 2) * ((Matrix.trace T - μ_min) / μ_min) * M_B * (lam1 ^ (m - 2) * lam1) =
              (q ^ (m₀ - 2) * (Matrix.trace T - μ_min) * M_B * lam1 ^ (m - 2)) * (lam1 / μ_min) := by ring
          rw [hrew]
          exact le_mul_of_one_le_right (by positivity) hrat
  -- Combine top term and tail!
  refine ⟨lam1, hμ_le_lam1, fun i => hi₁_max i (Finset.mem_univ i), ⟨i₁, rfl⟩, ?_⟩
  rw [htr_B, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), add_div]
  have htop_term : lam1 ^ (m - 1) * dotProduct (u i₁) (B.mulVec (u i₁)) / lam1 ^ (m - 1) =
      dotProduct (u i₁) (B.mulVec (u i₁)) := by
    field_simp [(pow_pos hlam1_pos (m - 1)).ne']
  rw [htop_term]
  linarith

end

end LadderSpin12.LadderPSDMPS
