import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_14

/-! Pure-kernel stitched chord certificate `B1_7` (`#14`, `[8/5, 9/5]`, `L_min = 128`, `b_fin = 72`). -/

namespace LadderSpin12.Chords.Chord_14

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_14

def subL_14 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 5
  b2 := 9
  eNum := 9
  eDen := 5
  kMult := 2
  p0 := (8 / 5)
  p1 := (9 / 5)
  a0 := (254321 / 500000)
  a1 := (602167 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (201393 / 200000), [-210, 5126, 10000]),
    (-1, (450669 / 1000000), [99955, -100000, 1389]),
    (1, (8129 / 20000), [10000, 4065, 1652]),
    (-1, (406391 / 1000000), [1000000, -406467, 165179]),
    (1, (417487 / 1000000), [10000, 4192, 1753]),
    (-1, (205391 / 500000), [10000, -4148, 1696]),
    (1, (624529 / 1000000), [9257, 10000, 7817]),
    (-1, (59649 / 125000), [536656, -1000000, 206056])
  ]
  rays2 := [
    (1, (251763 / 250000), [-398, 5485, 10000]),
    (-1, (528253 / 1000000), [95482, -100000, 10609]),
    (1, (479623 / 1000000), [100000, 48005, 23027]),
    (-1, (479181 / 1000000), [10000, -4797, 2298]),
    (1, (255853 / 500000), [100000, 51792, 26609]),
    (-1, (497929 / 1000000), [10000, -5089, 2512]),
    (1, (170707 / 250000), [-1566, 88242, 100000]),
    (-1, (109553 / 200000), [4724, -10000, 3218])
  ]
  lo1 := (2499999 / 2500000)
  lo1_lo := (312499 / 312500)
  lo1_hi := (99999681 / 100000000)
  cap1_0 := (105709741 / 100000000)
  cap1_1 := (74483 / 100000000)
  cap1_2 := (721 / 781250)
  cap1_3 := (2314307 / 100000000)
  u1_ceil := (12487171 / 10000000)
  relTail := (817093 / 10000000)
  lo2 := (9999991 / 10000000)
  lo2_lo := (1249991 / 1250000)
  lo2_hi := (99999281 / 100000000)
  cap2_0 := (26445707 / 25000000)
  cap2_1 := (70007 / 25000000)
  cap2_2 := (58759 / 12500000)
  cap2_3 := (2362983 / 50000000)
  chain := [((1787 / 78125), (726843 / 5000000)), ((63573 / 2500000), (51219 / 625000)), ((107827 / 10000000), (49717 / 2500000)), ((9097 / 10000000), (1759 / 2000000))]

def subR_14 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 5
  b2 := 9
  eNum := 9
  eDen := 5
  kMult := 2
  p0 := (8 / 5)
  p1 := (9 / 5)
  a0 := (254321 / 500000)
  a1 := (602167 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (62879 / 62500), [-267, 5041, 10000]),
    (-1, (447913 / 1000000), [10000, -9878, 0]),
    (1, (79093 / 200000), [10000, 3955, 1564]),
    (-1, (79079 / 200000), [1000000, -395453, 156356]),
    (1, (205147 / 500000), [10000, 4118, 1692]),
    (-1, (403061 / 1000000), [1000000, -406459, 163188]),
    (1, (9726 / 15625), [1999, 10000, 9769]),
    (-1, (5847 / 12500), [53419, -100000, 19368])
  ]
  rays2 := [
    (1, (251727 / 250000), [-310, 5449, 10000]),
    (-1, (518151 / 1000000), [9738, -10000, 850]),
    (1, (467737 / 1000000), [10000, 4681, 2189]),
    (-1, (233613 / 500000), [100000, -46763, 21846]),
    (1, (20241 / 40000), [100000, 51125, 25956]),
    (-1, (491173 / 1000000), [10000, -5001, 2440]),
    (1, (679093 / 1000000), [-12, 9003, 10000]),
    (-1, (268607 / 500000), [4768, -10000, 3012])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (1249997 / 1250000)
  lo1_hi := (99999761 / 100000000)
  cap1_0 := (104955421 / 100000000)
  cap1_1 := (59823 / 100000000)
  cap1_2 := (80309 / 100000000)
  cap1_3 := (2253793 / 100000000)
  u1_ceil := (24269 / 20000)
  relTail := (62049 / 1000000)
  lo2 := (9999993 / 10000000)
  lo2_lo := (1249993 / 1250000)
  lo2_hi := (99999441 / 100000000)
  cap2_0 := (2641547 / 2500000)
  cap2_1 := (45819 / 20000000)
  cap2_2 := (429909 / 100000000)
  cap2_3 := (2261539 / 50000000)
  chain := [((103783 / 5000000), (141793 / 1250000)), ((971 / 62500), (6677 / 156250)), ((30321 / 10000000), (44739 / 10000000))]

theorem subL_14_ok : checkLadderSubChord anchorTbl_56 anchorTbl_58 anchorTbl_57 anchorTbl_59 subL_14 = true := by
  decide +kernel

theorem subR_14_ok : checkLadderSubChord anchorTbl_56 anchorTbl_58 anchorTbl_57 anchorTbl_59 subR_14 = true := by
  decide +kernel

theorem chord_14_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((8 / 5) : ℝ) ≤ p → p ≤ ((9 / 5) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 128 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (72 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_14.a0 + subL_14.a1 * subL_14.p0 = (3680273 / 2500000) := by
    dsimp [subL_14]; norm_num
  have ha1_eq : subL_14.a0 + subL_14.a1 * subL_14.p1 = (7962713 / 5000000) := by
    dsimp [subL_14]; norm_num
  have hE0_1 : AnchorEnclosed subL_14.isLam subL_14.nMax subL_14.p0 (subL_14.a0 + subL_14.a1 * subL_14.p0) subL_14.b1 anchorTbl_56 := by
    rw [ha0_eq]; exact enc.enc_56
  have hE1_1 : AnchorEnclosed subL_14.isLam subL_14.nMax subL_14.p1 (subL_14.a0 + subL_14.a1 * subL_14.p1) subL_14.b1 anchorTbl_58 := by
    rw [ha1_eq]; exact enc.enc_58
  have hE0_2 : AnchorEnclosed subL_14.isLam subL_14.nMax subL_14.p0 (subL_14.a0 + subL_14.a1 * subL_14.p0) subL_14.b2 anchorTbl_57 := by
    rw [ha0_eq]; exact enc.enc_57
  have hE1_2 : AnchorEnclosed subL_14.isLam subL_14.nMax subL_14.p1 (subL_14.a0 + subL_14.a1 * subL_14.p1) subL_14.b2 anchorTbl_59 := by
    rw [ha1_eq]; exact enc.enc_59
  by_cases hmid : p ≤ ((17 / 10) : ℝ)
  · have hLlo : ((subL_14.p0 + subL_14.tLo * (subL_14.p1 - subL_14.p0) : ℚ) : ℝ) = ((8 / 5) : ℝ) := by
      dsimp [subL_14]; push_cast; norm_num
    have hLhi : ((subL_14.p0 + subL_14.tHi * (subL_14.p1 - subL_14.p0) : ℚ) : ℝ) = ((17 / 10) : ℝ) := by
      dsimp [subL_14]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_56 anchorTbl_58 anchorTbl_57 anchorTbl_59 subL_14 subL_14_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_14, LadderSubChordCert.n0] using hnt
        exact mpsCert_14_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_14, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_14] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_14.b_fin : ℝ) = (72 : ℝ) := by
      have hnat : subL_14.b_fin = 72 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (72 : ℝ) ≤ Real.log 20 / (72 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_14] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_14.p0 + subR_14.tLo * (subR_14.p1 - subR_14.p0) : ℚ) : ℝ) = ((17 / 10) : ℝ) := by
      dsimp [subR_14]; push_cast; norm_num
    have hRhi : ((subR_14.p0 + subR_14.tHi * (subR_14.p1 - subR_14.p0) : ℚ) : ℝ) = ((9 / 5) : ℝ) := by
      dsimp [subR_14]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_56 anchorTbl_58 anchorTbl_57 anchorTbl_59 subR_14 subR_14_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_14, LadderSubChordCert.n0] using hnt
        exact mpsCert_14_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_14, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_14] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_14.b_fin : ℝ) = (36 : ℝ) := by
      have hnat : subR_14.b_fin = 36 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (72 : ℝ) ≤ Real.log 20 / (36 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_14] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_14
