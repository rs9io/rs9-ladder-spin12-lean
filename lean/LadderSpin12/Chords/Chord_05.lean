import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_05

/-! Pure-kernel stitched chord certificate `A6` (`#05`, `[5/16, 3/8]`, `L_min = 96`, `b_fin = 88`). -/

namespace LadderSpin12.Chords.Chord_05

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_05

def subL_05 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (5 / 16)
  p1 := (3 / 8)
  a0 := (695457 / 1000000)
  a1 := (76439 / 250000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1007841 / 1000000), [4697, 10000]),
    (-1, (425149 / 1000000), [100000, -98629]),
    (1, (358987 / 1000000), [100000, 35899]),
    (-1, (358987 / 1000000), [100000, -35899]),
    (1, (2779 / 8000), [10000, 3474]),
    (-1, (43413 / 125000), [10000, -3473]),
    (1, (215733 / 500000), [1000000, 433896]),
    (-1, (407959 / 1000000), [10000, -4184])
  ]
  rays2 := [
    (1, (1005571 / 1000000), [4873, 10000]),
    (-1, (93619 / 200000), [10000, -9862]),
    (1, (10067 / 25000), [1000000, 402685]),
    (-1, (10067 / 25000), [1000000, -402685]),
    (1, (97569 / 250000), [10000, 3903]),
    (-1, (390137 / 1000000), [10000, -3902]),
    (1, (476997 / 1000000), [10000, 4804]),
    (-1, (451407 / 1000000), [10000, -4619])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (4999991 / 5000000)
  lo1_hi := (99999821 / 100000000)
  cap1_0 := (3274931 / 3125000)
  cap1_1 := (214029 / 100000000)
  cap1_2 := (43927 / 25000000)
  cap1_3 := (322589 / 50000000)
  u1_ceil := (6030877 / 5000000)
  relTail := (418161 / 5000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (51694751 / 50000000)
  cap2_1 := (85269 / 20000000)
  cap2_2 := (88343 / 25000000)
  cap2_3 := (1177861 / 100000000)
  chain := [((54687 / 10000000), (148399 / 1000000)), ((35047 / 2000000), (203493 / 2500000)), ((81651 / 10000000), (189789 / 10000000)), ((819 / 1250000), (79 / 100000))]

def subR_05 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (5 / 16)
  p1 := (3 / 8)
  a0 := (695457 / 1000000)
  a1 := (76439 / 250000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1008053 / 1000000), [4647, 10000]),
    (-1, (424387 / 1000000), [10000, -9861]),
    (1, (35861 / 100000), [10000, 3586]),
    (-1, (35861 / 100000), [10000, -3586]),
    (1, (346611 / 1000000), [100000, 34666]),
    (-1, (173277 / 500000), [10000, -3466]),
    (1, (430503 / 1000000), [10000, 4333]),
    (-1, (25463 / 62500), [10000, -4225])
  ]
  rays2 := [
    (1, (125697 / 125000), [4769, 10000]),
    (-1, (46711 / 100000), [100000, -98635]),
    (1, (402279 / 1000000), [100000, 40228]),
    (-1, (402279 / 1000000), [100000, -40228]),
    (1, (389289 / 1000000), [10000, 3894]),
    (-1, (389173 / 1000000), [10000, -3893]),
    (1, (95127 / 200000), [100000, 47997]),
    (-1, (450667 / 1000000), [10000, -4658])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (4999991 / 5000000)
  lo1_hi := (99999821 / 100000000)
  cap1_0 := (6558133 / 6250000)
  cap1_1 := (53171 / 25000000)
  cap1_2 := (86701 / 50000000)
  cap1_3 := (636587 / 100000000)
  u1_ceil := (30307 / 25000)
  relTail := (437781 / 5000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (51696293 / 50000000)
  cap2_1 := (105951 / 25000000)
  cap2_2 := (348043 / 100000000)
  cap2_3 := (46313 / 4000000)
  chain := [((53887 / 10000000), (386333 / 2500000)), ((38271 / 2000000), (908477 / 10000000)), ((102619 / 10000000), (123633 / 5000000)), ((10917 / 10000000), (13781 / 10000000))]

theorem subL_05_ok : checkLadderSubChord anchorTbl_20 anchorTbl_22 anchorTbl_21 anchorTbl_23 subL_05 = true := by
  decide +kernel

theorem subR_05_ok : checkLadderSubChord anchorTbl_20 anchorTbl_22 anchorTbl_21 anchorTbl_23 subR_05 = true := by
  decide +kernel

theorem chord_05_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((5 / 16) : ℝ) ≤ p → p ≤ ((3 / 8) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 96 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (88 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_05.a0 + subL_05.a1 * subL_05.p0 = (3164023 / 4000000) := by
    dsimp [subL_05]; norm_num
  have ha1_eq : subL_05.a0 + subL_05.a1 * subL_05.p1 = (1620231 / 2000000) := by
    dsimp [subL_05]; norm_num
  have hE0_1 : AnchorEnclosed subL_05.isLam subL_05.nMax subL_05.p0 (subL_05.a0 + subL_05.a1 * subL_05.p0) subL_05.b1 anchorTbl_20 := by
    rw [ha0_eq]; exact enc.enc_20
  have hE1_1 : AnchorEnclosed subL_05.isLam subL_05.nMax subL_05.p1 (subL_05.a0 + subL_05.a1 * subL_05.p1) subL_05.b1 anchorTbl_22 := by
    rw [ha1_eq]; exact enc.enc_22
  have hE0_2 : AnchorEnclosed subL_05.isLam subL_05.nMax subL_05.p0 (subL_05.a0 + subL_05.a1 * subL_05.p0) subL_05.b2 anchorTbl_21 := by
    rw [ha0_eq]; exact enc.enc_21
  have hE1_2 : AnchorEnclosed subL_05.isLam subL_05.nMax subL_05.p1 (subL_05.a0 + subL_05.a1 * subL_05.p1) subL_05.b2 anchorTbl_23 := by
    rw [ha1_eq]; exact enc.enc_23
  by_cases hmid : p ≤ ((11 / 32) : ℝ)
  · have hLlo : ((subL_05.p0 + subL_05.tLo * (subL_05.p1 - subL_05.p0) : ℚ) : ℝ) = ((5 / 16) : ℝ) := by
      dsimp [subL_05]; push_cast; norm_num
    have hLhi : ((subL_05.p0 + subL_05.tHi * (subL_05.p1 - subL_05.p0) : ℚ) : ℝ) = ((11 / 32) : ℝ) := by
      dsimp [subL_05]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_20 anchorTbl_22 anchorTbl_21 anchorTbl_23 subL_05 subL_05_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_05, LadderSubChordCert.n0] using hnt
        exact mpsCert_05_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_05, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_05] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_05.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subL_05.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_05] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_05.p0 + subR_05.tLo * (subR_05.p1 - subR_05.p0) : ℚ) : ℝ) = ((11 / 32) : ℝ) := by
      dsimp [subR_05]; push_cast; norm_num
    have hRhi : ((subR_05.p0 + subR_05.tHi * (subR_05.p1 - subR_05.p0) : ℚ) : ℝ) = ((3 / 8) : ℝ) := by
      dsimp [subR_05]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_20 anchorTbl_22 anchorTbl_21 anchorTbl_23 subR_05 subR_05_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_05, LadderSubChordCert.n0] using hnt
        exact mpsCert_05_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_05, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_05] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_05.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subR_05.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_05] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_05
