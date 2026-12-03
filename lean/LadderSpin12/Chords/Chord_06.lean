import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_06

/-! Pure-kernel stitched chord certificate `A7` (`#06`, `[3/8, 7/16]`, `L_min = 96`, `b_fin = 88`). -/

namespace LadderSpin12.Chords.Chord_06

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_06

def subL_06 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (3 / 8)
  p1 := (7 / 16)
  a0 := (673989 / 1000000)
  a1 := (181519 / 500000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (201631 / 200000), [4572, 10000]),
    (-1, (421923 / 1000000), [10000, -9862]),
    (1, (356127 / 1000000), [10000, 3561]),
    (-1, (356127 / 1000000), [10000, -3561]),
    (1, (3457 / 10000), [100000, 34579]),
    (-1, (21587 / 62500), [100000, -34556]),
    (1, (472369 / 1000000), [10000, 4771]),
    (-1, (423407 / 1000000), [7623, -10000])
  ]
  rays2 := [
    (1, (502717 / 500000), [4568, 10000]),
    (-1, (232423 / 500000), [10000, -9868]),
    (1, (99923 / 250000), [10000, 3997]),
    (-1, (39969 / 100000), [100000, -39969]),
    (1, (97441 / 250000), [100000, 38997]),
    (-1, (389109 / 1000000), [10000, -3894]),
    (1, (520451 / 1000000), [10000, 5276]),
    (-1, (465893 / 1000000), [73044, -100000])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (4999991 / 5000000)
  lo1_hi := (99999821 / 100000000)
  cap1_0 := (13124231 / 12500000)
  cap1_1 := (51 / 25000)
  cap1_2 := (85343 / 50000000)
  cap1_3 := (222187 / 20000000)
  u1_ceil := (12152277 / 10000000)
  relTail := (894743 / 10000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (20661003 / 20000000)
  cap2_1 := (12741 / 3125000)
  cap2_2 := (350599 / 100000000)
  cap2_3 := (496843 / 25000000)
  chain := [((12923 / 2000000), (393769 / 2500000)), ((204917 / 10000000), (480343 / 5000000)), ((117123 / 10000000), (284069 / 10000000)), ((723 / 500000), (9261 / 5000000))]

def subR_06 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (3 / 8)
  p1 := (7 / 16)
  a0 := (673989 / 1000000)
  a1 := (181519 / 500000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (201669 / 200000), [4429, 10000]),
    (-1, (105089 / 250000), [100000, -98616]),
    (1, (177549 / 500000), [10000, 3551]),
    (-1, (177549 / 500000), [10000, -3551]),
    (1, (344167 / 1000000), [10000, 3443]),
    (-1, (343893 / 1000000), [100000, -34419]),
    (1, (58907 / 125000), [10000, 4765]),
    (-1, (211043 / 500000), [10000, -8202])
  ]
  rays2 := [
    (1, (1005431 / 1000000), [4278, 10000]),
    (-1, (46301 / 100000), [10000, -9871]),
    (1, (79741 / 200000), [10000, 3987]),
    (-1, (398703 / 1000000), [10000, -3987]),
    (1, (193979 / 500000), [10000, 3883]),
    (-1, (19369 / 50000), [100000, -38797]),
    (1, (518913 / 1000000), [10000, 5275]),
    (-1, (116307 / 250000), [10000, -8691])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (4999991 / 5000000)
  lo1_hi := (99999821 / 100000000)
  cap1_0 := (105112629 / 100000000)
  cap1_1 := (200489 / 100000000)
  cap1_2 := (33239 / 20000000)
  cap1_3 := (1095321 / 100000000)
  u1_ceil := (1525921 / 1250000)
  relTail := (186199 / 2000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (51651583 / 50000000)
  cap2_1 := (100427 / 25000000)
  cap2_2 := (85241 / 25000000)
  cap2_3 := (976197 / 50000000)
  chain := [((31447 / 5000000), (326173 / 2000000)), ((27573 / 1250000), (66099 / 625000)), ((143283 / 10000000), (360991 / 10000000)), ((23007 / 10000000), (31037 / 10000000))]

theorem subL_06_ok : checkLadderSubChord anchorTbl_24 anchorTbl_26 anchorTbl_25 anchorTbl_27 subL_06 = true := by
  decide +kernel

theorem subR_06_ok : checkLadderSubChord anchorTbl_24 anchorTbl_26 anchorTbl_25 anchorTbl_27 subR_06 = true := by
  decide +kernel

theorem chord_06_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((3 / 8) : ℝ) ≤ p → p ≤ ((7 / 16) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 96 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (88 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_06.a0 + subL_06.a1 * subL_06.p0 = (3240513 / 4000000) := by
    dsimp [subL_06]; norm_num
  have ha1_eq : subL_06.a0 + subL_06.a1 * subL_06.p1 = (1332509 / 1600000) := by
    dsimp [subL_06]; norm_num
  have hE0_1 : AnchorEnclosed subL_06.isLam subL_06.nMax subL_06.p0 (subL_06.a0 + subL_06.a1 * subL_06.p0) subL_06.b1 anchorTbl_24 := by
    rw [ha0_eq]; exact enc.enc_24
  have hE1_1 : AnchorEnclosed subL_06.isLam subL_06.nMax subL_06.p1 (subL_06.a0 + subL_06.a1 * subL_06.p1) subL_06.b1 anchorTbl_26 := by
    rw [ha1_eq]; exact enc.enc_26
  have hE0_2 : AnchorEnclosed subL_06.isLam subL_06.nMax subL_06.p0 (subL_06.a0 + subL_06.a1 * subL_06.p0) subL_06.b2 anchorTbl_25 := by
    rw [ha0_eq]; exact enc.enc_25
  have hE1_2 : AnchorEnclosed subL_06.isLam subL_06.nMax subL_06.p1 (subL_06.a0 + subL_06.a1 * subL_06.p1) subL_06.b2 anchorTbl_27 := by
    rw [ha1_eq]; exact enc.enc_27
  by_cases hmid : p ≤ ((13 / 32) : ℝ)
  · have hLlo : ((subL_06.p0 + subL_06.tLo * (subL_06.p1 - subL_06.p0) : ℚ) : ℝ) = ((3 / 8) : ℝ) := by
      dsimp [subL_06]; push_cast; norm_num
    have hLhi : ((subL_06.p0 + subL_06.tHi * (subL_06.p1 - subL_06.p0) : ℚ) : ℝ) = ((13 / 32) : ℝ) := by
      dsimp [subL_06]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_24 anchorTbl_26 anchorTbl_25 anchorTbl_27 subL_06 subL_06_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_06, LadderSubChordCert.n0] using hnt
        exact mpsCert_06_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_06, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_06] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_06.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subL_06.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_06] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_06.p0 + subR_06.tLo * (subR_06.p1 - subR_06.p0) : ℚ) : ℝ) = ((13 / 32) : ℝ) := by
      dsimp [subR_06]; push_cast; norm_num
    have hRhi : ((subR_06.p0 + subR_06.tHi * (subR_06.p1 - subR_06.p0) : ℚ) : ℝ) = ((7 / 16) : ℝ) := by
      dsimp [subR_06]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_24 anchorTbl_26 anchorTbl_25 anchorTbl_27 subR_06 subR_06_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_06, LadderSubChordCert.n0] using hnt
        exact mpsCert_06_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_06, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_06] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_06.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subR_06.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_06] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_06
