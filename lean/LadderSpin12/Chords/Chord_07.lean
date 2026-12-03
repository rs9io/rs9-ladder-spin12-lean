import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_07

/-! Pure-kernel stitched chord certificate `A8` (`#07`, `[7/16, 1/2]`, `L_min = 96`, `b_fin = 88`). -/

namespace LadderSpin12.Chords.Chord_07

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_07

def subL_07 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (7 / 16)
  p1 := (1 / 2)
  a0 := (162579 / 250000)
  a1 := (417191 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1008377 / 1000000), [4203, 10000]),
    (-1, (52113 / 125000), [10000, -9864]),
    (1, (351161 / 1000000), [100000, 35116]),
    (-1, (351159 / 1000000), [100000, -35116]),
    (1, (344719 / 1000000), [100000, 34498]),
    (-1, (343629 / 1000000), [100000, -34417]),
    (1, (258347 / 500000), [10000, 5258]),
    (-1, (424187 / 1000000), [6286, -10000])
  ]
  rays2 := [
    (1, (502611 / 500000), [3802, 10000]),
    (-1, (460169 / 1000000), [100000, -98795]),
    (1, (98663 / 250000), [100000, 39466]),
    (-1, (197317 / 500000), [10000, -3946]),
    (1, (24517 / 62500), [100000, 39287]),
    (-1, (195003 / 500000), [10000, -3911]),
    (1, (566661 / 1000000), [5653, 10000]),
    (-1, (23321 / 50000), [6014, -10000])
  ]
  lo1 := (2499999 / 2500000)
  lo1_lo := (1249997 / 1250000)
  lo1_hi := (99999761 / 100000000)
  cap1_0 := (21026529 / 20000000)
  cap1_1 := (46879 / 25000000)
  cap1_2 := (839 / 500000)
  cap1_3 := (1902833 / 100000000)
  u1_ceil := (12216673 / 10000000)
  relTail := (937169 / 10000000)
  lo2 := (4999999 / 5000000)
  lo2_lo := (2499997 / 2500000)
  lo2_hi := (99999881 / 100000000)
  cap2_0 := (10317439 / 10000000)
  cap2_1 := (377821 / 100000000)
  cap2_2 := (72871 / 20000000)
  cap2_3 := (1655427 / 50000000)
  chain := [((9821 / 1000000), (1640311 / 10000000)), ((12107 / 500000), (543923 / 5000000)), ((19901 / 1250000), (97577 / 2500000)), ((6949 / 2500000), (7379 / 2000000))]

def subR_07 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (7 / 16)
  p1 := (1 / 2)
  a0 := (162579 / 250000)
  a1 := (417191 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (50427 / 50000), [3877, 10000]),
    (-1, (51833 / 125000), [10000, -9865]),
    (1, (349621 / 1000000), [10000, 3496]),
    (-1, (349619 / 1000000), [10000, -3496]),
    (1, (342621 / 1000000), [10000, 3430]),
    (-1, (68319 / 200000), [10000, -3425]),
    (1, (516209 / 1000000), [10000, 6841]),
    (-1, (105787 / 250000), [5963, -10000])
  ]
  rays2 := [
    (1, (1005213 / 1000000), [3249, 10000]),
    (-1, (18307 / 40000), [10000, -9886]),
    (1, (78661 / 200000), [10000, 3933]),
    (-1, (78659 / 200000), [10000, -3933]),
    (1, (77991 / 200000), [100000, 39089]),
    (-1, (48479 / 125000), [100000, -38966]),
    (1, (565059 / 1000000), [4799, 10000]),
    (-1, (465311 / 1000000), [56944, -100000])
  ]
  lo1 := (2499999 / 2500000)
  lo1_lo := (1249997 / 1250000)
  lo1_hi := (99999761 / 100000000)
  cap1_0 := (26308663 / 25000000)
  cap1_1 := (45659 / 25000000)
  cap1_2 := (32353 / 20000000)
  cap1_3 := (1892141 / 100000000)
  u1_ceil := (12264161 / 10000000)
  relTail := (968911 / 10000000)
  lo2 := (4999999 / 5000000)
  lo2_lo := (2499997 / 2500000)
  lo2_hi := (99999881 / 100000000)
  cap2_0 := (6448053 / 6250000)
  cap2_1 := (7403 / 2000000)
  cap2_2 := (351631 / 100000000)
  cap2_3 := (3255089 / 100000000)
  chain := [((47543 / 5000000), (105539 / 625000)), ((64061 / 2500000), (1179467 / 10000000)), ((188437 / 10000000), (120127 / 2500000)), ((13 / 3125), (58439 / 10000000))]

theorem subL_07_ok : checkLadderSubChord anchorTbl_28 anchorTbl_30 anchorTbl_29 anchorTbl_31 subL_07 = true := by
  decide +kernel

theorem subR_07_ok : checkLadderSubChord anchorTbl_28 anchorTbl_30 anchorTbl_29 anchorTbl_31 subR_07 = true := by
  decide +kernel

theorem chord_07_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((7 / 16) : ℝ) ≤ p → p ≤ ((1 / 2) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 96 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (88 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_07.a0 + subL_07.a1 * subL_07.p0 = (13325393 / 16000000) := by
    dsimp [subL_07]; norm_num
  have ha1_eq : subL_07.a0 + subL_07.a1 * subL_07.p1 = (1717823 / 2000000) := by
    dsimp [subL_07]; norm_num
  have hE0_1 : AnchorEnclosed subL_07.isLam subL_07.nMax subL_07.p0 (subL_07.a0 + subL_07.a1 * subL_07.p0) subL_07.b1 anchorTbl_28 := by
    rw [ha0_eq]; exact enc.enc_28
  have hE1_1 : AnchorEnclosed subL_07.isLam subL_07.nMax subL_07.p1 (subL_07.a0 + subL_07.a1 * subL_07.p1) subL_07.b1 anchorTbl_30 := by
    rw [ha1_eq]; exact enc.enc_30
  have hE0_2 : AnchorEnclosed subL_07.isLam subL_07.nMax subL_07.p0 (subL_07.a0 + subL_07.a1 * subL_07.p0) subL_07.b2 anchorTbl_29 := by
    rw [ha0_eq]; exact enc.enc_29
  have hE1_2 : AnchorEnclosed subL_07.isLam subL_07.nMax subL_07.p1 (subL_07.a0 + subL_07.a1 * subL_07.p1) subL_07.b2 anchorTbl_31 := by
    rw [ha1_eq]; exact enc.enc_31
  by_cases hmid : p ≤ ((15 / 32) : ℝ)
  · have hLlo : ((subL_07.p0 + subL_07.tLo * (subL_07.p1 - subL_07.p0) : ℚ) : ℝ) = ((7 / 16) : ℝ) := by
      dsimp [subL_07]; push_cast; norm_num
    have hLhi : ((subL_07.p0 + subL_07.tHi * (subL_07.p1 - subL_07.p0) : ℚ) : ℝ) = ((15 / 32) : ℝ) := by
      dsimp [subL_07]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_28 anchorTbl_30 anchorTbl_29 anchorTbl_31 subL_07 subL_07_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_07, LadderSubChordCert.n0] using hnt
        exact mpsCert_07_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_07, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_07] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_07.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subL_07.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_07] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_07.p0 + subR_07.tLo * (subR_07.p1 - subR_07.p0) : ℚ) : ℝ) = ((15 / 32) : ℝ) := by
      dsimp [subR_07]; push_cast; norm_num
    have hRhi : ((subR_07.p0 + subR_07.tHi * (subR_07.p1 - subR_07.p0) : ℚ) : ℝ) = ((1 / 2) : ℝ) := by
      dsimp [subR_07]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_28 anchorTbl_30 anchorTbl_29 anchorTbl_31 subR_07 subR_07_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_07, LadderSubChordCert.n0] using hnt
        exact mpsCert_07_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_07, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_07] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_07.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subR_07.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_07] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_07
