import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_09

/-! Pure-kernel stitched chord certificate `B1_2` (`#09`, `[21/20, 11/10]`, `L_min = 128`, `b_fin = 112`). -/

namespace LadderSpin12.Chords.Chord_09

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_09

def subL_09 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 8
  b2 := 14
  eNum := 7
  eDen := 4
  kMult := 2
  p0 := (21 / 20)
  p1 := (11 / 10)
  a0 := (169687 / 250000)
  a1 := (476521 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1004007 / 1000000), [-736, 23, 10000]),
    (-1, (440371 / 1000000), [25714, -100000, 74029]),
    (1, (367721 / 1000000), [10000, 3820, 1418]),
    (-1, (35279 / 100000), [10000, -7355, 2088]),
    (1, (509701 / 1000000), [-1018, 9827, 10000]),
    (-1, (387849 / 1000000), [39390, -100000, 25638]),
    (1, (367063 / 500000), [-1115, -534, 10000]),
    (-1, (442197 / 1000000), [21485, -99950, 100000])
  ]
  rays2 := [
    (1, (501367 / 500000), [-831, 1247, 10000]),
    (-1, (500377 / 1000000), [1903, -10000, 8119]),
    (1, (489767 / 1000000), [456, 10000, 6445]),
    (-1, (3563 / 8000), [21053, -100000, 41148]),
    (1, (294629 / 500000), [-986, 5612, 10000]),
    (-1, (471377 / 1000000), [1835, -10000, 9630]),
    (1, (781243 / 1000000), [-769, -696, 10000]),
    (-1, (203 / 400), [14827, -89029, 100000])
  ]
  lo1 := (624997 / 625000)
  lo1_lo := (78122 / 78125)
  lo1_hi := (99996161 / 100000000)
  cap1_0 := (2581273 / 2500000)
  cap1_1 := (33431 / 100000000)
  cap1_2 := (227769 / 50000000)
  cap1_3 := (168731 / 2000000)
  u1_ceil := (11366697 / 10000000)
  relTail := (61441 / 2000000)
  lo2 := (9999651 / 10000000)
  lo2_lo := (99972083 / 100000000)
  lo2_hi := (24993021 / 25000000)
  cap2_0 := (20441649 / 20000000)
  cap2_1 := (82767 / 25000000)
  cap2_2 := (1453597 / 100000000)
  cap2_3 := (6938397 / 50000000)
  chain := [((223589 / 2000000), (117443 / 2000000)), ((300417 / 5000000), (25203 / 1250000)), ((120477 / 10000000), (3683 / 2500000)), ((3393 / 10000000), (11 / 2000000))]

def subR_09 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 8
  b2 := 14
  eNum := 7
  eDen := 4
  kMult := 2
  p0 := (21 / 20)
  p1 := (11 / 10)
  a0 := (169687 / 250000)
  a1 := (476521 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (250967 / 250000), [-724, -83, 10000]),
    (-1, (5487 / 12500), [26293, -100000, 73457]),
    (1, (366847 / 1000000), [10000, 3802, 1407]),
    (-1, (351779 / 1000000), [100000, -70908, 20277]),
    (1, (508913 / 1000000), [-1026, 10000, 9911]),
    (-1, (387147 / 1000000), [3984, -10000, 2482]),
    (1, (734109 / 1000000), [-1142, -580, 10000]),
    (-1, (88107 / 200000), [2198, -10000, 9917])
  ]
  rays2 := [
    (1, (62671 / 62500), [-839, 1320, 10000]),
    (-1, (499133 / 1000000), [1922, -10000, 8094]),
    (1, (488041 / 1000000), [4949, 100000, 63746]),
    (-1, (442799 / 1000000), [2127, -10000, 4026]),
    (1, (29443 / 50000), [-1020, 5690, 10000]),
    (-1, (46983 / 100000), [18525, -100000, 94571]),
    (1, (156183 / 200000), [-764, -850, 10000]),
    (-1, (7902 / 15625), [1499, -8900, 10000])
  ]
  lo1 := (624997 / 625000)
  lo1_lo := (78122 / 78125)
  lo1_hi := (99996161 / 100000000)
  cap1_0 := (51568309 / 50000000)
  cap1_1 := (32801 / 100000000)
  cap1_2 := (224967 / 50000000)
  cap1_3 := (8434987 / 100000000)
  u1_ceil := (226329 / 200000)
  relTail := (143857 / 5000000)
  lo2 := (1249957 / 1250000)
  lo2_lo := (99972483 / 100000000)
  lo2_hi := (24993121 / 25000000)
  cap2_0 := (25552469 / 25000000)
  cap2_1 := (40231 / 12500000)
  cap2_2 := (1445761 / 100000000)
  cap2_3 := (13830253 / 100000000)
  chain := [((1100817 / 10000000), (275757 / 5000000)), ((141459 / 2500000), (175467 / 10000000)), ((25783 / 2500000), (1371 / 1250000)), ((609 / 2500000), (3 / 1000000))]

theorem subL_09_ok : checkLadderSubChord anchorTbl_36 anchorTbl_38 anchorTbl_37 anchorTbl_39 subL_09 = true := by
  decide +kernel

theorem subR_09_ok : checkLadderSubChord anchorTbl_36 anchorTbl_38 anchorTbl_37 anchorTbl_39 subR_09 = true := by
  decide +kernel

theorem chord_09_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((21 / 20) : ℝ) ≤ p → p ≤ ((11 / 10) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 128 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (112 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_09.a0 + subL_09.a1 * subL_09.p0 = (23581901 / 20000000) := by
    dsimp [subL_09]; norm_num
  have ha1_eq : subL_09.a0 + subL_09.a1 * subL_09.p1 = (12029211 / 10000000) := by
    dsimp [subL_09]; norm_num
  have hE0_1 : AnchorEnclosed subL_09.isLam subL_09.nMax subL_09.p0 (subL_09.a0 + subL_09.a1 * subL_09.p0) subL_09.b1 anchorTbl_36 := by
    rw [ha0_eq]; exact enc.enc_36
  have hE1_1 : AnchorEnclosed subL_09.isLam subL_09.nMax subL_09.p1 (subL_09.a0 + subL_09.a1 * subL_09.p1) subL_09.b1 anchorTbl_38 := by
    rw [ha1_eq]; exact enc.enc_38
  have hE0_2 : AnchorEnclosed subL_09.isLam subL_09.nMax subL_09.p0 (subL_09.a0 + subL_09.a1 * subL_09.p0) subL_09.b2 anchorTbl_37 := by
    rw [ha0_eq]; exact enc.enc_37
  have hE1_2 : AnchorEnclosed subL_09.isLam subL_09.nMax subL_09.p1 (subL_09.a0 + subL_09.a1 * subL_09.p1) subL_09.b2 anchorTbl_39 := by
    rw [ha1_eq]; exact enc.enc_39
  by_cases hmid : p ≤ ((43 / 40) : ℝ)
  · have hLlo : ((subL_09.p0 + subL_09.tLo * (subL_09.p1 - subL_09.p0) : ℚ) : ℝ) = ((21 / 20) : ℝ) := by
      dsimp [subL_09]; push_cast; norm_num
    have hLhi : ((subL_09.p0 + subL_09.tHi * (subL_09.p1 - subL_09.p0) : ℚ) : ℝ) = ((43 / 40) : ℝ) := by
      dsimp [subL_09]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_36 anchorTbl_38 anchorTbl_37 anchorTbl_39 subL_09 subL_09_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_09, LadderSubChordCert.n0] using hnt
        exact mpsCert_09_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_09, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_09] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_09.b_fin : ℝ) = (112 : ℝ) := by
      have hnat : subL_09.b_fin = 112 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (112 : ℝ) ≤ Real.log 20 / (112 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_09] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_09.p0 + subR_09.tLo * (subR_09.p1 - subR_09.p0) : ℚ) : ℝ) = ((43 / 40) : ℝ) := by
      dsimp [subR_09]; push_cast; norm_num
    have hRhi : ((subR_09.p0 + subR_09.tHi * (subR_09.p1 - subR_09.p0) : ℚ) : ℝ) = ((11 / 10) : ℝ) := by
      dsimp [subR_09]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_36 anchorTbl_38 anchorTbl_37 anchorTbl_39 subR_09 subR_09_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_09, LadderSubChordCert.n0] using hnt
        exact mpsCert_09_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_09, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_09] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_09.b_fin : ℝ) = (112 : ℝ) := by
      have hnat : subR_09.b_fin = 112 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (112 : ℝ) ≤ Real.log 20 / (112 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_09] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_09
