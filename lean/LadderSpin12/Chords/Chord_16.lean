import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_16

/-! Pure-kernel stitched chord certificate `B2_1` (`#16`, `[3/4, 31/40]`, `L_min = 480`, `b_fin = 336`). -/

namespace LadderSpin12.Chords.Chord_16

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_16

def subL_16 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 13
  b2 := 21
  eNum := 21
  eDen := 13
  kMult := 3
  p0 := (3 / 4)
  p1 := (31 / 40)
  a0 := (191521 / 250000)
  a1 := (95197 / 250000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1003133 / 1000000), [-232, -1757, 2422, 10000]),
    (-1, (266877 / 500000), [-59, -2960, 10000, -6973]),
    (1, (502361 / 1000000), [-4327, 72085, 100000, 62704]),
    (-1, (218147 / 500000), [1156, -9346, 10000, -2922]),
    (1, (127261 / 200000), [-381, -1193, 8146, 10000]),
    (-1, (118977 / 250000), [293, -4494, 10000, -4493]),
    (1, (206839 / 250000), [-1203, -23423, 9299, 100000]),
    (-1, (264481 / 500000), [-174, -1924, 10000, -9499])
  ]
  rays2 := [
    (1, (200721 / 200000), [-33, -1676, 904, 10000]),
    (-1, (72537 / 125000), [-43, -2608, 10000, -7385]),
    (1, (591561 / 1000000), [-179, 720, 10000, 8597]),
    (-1, (517959 / 1000000), [1476, -38713, 100000, -41161]),
    (1, (35417 / 50000), [-101, -1656, 5434, 10000]),
    (-1, (273589 / 500000), [67, -3219, 10000, -6774]),
    (1, (434297 / 500000), [-7, -1881, 469, 10000]),
    (-1, (73031 / 125000), [-100, -1070, 8808, -10000])
  ]
  lo1 := (4999997 / 5000000)
  lo1_lo := (499997 / 500000)
  lo1_hi := (99999401 / 100000000)
  cap1_0 := (51588771 / 50000000)
  cap1_1 := (102367 / 100000000)
  cap1_2 := (544031 / 50000000)
  cap1_3 := (15028797 / 100000000)
  u1_ceil := (6032447 / 5000000)
  relTail := (195541 / 2500000)
  lo2 := (9999893 / 10000000)
  lo2_lo := (999893 / 1000000)
  lo2_hi := (99989301 / 100000000)
  cap2_0 := (6479003 / 6250000)
  cap2_1 := (262401 / 50000000)
  cap2_2 := (3179931 / 100000000)
  cap2_3 := (12221887 / 50000000)
  chain := [((167991 / 2000000), (87389 / 625000)), ((92897 / 1250000), (529069 / 5000000)), ((465469 / 10000000), (485881 / 10000000)), ((15249 / 1250000), (35041 / 5000000)), ((1287 / 2500000), (1079 / 10000000))]

def subR_16 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 13
  b2 := 21
  eNum := 21
  eDen := 13
  kMult := 3
  p0 := (3 / 4)
  p1 := (31 / 40)
  a0 := (191521 / 250000)
  a1 := (95197 / 250000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1003129 / 1000000), [-224, -1759, 2360, 10000]),
    (-1, (133343 / 250000), [-475, -29893, 100000, -69554]),
    (1, (501813 / 1000000), [-451, 7307, 10000, 6266]),
    (-1, (108839 / 250000), [1189, -9512, 10000, -2917]),
    (1, (636073 / 1000000), [-376, -1244, 8105, 10000]),
    (-1, (475423 / 1000000), [30480, -452668, 1000000, -442479]),
    (1, (827071 / 1000000), [-109, -2365, 815, 10000]),
    (-1, (132037 / 250000), [-164, -1961, 10000, -9474])
  ]
  rays2 := [
    (1, (501793 / 500000), [-29, -1671, 846, 10000]),
    (-1, (144961 / 250000), [-39, -2619, 10000, -7375]),
    (1, (9232 / 15625), [-180, 693, 10000, 8593]),
    (-1, (51669 / 100000), [153, -3881, 10000, -4074]),
    (1, (141587 / 200000), [-963, -16991, 53754, 100000]),
    (-1, (273287 / 500000), [72, -3228, 10000, -6757]),
    (1, (43387 / 50000), [-1, -1887, 326, 10000]),
    (-1, (582959 / 1000000), [-97, -1108, 8845, -10000])
  ]
  lo1 := (4999997 / 5000000)
  lo1_lo := (499997 / 500000)
  lo1_hi := (99999401 / 100000000)
  cap1_0 := (25793357 / 25000000)
  cap1_1 := (12657 / 12500000)
  cap1_2 := (1084101 / 100000000)
  cap1_3 := (14977107 / 100000000)
  u1_ceil := (12062001 / 10000000)
  relTail := (390197 / 5000000)
  lo2 := (9999899 / 10000000)
  lo2_lo := (999899 / 1000000)
  lo2_hi := (99989901 / 100000000)
  cap2_0 := (4145777 / 4000000)
  cap2_1 := (518511 / 100000000)
  cap2_2 := (790449 / 25000000)
  cap2_3 := (3025563 / 12500000)
  chain := [((813363 / 10000000), (6977 / 50000)), ((5554 / 78125), (515299 / 5000000)), ((213281 / 5000000), (445183 / 10000000)), ((10073 / 1000000), (28357 / 5000000)), ((863 / 2500000), (139 / 2000000))]

theorem subL_16_ok : checkLadderSubChord anchorTbl_64 anchorTbl_66 anchorTbl_65 anchorTbl_67 subL_16 = true := by
  decide +kernel

theorem subR_16_ok : checkLadderSubChord anchorTbl_64 anchorTbl_66 anchorTbl_65 anchorTbl_67 subR_16 = true := by
  decide +kernel

theorem chord_16_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((3 / 4) : ℝ) ≤ p → p ≤ ((31 / 40) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 480 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (336 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_16.a0 + subL_16.a1 * subL_16.p0 = (42067 / 40000) := by
    dsimp [subL_16]; norm_num
  have ha1_eq : subL_16.a0 + subL_16.a1 * subL_16.p1 = (10611947 / 10000000) := by
    dsimp [subL_16]; norm_num
  have hE0_1 : AnchorEnclosed subL_16.isLam subL_16.nMax subL_16.p0 (subL_16.a0 + subL_16.a1 * subL_16.p0) subL_16.b1 anchorTbl_64 := by
    rw [ha0_eq]; exact enc.enc_64
  have hE1_1 : AnchorEnclosed subL_16.isLam subL_16.nMax subL_16.p1 (subL_16.a0 + subL_16.a1 * subL_16.p1) subL_16.b1 anchorTbl_66 := by
    rw [ha1_eq]; exact enc.enc_66
  have hE0_2 : AnchorEnclosed subL_16.isLam subL_16.nMax subL_16.p0 (subL_16.a0 + subL_16.a1 * subL_16.p0) subL_16.b2 anchorTbl_65 := by
    rw [ha0_eq]; exact enc.enc_65
  have hE1_2 : AnchorEnclosed subL_16.isLam subL_16.nMax subL_16.p1 (subL_16.a0 + subL_16.a1 * subL_16.p1) subL_16.b2 anchorTbl_67 := by
    rw [ha1_eq]; exact enc.enc_67
  by_cases hmid : p ≤ ((61 / 80) : ℝ)
  · have hLlo : ((subL_16.p0 + subL_16.tLo * (subL_16.p1 - subL_16.p0) : ℚ) : ℝ) = ((3 / 4) : ℝ) := by
      dsimp [subL_16]; push_cast; norm_num
    have hLhi : ((subL_16.p0 + subL_16.tHi * (subL_16.p1 - subL_16.p0) : ℚ) : ℝ) = ((61 / 80) : ℝ) := by
      dsimp [subL_16]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_64 anchorTbl_66 anchorTbl_65 anchorTbl_67 subL_16 subL_16_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 60 := by simpa [subL_16, LadderSubChordCert.n0] using hnt
        exact mpsCert_16_var n_t (by omega) ⟨30, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_16, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_16] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_16.b_fin : ℝ) = (336 : ℝ) := by
      have hnat : subL_16.b_fin = 336 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (336 : ℝ) ≤ Real.log 20 / (336 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_16] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_16.p0 + subR_16.tLo * (subR_16.p1 - subR_16.p0) : ℚ) : ℝ) = ((61 / 80) : ℝ) := by
      dsimp [subR_16]; push_cast; norm_num
    have hRhi : ((subR_16.p0 + subR_16.tHi * (subR_16.p1 - subR_16.p0) : ℚ) : ℝ) = ((31 / 40) : ℝ) := by
      dsimp [subR_16]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_64 anchorTbl_66 anchorTbl_65 anchorTbl_67 subR_16 subR_16_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 60 := by simpa [subR_16, LadderSubChordCert.n0] using hnt
        exact mpsCert_16_var n_t (by omega) ⟨30, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_16, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_16] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_16.b_fin : ℝ) = (336 : ℝ) := by
      have hnat : subR_16.b_fin = 336 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (336 : ℝ) ≤ Real.log 20 / (336 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_16] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_16
