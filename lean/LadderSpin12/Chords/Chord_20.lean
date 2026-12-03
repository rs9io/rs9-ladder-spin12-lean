import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_20

/-! Pure-kernel stitched chord certificate `B2_5` (`#20`, `[17/20, 7/8]`, `L_min = 160`, `b_fin = 144`). -/

namespace LadderSpin12.Chords.Chord_20

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_20

def subL_20 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 11
  b2 := 18
  eNum := 18
  eDen := 11
  kMult := 2
  p0 := (17 / 20)
  p1 := (7 / 8)
  a0 := (369607 / 500000)
  a1 := (51737 / 125000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1002813 / 1000000), [-32, -1468, -139, 10000]),
    (-1, (487039 / 1000000), [1346, -7817, 10000, -3536]),
    (1, (222729 / 500000), [10145, 100000, 59548, 29787]),
    (-1, (47551 / 125000), [2553, -10000, 3493, -1385]),
    (1, (292077 / 500000), [-493, -846, 9544, 10000]),
    (-1, (42843 / 100000), [530, -5279, 10000, -3190]),
    (1, (789987 / 1000000), [-109, -2466, 844, 10000]),
    (-1, (482589 / 1000000), [219, -3889, 10000, -6815])
  ]
  rays2 := [
    (1, (1002131 / 1000000), [-9, -1557, 134, 10000]),
    (-1, (266549 / 500000), [2579, -41999, 100000, -60372]),
    (1, (540419 / 1000000), [-2449, 11328, 100000, 78109]),
    (-1, (473047 / 1000000), [873, -8595, 10000, -3268]),
    (1, (647431 / 1000000), [-92, -1952, 5199, 10000]),
    (-1, (495497 / 1000000), [1214, -33432, 100000, -66271]),
    (1, (2057 / 2500), [50, -1766, -1223, 10000]),
    (-1, (532599 / 1000000), [43, -2786, 10000, -8513])
  ]
  lo1 := (9999939 / 10000000)
  lo1_lo := (999939 / 1000000)
  lo1_hi := (99993901 / 100000000)
  cap1_0 := (102848877 / 100000000)
  cap1_1 := (15383 / 50000000)
  cap1_2 := (462673 / 100000000)
  cap1_3 := (9466719 / 100000000)
  u1_ceil := (5595799 / 5000000)
  relTail := (153881 / 5000000)
  lo2 := (999969 / 1000000)
  lo2_lo := (24992251 / 25000000)
  lo2_hi := (19993801 / 20000000)
  cap2_0 := (798059 / 781250)
  cap2_1 := (8499 / 4000000)
  cap2_2 := (647001 / 50000000)
  cap2_3 := (1777677 / 12500000)
  chain := [((1217091 / 10000000), (73529 / 1250000)), ((356029 / 5000000), (2321 / 100000)), ((174381 / 10000000), (22237 / 10000000)), ((3633 / 5000000), (27 / 2000000))]

def subR_20 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 11
  b2 := 18
  eNum := 18
  eDen := 11
  kMult := 2
  p0 := (17 / 20)
  p1 := (7 / 8)
  a0 := (369607 / 500000)
  a1 := (51737 / 125000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (250699 / 250000), [-323, -1629, 3546, 10000]),
    (-1, (487099 / 1000000), [1407, -7989, 10000, -3426]),
    (1, (3561 / 8000), [10229, 100000, 59384, 29648]),
    (-1, (379873 / 1000000), [2564, -10000, 3449, -1374]),
    (1, (584029 / 1000000), [-4916, -8758, 95067, 100000]),
    (-1, (42751 / 100000), [546, -5330, 10000, -3094]),
    (1, (197461 / 250000), [-94, -2492, 728, 10000]),
    (-1, (12049 / 25000), [2349, -39373, 100000, -67697])
  ]
  rays2 := [
    (1, (8017 / 8000), [-6, -1547, 112, 10000]),
    (-1, (532753 / 1000000), [266, -4212, 10000, -6034]),
    (1, (107939 / 200000), [-248, 1166, 10000, 7788]),
    (-1, (236129 / 500000), [268, -4362, 10000, -3284]),
    (1, (647367 / 1000000), [-87, -1986, 5177, 10000]),
    (-1, (98941 / 200000), [1280, -33644, 100000, -65665]),
    (1, (822699 / 1000000), [57, -1759, -1346, 10000]),
    (-1, (132943 / 250000), [496, -28075, 100000, -85036])
  ]
  lo1 := (499997 / 500000)
  lo1_lo := (49997 / 50000)
  lo1_hi := (99994001 / 100000000)
  cap1_0 := (102831443 / 100000000)
  cap1_1 := (30537 / 100000000)
  cap1_2 := (115421 / 25000000)
  cap1_3 := (2362399 / 25000000)
  u1_ceil := (5591997 / 5000000)
  relTail := (60911 / 2000000)
  lo2 := (9999693 / 10000000)
  lo2_lo := (12496163 / 12500000)
  lo2_hi := (19993861 / 20000000)
  cap2_0 := (25536359 / 25000000)
  cap2_1 := (41929 / 20000000)
  cap2_2 := (323181 / 25000000)
  cap2_3 := (14203969 / 100000000)
  chain := [((299243 / 2500000), (582373 / 10000000)), ((342681 / 5000000), (221471 / 10000000)), ((79813 / 5000000), (2463 / 1250000)), ((6037 / 10000000), (13 / 1250000))]

theorem subL_20_ok : checkLadderSubChord anchorTbl_80 anchorTbl_82 anchorTbl_81 anchorTbl_83 subL_20 = true := by
  decide +kernel

theorem subR_20_ok : checkLadderSubChord anchorTbl_80 anchorTbl_82 anchorTbl_81 anchorTbl_83 subR_20 = true := by
  decide +kernel

theorem chord_20_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((17 / 20) : ℝ) ≤ p → p ≤ ((7 / 8) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 160 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (144 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_20.a0 + subL_20.a1 * subL_20.p0 = (681891 / 625000) := by
    dsimp [subL_20]; norm_num
  have ha1_eq : subL_20.a0 + subL_20.a1 * subL_20.p1 = (1101373 / 1000000) := by
    dsimp [subL_20]; norm_num
  have hE0_1 : AnchorEnclosed subL_20.isLam subL_20.nMax subL_20.p0 (subL_20.a0 + subL_20.a1 * subL_20.p0) subL_20.b1 anchorTbl_80 := by
    rw [ha0_eq]; exact enc.enc_80
  have hE1_1 : AnchorEnclosed subL_20.isLam subL_20.nMax subL_20.p1 (subL_20.a0 + subL_20.a1 * subL_20.p1) subL_20.b1 anchorTbl_82 := by
    rw [ha1_eq]; exact enc.enc_82
  have hE0_2 : AnchorEnclosed subL_20.isLam subL_20.nMax subL_20.p0 (subL_20.a0 + subL_20.a1 * subL_20.p0) subL_20.b2 anchorTbl_81 := by
    rw [ha0_eq]; exact enc.enc_81
  have hE1_2 : AnchorEnclosed subL_20.isLam subL_20.nMax subL_20.p1 (subL_20.a0 + subL_20.a1 * subL_20.p1) subL_20.b2 anchorTbl_83 := by
    rw [ha1_eq]; exact enc.enc_83
  by_cases hmid : p ≤ ((69 / 80) : ℝ)
  · have hLlo : ((subL_20.p0 + subL_20.tLo * (subL_20.p1 - subL_20.p0) : ℚ) : ℝ) = ((17 / 20) : ℝ) := by
      dsimp [subL_20]; push_cast; norm_num
    have hLhi : ((subL_20.p0 + subL_20.tHi * (subL_20.p1 - subL_20.p0) : ℚ) : ℝ) = ((69 / 80) : ℝ) := by
      dsimp [subL_20]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_80 anchorTbl_82 anchorTbl_81 anchorTbl_83 subL_20 subL_20_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subL_20, LadderSubChordCert.n0] using hnt
        exact mpsCert_20_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_20, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_20] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_20.b_fin : ℝ) = (144 : ℝ) := by
      have hnat : subL_20.b_fin = 144 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (144 : ℝ) ≤ Real.log 20 / (144 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_20] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_20.p0 + subR_20.tLo * (subR_20.p1 - subR_20.p0) : ℚ) : ℝ) = ((69 / 80) : ℝ) := by
      dsimp [subR_20]; push_cast; norm_num
    have hRhi : ((subR_20.p0 + subR_20.tHi * (subR_20.p1 - subR_20.p0) : ℚ) : ℝ) = ((7 / 8) : ℝ) := by
      dsimp [subR_20]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_80 anchorTbl_82 anchorTbl_81 anchorTbl_83 subR_20 subR_20_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subR_20, LadderSubChordCert.n0] using hnt
        exact mpsCert_20_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_20, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_20] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_20.b_fin : ℝ) = (144 : ℝ) := by
      have hnat : subR_20.b_fin = 144 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (144 : ℝ) ≤ Real.log 20 / (144 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_20] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_20
