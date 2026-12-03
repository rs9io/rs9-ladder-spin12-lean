import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_19

/-! Pure-kernel stitched chord certificate `B2_4` (`#19`, `[33/40, 17/20]`, `L_min = 160`, `b_fin = 144`). -/

namespace LadderSpin12.Chords.Chord_19

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_19

def subL_19 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 11
  b2 := 18
  eNum := 18
  eDen := 11
  kMult := 2
  p0 := (33 / 40)
  p1 := (17 / 20)
  a0 := (373029 / 500000)
  a1 := (50729 / 125000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (25081 / 25000), [-316, -1644, 3295, 10000]),
    (-1, (1239 / 2500), [11706, -73001, 100000, -38738]),
    (1, (45121 / 100000), [9419, 100000, 60803, 30876]),
    (-1, (386187 / 1000000), [2501, -10000, 3662, -1449]),
    (1, (591219 / 1000000), [-4796, -9402, 93240, 100000]),
    (-1, (1739 / 4000), [480, -5107, 10000, -3490]),
    (1, (398309 / 500000), [-116, -2413, 740, 10000]),
    (-1, (7648 / 15625), [167, -3714, 10000, -7006])
  ]
  rays2 := [
    (1, (200483 / 200000), [-11, -1566, 85, 10000]),
    (-1, (270451 / 500000), [221, -4076, 10000, -6124]),
    (1, (8532 / 15625), [-2337, 9581, 100000, 79465]),
    (-1, (478479 / 1000000), [235, -4192, 10000, -3456]),
    (1, (163939 / 250000), [-96, -1897, 4969, 10000]),
    (-1, (250723 / 500000), [1022, -32484, 100000, -68997]),
    (1, (414897 / 500000), [43, -1747, -1204, 10000]),
    (-1, (53977 / 100000), [23, -2690, 10000, -8624])
  ]
  lo1 := (1999983 / 2000000)
  lo1_lo := (199983 / 200000)
  lo1_hi := (99991501 / 100000000)
  cap1_0 := (2065753 / 2000000)
  cap1_1 := (17489 / 50000000)
  cap1_2 := (32611 / 6250000)
  cap1_3 := (10292033 / 100000000)
  u1_ceil := (1423091 / 1250000)
  relTail := (98379 / 2500000)
  lo2 := (4999783 / 5000000)
  lo2_lo := (780911 / 781250)
  lo2_hi := (99956609 / 100000000)
  cap2_0 := (20488283 / 20000000)
  cap2_1 := (235673 / 100000000)
  cap2_2 := (1470357 / 100000000)
  cap2_3 := (619103 / 4000000)
  chain := [((711529 / 5000000), (742899 / 10000000)), ((548621 / 5000000), (1509 / 31250)), ((132601 / 2500000), (137597 / 10000000)), ((85437 / 10000000), (683 / 1000000))]

def subR_19 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 11
  b2 := 18
  eNum := 18
  eDen := 11
  kMult := 2
  p0 := (33 / 40)
  p1 := (17 / 20)
  a0 := (373029 / 500000)
  a1 := (50729 / 125000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1003213 / 1000000), [-309, -1651, 3246, 10000]),
    (-1, (99139 / 200000), [1228, -7466, 10000, -3767]),
    (1, (450839 / 1000000), [946, 10000, 6063, 3073]),
    (-1, (385639 / 1000000), [2511, -10000, 3615, -1436]),
    (1, (591091 / 1000000), [-4769, -9758, 92825, 100000]),
    (-1, (433859 / 1000000), [496, -5157, 10000, -3393]),
    (1, (398229 / 500000), [-101, -2437, 619, 10000]),
    (-1, (244441 / 500000), [183, -3761, 10000, -6965])
  ]
  rays2 := [
    (1, (1002407 / 1000000), [-8, -1555, 57, 10000]),
    (-1, (540579 / 1000000), [2286, -40856, 100000, -61228]),
    (1, (109073 / 200000), [-2366, 9807, 100000, 79260]),
    (-1, (119281 / 250000), [243, -4226, 10000, -3411]),
    (1, (655669 / 1000000), [-90, -1931, 4942, 10000]),
    (-1, (62587 / 125000), [109, -3270, 10000, -6844]),
    (1, (414827 / 500000), [50, -1739, -1331, 10000]),
    (-1, (538973 / 1000000), [29, -2712, 10000, -8615])
  ]
  lo1 := (2499979 / 2500000)
  lo1_lo := (249979 / 250000)
  lo1_hi := (99991601 / 100000000)
  cap1_0 := (6453741 / 6250000)
  cap1_1 := (34691 / 100000000)
  cap1_2 := (65081 / 12500000)
  cap1_3 := (513569 / 5000000)
  u1_ceil := (11372451 / 10000000)
  relTail := (387823 / 10000000)
  lo2 := (999957 / 1000000)
  lo2_lo := (6247313 / 6250000)
  lo2_hi := (99957009 / 100000000)
  cap2_0 := (2560831 / 2500000)
  cap2_1 := (232741 / 100000000)
  cap2_2 := (183551 / 12500000)
  cap2_3 := (7725741 / 50000000)
  chain := [((1398099 / 10000000), (2931 / 40000)), ((1050401 / 10000000), (226581 / 5000000)), ((47363 / 1000000), (57561 / 5000000)), ((65827 / 10000000), (1141 / 2500000))]

theorem subL_19_ok : checkLadderSubChord anchorTbl_76 anchorTbl_78 anchorTbl_77 anchorTbl_79 subL_19 = true := by
  decide +kernel

theorem subR_19_ok : checkLadderSubChord anchorTbl_76 anchorTbl_78 anchorTbl_77 anchorTbl_79 subR_19 = true := by
  decide +kernel

theorem chord_19_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((33 / 40) : ℝ) ≤ p → p ≤ ((17 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 160 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (144 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_19.a0 + subL_19.a1 * subL_19.p0 = (5404347 / 5000000) := by
    dsimp [subL_19]; norm_num
  have ha1_eq : subL_19.a0 + subL_19.a1 * subL_19.p1 = (1363769 / 1250000) := by
    dsimp [subL_19]; norm_num
  have hE0_1 : AnchorEnclosed subL_19.isLam subL_19.nMax subL_19.p0 (subL_19.a0 + subL_19.a1 * subL_19.p0) subL_19.b1 anchorTbl_76 := by
    rw [ha0_eq]; exact enc.enc_76
  have hE1_1 : AnchorEnclosed subL_19.isLam subL_19.nMax subL_19.p1 (subL_19.a0 + subL_19.a1 * subL_19.p1) subL_19.b1 anchorTbl_78 := by
    rw [ha1_eq]; exact enc.enc_78
  have hE0_2 : AnchorEnclosed subL_19.isLam subL_19.nMax subL_19.p0 (subL_19.a0 + subL_19.a1 * subL_19.p0) subL_19.b2 anchorTbl_77 := by
    rw [ha0_eq]; exact enc.enc_77
  have hE1_2 : AnchorEnclosed subL_19.isLam subL_19.nMax subL_19.p1 (subL_19.a0 + subL_19.a1 * subL_19.p1) subL_19.b2 anchorTbl_79 := by
    rw [ha1_eq]; exact enc.enc_79
  by_cases hmid : p ≤ ((67 / 80) : ℝ)
  · have hLlo : ((subL_19.p0 + subL_19.tLo * (subL_19.p1 - subL_19.p0) : ℚ) : ℝ) = ((33 / 40) : ℝ) := by
      dsimp [subL_19]; push_cast; norm_num
    have hLhi : ((subL_19.p0 + subL_19.tHi * (subL_19.p1 - subL_19.p0) : ℚ) : ℝ) = ((67 / 80) : ℝ) := by
      dsimp [subL_19]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_76 anchorTbl_78 anchorTbl_77 anchorTbl_79 subL_19 subL_19_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subL_19, LadderSubChordCert.n0] using hnt
        exact mpsCert_19_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_19, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_19] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_19.b_fin : ℝ) = (144 : ℝ) := by
      have hnat : subL_19.b_fin = 144 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (144 : ℝ) ≤ Real.log 20 / (144 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_19] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_19.p0 + subR_19.tLo * (subR_19.p1 - subR_19.p0) : ℚ) : ℝ) = ((67 / 80) : ℝ) := by
      dsimp [subR_19]; push_cast; norm_num
    have hRhi : ((subR_19.p0 + subR_19.tHi * (subR_19.p1 - subR_19.p0) : ℚ) : ℝ) = ((17 / 20) : ℝ) := by
      dsimp [subR_19]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_76 anchorTbl_78 anchorTbl_77 anchorTbl_79 subR_19 subR_19_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subR_19, LadderSubChordCert.n0] using hnt
        exact mpsCert_19_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_19, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_19] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_19.b_fin : ℝ) = (144 : ℝ) := by
      have hnat : subR_19.b_fin = 144 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (144 : ℝ) ≤ Real.log 20 / (144 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_19] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_19
