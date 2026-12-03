import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_22

/-! Pure-kernel stitched chord certificate `B2_7` (`#22`, `[9/10, 19/20]`, `L_min = 320`, `b_fin = 240`). -/

namespace LadderSpin12.Chords.Chord_22

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_22

def subL_22 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 9
  b2 := 15
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := (9 / 10)
  p1 := (19 / 20)
  a0 := (721783 / 1000000)
  a1 := (433417 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1004839 / 1000000), [-389, -1495, 3988, 10000]),
    (-1, (496413 / 1000000), [39387, -100000, 69913, -10132]),
    (1, (446147 / 1000000), [9684, 10000, 5017, 2364]),
    (-1, (51331 / 125000), [3768, -10000, 3229, -1517]),
    (1, (572391 / 1000000), [288, 10000, 9094, 6312]),
    (-1, (44501 / 100000), [34835, -100000, 42789, -18084]),
    (1, (775639 / 1000000), [-6415, -25564, 51403, 100000]),
    (-1, (499951 / 1000000), [2892, -10000, 9070, -1904])
  ]
  rays2 := [
    (1, (50147 / 50000), [-541, -631, 6199, 10000]),
    (-1, (140751 / 250000), [2574, -10000, 9374, -2123]),
    (1, (137373 / 250000), [-260, 100000, 78937, 48568]),
    (-1, (251129 / 500000), [17725, -100000, 56798, -26566]),
    (1, (10072 / 15625), [-798, 3571, 10000, 9184]),
    (-1, (262931 / 500000), [12658, -80345, 100000, -30798]),
    (1, (162321 / 200000), [-467, -1924, 5604, 10000]),
    (-1, (564379 / 1000000), [922, -6688, 10000, -3546])
  ]
  lo1 := (9999969 / 10000000)
  lo1_lo := (999969 / 1000000)
  lo1_hi := (99996901 / 100000000)
  cap1_0 := (104945743 / 100000000)
  cap1_1 := (6249 / 20000000)
  cap1_2 := (37751 / 10000000)
  cap1_3 := (3940637 / 50000000)
  u1_ceil := (12131173 / 10000000)
  relTail := (760383 / 10000000)
  lo2 := (4999911 / 5000000)
  lo2_lo := (99982201 / 100000000)
  lo2_hi := (49991101 / 50000000)
  cap2_0 := (102979203 / 100000000)
  cap2_1 := (125483 / 50000000)
  cap2_2 := (619337 / 50000000)
  cap2_3 := (12400727 / 100000000)
  chain := [((11157 / 125000), (681683 / 5000000)), ((783793 / 10000000), (1033537 / 10000000)), ((489937 / 10000000), (47401 / 1000000)), ((8071 / 625000), (847 / 125000)), ((2779 / 5000000), (127 / 1250000))]

def subR_22 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 9
  b2 := 15
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := (9 / 10)
  p1 := (19 / 20)
  a0 := (721783 / 1000000)
  a1 := (433417 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (251149 / 250000), [-784, 515, 7006, 10000]),
    (-1, (62031 / 125000), [40375, -100000, 68474, -9650]),
    (1, (445267 / 1000000), [10000, 9899, 4947, 2320]),
    (-1, (407879 / 1000000), [39258, -100000, 31730, -14867]),
    (1, (143041 / 250000), [333, 10000, 8980, 6215]),
    (-1, (55521 / 125000), [3534, -10000, 4081, -1791]),
    (1, (388043 / 500000), [-608, -2709, 4895, 10000]),
    (-1, (249477 / 500000), [2923, -10000, 8944, -1812])
  ]
  rays2 := [
    (1, (1002933 / 1000000), [-538, -624, 6171, 10000]),
    (-1, (28069 / 50000), [10182, -69323, 100000, -40887]),
    (1, (13687 / 25000), [-31, 10000, 7793, 4764]),
    (-1, (499253 / 1000000), [1784, -10000, 5528, -2590]),
    (1, (2013 / 3125), [-826, 3536, 10000, 9218]),
    (-1, (32767 / 62500), [1295, -8116, 10000, -3041]),
    (1, (811129 / 1000000), [-445, -2107, 5432, 10000]),
    (-1, (140601 / 250000), [9440, -67308, 100000, -34776])
  ]
  lo1 := (999997 / 1000000)
  lo1_lo := (99997 / 100000)
  lo1_hi := (99997001 / 100000000)
  cap1_0 := (104692229 / 100000000)
  cap1_1 := (6127 / 20000000)
  cap1_2 := (23501 / 6250000)
  cap1_3 := (7926811 / 100000000)
  u1_ceil := (12014363 / 10000000)
  relTail := (692199 / 10000000)
  lo2 := (4999913 / 5000000)
  lo2_lo := (99982601 / 100000000)
  lo2_hi := (49991301 / 50000000)
  cap2_0 := (6435751 / 6250000)
  cap2_1 := (241927 / 100000000)
  cap2_2 := (307523 / 25000000)
  cap2_3 := (1232819 / 10000000)
  chain := [((881921 / 10000000), (1252863 / 10000000)), ((351709 / 5000000), (823649 / 10000000)), ((68073 / 2000000), (131581 / 5000000)), ((25341 / 5000000), (1131 / 625000))]

theorem subL_22_ok : checkLadderSubChord anchorTbl_88 anchorTbl_90 anchorTbl_89 anchorTbl_91 subL_22 = true := by
  decide +kernel

theorem subR_22_ok : checkLadderSubChord anchorTbl_88 anchorTbl_90 anchorTbl_89 anchorTbl_91 subR_22 = true := by
  decide +kernel

theorem chord_22_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((9 / 10) : ℝ) ≤ p → p ≤ ((19 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 320 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (240 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_22.a0 + subL_22.a1 * subL_22.p0 = (11118583 / 10000000) := by
    dsimp [subL_22]; norm_num
  have ha1_eq : subL_22.a0 + subL_22.a1 * subL_22.p1 = (22670583 / 20000000) := by
    dsimp [subL_22]; norm_num
  have hE0_1 : AnchorEnclosed subL_22.isLam subL_22.nMax subL_22.p0 (subL_22.a0 + subL_22.a1 * subL_22.p0) subL_22.b1 anchorTbl_88 := by
    rw [ha0_eq]; exact enc.enc_88
  have hE1_1 : AnchorEnclosed subL_22.isLam subL_22.nMax subL_22.p1 (subL_22.a0 + subL_22.a1 * subL_22.p1) subL_22.b1 anchorTbl_90 := by
    rw [ha1_eq]; exact enc.enc_90
  have hE0_2 : AnchorEnclosed subL_22.isLam subL_22.nMax subL_22.p0 (subL_22.a0 + subL_22.a1 * subL_22.p0) subL_22.b2 anchorTbl_89 := by
    rw [ha0_eq]; exact enc.enc_89
  have hE1_2 : AnchorEnclosed subL_22.isLam subL_22.nMax subL_22.p1 (subL_22.a0 + subL_22.a1 * subL_22.p1) subL_22.b2 anchorTbl_91 := by
    rw [ha1_eq]; exact enc.enc_91
  by_cases hmid : p ≤ ((37 / 40) : ℝ)
  · have hLlo : ((subL_22.p0 + subL_22.tLo * (subL_22.p1 - subL_22.p0) : ℚ) : ℝ) = ((9 / 10) : ℝ) := by
      dsimp [subL_22]; push_cast; norm_num
    have hLhi : ((subL_22.p0 + subL_22.tHi * (subL_22.p1 - subL_22.p0) : ℚ) : ℝ) = ((37 / 40) : ℝ) := by
      dsimp [subL_22]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_88 anchorTbl_90 anchorTbl_89 anchorTbl_91 subL_22 subL_22_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subL_22, LadderSubChordCert.n0] using hnt
        exact mpsCert_22_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_22, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_22] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_22.b_fin : ℝ) = (240 : ℝ) := by
      have hnat : subL_22.b_fin = 240 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (240 : ℝ) ≤ Real.log 20 / (240 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_22] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_22.p0 + subR_22.tLo * (subR_22.p1 - subR_22.p0) : ℚ) : ℝ) = ((37 / 40) : ℝ) := by
      dsimp [subR_22]; push_cast; norm_num
    have hRhi : ((subR_22.p0 + subR_22.tHi * (subR_22.p1 - subR_22.p0) : ℚ) : ℝ) = ((19 / 20) : ℝ) := by
      dsimp [subR_22]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_88 anchorTbl_90 anchorTbl_89 anchorTbl_91 subR_22 subR_22_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subR_22, LadderSubChordCert.n0] using hnt
        exact mpsCert_22_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_22, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_22] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_22.b_fin : ℝ) = (120 : ℝ) := by
      have hnat : subR_22.b_fin = 120 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (240 : ℝ) ≤ Real.log 20 / (120 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_22] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_22
