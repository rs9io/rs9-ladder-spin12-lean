import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_11

/-! Pure-kernel stitched chord certificate `B1_4` (`#11`, `[6/5, 13/10]`, `L_min = 64`, `b_fin = 48`). -/

namespace LadderSpin12.Chords.Chord_11

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_11

def subL_11 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 7
  b2 := 12
  eNum := 12
  eDen := 7
  kMult := 2
  p0 := (6 / 5)
  p1 := (13 / 10)
  a0 := (628177 / 1000000)
  a1 := (260057 / 500000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (502591 / 500000), [-1005, 3428, 10000]),
    (-1, (228357 / 500000), [8575, -10000, 1557]),
    (1, (372909 / 1000000), [100000, 37448, 13979]),
    (-1, (370251 / 1000000), [100000, -37288, 13775]),
    (1, (12473 / 25000), [10000, 9670, 5736]),
    (-1, (430161 / 1000000), [4426, -10000, 2637]),
    (1, (704817 / 1000000), [-2109, 5277, 10000]),
    (-1, (466267 / 1000000), [5358, -10000, 2626])
  ]
  rays2 := [
    (1, (1004663 / 1000000), [-845, 5942, 10000]),
    (-1, (541271 / 1000000), [6066, -10000, 3951]),
    (1, (99117 / 200000), [10000, 5088, 2534]),
    (-1, (242527 / 500000), [10000, -5579, 2620]),
    (1, (585369 / 1000000), [-3258, 100000, 89628]),
    (-1, (505767 / 1000000), [2867, -10000, 4497]),
    (1, (376169 / 500000), [-17638, 36804, 100000]),
    (-1, (54631 / 100000), [4362, -10000, 4415])
  ]
  lo1 := (9999987 / 10000000)
  lo1_lo := (1249987 / 1250000)
  lo1_hi := (99998961 / 100000000)
  cap1_0 := (52110787 / 50000000)
  cap1_1 := (9349 / 25000000)
  cap1_2 := (191963 / 50000000)
  cap1_3 := (761239 / 12500000)
  u1_ceil := (5899497 / 5000000)
  relTail := (105667 / 2000000)
  lo2 := (9999913 / 10000000)
  lo2_lo := (1249913 / 1250000)
  lo2_hi := (99993041 / 100000000)
  cap2_0 := (51895927 / 50000000)
  cap2_1 := (36387 / 10000000)
  cap2_2 := (1378599 / 100000000)
  cap2_3 := (10263701 / 100000000)
  chain := [((603711 / 10000000), (489231 / 5000000)), ((40791 / 1250000), (182423 / 5000000)), ((59481 / 10000000), (6991 / 2000000))]

def subR_11 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 7
  b2 := 12
  eNum := 12
  eDen := 7
  kMult := 2
  p0 := (6 / 5)
  p1 := (13 / 10)
  a0 := (628177 / 1000000)
  a1 := (260057 / 500000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1004767 / 1000000), [262, 6864, 10000]),
    (-1, (113441 / 250000), [87528, -100000, 13817]),
    (1, (368373 / 1000000), [10000, 3697, 1363]),
    (-1, (365601 / 1000000), [10000, -3679, 1342]),
    (1, (62219 / 125000), [10000, 9301, 5472]),
    (-1, (213131 / 500000), [4573, -10000, 2581]),
    (1, (704699 / 1000000), [-2248, 5306, 10000]),
    (-1, (462613 / 1000000), [5392, -10000, 2460])
  ]
  rays2 := [
    (1, (1004669 / 1000000), [-769, 6163, 10000]),
    (-1, (538949 / 1000000), [6303, -10000, 3733]),
    (1, (491579 / 1000000), [10000, 5027, 2482]),
    (-1, (240291 / 500000), [10000, -7203, 3191]),
    (1, (581683 / 1000000), [-1156, 100000, 86460]),
    (-1, (500349 / 1000000), [295603, -1000000, 419857]),
    (1, (376077 / 500000), [-1848, 3566, 10000]),
    (-1, (270809 / 500000), [2919, -10000, 7694])
  ]
  lo1 := (2499997 / 2500000)
  lo1_lo := (312497 / 312500)
  lo1_hi := (99999041 / 100000000)
  cap1_0 := (103877839 / 100000000)
  cap1_1 := (33909 / 100000000)
  cap1_2 := (75359 / 20000000)
  cap1_3 := (38011 / 625000)
  u1_ceil := (1164409 / 1000000)
  relTail := (452767 / 10000000)
  lo2 := (9999913 / 10000000)
  lo2_lo := (1249913 / 1250000)
  lo2_hi := (99993041 / 100000000)
  cap2_0 := (103796813 / 100000000)
  cap2_1 := (170497 / 50000000)
  cap2_2 := (1310663 / 100000000)
  cap2_3 := (10243637 / 100000000)
  chain := [((298849 / 5000000), (211887 / 2500000)), ((278317 / 10000000), (10393 / 400000)), ((931 / 250000), (8411 / 5000000))]

theorem subL_11_ok : checkLadderSubChord anchorTbl_44 anchorTbl_46 anchorTbl_45 anchorTbl_47 subL_11 = true := by
  decide +kernel

theorem subR_11_ok : checkLadderSubChord anchorTbl_44 anchorTbl_46 anchorTbl_45 anchorTbl_47 subR_11 = true := by
  decide +kernel

theorem chord_11_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((6 / 5) : ℝ) ≤ p → p ≤ ((13 / 10) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 64 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (48 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_11.a0 + subL_11.a1 * subL_11.p0 = (6261569 / 5000000) := by
    dsimp [subL_11]; norm_num
  have ha1_eq : subL_11.a0 + subL_11.a1 * subL_11.p1 = (3260813 / 2500000) := by
    dsimp [subL_11]; norm_num
  have hE0_1 : AnchorEnclosed subL_11.isLam subL_11.nMax subL_11.p0 (subL_11.a0 + subL_11.a1 * subL_11.p0) subL_11.b1 anchorTbl_44 := by
    rw [ha0_eq]; exact enc.enc_44
  have hE1_1 : AnchorEnclosed subL_11.isLam subL_11.nMax subL_11.p1 (subL_11.a0 + subL_11.a1 * subL_11.p1) subL_11.b1 anchorTbl_46 := by
    rw [ha1_eq]; exact enc.enc_46
  have hE0_2 : AnchorEnclosed subL_11.isLam subL_11.nMax subL_11.p0 (subL_11.a0 + subL_11.a1 * subL_11.p0) subL_11.b2 anchorTbl_45 := by
    rw [ha0_eq]; exact enc.enc_45
  have hE1_2 : AnchorEnclosed subL_11.isLam subL_11.nMax subL_11.p1 (subL_11.a0 + subL_11.a1 * subL_11.p1) subL_11.b2 anchorTbl_47 := by
    rw [ha1_eq]; exact enc.enc_47
  by_cases hmid : p ≤ ((5 / 4) : ℝ)
  · have hLlo : ((subL_11.p0 + subL_11.tLo * (subL_11.p1 - subL_11.p0) : ℚ) : ℝ) = ((6 / 5) : ℝ) := by
      dsimp [subL_11]; push_cast; norm_num
    have hLhi : ((subL_11.p0 + subL_11.tHi * (subL_11.p1 - subL_11.p0) : ℚ) : ℝ) = ((5 / 4) : ℝ) := by
      dsimp [subL_11]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_44 anchorTbl_46 anchorTbl_45 anchorTbl_47 subL_11 subL_11_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_11, LadderSubChordCert.n0] using hnt
        exact mpsCert_11_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_11, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_11] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_11.b_fin : ℝ) = (48 : ℝ) := by
      have hnat : subL_11.b_fin = 48 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (48 : ℝ) ≤ Real.log 20 / (48 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_11] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_11.p0 + subR_11.tLo * (subR_11.p1 - subR_11.p0) : ℚ) : ℝ) = ((5 / 4) : ℝ) := by
      dsimp [subR_11]; push_cast; norm_num
    have hRhi : ((subR_11.p0 + subR_11.tHi * (subR_11.p1 - subR_11.p0) : ℚ) : ℝ) = ((13 / 10) : ℝ) := by
      dsimp [subR_11]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_44 anchorTbl_46 anchorTbl_45 anchorTbl_47 subR_11 subR_11_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_11, LadderSubChordCert.n0] using hnt
        exact mpsCert_11_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_11, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_11] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_11.b_fin : ℝ) = (48 : ℝ) := by
      have hnat : subR_11.b_fin = 48 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (48 : ℝ) ≤ Real.log 20 / (48 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_11] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_11
