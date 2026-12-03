import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_21

/-! Pure-kernel stitched chord certificate `B2_6` (`#21`, `[7/8, 9/10]`, `L_min = 80`, `b_fin = 72`). -/

namespace LadderSpin12.Chords.Chord_21

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_21

def subL_21 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 11
  b2 := 18
  eNum := 18
  eDen := 11
  kMult := 2
  p0 := (7 / 8)
  p1 := (9 / 10)
  a0 := (11442 / 15625)
  a1 := (421813 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (250631 / 250000), [-43, -1457, 50, 10000]),
    (-1, (239301 / 500000), [1531, -8351, 10000, -3189]),
    (1, (439853 / 1000000), [10959, 100000, 58364, 28759]),
    (-1, (374927 / 1000000), [26069, -100000, 33378, -13275]),
    (1, (577233 / 1000000), [-5098, -7340, 97585, 100000]),
    (-1, (211151 / 500000), [580, -5449, 10000, -2902]),
    (1, (156689 / 200000), [-101, -2524, 955, 10000]),
    (-1, (23799 / 50000), [27014, -406484, 1000000, -661858])
  ]
  rays2 := [
    (1, (501013 / 500000), [-7, -1552, 194, 10000]),
    (-1, (131449 / 250000), [295, -4325, 10000, -5950]),
    (1, (532719 / 1000000), [-483, 6983, 10000, 6658]),
    (-1, (233223 / 500000), [9438, -90129, 100000, -32184]),
    (1, (639429 / 1000000), [-89, -2006, 5430, 10000]),
    (-1, (97969 / 200000), [1404, -34349, 100000, -63540]),
    (1, (101999 / 125000), [575, -17888, -12342, 100000]),
    (-1, (525963 / 1000000), [63, -2879, 10000, -8406])
  ]
  lo1 := (2499989 / 2500000)
  lo1_lo := (249989 / 250000)
  lo1_hi := (99995601 / 100000000)
  cap1_0 := (51276431 / 50000000)
  cap1_1 := (27107 / 100000000)
  cap1_2 := (6417 / 1562500)
  cap1_3 := (544459 / 6250000)
  u1_ceil := (11062651 / 10000000)
  relTail := (255167 / 10000000)
  lo2 := (4999889 / 5000000)
  lo2_lo := (49988901 / 50000000)
  lo2_hi := (99977803 / 100000000)
  cap2_0 := (25511143 / 25000000)
  cap2_1 := (18407 / 10000000)
  cap2_2 := (1142677 / 100000000)
  cap2_3 := (1308757 / 10000000)
  chain := [((1042247 / 10000000), (98289 / 2000000)), ((482523 / 10000000), (131407 / 10000000)), ((70411 / 10000000), (5811 / 10000000))]

def subR_21 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 11
  b2 := 18
  eNum := 18
  eDen := 11
  kMult := 2
  p0 := (7 / 8)
  p1 := (9 / 10)
  a0 := (11442 / 15625)
  a1 := (421813 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (200503 / 200000), [-338, -1603, 3846, 10000]),
    (-1, (239311 / 500000), [1595, -8530, 10000, -3076]),
    (1, (439789 / 1000000), [-387, 10000, 8017, 4231]),
    (-1, (374707 / 1000000), [26446, -100000, 32829, -13172]),
    (1, (577103 / 1000000), [-509, -757, 9726, 10000]),
    (-1, (210679 / 500000), [597, -5502, 10000, -2809]),
    (1, (783321 / 1000000), [-86, -2553, 844, 10000]),
    (-1, (475313 / 1000000), [287, -4114, 10000, -6569])
  ]
  rays2 := [
    (1, (50101 / 50000), [-5, -1544, 180, 10000]),
    (-1, (525427 / 1000000), [3039, -43392, 100000, -59449]),
    (1, (266119 / 500000), [-497, 7053, 10000, 6648]),
    (-1, (465699 / 1000000), [963, -9127, 10000, -3218]),
    (1, (639381 / 1000000), [-83, -2041, 5413, 10000]),
    (-1, (244507 / 500000), [147, -3456, 10000, -6289]),
    (1, (815931 / 1000000), [64, -1783, -1354, 10000]),
    (-1, (52511 / 100000), [70, -2900, 10000, -8396])
  ]
  lo1 := (2499989 / 2500000)
  lo1_lo := (249989 / 250000)
  lo1_hi := (99995601 / 100000000)
  cap1_0 := (12817957 / 12500000)
  cap1_1 := (6767 / 25000000)
  cap1_2 := (102441 / 25000000)
  cap1_3 := (4348783 / 50000000)
  u1_ceil := (2764667 / 2500000)
  relTail := (63401 / 2500000)
  lo2 := (9999779 / 10000000)
  lo2_lo := (49988951 / 50000000)
  lo2_hi := (99977903 / 100000000)
  cap2_0 := (51019231 / 50000000)
  cap2_1 := (36483 / 20000000)
  cap2_2 := (1141819 / 100000000)
  cap2_3 := (1307779 / 10000000)
  chain := [((1026271 / 10000000), (244273 / 5000000)), ((46693 / 1000000), (127213 / 10000000)), ((13119 / 2000000), (107 / 200000))]

theorem subL_21_ok : checkLadderSubChord anchorTbl_84 anchorTbl_86 anchorTbl_85 anchorTbl_87 subL_21 = true := by
  decide +kernel

theorem subR_21_ok : checkLadderSubChord anchorTbl_84 anchorTbl_86 anchorTbl_85 anchorTbl_87 subR_21 = true := by
  decide +kernel

theorem chord_21_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((7 / 8) : ℝ) ≤ p → p ≤ ((9 / 10) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 80 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (72 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_21.a0 + subL_21.a1 * subL_21.p0 = (1762199 / 1600000) := by
    dsimp [subL_21]; norm_num
  have ha1_eq : subL_21.a0 + subL_21.a1 * subL_21.p1 = (11119197 / 10000000) := by
    dsimp [subL_21]; norm_num
  have hE0_1 : AnchorEnclosed subL_21.isLam subL_21.nMax subL_21.p0 (subL_21.a0 + subL_21.a1 * subL_21.p0) subL_21.b1 anchorTbl_84 := by
    rw [ha0_eq]; exact enc.enc_84
  have hE1_1 : AnchorEnclosed subL_21.isLam subL_21.nMax subL_21.p1 (subL_21.a0 + subL_21.a1 * subL_21.p1) subL_21.b1 anchorTbl_86 := by
    rw [ha1_eq]; exact enc.enc_86
  have hE0_2 : AnchorEnclosed subL_21.isLam subL_21.nMax subL_21.p0 (subL_21.a0 + subL_21.a1 * subL_21.p0) subL_21.b2 anchorTbl_85 := by
    rw [ha0_eq]; exact enc.enc_85
  have hE1_2 : AnchorEnclosed subL_21.isLam subL_21.nMax subL_21.p1 (subL_21.a0 + subL_21.a1 * subL_21.p1) subL_21.b2 anchorTbl_87 := by
    rw [ha1_eq]; exact enc.enc_87
  by_cases hmid : p ≤ ((71 / 80) : ℝ)
  · have hLlo : ((subL_21.p0 + subL_21.tLo * (subL_21.p1 - subL_21.p0) : ℚ) : ℝ) = ((7 / 8) : ℝ) := by
      dsimp [subL_21]; push_cast; norm_num
    have hLhi : ((subL_21.p0 + subL_21.tHi * (subL_21.p1 - subL_21.p0) : ℚ) : ℝ) = ((71 / 80) : ℝ) := by
      dsimp [subL_21]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_84 anchorTbl_86 anchorTbl_85 anchorTbl_87 subL_21 subL_21_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subL_21, LadderSubChordCert.n0] using hnt
        exact mpsCert_21_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_21, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_21] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_21.b_fin : ℝ) = (72 : ℝ) := by
      have hnat : subL_21.b_fin = 72 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (72 : ℝ) ≤ Real.log 20 / (72 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_21] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_21.p0 + subR_21.tLo * (subR_21.p1 - subR_21.p0) : ℚ) : ℝ) = ((71 / 80) : ℝ) := by
      dsimp [subR_21]; push_cast; norm_num
    have hRhi : ((subR_21.p0 + subR_21.tHi * (subR_21.p1 - subR_21.p0) : ℚ) : ℝ) = ((9 / 10) : ℝ) := by
      dsimp [subR_21]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_84 anchorTbl_86 anchorTbl_85 anchorTbl_87 subR_21 subR_21_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subR_21, LadderSubChordCert.n0] using hnt
        exact mpsCert_21_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_21, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_21] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_21.b_fin : ℝ) = (72 : ℝ) := by
      have hnat : subR_21.b_fin = 72 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (72 : ℝ) ≤ Real.log 20 / (72 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_21] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_21
