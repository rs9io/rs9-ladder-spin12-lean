import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_13

/-! Pure-kernel stitched chord certificate `B1_6` (`#13`, `[29/20, 8/5]`, `L_min = 64`, `b_fin = 40`). -/

namespace LadderSpin12.Chords.Chord_13

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_13

def subL_13 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 6
  b2 := 10
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := (29 / 20)
  p1 := (8 / 5)
  a0 := (69063 / 125000)
  a1 := (143729 / 250000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1005333 / 1000000), [-633, 5051, 10000]),
    (-1, (28031 / 62500), [10000, -9679, 0]),
    (1, (4837 / 12500), [100000, 38721, 14985]),
    (-1, (193299 / 500000), [1000000, -386960, 149566]),
    (1, (109171 / 250000), [10000, 4420, 1939]),
    (-1, (52591 / 125000), [10000, -4334, 1795]),
    (1, (653969 / 1000000), [-811, 8616, 10000]),
    (-1, (469493 / 1000000), [6592, -10000, 1796])
  ]
  rays2 := [
    (1, (1005659 / 1000000), [-972, 4969, 10000]),
    (-1, (259753 / 500000), [8825, -10000, 1541]),
    (1, (459147 / 1000000), [10000, 4606, 2116]),
    (-1, (228691 / 500000), [10000, -4594, 2099]),
    (1, (269417 / 500000), [100000, 55664, 30316]),
    (-1, (503899 / 1000000), [100000, -94760, 38426]),
    (1, (702037 / 1000000), [-1757, 7271, 10000]),
    (-1, (266689 / 500000), [5760, -10000, 2838])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (1249997 / 1250000)
  lo1_hi := (99999761 / 100000000)
  cap1_0 := (10434689 / 10000000)
  cap1_1 := (50273 / 100000000)
  cap1_2 := (132233 / 100000000)
  cap1_3 := (52273 / 1562500)
  u1_ceil := (11855523 / 10000000)
  relTail := (603641 / 10000000)
  lo2 := (9999987 / 10000000)
  lo2_lo := (1249987 / 1250000)
  lo2_hi := (99998961 / 100000000)
  cap2_0 := (104617891 / 100000000)
  cap2_1 := (98761 / 50000000)
  cap2_2 := (1137 / 160000)
  cap2_3 := (5900381 / 100000000)
  chain := [((133893 / 5000000), (1106147 / 10000000)), ((17503 / 1000000), (411083 / 10000000)), ((1009 / 312500), (20749 / 5000000))]

def subR_13 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 6
  b2 := 10
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := (29 / 20)
  p1 := (8 / 5)
  a0 := (69063 / 125000)
  a1 := (143729 / 250000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1004869 / 1000000), [-672, 4934, 10000]),
    (-1, (223089 / 500000), [895094, -1000000, 111757]),
    (1, (94783 / 250000), [10000, 3793, 1438]),
    (-1, (189369 / 500000), [10000, -3790, 1435]),
    (1, (433309 / 1000000), [100000, 43810, 19066]),
    (-1, (83361 / 200000), [100000, -42777, 17596]),
    (1, (326249 / 500000), [-934, 8610, 10000]),
    (-1, (463309 / 1000000), [48163, -100000, 25386])
  ]
  rays2 := [
    (1, (1005623 / 1000000), [-920, 5001, 10000]),
    (-1, (128263 / 250000), [90397, -100000, 13309]),
    (1, (450637 / 1000000), [100000, 45179, 20369]),
    (-1, (44869 / 100000), [100000, -45026, 20189]),
    (1, (268181 / 500000), [10000, 5989, 3323]),
    (-1, (499391 / 1000000), [5776, -10000, 3630]),
    (1, (350003 / 500000), [-1756, 7455, 10000]),
    (-1, (527481 / 1000000), [58537, -100000, 27366])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (624999 / 625000)
  lo1_hi := (99999841 / 100000000)
  cap1_0 := (103962231 / 100000000)
  cap1_1 := (4269 / 10000000)
  cap1_2 := (4971 / 4000000)
  cap1_3 := (3285743 / 100000000)
  u1_ceil := (5840829 / 5000000)
  relTail := (512347 / 10000000)
  lo2 := (2499997 / 2500000)
  lo2_lo := (312497 / 312500)
  lo2_hi := (99999041 / 100000000)
  cap2_0 := (52293967 / 50000000)
  cap2_1 := (34013 / 20000000)
  cap2_2 := (684959 / 100000000)
  cap2_3 := (5765197 / 100000000)
  chain := [((253493 / 10000000), (951 / 10000)), ((133377 / 10000000), (17663 / 625000)), ((16299 / 10000000), (18447 / 10000000))]

theorem subL_13_ok : checkLadderSubChord anchorTbl_52 anchorTbl_54 anchorTbl_53 anchorTbl_55 subL_13 = true := by
  decide +kernel

theorem subR_13_ok : checkLadderSubChord anchorTbl_52 anchorTbl_54 anchorTbl_53 anchorTbl_55 subR_13 = true := by
  decide +kernel

theorem chord_13_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((29 / 20) : ℝ) ≤ p → p ≤ ((8 / 5) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 64 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (40 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_13.a0 + subL_13.a1 * subL_13.p0 = (6930661 / 5000000) := by
    dsimp [subL_13]; norm_num
  have ha1_eq : subL_13.a0 + subL_13.a1 * subL_13.p1 = (920231 / 625000) := by
    dsimp [subL_13]; norm_num
  have hE0_1 : AnchorEnclosed subL_13.isLam subL_13.nMax subL_13.p0 (subL_13.a0 + subL_13.a1 * subL_13.p0) subL_13.b1 anchorTbl_52 := by
    rw [ha0_eq]; exact enc.enc_52
  have hE1_1 : AnchorEnclosed subL_13.isLam subL_13.nMax subL_13.p1 (subL_13.a0 + subL_13.a1 * subL_13.p1) subL_13.b1 anchorTbl_54 := by
    rw [ha1_eq]; exact enc.enc_54
  have hE0_2 : AnchorEnclosed subL_13.isLam subL_13.nMax subL_13.p0 (subL_13.a0 + subL_13.a1 * subL_13.p0) subL_13.b2 anchorTbl_53 := by
    rw [ha0_eq]; exact enc.enc_53
  have hE1_2 : AnchorEnclosed subL_13.isLam subL_13.nMax subL_13.p1 (subL_13.a0 + subL_13.a1 * subL_13.p1) subL_13.b2 anchorTbl_55 := by
    rw [ha1_eq]; exact enc.enc_55
  by_cases hmid : p ≤ ((61 / 40) : ℝ)
  · have hLlo : ((subL_13.p0 + subL_13.tLo * (subL_13.p1 - subL_13.p0) : ℚ) : ℝ) = ((29 / 20) : ℝ) := by
      dsimp [subL_13]; push_cast; norm_num
    have hLhi : ((subL_13.p0 + subL_13.tHi * (subL_13.p1 - subL_13.p0) : ℚ) : ℝ) = ((61 / 40) : ℝ) := by
      dsimp [subL_13]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_52 anchorTbl_54 anchorTbl_53 anchorTbl_55 subL_13 subL_13_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_13, LadderSubChordCert.n0] using hnt
        exact mpsCert_13_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_13, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_13] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_13.b_fin : ℝ) = (40 : ℝ) := by
      have hnat : subL_13.b_fin = 40 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (40 : ℝ) ≤ Real.log 20 / (40 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_13] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_13.p0 + subR_13.tLo * (subR_13.p1 - subR_13.p0) : ℚ) : ℝ) = ((61 / 40) : ℝ) := by
      dsimp [subR_13]; push_cast; norm_num
    have hRhi : ((subR_13.p0 + subR_13.tHi * (subR_13.p1 - subR_13.p0) : ℚ) : ℝ) = ((8 / 5) : ℝ) := by
      dsimp [subR_13]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_52 anchorTbl_54 anchorTbl_53 anchorTbl_55 subR_13 subR_13_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_13, LadderSubChordCert.n0] using hnt
        exact mpsCert_13_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_13, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_13] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_13.b_fin : ℝ) = (40 : ℝ) := by
      have hnat : subR_13.b_fin = 40 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (40 : ℝ) ≤ Real.log 20 / (40 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_13] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_13
