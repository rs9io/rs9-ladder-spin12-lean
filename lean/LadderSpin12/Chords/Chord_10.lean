import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_10

/-! Pure-kernel stitched chord certificate `B1_3` (`#10`, `[11/10, 6/5]`, `L_min = 256`, `b_fin = 208`). -/

namespace LadderSpin12.Chords.Chord_10

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_10

def subL_10 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 8
  b2 := 13
  eNum := 13
  eDen := 8
  kMult := 2
  p0 := (11 / 10)
  p1 := (6 / 5)
  a0 := (657 / 1000)
  a1 := (248039 / 500000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (40213 / 40000), [-1009, 2597, 10000]),
    (-1, (497841 / 1000000), [740039, -1000000, 269065]),
    (1, (83549 / 200000), [10000, 4214, 1764]),
    (-1, (41241 / 100000), [1000000, -418330, 171766]),
    (1, (546221 / 1000000), [1240, 10000, 7889]),
    (-1, (18479 / 40000), [374574, -1000000, 331589]),
    (1, (739483 / 1000000), [-1938, 3815, 10000]),
    (-1, (50281 / 100000), [49119, -100000, 36077])
  ]
  rays2 := [
    (1, (50289 / 50000), [-995, 5102, 10000]),
    (-1, (573729 / 1000000), [51377, -100000, 48262]),
    (1, (275327 / 500000), [10000, 9660, 5749]),
    (-1, (132401 / 250000), [45692, -100000, 44896]),
    (1, (154649 / 250000), [-631, 9994, 10000]),
    (-1, (134077 / 250000), [2662, -10000, 5467]),
    (1, (78453 / 100000), [-1527, 3489, 10000]),
    (-1, (288391 / 500000), [2658, -10000, 8314])
  ]
  lo1 := (2499987 / 2500000)
  lo1_lo := (312487 / 312500)
  lo1_hi := (99995841 / 100000000)
  cap1_0 := (104340247 / 100000000)
  cap1_1 := (18549 / 20000000)
  cap1_2 := (158481 / 20000000)
  cap1_3 := (8941813 / 100000000)
  u1_ceil := (740879 / 625000)
  relTail := (323351 / 5000000)
  lo2 := (9999661 / 10000000)
  lo2_lo := (99972883 / 100000000)
  lo2_hi := (24993221 / 25000000)
  cap2_0 := (104718633 / 100000000)
  cap2_1 := (422669 / 50000000)
  cap2_2 := (2144159 / 100000000)
  cap2_3 := (14350811 / 100000000)
  chain := [((1137497 / 10000000), (235589 / 2000000)), ((490999 / 5000000), (902223 / 10000000)), ((154517 / 2500000), (12939 / 312500)), ((85719 / 5000000), (7187 / 1250000)), ((4239 / 5000000), (97 / 1250000))]

def subR_10 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 8
  b2 := 13
  eNum := 13
  eDen := 8
  kMult := 2
  p0 := (11 / 10)
  p1 := (6 / 5)
  a0 := (657 / 1000)
  a1 := (248039 / 500000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1005063 / 1000000), [-293, 6337, 10000]),
    (-1, (12381 / 25000), [76061, -100000, 24937]),
    (1, (6457 / 15625), [10000, 4164, 1724]),
    (-1, (203847 / 500000), [1000000, -412775, 167657]),
    (1, (271803 / 500000), [1491, 10000, 7734]),
    (-1, (91469 / 200000), [3851, -10000, 3150]),
    (1, (184833 / 250000), [-20758, 39343, 100000]),
    (-1, (499243 / 1000000), [4985, -10000, 3383])
  ]
  rays2 := [
    (1, (100581 / 100000), [-968, 5416, 10000]),
    (-1, (114087 / 200000), [30910, -100000, 68536]),
    (1, (109359 / 200000), [10000, 9174, 5395]),
    (-1, (261641 / 500000), [48981, -100000, 44386]),
    (1, (308359 / 500000), [-6577, 100000, 98460]),
    (-1, (33209 / 62500), [2669, -10000, 5245]),
    (1, (784193 / 1000000), [-1611, 3286, 10000]),
    (-1, (71441 / 125000), [26918, -100000, 82541])
  ]
  lo1 := (199999 / 200000)
  lo1_lo := (24999 / 25000)
  lo1_hi := (99996001 / 100000000)
  cap1_0 := (104122907 / 100000000)
  cap1_1 := (85053 / 100000000)
  cap1_2 := (2383 / 312500)
  cap1_3 := (557951 / 6250000)
  u1_ceil := (183681 / 156250)
  relTail := (73977 / 1250000)
  lo2 := (9999661 / 10000000)
  lo2_lo := (99972883 / 100000000)
  lo2_hi := (24993221 / 25000000)
  cap2_0 := (13092953 / 12500000)
  cap2_1 := (199773 / 25000000)
  cap2_2 := (2092633 / 100000000)
  cap2_3 := (1430157 / 10000000)
  chain := [((1131371 / 10000000), (1086277 / 10000000)), ((908897 / 10000000), (738861 / 10000000)), ((469647 / 10000000), (249499 / 10000000)), ((83411 / 10000000), (1841 / 1000000))]

theorem subL_10_ok : checkLadderSubChord anchorTbl_40 anchorTbl_42 anchorTbl_41 anchorTbl_43 subL_10 = true := by
  decide +kernel

theorem subR_10_ok : checkLadderSubChord anchorTbl_40 anchorTbl_42 anchorTbl_41 anchorTbl_43 subR_10 = true := by
  decide +kernel

theorem chord_10_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((11 / 10) : ℝ) ≤ p → p ≤ ((6 / 5) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 256 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (208 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_10.a0 + subL_10.a1 * subL_10.p0 = (6013429 / 5000000) := by
    dsimp [subL_10]; norm_num
  have ha1_eq : subL_10.a0 + subL_10.a1 * subL_10.p1 = (1565367 / 1250000) := by
    dsimp [subL_10]; norm_num
  have hE0_1 : AnchorEnclosed subL_10.isLam subL_10.nMax subL_10.p0 (subL_10.a0 + subL_10.a1 * subL_10.p0) subL_10.b1 anchorTbl_40 := by
    rw [ha0_eq]; exact enc.enc_40
  have hE1_1 : AnchorEnclosed subL_10.isLam subL_10.nMax subL_10.p1 (subL_10.a0 + subL_10.a1 * subL_10.p1) subL_10.b1 anchorTbl_42 := by
    rw [ha1_eq]; exact enc.enc_42
  have hE0_2 : AnchorEnclosed subL_10.isLam subL_10.nMax subL_10.p0 (subL_10.a0 + subL_10.a1 * subL_10.p0) subL_10.b2 anchorTbl_41 := by
    rw [ha0_eq]; exact enc.enc_41
  have hE1_2 : AnchorEnclosed subL_10.isLam subL_10.nMax subL_10.p1 (subL_10.a0 + subL_10.a1 * subL_10.p1) subL_10.b2 anchorTbl_43 := by
    rw [ha1_eq]; exact enc.enc_43
  by_cases hmid : p ≤ ((23 / 20) : ℝ)
  · have hLlo : ((subL_10.p0 + subL_10.tLo * (subL_10.p1 - subL_10.p0) : ℚ) : ℝ) = ((11 / 10) : ℝ) := by
      dsimp [subL_10]; push_cast; norm_num
    have hLhi : ((subL_10.p0 + subL_10.tHi * (subL_10.p1 - subL_10.p0) : ℚ) : ℝ) = ((23 / 20) : ℝ) := by
      dsimp [subL_10]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_40 anchorTbl_42 anchorTbl_41 anchorTbl_43 subL_10 subL_10_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_10, LadderSubChordCert.n0] using hnt
        exact mpsCert_10_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_10, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_10] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_10.b_fin : ℝ) = (208 : ℝ) := by
      have hnat : subL_10.b_fin = 208 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (208 : ℝ) ≤ Real.log 20 / (208 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_10] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_10.p0 + subR_10.tLo * (subR_10.p1 - subR_10.p0) : ℚ) : ℝ) = ((23 / 20) : ℝ) := by
      dsimp [subR_10]; push_cast; norm_num
    have hRhi : ((subR_10.p0 + subR_10.tHi * (subR_10.p1 - subR_10.p0) : ℚ) : ℝ) = ((6 / 5) : ℝ) := by
      dsimp [subR_10]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_40 anchorTbl_42 anchorTbl_41 anchorTbl_43 subR_10 subR_10_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_10, LadderSubChordCert.n0] using hnt
        exact mpsCert_10_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_10, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_10] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_10.b_fin : ℝ) = (104 : ℝ) := by
      have hnat : subR_10.b_fin = 104 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (208 : ℝ) ≤ Real.log 20 / (104 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_10] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_10
