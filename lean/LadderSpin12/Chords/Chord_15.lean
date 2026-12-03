import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_15

/-! Pure-kernel stitched chord certificate `B1_8` (`#15`, `[9/5, 2]`, `L_min = 64`, `b_fin = 32`). -/

namespace LadderSpin12.Chords.Chord_15

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_15

def subL_15 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 5
  b2 := 8
  eNum := 8
  eDen := 5
  kMult := 2
  p0 := (9 / 5)
  p1 := 2
  a0 := (231691 / 500000)
  a1 := (125473 / 200000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (502279 / 500000), [93, 5331, 10000]),
    (-1, (88217 / 200000), [8714, -10000, 1317]),
    (1, (18867 / 50000), [1000000, 377375, 142401]),
    (-1, (188653 / 500000), [100000, -37735, 14237]),
    (1, (192153 / 500000), [10000, 3856, 1484]),
    (-1, (94957 / 250000), [100000, -38277, 14487]),
    (1, (146741 / 250000), [9951, 10000, 7360]),
    (-1, (451193 / 1000000), [52626, -100000, 17625])
  ]
  rays2 := [
    (1, (201009 / 200000), [-34, 5591, 10000]),
    (-1, (474471 / 1000000), [10000, -9659, 136]),
    (1, (430473 / 1000000), [10000, 4306, 1854]),
    (-1, (430311 / 1000000), [10000, -4305, 1852]),
    (1, (225361 / 500000), [10000, 4541, 2052]),
    (-1, (442419 / 1000000), [10000, -4487, 1974]),
    (1, (127161 / 200000), [7145, 97835, 100000]),
    (-1, (503191 / 1000000), [4857, -10000, 2529])
  ]
  lo1 := (9999999 / 10000000)
  lo1_lo := (1249999 / 1250000)
  lo1_hi := (99999921 / 100000000)
  cap1_0 := (20741021 / 20000000)
  cap1_1 := (20551 / 50000000)
  cap1_2 := (2379 / 5000000)
  cap1_3 := (704469 / 50000000)
  u1_ceil := (11566483 / 10000000)
  relTail := (51509 / 1000000)
  lo2 := (4999999 / 5000000)
  lo2_lo := (624999 / 625000)
  lo2_hi := (99999841 / 100000000)
  cap2_0 := (10410799 / 10000000)
  cap2_1 := (23583 / 20000000)
  cap2_2 := (85161 / 50000000)
  cap2_3 := (1335247 / 50000000)
  chain := [((88839 / 10000000), (23893 / 250000)), ((39427 / 5000000), (67411 / 2500000)), ((973 / 1000000), (16371 / 10000000))]

def subR_15 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 5
  b2 := 8
  eNum := 8
  eDen := 5
  kMult := 2
  p0 := (9 / 5)
  p1 := 2
  a0 := (231691 / 500000)
  a1 := (125473 / 200000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (200811 / 200000), [127, 5313, 10000]),
    (-1, (107009 / 250000), [9119, -10000, 912]),
    (1, (36777 / 100000), [1000000, 367797, 135266]),
    (-1, (367731 / 1000000), [10000, -3678, 1352]),
    (1, (3021 / 8000), [1000000, 378768, 143196]),
    (-1, (74563 / 200000), [10000, -3753, 1395]),
    (1, (292533 / 500000), [9823, 10000, 7369]),
    (-1, (443181 / 1000000), [52396, -100000, 16867])
  ]
  rays2 := [
    (1, (1004859 / 1000000), [93, 5607, 10000]),
    (-1, (468379 / 1000000), [10000, -9550, 0]),
    (1, (420123 / 1000000), [100000, 42025, 17656]),
    (-1, (52493 / 125000), [10000, -4201, 1764]),
    (1, (111187 / 250000), [10000, 4476, 1995]),
    (-1, (108961 / 250000), [100000, -44104, 19138]),
    (1, (632311 / 1000000), [864, 9952, 10000]),
    (-1, (494433 / 1000000), [4870, -10000, 2411])
  ]
  lo1 := (9999999 / 10000000)
  lo1_lo := (1249999 / 1250000)
  lo1_hi := (99999921 / 100000000)
  cap1_0 := (6455651 / 6250000)
  cap1_1 := (33467 / 100000000)
  cap1_2 := (41351 / 100000000)
  cap1_3 := (13729 / 1000000)
  u1_ceil := (5691289 / 5000000)
  relTail := (421799 / 10000000)
  lo2 := (4999999 / 5000000)
  lo2_lo := (624999 / 625000)
  lo2_hi := (99999841 / 100000000)
  cap2_0 := (20790791 / 20000000)
  cap2_1 := (48527 / 50000000)
  cap2_2 := (76539 / 50000000)
  cap2_3 := (638831 / 25000000)
  chain := [((80457 / 10000000), (31723 / 400000)), ((3369 / 625000), (3463 / 200000)), ((4113 / 10000000), (809 / 1250000))]

theorem subL_15_ok : checkLadderSubChord anchorTbl_60 anchorTbl_62 anchorTbl_61 anchorTbl_63 subL_15 = true := by
  decide +kernel

theorem subR_15_ok : checkLadderSubChord anchorTbl_60 anchorTbl_62 anchorTbl_61 anchorTbl_63 subR_15 = true := by
  decide +kernel

theorem chord_15_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((9 / 5) : ℝ) ≤ p → p ≤ (2 : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 64 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (32 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_15.a0 + subL_15.a1 * subL_15.p0 = (1592639 / 1000000) := by
    dsimp [subL_15]; norm_num
  have ha1_eq : subL_15.a0 + subL_15.a1 * subL_15.p1 = (53691 / 31250) := by
    dsimp [subL_15]; norm_num
  have hE0_1 : AnchorEnclosed subL_15.isLam subL_15.nMax subL_15.p0 (subL_15.a0 + subL_15.a1 * subL_15.p0) subL_15.b1 anchorTbl_60 := by
    rw [ha0_eq]; exact enc.enc_60
  have hE1_1 : AnchorEnclosed subL_15.isLam subL_15.nMax subL_15.p1 (subL_15.a0 + subL_15.a1 * subL_15.p1) subL_15.b1 anchorTbl_62 := by
    rw [ha1_eq]; exact enc.enc_62
  have hE0_2 : AnchorEnclosed subL_15.isLam subL_15.nMax subL_15.p0 (subL_15.a0 + subL_15.a1 * subL_15.p0) subL_15.b2 anchorTbl_61 := by
    rw [ha0_eq]; exact enc.enc_61
  have hE1_2 : AnchorEnclosed subL_15.isLam subL_15.nMax subL_15.p1 (subL_15.a0 + subL_15.a1 * subL_15.p1) subL_15.b2 anchorTbl_63 := by
    rw [ha1_eq]; exact enc.enc_63
  by_cases hmid : p ≤ ((19 / 10) : ℝ)
  · have hLlo : ((subL_15.p0 + subL_15.tLo * (subL_15.p1 - subL_15.p0) : ℚ) : ℝ) = ((9 / 5) : ℝ) := by
      dsimp [subL_15]; push_cast; norm_num
    have hLhi : ((subL_15.p0 + subL_15.tHi * (subL_15.p1 - subL_15.p0) : ℚ) : ℝ) = ((19 / 10) : ℝ) := by
      dsimp [subL_15]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_60 anchorTbl_62 anchorTbl_61 anchorTbl_63 subL_15 subL_15_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_15, LadderSubChordCert.n0] using hnt
        exact mpsCert_15_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_15, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_15] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_15.b_fin : ℝ) = (32 : ℝ) := by
      have hnat : subL_15.b_fin = 32 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (32 : ℝ) ≤ Real.log 20 / (32 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_15] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_15.p0 + subR_15.tLo * (subR_15.p1 - subR_15.p0) : ℚ) : ℝ) = ((19 / 10) : ℝ) := by
      dsimp [subR_15]; push_cast; norm_num
    have hRhi : ((subR_15.p0 + subR_15.tHi * (subR_15.p1 - subR_15.p0) : ℚ) : ℝ) = (2 : ℝ) := by
      dsimp [subR_15]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_60 anchorTbl_62 anchorTbl_61 anchorTbl_63 subR_15 subR_15_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_15, LadderSubChordCert.n0] using hnt
        exact mpsCert_15_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_15, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_15] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_15.b_fin : ℝ) = (32 : ℝ) := by
      have hnat : subR_15.b_fin = 32 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (32 : ℝ) ≤ Real.log 20 / (32 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_15] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_15
