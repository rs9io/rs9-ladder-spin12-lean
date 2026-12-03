import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_04

/-! Pure-kernel stitched chord certificate `A5` (`#04`, `[1/4, 5/16]`, `L_min = 96`, `b_fin = 88`). -/

namespace LadderSpin12.Chords.Chord_04

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_04

def subL_04 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (1 / 4)
  p1 := (5 / 16)
  a0 := (713893 / 1000000)
  a1 := (123373 / 500000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1007439 / 1000000), [4727, 10000]),
    (-1, (426043 / 1000000), [10000, -9866]),
    (1, (179717 / 500000), [10000, 3594]),
    (-1, (179717 / 500000), [10000, -3594]),
    (1, (173897 / 500000), [10000, 3478]),
    (-1, (43473 / 125000), [100000, -34779]),
    (1, (198713 / 500000), [10000, 3986]),
    (-1, (386419 / 1000000), [10000, -3906])
  ]
  rays2 := [
    (1, (502799 / 500000), [4950, 10000]),
    (-1, (234503 / 500000), [100000, -98609]),
    (1, (100781 / 250000), [10000, 4031]),
    (-1, (100781 / 250000), [10000, -4031]),
    (1, (195181 / 500000), [100000, 39037]),
    (-1, (195171 / 500000), [100000, -39036]),
    (1, (441491 / 1000000), [10000, 4430]),
    (-1, (429637 / 1000000), [10000, -4338])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (2499997 / 2500000)
  lo1_hi := (99999881 / 100000000)
  cap1_0 := (104547237 / 100000000)
  cap1_1 := (215633 / 100000000)
  cap1_2 := (22123 / 12500000)
  cap1_3 := (197019 / 50000000)
  u1_ceil := (5973403 / 5000000)
  relTail := (764227 / 10000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (103406159 / 100000000)
  cap2_1 := (429173 / 100000000)
  cap2_2 := (353839 / 100000000)
  cap2_3 := (740511 / 100000000)
  chain := [((48421 / 10000000), (1369533 / 10000000)), ((72241 / 5000000), (656071 / 10000000)), ((51839 / 10000000), (57249 / 5000000)), ((1227 / 5000000), (1387 / 5000000))]

def subR_04 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (1 / 4)
  p1 := (5 / 16)
  a0 := (713893 / 1000000)
  a1 := (123373 / 500000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (503831 / 500000), [4711, 10000]),
    (-1, (426141 / 1000000), [10000, -9864]),
    (1, (359799 / 1000000), [10000, 3598]),
    (-1, (359799 / 1000000), [10000, -3598]),
    (1, (173937 / 500000), [100000, 34789]),
    (-1, (347867 / 1000000), [100000, -34788]),
    (1, (396961 / 1000000), [100000, 39846]),
    (-1, (7729 / 20000), [100000, -39306])
  ]
  rays2 := [
    (1, (502809 / 500000), [4924, 10000]),
    (-1, (117241 / 250000), [10000, -9861]),
    (1, (403463 / 1000000), [100000, 40346]),
    (-1, (403463 / 1000000), [100000, -40346]),
    (1, (390309 / 1000000), [10000, 3903]),
    (-1, (48787 / 125000), [10000, -3903]),
    (1, (440739 / 1000000), [100000, 44286]),
    (-1, (429523 / 1000000), [10000, -4361])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (4999991 / 5000000)
  lo1_hi := (99999821 / 100000000)
  cap1_0 := (20937233 / 20000000)
  cap1_1 := (216951 / 100000000)
  cap1_2 := (44307 / 25000000)
  cap1_3 := (4891 / 1250000)
  u1_ceil := (300261 / 250000)
  relTail := (401923 / 5000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (206837 / 200000)
  cap2_1 := (431343 / 100000000)
  cap2_2 := (353551 / 100000000)
  cap2_3 := (29319 / 4000000)
  chain := [((6057 / 1250000), (286543 / 2000000)), ((9971 / 625000), (739263 / 10000000)), ((66269 / 10000000), (37761 / 2500000)), ((837 / 2000000), (4911 / 10000000))]

theorem subL_04_ok : checkLadderSubChord anchorTbl_16 anchorTbl_18 anchorTbl_17 anchorTbl_19 subL_04 = true := by
  decide +kernel

theorem subR_04_ok : checkLadderSubChord anchorTbl_16 anchorTbl_18 anchorTbl_17 anchorTbl_19 subR_04 = true := by
  decide +kernel

theorem chord_04_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((1 / 4) : ℝ) ≤ p → p ≤ ((5 / 16) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 96 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (88 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_04.a0 + subL_04.a1 * subL_04.p0 = (1551159 / 2000000) := by
    dsimp [subL_04]; norm_num
  have ha1_eq : subL_04.a0 + subL_04.a1 * subL_04.p1 = (6328009 / 8000000) := by
    dsimp [subL_04]; norm_num
  have hE0_1 : AnchorEnclosed subL_04.isLam subL_04.nMax subL_04.p0 (subL_04.a0 + subL_04.a1 * subL_04.p0) subL_04.b1 anchorTbl_16 := by
    rw [ha0_eq]; exact enc.enc_16
  have hE1_1 : AnchorEnclosed subL_04.isLam subL_04.nMax subL_04.p1 (subL_04.a0 + subL_04.a1 * subL_04.p1) subL_04.b1 anchorTbl_18 := by
    rw [ha1_eq]; exact enc.enc_18
  have hE0_2 : AnchorEnclosed subL_04.isLam subL_04.nMax subL_04.p0 (subL_04.a0 + subL_04.a1 * subL_04.p0) subL_04.b2 anchorTbl_17 := by
    rw [ha0_eq]; exact enc.enc_17
  have hE1_2 : AnchorEnclosed subL_04.isLam subL_04.nMax subL_04.p1 (subL_04.a0 + subL_04.a1 * subL_04.p1) subL_04.b2 anchorTbl_19 := by
    rw [ha1_eq]; exact enc.enc_19
  by_cases hmid : p ≤ ((9 / 32) : ℝ)
  · have hLlo : ((subL_04.p0 + subL_04.tLo * (subL_04.p1 - subL_04.p0) : ℚ) : ℝ) = ((1 / 4) : ℝ) := by
      dsimp [subL_04]; push_cast; norm_num
    have hLhi : ((subL_04.p0 + subL_04.tHi * (subL_04.p1 - subL_04.p0) : ℚ) : ℝ) = ((9 / 32) : ℝ) := by
      dsimp [subL_04]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_16 anchorTbl_18 anchorTbl_17 anchorTbl_19 subL_04 subL_04_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_04, LadderSubChordCert.n0] using hnt
        exact mpsCert_04_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_04, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_04] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_04.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subL_04.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_04] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_04.p0 + subR_04.tLo * (subR_04.p1 - subR_04.p0) : ℚ) : ℝ) = ((9 / 32) : ℝ) := by
      dsimp [subR_04]; push_cast; norm_num
    have hRhi : ((subR_04.p0 + subR_04.tHi * (subR_04.p1 - subR_04.p0) : ℚ) : ℝ) = ((5 / 16) : ℝ) := by
      dsimp [subR_04]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_16 anchorTbl_18 anchorTbl_17 anchorTbl_19 subR_04 subR_04_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_04, LadderSubChordCert.n0] using hnt
        exact mpsCert_04_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_04, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_04] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_04.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subR_04.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (88 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_04] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_04
