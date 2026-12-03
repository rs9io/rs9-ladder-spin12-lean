import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_01

/-! Pure-kernel stitched chord certificate `A2` (`#01`, `[1/16, 1/8]`, `L_min = 48`, `b_fin = 44`). -/

namespace LadderSpin12.Chords.Chord_01

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_01

def subL_01 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (1 / 16)
  p1 := (1 / 8)
  a0 := (93297 / 125000)
  a1 := (15021 / 200000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1006041 / 1000000), [4810, 10000]),
    (-1, (414651 / 1000000), [10000, -9884]),
    (1, (347129 / 1000000), [10000, 3471]),
    (-1, (347129 / 1000000), [10000, -3471]),
    (1, (8413 / 25000), [10000, 3365]),
    (-1, (8413 / 25000), [10000, -3365]),
    (1, (173877 / 500000), [100000, 34777]),
    (-1, (347673 / 1000000), [10000, -3477])
  ]
  rays2 := [
    (1, (125621 / 125000), [4938, 10000]),
    (-1, (228199 / 500000), [100000, -98735]),
    (1, (77871 / 200000), [1000000, 389355]),
    (-1, (77871 / 200000), [1000000, -389355]),
    (1, (377603 / 1000000), [10000, 3776]),
    (-1, (377603 / 1000000), [10000, -3776]),
    (1, (194983 / 500000), [100000, 38999]),
    (-1, (389879 / 1000000), [10000, -3899])
  ]
  lo1 := (9999999 / 10000000)
  lo1_lo := (4999997 / 5000000)
  lo1_hi := (99999941 / 100000000)
  cap1_0 := (12959973 / 12500000)
  cap1_1 := (174963 / 100000000)
  cap1_2 := (145233 / 100000000)
  cap1_3 := (88431 / 50000000)
  u1_ceil := (11555189 / 10000000)
  relTail := (268483 / 5000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (25754517 / 25000000)
  cap2_1 := (174199 / 50000000)
  cap2_2 := (289877 / 100000000)
  cap2_3 := (351691 / 100000000)
  chain := [((33501 / 10000000), (198647 / 2000000)), ((6933 / 1000000), (291177 / 10000000)), ((9867 / 10000000), (19177 / 10000000))]

def subR_01 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (1 / 16)
  p1 := (1 / 8)
  a0 := (93297 / 125000)
  a1 := (15021 / 200000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1006179 / 1000000), [4813, 10000]),
    (-1, (416873 / 1000000), [10000, -9882]),
    (1, (87351 / 250000), [10000, 3494]),
    (-1, (317291 / 1000000), [100000, -6018]),
    (1, (169341 / 500000), [100000, 33868]),
    (-1, (169341 / 500000), [100000, -33868]),
    (1, (87453 / 250000), [100000, 34987]),
    (-1, (349789 / 1000000), [100000, -34989])
  ]
  rays2 := [
    (1, (1005029 / 1000000), [4937, 10000]),
    (-1, (458791 / 1000000), [100000, -98717]),
    (1, (2449 / 6250), [10000, 3918]),
    (-1, (2449 / 6250), [10000, -3918]),
    (1, (189987 / 500000), [100000, 37997]),
    (-1, (189987 / 500000), [100000, -37997]),
    (1, (39223 / 100000), [1000000, 392296]),
    (-1, (196103 / 500000), [10000, -3923])
  ]
  lo1 := (9999999 / 10000000)
  lo1_lo := (4999997 / 5000000)
  lo1_hi := (99999941 / 100000000)
  cap1_0 := (20753029 / 20000000)
  cap1_1 := (181957 / 100000000)
  cap1_2 := (150923 / 100000000)
  cap1_3 := (36647 / 20000000)
  u1_ceil := (2898323 / 2500000)
  relTail := (69723 / 1250000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (12881949 / 12500000)
  cap2_1 := (180977 / 50000000)
  cap2_2 := (300971 / 100000000)
  cap2_3 := (364121 / 100000000)
  chain := [((34817 / 10000000), (12859 / 125000)), ((18749 / 2500000), (158601 / 5000000)), ((5863 / 5000000), (4603 / 2000000))]

theorem subL_01_ok : checkLadderSubChord anchorTbl_04 anchorTbl_06 anchorTbl_05 anchorTbl_07 subL_01 = true := by
  decide +kernel

theorem subR_01_ok : checkLadderSubChord anchorTbl_04 anchorTbl_06 anchorTbl_05 anchorTbl_07 subR_01 = true := by
  decide +kernel

theorem chord_01_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((1 / 16) : ℝ) ≤ p → p ≤ ((1 / 8) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 48 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (44 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_01.a0 + subL_01.a1 * subL_01.p0 = (12017121 / 16000000) := by
    dsimp [subL_01]; norm_num
  have ha1_eq : subL_01.a0 + subL_01.a1 * subL_01.p1 = (6046113 / 8000000) := by
    dsimp [subL_01]; norm_num
  have hE0_1 : AnchorEnclosed subL_01.isLam subL_01.nMax subL_01.p0 (subL_01.a0 + subL_01.a1 * subL_01.p0) subL_01.b1 anchorTbl_04 := by
    rw [ha0_eq]; exact enc.enc_04
  have hE1_1 : AnchorEnclosed subL_01.isLam subL_01.nMax subL_01.p1 (subL_01.a0 + subL_01.a1 * subL_01.p1) subL_01.b1 anchorTbl_06 := by
    rw [ha1_eq]; exact enc.enc_06
  have hE0_2 : AnchorEnclosed subL_01.isLam subL_01.nMax subL_01.p0 (subL_01.a0 + subL_01.a1 * subL_01.p0) subL_01.b2 anchorTbl_05 := by
    rw [ha0_eq]; exact enc.enc_05
  have hE1_2 : AnchorEnclosed subL_01.isLam subL_01.nMax subL_01.p1 (subL_01.a0 + subL_01.a1 * subL_01.p1) subL_01.b2 anchorTbl_07 := by
    rw [ha1_eq]; exact enc.enc_07
  by_cases hmid : p ≤ ((3 / 32) : ℝ)
  · have hLlo : ((subL_01.p0 + subL_01.tLo * (subL_01.p1 - subL_01.p0) : ℚ) : ℝ) = ((1 / 16) : ℝ) := by
      dsimp [subL_01]; push_cast; norm_num
    have hLhi : ((subL_01.p0 + subL_01.tHi * (subL_01.p1 - subL_01.p0) : ℚ) : ℝ) = ((3 / 32) : ℝ) := by
      dsimp [subL_01]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_04 anchorTbl_06 anchorTbl_05 anchorTbl_07 subL_01 subL_01_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_01, LadderSubChordCert.n0] using hnt
        exact mpsCert_01_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_01, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_01] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_01.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subL_01.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_01] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_01.p0 + subR_01.tLo * (subR_01.p1 - subR_01.p0) : ℚ) : ℝ) = ((3 / 32) : ℝ) := by
      dsimp [subR_01]; push_cast; norm_num
    have hRhi : ((subR_01.p0 + subR_01.tHi * (subR_01.p1 - subR_01.p0) : ℚ) : ℝ) = ((1 / 8) : ℝ) := by
      dsimp [subR_01]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_04 anchorTbl_06 anchorTbl_05 anchorTbl_07 subR_01 subR_01_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_01, LadderSubChordCert.n0] using hnt
        exact mpsCert_01_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_01, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_01] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_01.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subR_01.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_01] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_01
