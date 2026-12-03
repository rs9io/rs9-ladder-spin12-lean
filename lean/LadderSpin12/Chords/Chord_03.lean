import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_03

/-! Pure-kernel stitched chord certificate `A4` (`#03`, `[3/16, 1/4]`, `L_min = 48`, `b_fin = 44`). -/

namespace LadderSpin12.Chords.Chord_03

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_03

def subL_03 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (3 / 16)
  p1 := (1 / 4)
  a0 := (728679 / 1000000)
  a1 := (9381 / 50000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1006971 / 1000000), [4740, 10000]),
    (-1, (424449 / 1000000), [10000, -9871]),
    (1, (357439 / 1000000), [10000, 3574]),
    (-1, (357439 / 1000000), [10000, -3574]),
    (1, (346121 / 1000000), [10000, 3461]),
    (-1, (8653 / 25000), [10000, -3461]),
    (1, (372889 / 1000000), [100000, 37337]),
    (-1, (36911 / 100000), [100000, -37046])
  ]
  rays2 := [
    (1, (1005491 / 1000000), [4956, 10000]),
    (-1, (233621 / 500000), [100000, -98628]),
    (1, (200449 / 500000), [10000, 4009]),
    (-1, (200449 / 500000), [10000, -4009]),
    (1, (97103 / 250000), [10000, 3884]),
    (-1, (38841 / 100000), [10000, -3884]),
    (1, (16651 / 40000), [100000, 41688]),
    (-1, (412253 / 1000000), [10000, -4136])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (2499997 / 2500000)
  lo1_hi := (99999881 / 100000000)
  cap1_0 := (52128087 / 50000000)
  cap1_1 := (208551 / 100000000)
  cap1_2 := (171937 / 100000000)
  cap1_3 := (26883 / 10000000)
  u1_ceil := (1181431 / 1000000)
  relTail := (6841 / 100000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (161469 / 156250)
  cap2_1 := (415149 / 100000000)
  cap2_2 := (68673 / 20000000)
  cap2_3 := (260167 / 50000000)
  chain := [((21801 / 5000000), (1239597 / 10000000)), ((14349 / 1250000), (506109 / 10000000)), ((30353 / 10000000), (31831 / 5000000))]

def subR_03 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (3 / 16)
  p1 := (1 / 4)
  a0 := (728679 / 1000000)
  a1 := (9381 / 50000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (201437 / 200000), [4738, 10000]),
    (-1, (425377 / 1000000), [10000, -9869]),
    (1, (44817 / 125000), [10000, 3585]),
    (-1, (44817 / 125000), [10000, -3585]),
    (1, (43377 / 125000), [10000, 3470]),
    (-1, (43377 / 125000), [10000, -3470]),
    (1, (74651 / 200000), [100000, 37398]),
    (-1, (369843 / 1000000), [100000, -37225])
  ]
  rays2 := [
    (1, (1005529 / 1000000), [4950, 10000]),
    (-1, (46813 / 100000), [10000, -9862]),
    (1, (201011 / 500000), [10000, 4020]),
    (-1, (201011 / 500000), [10000, -4020]),
    (1, (194647 / 500000), [10000, 3893]),
    (-1, (389293 / 1000000), [10000, -3893]),
    (1, (416527 / 1000000), [100000, 41747]),
    (-1, (82589 / 200000), [100000, -41536])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (2499997 / 2500000)
  lo1_hi := (99999881 / 100000000)
  cap1_0 := (104389183 / 100000000)
  cap1_1 := (212421 / 100000000)
  cap1_2 := (87311 / 50000000)
  cap1_3 := (270417 / 100000000)
  u1_ceil := (74217 / 62500)
  relTail := (720233 / 10000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (20672719 / 20000000)
  cap2_1 := (211091 / 50000000)
  cap2_2 := (34807 / 10000000)
  cap2_3 := (522227 / 100000000)
  chain := [((44363 / 10000000), (162319 / 1250000)), ((159 / 12500), (570393 / 10000000)), ((19357 / 5000000), (83217 / 10000000))]

theorem subL_03_ok : checkLadderSubChord anchorTbl_12 anchorTbl_14 anchorTbl_13 anchorTbl_15 subL_03 = true := by
  decide +kernel

theorem subR_03_ok : checkLadderSubChord anchorTbl_12 anchorTbl_14 anchorTbl_13 anchorTbl_15 subR_03 = true := by
  decide +kernel

theorem chord_03_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((3 / 16) : ℝ) ≤ p → p ≤ ((1 / 4) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 48 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (44 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_03.a0 + subL_03.a1 * subL_03.p0 = (3055431 / 4000000) := by
    dsimp [subL_03]; norm_num
  have ha1_eq : subL_03.a0 + subL_03.a1 * subL_03.p1 = (24237 / 31250) := by
    dsimp [subL_03]; norm_num
  have hE0_1 : AnchorEnclosed subL_03.isLam subL_03.nMax subL_03.p0 (subL_03.a0 + subL_03.a1 * subL_03.p0) subL_03.b1 anchorTbl_12 := by
    rw [ha0_eq]; exact enc.enc_12
  have hE1_1 : AnchorEnclosed subL_03.isLam subL_03.nMax subL_03.p1 (subL_03.a0 + subL_03.a1 * subL_03.p1) subL_03.b1 anchorTbl_14 := by
    rw [ha1_eq]; exact enc.enc_14
  have hE0_2 : AnchorEnclosed subL_03.isLam subL_03.nMax subL_03.p0 (subL_03.a0 + subL_03.a1 * subL_03.p0) subL_03.b2 anchorTbl_13 := by
    rw [ha0_eq]; exact enc.enc_13
  have hE1_2 : AnchorEnclosed subL_03.isLam subL_03.nMax subL_03.p1 (subL_03.a0 + subL_03.a1 * subL_03.p1) subL_03.b2 anchorTbl_15 := by
    rw [ha1_eq]; exact enc.enc_15
  by_cases hmid : p ≤ ((7 / 32) : ℝ)
  · have hLlo : ((subL_03.p0 + subL_03.tLo * (subL_03.p1 - subL_03.p0) : ℚ) : ℝ) = ((3 / 16) : ℝ) := by
      dsimp [subL_03]; push_cast; norm_num
    have hLhi : ((subL_03.p0 + subL_03.tHi * (subL_03.p1 - subL_03.p0) : ℚ) : ℝ) = ((7 / 32) : ℝ) := by
      dsimp [subL_03]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_12 anchorTbl_14 anchorTbl_13 anchorTbl_15 subL_03 subL_03_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_03, LadderSubChordCert.n0] using hnt
        exact mpsCert_03_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_03, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_03] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_03.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subL_03.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_03] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_03.p0 + subR_03.tLo * (subR_03.p1 - subR_03.p0) : ℚ) : ℝ) = ((7 / 32) : ℝ) := by
      dsimp [subR_03]; push_cast; norm_num
    have hRhi : ((subR_03.p0 + subR_03.tHi * (subR_03.p1 - subR_03.p0) : ℚ) : ℝ) = ((1 / 4) : ℝ) := by
      dsimp [subR_03]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_12 anchorTbl_14 anchorTbl_13 anchorTbl_15 subR_03 subR_03_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_03, LadderSubChordCert.n0] using hnt
        exact mpsCert_03_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_03, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_03] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_03.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subR_03.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_03] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_03
