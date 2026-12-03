import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_02

/-! Pure-kernel stitched chord certificate `A3` (`#02`, `[1/8, 3/16]`, `L_min = 48`, `b_fin = 44`). -/

namespace LadderSpin12.Chords.Chord_02

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_02

def subL_02 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (1 / 8)
  p1 := (3 / 16)
  a0 := (739501 / 1000000)
  a1 := (129963 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1006491 / 1000000), [4764, 10000]),
    (-1, (42053 / 100000), [10000, -9877]),
    (1, (353211 / 1000000), [10000, 3532]),
    (-1, (353211 / 1000000), [10000, -3532]),
    (1, (342267 / 1000000), [1000000, 342267]),
    (-1, (342267 / 1000000), [1000000, -342267]),
    (1, (357499 / 1000000), [10000, 3576]),
    (-1, (89173 / 250000), [100000, -35699])
  ]
  rays2 := [
    (1, (1005277 / 1000000), [4946, 10000]),
    (-1, (231457 / 500000), [10000, -9867]),
    (1, (24761 / 62500), [1000000, 396176]),
    (-1, (24761 / 62500), [1000000, -396176]),
    (1, (96019 / 250000), [1000000, 384076]),
    (-1, (96019 / 250000), [1000000, -384078]),
    (1, (200201 / 500000), [100000, 40057]),
    (-1, (99887 / 250000), [100000, -39985])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (2499997 / 2500000)
  lo1_hi := (99999881 / 100000000)
  cap1_0 := (2079167 / 2000000)
  cap1_1 := (194181 / 100000000)
  cap1_2 := (32153 / 20000000)
  cap1_3 := (208761 / 100000000)
  u1_ceil := (5839941 / 5000000)
  relTail := (606153 / 10000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (51604133 / 50000000)
  cap2_1 := (19333 / 5000000)
  cap2_2 := (320999 / 100000000)
  cap2_3 := (412077 / 100000000)
  chain := [((38659 / 10000000), (1110359 / 10000000)), ((22329 / 2500000), (383133 / 10000000)), ((17209 / 10000000), (17277 / 5000000))]

def subR_02 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (1 / 8)
  p1 := (3 / 16)
  a0 := (739501 / 1000000)
  a1 := (129963 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1006677 / 1000000), [4764, 10000]),
    (-1, (211091 / 500000), [10000, -9875]),
    (1, (88741 / 250000), [100000, 35496]),
    (-1, (88741 / 250000), [100000, -35496]),
    (1, (5373 / 15625), [100000, 34387]),
    (-1, (5373 / 15625), [100000, -34387]),
    (1, (358797 / 1000000), [100000, 35907]),
    (-1, (179083 / 500000), [10000, -3588])
  ]
  rays2 := [
    (1, (1005329 / 1000000), [4945, 10000]),
    (-1, (464633 / 1000000), [100000, -98657]),
    (1, (398041 / 1000000), [10000, 3980]),
    (-1, (398041 / 1000000), [10000, -3980]),
    (1, (385783 / 1000000), [100000, 38579]),
    (-1, (385783 / 1000000), [100000, -38579]),
    (1, (401761 / 1000000), [100000, 40209]),
    (-1, (50139 / 125000), [100000, -40177])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (2499997 / 2500000)
  lo1_hi := (99999881 / 100000000)
  cap1_0 := (13009209 / 12500000)
  cap1_1 := (40007 / 20000000)
  cap1_2 := (82671 / 50000000)
  cap1_3 := (213351 / 100000000)
  u1_ceil := (11731797 / 10000000)
  relTail := (635849 / 10000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (51620151 / 50000000)
  cap2_1 := (397711 / 100000000)
  cap2_2 := (65931 / 20000000)
  cap2_3 := (21027 / 5000000)
  chain := [((39859 / 10000000), (1159931 / 10000000)), ((123 / 12500), (427371 / 10000000)), ((21459 / 10000000), (21917 / 5000000))]

theorem subL_02_ok : checkLadderSubChord anchorTbl_08 anchorTbl_10 anchorTbl_09 anchorTbl_11 subL_02 = true := by
  decide +kernel

theorem subR_02_ok : checkLadderSubChord anchorTbl_08 anchorTbl_10 anchorTbl_09 anchorTbl_11 subR_02 = true := by
  decide +kernel

theorem chord_02_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((1 / 8) : ℝ) ≤ p → p ≤ ((3 / 16) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 48 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (44 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_02.a0 + subL_02.a1 * subL_02.p0 = (6045971 / 8000000) := by
    dsimp [subL_02]; norm_num
  have ha1_eq : subL_02.a0 + subL_02.a1 * subL_02.p1 = (2444381 / 3200000) := by
    dsimp [subL_02]; norm_num
  have hE0_1 : AnchorEnclosed subL_02.isLam subL_02.nMax subL_02.p0 (subL_02.a0 + subL_02.a1 * subL_02.p0) subL_02.b1 anchorTbl_08 := by
    rw [ha0_eq]; exact enc.enc_08
  have hE1_1 : AnchorEnclosed subL_02.isLam subL_02.nMax subL_02.p1 (subL_02.a0 + subL_02.a1 * subL_02.p1) subL_02.b1 anchorTbl_10 := by
    rw [ha1_eq]; exact enc.enc_10
  have hE0_2 : AnchorEnclosed subL_02.isLam subL_02.nMax subL_02.p0 (subL_02.a0 + subL_02.a1 * subL_02.p0) subL_02.b2 anchorTbl_09 := by
    rw [ha0_eq]; exact enc.enc_09
  have hE1_2 : AnchorEnclosed subL_02.isLam subL_02.nMax subL_02.p1 (subL_02.a0 + subL_02.a1 * subL_02.p1) subL_02.b2 anchorTbl_11 := by
    rw [ha1_eq]; exact enc.enc_11
  by_cases hmid : p ≤ ((5 / 32) : ℝ)
  · have hLlo : ((subL_02.p0 + subL_02.tLo * (subL_02.p1 - subL_02.p0) : ℚ) : ℝ) = ((1 / 8) : ℝ) := by
      dsimp [subL_02]; push_cast; norm_num
    have hLhi : ((subL_02.p0 + subL_02.tHi * (subL_02.p1 - subL_02.p0) : ℚ) : ℝ) = ((5 / 32) : ℝ) := by
      dsimp [subL_02]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_08 anchorTbl_10 anchorTbl_09 anchorTbl_11 subL_02 subL_02_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_02, LadderSubChordCert.n0] using hnt
        exact mpsCert_02_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_02, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_02] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_02.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subL_02.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_02] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_02.p0 + subR_02.tLo * (subR_02.p1 - subR_02.p0) : ℚ) : ℝ) = ((5 / 32) : ℝ) := by
      dsimp [subR_02]; push_cast; norm_num
    have hRhi : ((subR_02.p0 + subR_02.tHi * (subR_02.p1 - subR_02.p0) : ℚ) : ℝ) = ((3 / 16) : ℝ) := by
      dsimp [subR_02]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_08 anchorTbl_10 anchorTbl_09 anchorTbl_11 subR_02 subR_02_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_02, LadderSubChordCert.n0] using hnt
        exact mpsCert_02_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_02, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_02] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_02.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subR_02.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_02] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_02
