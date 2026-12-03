import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_12

/-! Pure-kernel stitched chord certificate `B1_5` (`#12`, `[13/10, 29/20]`, `L_min = 256`, `b_fin = 176`). -/

namespace LadderSpin12.Chords.Chord_12

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_12

def subL_12 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (13 / 10)
  p1 := (29 / 20)
  a0 := (118587 / 200000)
  a1 := (546993 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (503089 / 500000), [-856, 4811, 10000]),
    (-1, (7654 / 15625), [94703, -100000, 8978]),
    (1, (214921 / 500000), [10000, 4305, 1851]),
    (-1, (428813 / 1000000), [100000, -42978, 18419]),
    (1, (125009 / 250000), [100000, 51054, 25728]),
    (-1, (236071 / 500000), [100000, -79852, 29867]),
    (1, (698451 / 1000000), [-14386, 74872, 100000]),
    (-1, (508401 / 1000000), [6251, -10000, 2350])
  ]
  rays2 := [
    (1, (50381 / 50000), [-11369, 42759, 100000]),
    (-1, (566181 / 1000000), [7865, -10000, 2500]),
    (1, (31851 / 62500), [10000, 5129, 2617]),
    (-1, (505923 / 1000000), [10000, -5104, 2577]),
    (1, (14933 / 25000), [8682, 10000, 6918]),
    (-1, (272031 / 500000), [4240, -10000, 4014]),
    (1, (370813 / 500000), [-18557, 62159, 100000]),
    (-1, (114863 / 200000), [5334, -10000, 3558])
  ]
  lo1 := (2499997 / 2500000)
  lo1_lo := (312497 / 312500)
  lo1_hi := (99999041 / 100000000)
  cap1_0 := (105050601 / 100000000)
  cap1_1 := (116539 / 100000000)
  cap1_2 := (390851 / 100000000)
  cap1_3 := (1132707 / 20000000)
  u1_ceil := (3044721 / 2500000)
  relTail := (456093 / 5000000)
  lo2 := (9999937 / 10000000)
  lo2_lo := (1249937 / 1250000)
  lo2_hi := (99994961 / 100000000)
  cap2_0 := (53130541 / 50000000)
  cap2_1 := (45493 / 10000000)
  cap2_2 := (101283 / 6250000)
  cap2_3 := (9151233 / 100000000)
  chain := [((584417 / 10000000), (1601989 / 10000000)), ((588809 / 10000000), (1283299 / 10000000)), ((108977 / 2500000), (8841 / 125000)), ((31131 / 2000000), (77727 / 5000000)), ((11601 / 10000000), (1091 / 2000000))]

def subR_12 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := (13 / 10)
  p1 := (29 / 20)
  a0 := (118587 / 200000)
  a1 := (546993 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1005827 / 1000000), [-877, 4747, 10000]),
    (-1, (30209 / 62500), [9654, -10000, 707]),
    (1, (421301 / 1000000), [100000, 42183, 17776]),
    (-1, (420173 / 1000000), [10000, -4209, 1768]),
    (1, (248591 / 500000), [100000, 50653, 25359]),
    (-1, (116973 / 250000), [10000, -7528, 2866]),
    (1, (697043 / 1000000), [-15346, 75425, 100000]),
    (-1, (502499 / 1000000), [6309, -10000, 2256])
  ]
  rays2 := [
    (1, (100737 / 100000), [886, 7307, 10000]),
    (-1, (27987 / 50000), [8119, -10000, 2262]),
    (1, (500503 / 1000000), [10000, 5031, 2520]),
    (-1, (124101 / 250000), [100000, -49989, 24779]),
    (1, (148547 / 250000), [3184, 10000, 7634]),
    (-1, (268417 / 500000), [4560, -10000, 3939]),
    (1, (370087 / 500000), [-19057, 64485, 100000]),
    (-1, (5673 / 10000), [54667, -100000, 33779])
  ]
  lo1 := (9999989 / 10000000)
  lo1_lo := (1249989 / 1250000)
  lo1_hi := (99999121 / 100000000)
  cap1_0 := (26189447 / 25000000)
  cap1_1 := (99253 / 100000000)
  cap1_2 := (373357 / 100000000)
  cap1_3 := (139321 / 2500000)
  u1_ceil := (12043627 / 10000000)
  relTail := (206199 / 2500000)
  lo2 := (9999941 / 10000000)
  lo2_lo := (1249941 / 1250000)
  lo2_hi := (99995281 / 100000000)
  cap2_0 := (2121007 / 2000000)
  cap2_1 := (19689 / 5000000)
  cap2_2 := (776893 / 50000000)
  cap2_3 := (2252219 / 25000000)
  chain := [((561983 / 10000000), (293169 / 2000000)), ((497579 / 10000000), (989783 / 10000000)), ((262493 / 10000000), (175529 / 5000000)), ((5407 / 1250000), (31013 / 10000000))]

theorem subL_12_ok : checkLadderSubChord anchorTbl_48 anchorTbl_50 anchorTbl_49 anchorTbl_51 subL_12 = true := by
  decide +kernel

theorem subR_12_ok : checkLadderSubChord anchorTbl_48 anchorTbl_50 anchorTbl_49 anchorTbl_51 subR_12 = true := by
  decide +kernel

theorem chord_12_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((13 / 10) : ℝ) ≤ p → p ≤ ((29 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 256 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (176 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_12.a0 + subL_12.a1 * subL_12.p0 = (13040259 / 10000000) := by
    dsimp [subL_12]; norm_num
  have ha1_eq : subL_12.a0 + subL_12.a1 * subL_12.p1 = (27721497 / 20000000) := by
    dsimp [subL_12]; norm_num
  have hE0_1 : AnchorEnclosed subL_12.isLam subL_12.nMax subL_12.p0 (subL_12.a0 + subL_12.a1 * subL_12.p0) subL_12.b1 anchorTbl_48 := by
    rw [ha0_eq]; exact enc.enc_48
  have hE1_1 : AnchorEnclosed subL_12.isLam subL_12.nMax subL_12.p1 (subL_12.a0 + subL_12.a1 * subL_12.p1) subL_12.b1 anchorTbl_50 := by
    rw [ha1_eq]; exact enc.enc_50
  have hE0_2 : AnchorEnclosed subL_12.isLam subL_12.nMax subL_12.p0 (subL_12.a0 + subL_12.a1 * subL_12.p0) subL_12.b2 anchorTbl_49 := by
    rw [ha0_eq]; exact enc.enc_49
  have hE1_2 : AnchorEnclosed subL_12.isLam subL_12.nMax subL_12.p1 (subL_12.a0 + subL_12.a1 * subL_12.p1) subL_12.b2 anchorTbl_51 := by
    rw [ha1_eq]; exact enc.enc_51
  by_cases hmid : p ≤ ((11 / 8) : ℝ)
  · have hLlo : ((subL_12.p0 + subL_12.tLo * (subL_12.p1 - subL_12.p0) : ℚ) : ℝ) = ((13 / 10) : ℝ) := by
      dsimp [subL_12]; push_cast; norm_num
    have hLhi : ((subL_12.p0 + subL_12.tHi * (subL_12.p1 - subL_12.p0) : ℚ) : ℝ) = ((11 / 8) : ℝ) := by
      dsimp [subL_12]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_48 anchorTbl_50 anchorTbl_49 anchorTbl_51 subL_12 subL_12_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_12, LadderSubChordCert.n0] using hnt
        exact mpsCert_12_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_12, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_12] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_12.b_fin : ℝ) = (176 : ℝ) := by
      have hnat : subL_12.b_fin = 176 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (176 : ℝ) ≤ Real.log 20 / (176 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_12] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_12.p0 + subR_12.tLo * (subR_12.p1 - subR_12.p0) : ℚ) : ℝ) = ((11 / 8) : ℝ) := by
      dsimp [subR_12]; push_cast; norm_num
    have hRhi : ((subR_12.p0 + subR_12.tHi * (subR_12.p1 - subR_12.p0) : ℚ) : ℝ) = ((29 / 20) : ℝ) := by
      dsimp [subR_12]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_48 anchorTbl_50 anchorTbl_49 anchorTbl_51 subR_12 subR_12_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_12, LadderSubChordCert.n0] using hnt
        exact mpsCert_12_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_12, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_12] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_12.b_fin : ℝ) = (88 : ℝ) := by
      have hnat : subR_12.b_fin = 88 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (176 : ℝ) ≤ Real.log 20 / (88 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_12] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_12
