import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_08

/-! Pure-kernel stitched chord certificate `B1_1` (`#08`, `[1, 21/20]`, `L_min = 256`, `b_fin = 240`). -/

namespace LadderSpin12.Chords.Chord_08

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_08

def subL_08 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 9
  b2 := 15
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := 1
  p1 := (21 / 20)
  a0 := (693209 / 1000000)
  a1 := (92549 / 200000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (501757 / 500000), [-723, -421, 10000]),
    (-1, (57779 / 125000), [2273, -10000, 7712]),
    (1, (103709 / 250000), [10000, 9051, 4236]),
    (-1, (383877 / 1000000), [4038, -10000, 2891]),
    (1, (269377 / 500000), [-11095, 74595, 100000]),
    (-1, (206763 / 500000), [34615, -100000, 34698]),
    (1, (188883 / 250000), [-972, -1067, 10000]),
    (-1, (92947 / 200000), [1808, -9471, 10000])
  ]
  rays2 := [
    (1, (501651 / 500000), [-784, 1047, 10000]),
    (-1, (130443 / 250000), [1788, -10000, 8265]),
    (1, (511121 / 1000000), [179, 10000, 6934]),
    (-1, (233071 / 500000), [190168, -1000000, 467905]),
    (1, (611211 / 1000000), [-435, 255, 10000]),
    (-1, (492157 / 1000000), [16388, -96392, 100000]),
    (1, (40149 / 50000), [-724, -493, 10000]),
    (-1, (529441 / 1000000), [833, -7655, 10000])
  ]
  lo1 := (249997 / 250000)
  lo1_lo := (31247 / 31250)
  lo1_hi := (99990401 / 100000000)
  cap1_0 := (5142301 / 5000000)
  cap1_1 := (87703 / 100000000)
  cap1_2 := (709781 / 100000000)
  cap1_3 := (2654379 / 25000000)
  u1_ceil := (11191757 / 10000000)
  relTail := (288613 / 10000000)
  lo2 := (9999161 / 10000000)
  lo2_lo := (99932899 / 100000000)
  lo2_hi := (999329 / 1000000)
  cap2_0 := (25668083 / 25000000)
  cap2_1 := (46579 / 10000000)
  cap2_2 := (1947733 / 100000000)
  cap2_3 := (3456749 / 20000000)
  chain := [((416051 / 2500000), (110633 / 2000000)), ((17123 / 125000), (445213 / 10000000)), ((820977 / 10000000), (23361 / 1250000)), ((219419 / 10000000), (3813 / 2000000)), ((11219 / 10000000), (123 / 10000000))]

def subR_08 : LadderSubChordCert where
  isLam := false
  nMax := 8
  b1 := 9
  b2 := 15
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := 1
  p1 := (21 / 20)
  a0 := (693209 / 1000000)
  a1 := (92549 / 200000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1003473 / 1000000), [-961, 2333, 10000]),
    (-1, (460961 / 1000000), [2325, -10000, 7658]),
    (1, (25877 / 62500), [10000, 8692, 4048]),
    (-1, (190799 / 500000), [4221, -10000, 2860]),
    (1, (10763 / 20000), [-11536, 77876, 100000]),
    (-1, (412687 / 1000000), [35057, -100000, 33188]),
    (1, (377801 / 500000), [-9706, -12006, 100000]),
    (-1, (231619 / 500000), [1841, -9496, 10000])
  ]
  rays2 := [
    (1, (10033 / 10000), [-789, 1083, 10000]),
    (-1, (520563 / 1000000), [1810, -10000, 8233]),
    (1, (254691 / 500000), [1946, 100000, 68542]),
    (-1, (463401 / 1000000), [191508, -1000000, 456566]),
    (1, (610659 / 1000000), [-43959, 25173, 1000000]),
    (-1, (490701 / 1000000), [1675, -9753, 10000]),
    (1, (20061 / 25000), [-718, -672, 10000]),
    (-1, (131839 / 250000), [854, -7661, 10000])
  ]
  lo1 := (249997 / 250000)
  lo1_lo := (31247 / 31250)
  lo1_hi := (99990401 / 100000000)
  cap1_0 := (102812409 / 100000000)
  cap1_1 := (5397 / 6250000)
  cap1_2 := (8793 / 1250000)
  cap1_3 := (2656347 / 25000000)
  u1_ceil := (2794287 / 2500000)
  relTail := (14137 / 500000)
  lo2 := (9999179 / 10000000)
  lo2_lo := (49967169 / 50000000)
  lo2_hi := (99934339 / 100000000)
  cap2_0 := (20534139 / 20000000)
  cap2_1 := (226631 / 50000000)
  cap2_2 := (386741 / 20000000)
  cap2_3 := (17190977 / 100000000)
  chain := [((1632401 / 10000000), (542371 / 10000000)), ((1301193 / 10000000), (203369 / 5000000)), ((178201 / 2500000), (72243 / 5000000)), ((9723 / 625000), (10491 / 10000000)), ((217 / 400000), (7 / 2000000))]

theorem subL_08_ok : checkLadderSubChord anchorTbl_32 anchorTbl_34 anchorTbl_33 anchorTbl_35 subL_08 = true := by
  decide +kernel

theorem subR_08_ok : checkLadderSubChord anchorTbl_32 anchorTbl_34 anchorTbl_33 anchorTbl_35 subR_08 = true := by
  decide +kernel

theorem chord_08_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, (1 : ℝ) ≤ p → p ≤ ((21 / 20) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 256 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (240 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_08.a0 + subL_08.a1 * subL_08.p0 = (577977 / 500000) := by
    dsimp [subL_08]; norm_num
  have ha1_eq : subL_08.a0 + subL_08.a1 * subL_08.p1 = (943273 / 800000) := by
    dsimp [subL_08]; norm_num
  have hE0_1 : AnchorEnclosed subL_08.isLam subL_08.nMax subL_08.p0 (subL_08.a0 + subL_08.a1 * subL_08.p0) subL_08.b1 anchorTbl_32 := by
    rw [ha0_eq]; exact enc.enc_32
  have hE1_1 : AnchorEnclosed subL_08.isLam subL_08.nMax subL_08.p1 (subL_08.a0 + subL_08.a1 * subL_08.p1) subL_08.b1 anchorTbl_34 := by
    rw [ha1_eq]; exact enc.enc_34
  have hE0_2 : AnchorEnclosed subL_08.isLam subL_08.nMax subL_08.p0 (subL_08.a0 + subL_08.a1 * subL_08.p0) subL_08.b2 anchorTbl_33 := by
    rw [ha0_eq]; exact enc.enc_33
  have hE1_2 : AnchorEnclosed subL_08.isLam subL_08.nMax subL_08.p1 (subL_08.a0 + subL_08.a1 * subL_08.p1) subL_08.b2 anchorTbl_35 := by
    rw [ha1_eq]; exact enc.enc_35
  by_cases hmid : p ≤ ((41 / 40) : ℝ)
  · have hLlo : ((subL_08.p0 + subL_08.tLo * (subL_08.p1 - subL_08.p0) : ℚ) : ℝ) = (1 : ℝ) := by
      dsimp [subL_08]; push_cast; norm_num
    have hLhi : ((subL_08.p0 + subL_08.tHi * (subL_08.p1 - subL_08.p0) : ℚ) : ℝ) = ((41 / 40) : ℝ) := by
      dsimp [subL_08]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_32 anchorTbl_34 anchorTbl_33 anchorTbl_35 subL_08 subL_08_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subL_08, LadderSubChordCert.n0] using hnt
        exact mpsCert_08_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_08, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_08] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_08.b_fin : ℝ) = (240 : ℝ) := by
      have hnat : subL_08.b_fin = 240 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (240 : ℝ) ≤ Real.log 20 / (240 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_08] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_08.p0 + subR_08.tLo * (subR_08.p1 - subR_08.p0) : ℚ) : ℝ) = ((41 / 40) : ℝ) := by
      dsimp [subR_08]; push_cast; norm_num
    have hRhi : ((subR_08.p0 + subR_08.tHi * (subR_08.p1 - subR_08.p0) : ℚ) : ℝ) = ((21 / 20) : ℝ) := by
      dsimp [subR_08]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_32 anchorTbl_34 anchorTbl_33 anchorTbl_35 subR_08 subR_08_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 32 := by simpa [subR_08, LadderSubChordCert.n0] using hnt
        exact mpsCert_08_var n_t (by omega) ⟨16, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_08, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_08] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_08.b_fin : ℝ) = (240 : ℝ) := by
      have hnat : subR_08.b_fin = 240 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (240 : ℝ) ≤ Real.log 20 / (240 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_08] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_08
