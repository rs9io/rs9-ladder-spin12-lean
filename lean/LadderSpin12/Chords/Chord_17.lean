import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_17

/-! Pure-kernel stitched chord certificate `B2_2` (`#17`, `[31/40, 4/5]`, `L_min = 240`, `b_fin = 152`). -/

namespace LadderSpin12.Chords.Chord_17

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_17

def subL_17 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 12
  b2 := 19
  eNum := 19
  eDen := 12
  kMult := 3
  p0 := (31 / 40)
  p1 := (4 / 5)
  a0 := (379753 / 500000)
  a1 := (389277 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (200649 / 200000), [-253, -1718, 2551, 10000]),
    (-1, (259867 / 500000), [-458, -30021, 100000, -69415]),
    (1, (480271 / 1000000), [-4596, 86505, 100000, 59295]),
    (-1, (415511 / 1000000), [1387, -10000, 9003, -2520]),
    (1, (617203 / 1000000), [-4185, -11505, 85576, 100000]),
    (-1, (458377 / 1000000), [3526, -46809, 100000, -41888]),
    (1, (163 / 200), [-117, -2355, 727, 10000]),
    (-1, (512503 / 1000000), [96, -3478, 10000, -7236])
  ]
  rays2 := [
    (1, (1002869 / 1000000), [-20, -1617, 283, 10000]),
    (-1, (28049 / 50000), [-77, -2477, 10000, -7471]),
    (1, (566091 / 1000000), [-204, 682, 10000, 8320]),
    (-1, (496099 / 1000000), [1784, -39366, 100000, -38316]),
    (1, (681079 / 1000000), [-1004, -17770, 48759, 100000]),
    (-1, (260801 / 500000), [71, -3137, 10000, -7128]),
    (1, (424443 / 500000), [19, -1786, -650, 10000]),
    (-1, (5631 / 10000), [1, -2601, 10000, -8675])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (999997 / 1000000)
  lo1_hi := (99999701 / 100000000)
  cap1_0 := (51646399 / 50000000)
  cap1_1 := (65293 / 100000000)
  cap1_2 := (200549 / 25000000)
  cap1_3 := (3232333 / 25000000)
  u1_ceil := (759111 / 625000)
  relTail := (218583 / 2500000)
  lo2 := (9999973 / 10000000)
  lo2_lo := (999973 / 1000000)
  lo2_hi := (99997301 / 100000000)
  cap2_0 := (51453163 / 50000000)
  cap2_1 := (168979 / 50000000)
  cap2_2 := (2147707 / 100000000)
  cap2_3 := (2428867 / 12500000)
  chain := [((43811 / 1000000), (1543419 / 10000000)), ((215143 / 5000000), (212711 / 2000000)), ((246209 / 10000000), (402709 / 10000000)), ((22671 / 5000000), (41067 / 10000000))]

def subR_17 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 12
  b2 := 19
  eNum := 19
  eDen := 12
  kMult := 3
  p0 := (31 / 40)
  p1 := (4 / 5)
  a0 := (379753 / 500000)
  a1 := (389277 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (501621 / 500000), [-242, -1723, 2450, 10000]),
    (-1, (129807 / 250000), [-31, -3041, 10000, -6917]),
    (1, (479629 / 1000000), [-479, 8783, 10000, 5920]),
    (-1, (51803 / 125000), [1399, -10000, 8814, -2468]),
    (1, (61703 / 100000), [-414, -1197, 8516, 10000]),
    (-1, (457719 / 1000000), [366, -4722, 10000, -4105]),
    (1, (814771 / 1000000), [-105, -2377, 610, 10000]),
    (-1, (64009 / 125000), [1090, -35167, 100000, -72063])
  ]
  rays2 := [
    (1, (1002857 / 1000000), [-16, -1606, 239, 10000]),
    (-1, (112099 / 200000), [-72, -2493, 10000, -7458]),
    (1, (282727 / 500000), [-206, 677, 10000, 8307]),
    (-1, (494783 / 1000000), [1853, -39582, 100000, -37836]),
    (1, (680877 / 1000000), [-95, -1813, 4832, 10000]),
    (-1, (260481 / 500000), [77, -3154, 10000, -7091]),
    (1, (848587 / 1000000), [26, -1782, -788, 10000]),
    (-1, (70297 / 125000), [699, -261987, 1000000, -866993])
  ]
  lo1 := (9999997 / 10000000)
  lo1_lo := (999997 / 1000000)
  lo1_hi := (99999701 / 100000000)
  cap1_0 := (103289709 / 100000000)
  cap1_1 := (2577 / 4000000)
  cap1_2 := (15999 / 2000000)
  cap1_3 := (12893049 / 100000000)
  u1_ceil := (2428719 / 2000000)
  relTail := (34917 / 400000)
  lo2 := (9999973 / 10000000)
  lo2_lo := (999973 / 1000000)
  lo2_hi := (99997301 / 100000000)
  cap2_0 := (102894013 / 100000000)
  cap2_1 := (13367 / 4000000)
  cap2_2 := (428269 / 20000000)
  cap2_3 := (4840651 / 25000000)
  chain := [((430541 / 10000000), (1541231 / 10000000)), ((84667 / 2000000), (263799 / 2500000)), ((119893 / 5000000), (196781 / 5000000)), ((43009 / 10000000), (19491 / 5000000))]

theorem subL_17_ok : checkLadderSubChord anchorTbl_68 anchorTbl_70 anchorTbl_69 anchorTbl_71 subL_17 = true := by
  decide +kernel

theorem subR_17_ok : checkLadderSubChord anchorTbl_68 anchorTbl_70 anchorTbl_69 anchorTbl_71 subR_17 = true := by
  decide +kernel

theorem chord_17_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((31 / 40) : ℝ) ≤ p → p ≤ ((4 / 5) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 240 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (152 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_17.a0 + subL_17.a1 * subL_17.p0 = (42447827 / 40000000) := by
    dsimp [subL_17]; norm_num
  have ha1_eq : subL_17.a0 + subL_17.a1 * subL_17.p1 = (2677319 / 2500000) := by
    dsimp [subL_17]; norm_num
  have hE0_1 : AnchorEnclosed subL_17.isLam subL_17.nMax subL_17.p0 (subL_17.a0 + subL_17.a1 * subL_17.p0) subL_17.b1 anchorTbl_68 := by
    rw [ha0_eq]; exact enc.enc_68
  have hE1_1 : AnchorEnclosed subL_17.isLam subL_17.nMax subL_17.p1 (subL_17.a0 + subL_17.a1 * subL_17.p1) subL_17.b1 anchorTbl_70 := by
    rw [ha1_eq]; exact enc.enc_70
  have hE0_2 : AnchorEnclosed subL_17.isLam subL_17.nMax subL_17.p0 (subL_17.a0 + subL_17.a1 * subL_17.p0) subL_17.b2 anchorTbl_69 := by
    rw [ha0_eq]; exact enc.enc_69
  have hE1_2 : AnchorEnclosed subL_17.isLam subL_17.nMax subL_17.p1 (subL_17.a0 + subL_17.a1 * subL_17.p1) subL_17.b2 anchorTbl_71 := by
    rw [ha1_eq]; exact enc.enc_71
  by_cases hmid : p ≤ ((63 / 80) : ℝ)
  · have hLlo : ((subL_17.p0 + subL_17.tLo * (subL_17.p1 - subL_17.p0) : ℚ) : ℝ) = ((31 / 40) : ℝ) := by
      dsimp [subL_17]; push_cast; norm_num
    have hLhi : ((subL_17.p0 + subL_17.tHi * (subL_17.p1 - subL_17.p0) : ℚ) : ℝ) = ((63 / 80) : ℝ) := by
      dsimp [subL_17]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_68 anchorTbl_70 anchorTbl_69 anchorTbl_71 subL_17 subL_17_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 60 := by simpa [subL_17, LadderSubChordCert.n0] using hnt
        exact mpsCert_17_var n_t (by omega) ⟨30, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_17, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_17] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_17.b_fin : ℝ) = (152 : ℝ) := by
      have hnat : subL_17.b_fin = 152 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (152 : ℝ) ≤ Real.log 20 / (152 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_17] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_17.p0 + subR_17.tLo * (subR_17.p1 - subR_17.p0) : ℚ) : ℝ) = ((63 / 80) : ℝ) := by
      dsimp [subR_17]; push_cast; norm_num
    have hRhi : ((subR_17.p0 + subR_17.tHi * (subR_17.p1 - subR_17.p0) : ℚ) : ℝ) = ((4 / 5) : ℝ) := by
      dsimp [subR_17]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_68 anchorTbl_70 anchorTbl_69 anchorTbl_71 subR_17 subR_17_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 60 := by simpa [subR_17, LadderSubChordCert.n0] using hnt
        exact mpsCert_17_var n_t (by omega) ⟨30, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_17, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_17] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_17.b_fin : ℝ) = (152 : ℝ) := by
      have hnat : subR_17.b_fin = 152 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (152 : ℝ) ≤ Real.log 20 / (152 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_17] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_17
