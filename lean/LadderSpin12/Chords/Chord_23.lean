import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_23

/-! Pure-kernel stitched chord certificate `B2_8` (`#23`, `[19/20, 1]`, `L_min = 80`, `b_fin = 60`). -/

namespace LadderSpin12.Chords.Chord_23

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_23

def subL_23 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 9
  b2 := 15
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := (19 / 20)
  p1 := 1
  a0 := (28303 / 40000)
  a1 := (56047 / 125000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (1003997 / 1000000), [-401, -1409, 4355, 10000]),
    (-1, (241473 / 500000), [41981, -100000, 64889, -7636]),
    (1, (86611 / 200000), [10000, 9204, 4465, 2034]),
    (-1, (200909 / 500000), [41086, -100000, 30878, -14335]),
    (1, (140029 / 250000), [522, 10000, 8603, 5800]),
    (-1, (433659 / 1000000), [3609, -10000, 3773, -1692]),
    (1, (763139 / 1000000), [-659, -2541, 5356, 10000]),
    (-1, (121587 / 250000), [3041, -10000, 8467, -1517])
  ]
  rays2 := [
    (1, (200537 / 200000), [-557, -487, 6311, 10000]),
    (-1, (547539 / 1000000), [2676, -10000, 8873, -1701]),
    (1, (107729 / 200000), [286, 100000, 75265, 45069]),
    (-1, (491467 / 1000000), [18299, -100000, 52567, -24585]),
    (1, (630601 / 1000000), [-862, 3986, 10000, 8960]),
    (-1, (257267 / 500000), [14067, -84879, 100000, -29226]),
    (1, (798349 / 1000000), [-470, -1993, 5657, 10000]),
    (-1, (550929 / 1000000), [10267, -69737, 100000, -32163])
  ]
  lo1 := (624999 / 625000)
  lo1_lo := (62499 / 62500)
  lo1_hi := (99998401 / 100000000)
  cap1_0 := (3252177 / 3125000)
  cap1_1 := (23197 / 100000000)
  cap1_2 := (60787 / 20000000)
  cap1_3 := (6699409 / 100000000)
  u1_ceil := (11730581 / 10000000)
  relTail := (53743 / 1000000)
  lo2 := (2499977 / 2500000)
  lo2_lo := (249977 / 250000)
  lo2_hi := (99990801 / 100000000)
  cap2_0 := (4108707 / 4000000)
  cap2_1 := (102801 / 50000000)
  cap2_2 := (994367 / 100000000)
  cap2_3 := (657367 / 6250000)
  chain := [((655199 / 10000000), (248507 / 2500000)), ((73733 / 2000000), (7847 / 200000)), ((37237 / 5000000), (8367 / 2000000))]

def subR_23 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 9
  b2 := 15
  eNum := 5
  eDen := 3
  kMult := 2
  p0 := (19 / 20)
  p1 := 1
  a0 := (28303 / 40000)
  a1 := (56047 / 125000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (1003799 / 1000000), [-814, 942, 7179, 10000]),
    (-1, (241151 / 500000), [2346, -10000, 9397, -1770]),
    (1, (54011 / 125000), [10000, 8841, 4268, 1935]),
    (-1, (199587 / 500000), [4293, -10000, 3047, -1407]),
    (1, (559979 / 1000000), [585, 10000, 8514, 5722]),
    (-1, (432817 / 1000000), [36579, -100000, 36106, -16794]),
    (1, (76327 / 100000), [-654, -2628, 5253, 10000]),
    (-1, (60733 / 125000), [31176, -100000, 82261, -14378])
  ]
  rays2 := [
    (1, (1002679 / 1000000), [-555, -463, 6291, 10000]),
    (-1, (136611 / 250000), [2686, -10000, 8789, -1616]),
    (1, (8384 / 15625), [342, 100000, 74287, 44170]),
    (-1, (488469 / 1000000), [1841, -10000, 5119, -2399]),
    (1, (25207 / 40000), [-890, 3982, 10000, 8978]),
    (-1, (256451 / 500000), [1440, -8591, 10000, -2893]),
    (1, (398991 / 500000), [-448, -2172, 5497, 10000]),
    (-1, (274421 / 500000), [10477, -70162, 100000, -31430])
  ]
  lo1 := (624999 / 625000)
  lo1_lo := (62499 / 62500)
  lo1_hi := (99998401 / 100000000)
  cap1_0 := (103864609 / 100000000)
  cap1_1 := (4537 / 20000000)
  cap1_2 := (37899 / 12500000)
  cap1_3 := (3355459 / 50000000)
  u1_ceil := (5819197 / 5000000)
  relTail := (61321 / 1250000)
  lo2 := (9999909 / 10000000)
  lo2_lo := (999909 / 1000000)
  lo2_hi := (99990901 / 100000000)
  cap2_0 := (102711529 / 100000000)
  cap2_1 := (2473 / 1250000)
  cap2_2 := (98767 / 10000000)
  cap2_3 := (10469621 / 100000000)
  chain := [((10139 / 156250), (228347 / 2500000)), ((167127 / 5000000), (64023 / 2000000)), ((55921 / 10000000), (13409 / 5000000))]

theorem subL_23_ok : checkLadderSubChord anchorTbl_92 anchorTbl_94 anchorTbl_93 anchorTbl_95 subL_23 = true := by
  decide +kernel

theorem subR_23_ok : checkLadderSubChord anchorTbl_92 anchorTbl_94 anchorTbl_93 anchorTbl_95 subR_23 = true := by
  decide +kernel

theorem chord_23_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((19 / 20) : ℝ) ≤ p → p ≤ (1 : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 80 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (60 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_23.a0 + subL_23.a1 * subL_23.p0 = (5667661 / 5000000) := by
    dsimp [subL_23]; norm_num
  have ha1_eq : subL_23.a0 + subL_23.a1 * subL_23.p1 = (1155951 / 1000000) := by
    dsimp [subL_23]; norm_num
  have hE0_1 : AnchorEnclosed subL_23.isLam subL_23.nMax subL_23.p0 (subL_23.a0 + subL_23.a1 * subL_23.p0) subL_23.b1 anchorTbl_92 := by
    rw [ha0_eq]; exact enc.enc_92
  have hE1_1 : AnchorEnclosed subL_23.isLam subL_23.nMax subL_23.p1 (subL_23.a0 + subL_23.a1 * subL_23.p1) subL_23.b1 anchorTbl_94 := by
    rw [ha1_eq]; exact enc.enc_94
  have hE0_2 : AnchorEnclosed subL_23.isLam subL_23.nMax subL_23.p0 (subL_23.a0 + subL_23.a1 * subL_23.p0) subL_23.b2 anchorTbl_93 := by
    rw [ha0_eq]; exact enc.enc_93
  have hE1_2 : AnchorEnclosed subL_23.isLam subL_23.nMax subL_23.p1 (subL_23.a0 + subL_23.a1 * subL_23.p1) subL_23.b2 anchorTbl_95 := by
    rw [ha1_eq]; exact enc.enc_95
  by_cases hmid : p ≤ ((39 / 40) : ℝ)
  · have hLlo : ((subL_23.p0 + subL_23.tLo * (subL_23.p1 - subL_23.p0) : ℚ) : ℝ) = ((19 / 20) : ℝ) := by
      dsimp [subL_23]; push_cast; norm_num
    have hLhi : ((subL_23.p0 + subL_23.tHi * (subL_23.p1 - subL_23.p0) : ℚ) : ℝ) = ((39 / 40) : ℝ) := by
      dsimp [subL_23]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_92 anchorTbl_94 anchorTbl_93 anchorTbl_95 subL_23 subL_23_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subL_23, LadderSubChordCert.n0] using hnt
        exact mpsCert_23_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_23, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_23] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_23.b_fin : ℝ) = (60 : ℝ) := by
      have hnat : subL_23.b_fin = 60 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (60 : ℝ) ≤ Real.log 20 / (60 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_23] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_23.p0 + subR_23.tLo * (subR_23.p1 - subR_23.p0) : ℚ) : ℝ) = ((39 / 40) : ℝ) := by
      dsimp [subR_23]; push_cast; norm_num
    have hRhi : ((subR_23.p0 + subR_23.tHi * (subR_23.p1 - subR_23.p0) : ℚ) : ℝ) = (1 : ℝ) := by
      dsimp [subR_23]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_92 anchorTbl_94 anchorTbl_93 anchorTbl_95 subR_23 subR_23_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 40 := by simpa [subR_23, LadderSubChordCert.n0] using hnt
        exact mpsCert_23_var n_t (by omega) ⟨20, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_23, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_23] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_23.b_fin : ℝ) = (60 : ℝ) := by
      have hnat : subR_23.b_fin = 60 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (60 : ℝ) ≤ Real.log 20 / (60 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_23] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_23
