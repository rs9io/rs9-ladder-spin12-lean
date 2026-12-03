import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_18

/-! Pure-kernel stitched chord certificate `B2_3` (`#18`, `[4/5, 33/40]`, `L_min = 240`, `b_fin = 152`). -/

namespace LadderSpin12.Chords.Chord_18

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_18

def subL_18 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 12
  b2 := 19
  eNum := 19
  eDen := 12
  kMult := 3
  p0 := (4 / 5)
  p1 := (33 / 40)
  a0 := (752827 / 1000000)
  a1 := (198813 / 500000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (501473 / 500000), [-256, -1706, 2690, 10000]),
    (-1, (512323 / 1000000), [7, -3173, 10000, -6823]),
    (1, (474313 / 1000000), [-4876, 91616, 100000, 58411]),
    (-1, (409587 / 1000000), [1423, -10000, 8454, -2345]),
    (1, (304881 / 500000), [-426, -1103, 8781, 10000]),
    (-1, (225863 / 500000), [397, -4841, 10000, -3890]),
    (1, (808403 / 1000000), [-111, -2401, 802, 10000]),
    (-1, (126227 / 250000), [142, -3647, 10000, -7052])
  ]
  rays2 := [
    (1, (501359 / 500000), [-17, -1607, 300, 10000]),
    (-1, (276601 / 500000), [-586, -25541, 100000, -74055]),
    (1, (559881 / 1000000), [-2118, 8019, 100000, 81769]),
    (-1, (24541 / 50000), [199, -4040, 10000, -3680]),
    (1, (10501 / 15625), [-973, -18309, 50738, 100000]),
    (-1, (51473 / 100000), [89, -3230, 10000, -6878]),
    (1, (841717 / 1000000), [26, -1804, -697, 10000]),
    (-1, (554601 / 1000000), [20, -2699, 10000, -8557])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (499999 / 500000)
  lo1_hi := (99999801 / 100000000)
  cap1_0 := (25746341 / 25000000)
  cap1_1 := (57631 / 100000000)
  cap1_2 := (142113 / 20000000)
  cap1_3 := (149001 / 1250000)
  u1_ceil := (11930433 / 10000000)
  relTail := (92441 / 1250000)
  lo2 := (9999983 / 10000000)
  lo2_lo := (999983 / 1000000)
  lo2_hi := (99998301 / 100000000)
  cap2_0 := (51375743 / 50000000)
  cap2_1 := (151331 / 50000000)
  cap2_2 := (1879777 / 100000000)
  cap2_3 := (2231367 / 12500000)
  chain := [((171047 / 5000000), (1329791 / 10000000)), ((69933 / 2500000), (679169 / 10000000)), ((2869 / 312500), (26149 / 2000000)), ((1289 / 2500000), (37 / 100000))]

def subR_18 : LadderSubChordCert where
  isLam := false
  nMax := 10
  b1 := 12
  b2 := 19
  eNum := 19
  eDen := 12
  kMult := 3
  p0 := (4 / 5)
  p1 := (33 / 40)
  a0 := (752827 / 1000000)
  a1 := (198813 / 500000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (15671 / 15625), [-245, -1712, 2598, 10000]),
    (-1, (511783 / 1000000), [22, -3217, 10000, -6795]),
    (1, (236821 / 500000), [-5065, 93059, 100000, 58289]),
    (-1, (408471 / 1000000), [14338, -100000, 82672, -22977]),
    (1, (304801 / 500000), [-4226, -11461, 87425, 100000]),
    (-1, (18041 / 40000), [412, -4882, 10000, -3805]),
    (1, (12628 / 15625), [-98, -2424, 690, 10000]),
    (-1, (504441 / 1000000), [156, -3686, 10000, -7019])
  ]
  rays2 := [
    (1, (1002709 / 1000000), [-14, -1597, 263, 10000]),
    (-1, (276341 / 500000), [-53, -2570, 10000, -7393]),
    (1, (559241 / 1000000), [-2138, 8056, 100000, 81618]),
    (-1, (489497 / 1000000), [2065, -40648, 100000, -36349]),
    (1, (134379 / 200000), [-92, -1867, 5035, 10000]),
    (-1, (514051 / 1000000), [95, -3247, 10000, -6837]),
    (1, (420729 / 500000), [33, -1800, -832, 10000]),
    (-1, (553837 / 1000000), [26, -2718, 10000, -8552])
  ]
  lo1 := (4999999 / 5000000)
  lo1_lo := (499999 / 500000)
  lo1_hi := (99999801 / 100000000)
  cap1_0 := (10298331 / 10000000)
  cap1_1 := (56821 / 100000000)
  cap1_2 := (708703 / 100000000)
  cap1_3 := (2972251 / 25000000)
  u1_ceil := (2982251 / 2500000)
  relTail := (738661 / 10000000)
  lo2 := (624999 / 625000)
  lo2_lo := (62499 / 62500)
  lo2_hi := (99998401 / 100000000)
  cap2_0 := (12842783 / 12500000)
  cap2_1 := (14961 / 5000000)
  cap2_2 := (117191 / 6250000)
  cap2_3 := (4449021 / 25000000)
  chain := [((42077 / 1250000), (1328391 / 10000000)), ((137979 / 5000000), (168897 / 2500000)), ((5627 / 625000), (32243 / 2500000)), ((249 / 500000), (719 / 2000000))]

theorem subL_18_ok : checkLadderSubChord anchorTbl_72 anchorTbl_74 anchorTbl_73 anchorTbl_75 subL_18 = true := by
  decide +kernel

theorem subR_18_ok : checkLadderSubChord anchorTbl_72 anchorTbl_74 anchorTbl_73 anchorTbl_75 subR_18 = true := by
  decide +kernel

theorem chord_18_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, ((4 / 5) : ℝ) ≤ p → p ≤ ((33 / 40) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 240 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (152 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) p 1 rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_18.a0 + subL_18.a1 * subL_18.p0 = (5354639 / 5000000) := by
    dsimp [subL_18]; norm_num
  have ha1_eq : subL_18.a0 + subL_18.a1 * subL_18.p1 = (21617369 / 20000000) := by
    dsimp [subL_18]; norm_num
  have hE0_1 : AnchorEnclosed subL_18.isLam subL_18.nMax subL_18.p0 (subL_18.a0 + subL_18.a1 * subL_18.p0) subL_18.b1 anchorTbl_72 := by
    rw [ha0_eq]; exact enc.enc_72
  have hE1_1 : AnchorEnclosed subL_18.isLam subL_18.nMax subL_18.p1 (subL_18.a0 + subL_18.a1 * subL_18.p1) subL_18.b1 anchorTbl_74 := by
    rw [ha1_eq]; exact enc.enc_74
  have hE0_2 : AnchorEnclosed subL_18.isLam subL_18.nMax subL_18.p0 (subL_18.a0 + subL_18.a1 * subL_18.p0) subL_18.b2 anchorTbl_73 := by
    rw [ha0_eq]; exact enc.enc_73
  have hE1_2 : AnchorEnclosed subL_18.isLam subL_18.nMax subL_18.p1 (subL_18.a0 + subL_18.a1 * subL_18.p1) subL_18.b2 anchorTbl_75 := by
    rw [ha1_eq]; exact enc.enc_75
  by_cases hmid : p ≤ ((13 / 16) : ℝ)
  · have hLlo : ((subL_18.p0 + subL_18.tLo * (subL_18.p1 - subL_18.p0) : ℚ) : ℝ) = ((4 / 5) : ℝ) := by
      dsimp [subL_18]; push_cast; norm_num
    have hLhi : ((subL_18.p0 + subL_18.tHi * (subL_18.p1 - subL_18.p0) : ℚ) : ℝ) = ((13 / 16) : ℝ) := by
      dsimp [subL_18]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_72 anchorTbl_74 anchorTbl_73 anchorTbl_75 subL_18 subL_18_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 60 := by simpa [subL_18, LadderSubChordCert.n0] using hnt
        exact mpsCert_18_var n_t (by omega) ⟨30, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_18, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_18] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_18.b_fin : ℝ) = (152 : ℝ) := by
      have hnat : subL_18.b_fin = 152 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (152 : ℝ) ≤ Real.log 20 / (152 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_18] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_18.p0 + subR_18.tLo * (subR_18.p1 - subR_18.p0) : ℚ) : ℝ) = ((13 / 16) : ℝ) := by
      dsimp [subR_18]; push_cast; norm_num
    have hRhi : ((subR_18.p0 + subR_18.tHi * (subR_18.p1 - subR_18.p0) : ℚ) : ℝ) = ((33 / 40) : ℝ) := by
      dsimp [subR_18]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_72 anchorTbl_74 anchorTbl_73 anchorTbl_75 subR_18 subR_18_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 60 := by simpa [subR_18, LadderSubChordCert.n0] using hnt
        exact mpsCert_18_var n_t (by omega) ⟨30, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_18, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_18] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_18.b_fin : ℝ) = (152 : ℝ) := by
      have hnat : subR_18.b_fin = 152 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (152 : ℝ) ≤ Real.log 20 / (152 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_18] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_18
