import LadderSpin12.LadderIntervalFilter
import LadderSpin12.LadderAnchorData
import LadderSpin12.MPSCerts.Chord_00

/-! Pure-kernel stitched chord certificate `A1` (`#00`, `[0, 1/16]`, `L_min = 48`, `b_fin = 44`). -/

namespace LadderSpin12.Chords.Chord_00

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderIntervalFilter
open LadderSpin12.LadderAnchorData
open LadderSpin12.MPSCerts.Chord_00

def subL_00 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := 0
  p1 := (1 / 16)
  a0 := (93699 / 125000)
  a1 := (23983 / 1000000)
  tLo := 0
  tHi := (1 / 2)
  side := 0
  rays1 := [
    (1, (12571 / 12500), [4880, 10000]),
    (-1, (407291 / 1000000), [100000, -98906]),
    (1, (67937 / 200000), [100000, 33968]),
    (-1, (67937 / 200000), [1000000, -339685]),
    (1, (41169 / 125000), [100000, 32935]),
    (-1, (82337 / 250000), [10000, -3293]),
    (1, (339711 / 1000000), [10000, 3397]),
    (-1, (339709 / 1000000), [10000, -3397])
  ]
  rays2 := [
    (1, (1004613 / 1000000), [4931, 10000]),
    (-1, (224109 / 500000), [10000, -9881]),
    (1, (380959 / 1000000), [1000000, 380959]),
    (-1, (380959 / 1000000), [1000000, -380959]),
    (1, (739 / 2000), [10000, 3695]),
    (-1, (739 / 2000), [10000, -3695]),
    (1, (190493 / 500000), [1000000, 380987]),
    (-1, (47623 / 125000), [1000000, -380989])
  ]
  lo1 := (9999999 / 10000000)
  lo1_lo := (4999997 / 5000000)
  lo1_hi := (99999941 / 100000000)
  cap1_0 := (51728381 / 50000000)
  cap1_1 := (19203 / 12500000)
  cap1_2 := (127633 / 100000000)
  cap1_3 := (30739 / 20000000)
  u1_ceil := (11456081 / 10000000)
  relTail := (484181 / 10000000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (102799917 / 100000000)
  cap2_1 := (152841 / 50000000)
  cap2_2 := (509 / 200000)
  cap2_3 := (76453 / 25000000)
  chain := [((5557 / 2000000), (451157 / 5000000)), ((1733 / 312500), (230987 / 10000000)), ((3079 / 5000000), (11759 / 10000000))]

def subR_00 : LadderSubChordCert where
  isLam := true
  nMax := 6
  b1 := 7
  b2 := 11
  eNum := 11
  eDen := 7
  kMult := 2
  p0 := 0
  p1 := (1 / 16)
  a0 := (93699 / 125000)
  a1 := (23983 / 1000000)
  tLo := (1 / 2)
  tHi := 1
  side := 1
  rays1 := [
    (1, (201151 / 200000), [4884, 10000]),
    (-1, (409911 / 1000000), [100000, -98888]),
    (1, (68463 / 200000), [10000, 3423]),
    (-1, (68463 / 200000), [10000, -3423]),
    (1, (331897 / 1000000), [1000000, 331897]),
    (-1, (331897 / 1000000), [1000000, -331897]),
    (1, (342287 / 1000000), [100000, 34229]),
    (-1, (342291 / 1000000), [100000, -34229])
  ]
  rays2 := [
    (1, (251169 / 250000), [4933, 10000]),
    (-1, (14097 / 31250), [10000, -9879]),
    (1, (11997 / 31250), [10000, 3839]),
    (-1, (11997 / 31250), [10000, -3839]),
    (1, (93087 / 250000), [10000, 3723]),
    (-1, (93087 / 250000), [10000, -3723]),
    (1, (191937 / 500000), [100000, 38388]),
    (-1, (383879 / 1000000), [100000, -38388])
  ]
  lo1 := (9999999 / 10000000)
  lo1_lo := (4999997 / 5000000)
  lo1_hi := (99999941 / 100000000)
  cap1_0 := (103503063 / 100000000)
  cap1_1 := (1609 / 1000000)
  cap1_2 := (66833 / 50000000)
  cap1_3 := (160833 / 100000000)
  u1_ceil := (2869151 / 2500000)
  relTail := (123737 / 2500000)
  lo2 := (9999999 / 10000000)
  lo2_lo := (4999997 / 5000000)
  lo2_hi := (99999941 / 100000000)
  cap2_0 := (102838603 / 100000000)
  cap2_1 := (320137 / 100000000)
  cap2_2 := (266499 / 100000000)
  cap2_3 := (80003 / 25000000)
  chain := [((29223 / 10000000), (920971 / 10000000)), ((29109 / 5000000), (242601 / 10000000)), ((6809 / 10000000), (3259 / 2500000))]

theorem subL_00_ok : checkLadderSubChord anchorTbl_00 anchorTbl_02 anchorTbl_01 anchorTbl_03 subL_00 = true := by
  decide +kernel

theorem subR_00_ok : checkLadderSubChord anchorTbl_00 anchorTbl_02 anchorTbl_01 anchorTbl_03 subR_00 = true := by
  decide +kernel

theorem chord_00_gap (enc : LadderRayEnclosures) :
    ∀ p : ℝ, (0 : ℝ) ≤ p → p ≤ ((1 / 16) : ℝ) →
      ∀ L : ℕ, Even L → ∀ hL : 48 ≤ L,
        ∃ k₀ : LadderCfg L,
          (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀ ≤
            (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k) ∧
          (∀ k : LadderCfg L, k ≠ k₀ →
            Real.log 20 / (44 : ℝ) <
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k -
              (H_RP_ladder_isHermitian L (by omega) 1 p rotI).eigenvalues k₀) := by
  intro p hp0 hp1 L hLeven hL
  have ha0_eq : subL_00.a0 + subL_00.a1 * subL_00.p0 = (93699 / 125000) := by
    dsimp [subL_00]; norm_num
  have ha1_eq : subL_00.a0 + subL_00.a1 * subL_00.p1 = (2403491 / 3200000) := by
    dsimp [subL_00]; norm_num
  have hE0_1 : AnchorEnclosed subL_00.isLam subL_00.nMax subL_00.p0 (subL_00.a0 + subL_00.a1 * subL_00.p0) subL_00.b1 anchorTbl_00 := by
    rw [ha0_eq]; exact lam0_A1_b7_enclosed
  have hE1_1 : AnchorEnclosed subL_00.isLam subL_00.nMax subL_00.p1 (subL_00.a0 + subL_00.a1 * subL_00.p1) subL_00.b1 anchorTbl_02 := by
    rw [ha1_eq]; exact enc.enc_02
  have hE0_2 : AnchorEnclosed subL_00.isLam subL_00.nMax subL_00.p0 (subL_00.a0 + subL_00.a1 * subL_00.p0) subL_00.b2 anchorTbl_01 := by
    rw [ha0_eq]; exact lam0_A1_b11_enclosed
  have hE1_2 : AnchorEnclosed subL_00.isLam subL_00.nMax subL_00.p1 (subL_00.a0 + subL_00.a1 * subL_00.p1) subL_00.b2 anchorTbl_03 := by
    rw [ha1_eq]; exact enc.enc_03
  by_cases hmid : p ≤ ((1 / 32) : ℝ)
  · have hLlo : ((subL_00.p0 + subL_00.tLo * (subL_00.p1 - subL_00.p0) : ℚ) : ℝ) = (0 : ℝ) := by
      dsimp [subL_00]; push_cast; norm_num
    have hLhi : ((subL_00.p0 + subL_00.tHi * (subL_00.p1 - subL_00.p0) : ℚ) : ℝ) = ((1 / 32) : ℝ) := by
      dsimp [subL_00]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_00 anchorTbl_02 anchorTbl_01 anchorTbl_03 subL_00 subL_00_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subL_00, LadderSubChordCert.n0] using hnt
        exact mpsCert_00_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subL_00, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subL_00] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subL_00.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subL_00.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subL_00] using lt_of_le_of_lt hmon hg
  · have hRlo : ((subR_00.p0 + subR_00.tLo * (subR_00.p1 - subR_00.p0) : ℚ) : ℝ) = ((1 / 32) : ℝ) := by
      dsimp [subR_00]; push_cast; norm_num
    have hRhi : ((subR_00.p0 + subR_00.tHi * (subR_00.p1 - subR_00.p0) : ℚ) : ℝ) = ((1 / 16) : ℝ) := by
      dsimp [subR_00]; push_cast; norm_num
    have hres := ladder_subchord_gap_of_var anchorTbl_00 anchorTbl_02 anchorTbl_01 anchorTbl_03 subR_00 subR_00_ok hE0_1 hE1_1 hE0_2 hE1_2
      (fun n_t hnt p' hp0' hp1' => by
        have hn_eq : n_t = 24 := by simpa [subR_00, LadderSubChordCert.n0] using hnt
        exact mpsCert_00_var n_t (by omega) ⟨12, by omega⟩ p' hp0' hp1')
      p (by linarith) (by linarith) L hLeven (by dsimp [subR_00, LadderSubChordCert.L_min, LadderSubChordCert.rounds, LadderSubChordCert.n0]; omega)
    rcases hres with ⟨k₀, hmin, hgap⟩
    refine ⟨k₀, fun k => by simpa [subR_00] using hmin k, fun k hne => ?_⟩
    have hg := hgap k hne
    have hbf : (subR_00.b_fin : ℝ) = (44 : ℝ) := by
      have hnat : subR_00.b_fin = 44 := rfl
      rw [hnat]; norm_num
    rw [hbf] at hg
    have hmon : Real.log 20 / (44 : ℝ) ≤ Real.log 20 / (44 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by norm_num) (by norm_num)
    simpa [subR_00] using lt_of_le_of_lt hmon hg

end LadderSpin12.Chords.Chord_00
