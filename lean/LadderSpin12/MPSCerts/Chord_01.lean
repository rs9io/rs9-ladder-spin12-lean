import LadderSpin12.LadderPSDMPSCheck

/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `A2` (`#01`). -/

set_option maxRecDepth 32768

namespace LadderSpin12.MPSCerts.Chord_01

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck

set_option maxHeartbeats 4000000 in
private def aRows_01 : Array (Array (Array ℤ)) := #[
    #[
      #[-233, 0, 0, 0],
      #[0, 4995, 0, 0],
      #[0, 0, 233, 0],
      #[0, 0, 0, -233]
    ],
    #[
      #[0, -782, 0, 0],
      #[0, 0, 0, -782],
      #[0, 0, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[0, 0, -782, 0],
      #[0, -782, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[-782, 0, 0, 0],
      #[0, 0, 0, 0],
      #[0, -782, 0, 0]
    ]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Plus_01 : Array (Array ℤ) := #[
    #[1345146],
    #[149200, 2229410],
    #[3885, 44751, 948701]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Minus_01 : Array (Array ℤ) := #[
    #[1341274],
    #[0, 789490],
    #[0, -288590, 734854]
  ]

set_option maxHeartbeats 4000000 in
private def posBlock_01_0 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (1, #[(0, 1), (0, 2), (1, 3), (2, 3)], #[
    #[789490],
    #[0, 948414],
    #[288590, 0, 734854],
    #[0, 0, 0, 948414]
  ])

set_option maxHeartbeats 4000000 in
private def posBlock_01_1 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (2, #[(0, 3)], #[
    #[948387]
  ])

set_option maxHeartbeats 4000000 in
def mpsCert_01 : PSDMPSChordCert where
  isLam := true
  p0 := (1 / 16)
  p1 := (1 / 8)
  a0 := (93297 / 125000)
  a1 := (15021 / 200000)
  m0 := 12
  chi := 4
  hM := #[1, 0, 0, -1]
  sigPair := #[3, 1, 2, 0]
  sigSgn := #[1, 1, -1, 1]
  plusOrbits := #[(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  minusOrbits := #[(0, 0, 2), (1, 2, 1), (2, 1, 1)]
  posBlocks := #[posBlock_01_0, posBlock_01_1]
  ARows := aRows_01
  v0Coords := #[-2449702, -99909944, -2449702]
  u0Coords := #[-2449702, -99909944, -2449702]
  qCap := (9 / 1000)
  cShiftFrac := (1041 / 1000)
  etaV := (1183 / 1000000000000)
  etaU := (1183 / 1000000000000)
  hFHi0 := (405993 / 125000)
  hFHi1 := (819017 / 250000)
  scaleNum := 100000000000000
  scaleDen := 624750377792418
  chol0Plus := chol0Plus_01
  chol0Minus := chol0Minus_01

set_option maxHeartbeats 4000000 in
theorem mpsCert_01_ok : checkPSDMPSChordCert mpsCert_01 = true := by
  decide +kernel

theorem mpsCert_01_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)
    (hp0 : (((1 / 16) : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (((1 / 8) : ℚ) : ℝ)) :
    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder n_t (by omega)
        (if true then 1 else p') (if true then p' else 1) rotI).mulVec φ) +
        (((((93297 / 125000) : ℚ) : ℝ) + (((15021 / 200000) : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  have h := psd_mps_chord_var mpsCert_01 mpsCert_01_ok n_t hn4 heven p'
  have hL : mpsCert_01.isLam = true := rfl
  have hP0 : mpsCert_01.p0 = (1 / 16) := rfl
  have hP1 : mpsCert_01.p1 = (1 / 8) := rfl
  have hA0 : mpsCert_01.a0 = (93297 / 125000) := rfl
  have hA1 : mpsCert_01.a1 = (15021 / 200000) := rfl
  rw [hL, hP0, hP1, hA0, hA1] at h
  exact h hp0 hp1

end LadderSpin12.MPSCerts.Chord_01
