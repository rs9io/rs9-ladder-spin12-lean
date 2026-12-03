import LadderSpin12.LadderPSDMPSCheck

/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `A4` (`#03`). -/

set_option maxRecDepth 32768

namespace LadderSpin12.MPSCerts.Chord_03

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck

set_option maxHeartbeats 4000000 in
private def aRows_03 : Array (Array (Array ℤ)) := #[
    #[
      #[-533, 0, 0, 0],
      #[0, 4973, 0, 0],
      #[0, 0, 533, 0],
      #[0, 0, 0, -533]
    ],
    #[
      #[0, -1220, 0, 0],
      #[0, 0, 0, -1220],
      #[0, 0, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[0, 0, -1220, 0],
      #[0, -1220, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[-1220, 0, 0, 0],
      #[0, 0, 0, 0],
      #[0, -1220, 0, 0]
    ]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Plus_03 : Array (Array ℤ) := #[
    #[2493652],
    #[90783, 2229574],
    #[8910, 50405, 1759337]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Minus_03 : Array (Array ℤ) := #[
    #[2484781],
    #[0, 1273322],
    #[0, -991493, 798931]
  ]

set_option maxHeartbeats 4000000 in
private def posBlock_03_0 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (1, #[(0, 1), (0, 2), (1, 3), (2, 3)], #[
    #[1273322],
    #[0, 1757000],
    #[991493, 0, 798931],
    #[0, 0, 0, 1757000]
  ])

set_option maxHeartbeats 4000000 in
private def posBlock_03_1 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (2, #[(0, 3)], #[
    #[1756923]
  ])

set_option maxHeartbeats 4000000 in
def mpsCert_03 : PSDMPSChordCert where
  isLam := true
  p0 := (3 / 16)
  p1 := (1 / 4)
  a0 := (728679 / 1000000)
  a1 := (9381 / 50000)
  m0 := 12
  chi := 4
  hM := #[1, 0, 0, -1]
  sigPair := #[3, 1, 2, 0]
  sigSgn := #[1, 1, -1, 1]
  plusOrbits := #[(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  minusOrbits := #[(0, 0, 2), (1, 2, 1), (2, 1, 1)]
  posBlocks := #[posBlock_03_0, posBlock_03_1]
  ARows := aRows_03
  v0Coords := #[-5989627, -99460410, -5989627]
  u0Coords := #[-5989627, -99460410, -5989627]
  qCap := (31 / 1000)
  cShiftFrac := (1019 / 1000)
  etaV := (701 / 100000000000)
  etaU := (701 / 100000000000)
  hFHi0 := (1661821 / 500000)
  hFHi1 := (339109 / 100000)
  scaleNum := 100000000000000
  scaleDen := 624981440079529
  chol0Plus := chol0Plus_03
  chol0Minus := chol0Minus_03

set_option maxHeartbeats 4000000 in
theorem mpsCert_03_ok : checkPSDMPSChordCert mpsCert_03 = true := by
  decide +kernel

theorem mpsCert_03_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)
    (hp0 : (((3 / 16) : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (((1 / 4) : ℚ) : ℝ)) :
    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder n_t (by omega)
        (if true then 1 else p') (if true then p' else 1) rotI).mulVec φ) +
        (((((728679 / 1000000) : ℚ) : ℝ) + (((9381 / 50000) : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  have h := psd_mps_chord_var mpsCert_03 mpsCert_03_ok n_t hn4 heven p'
  have hL : mpsCert_03.isLam = true := rfl
  have hP0 : mpsCert_03.p0 = (3 / 16) := rfl
  have hP1 : mpsCert_03.p1 = (1 / 4) := rfl
  have hA0 : mpsCert_03.a0 = (728679 / 1000000) := rfl
  have hA1 : mpsCert_03.a1 = (9381 / 50000) := rfl
  rw [hL, hP0, hP1, hA0, hA1] at h
  exact h hp0 hp1

end LadderSpin12.MPSCerts.Chord_03
