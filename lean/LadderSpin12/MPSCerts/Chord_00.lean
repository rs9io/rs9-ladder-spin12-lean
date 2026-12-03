import LadderSpin12.LadderPSDMPSCheck

/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `A1` (`#00`). -/

set_option maxRecDepth 32768

namespace LadderSpin12.MPSCerts.Chord_00

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck

set_option maxHeartbeats 4000000 in
private def aRows_00 : Array (Array (Array ℤ)) := #[
    #[
      #[-78, 0, 0, 0],
      #[0, 5000, 0, 0],
      #[0, 0, 78, 0],
      #[0, 0, 0, -78]
    ],
    #[
      #[0, -445, 0, 0],
      #[0, 0, 0, -445],
      #[0, 0, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[0, 0, -445, 0],
      #[0, -445, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[-445, 0, 0, 0],
      #[0, 0, 0, 0],
      #[0, -445, 0, 0]
    ]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Plus_00 : Array (Array ℤ) := #[
    #[895047],
    #[81407, 2234383],
    #[649, 16281, 632439]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Minus_00 : Array (Array ℤ) := #[
    #[894401],
    #[0, 607756],
    #[0, -40648, 606395]
  ]

set_option maxHeartbeats 4000000 in
private def posBlock_00_0 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (1, #[(0, 1), (0, 2), (1, 3), (2, 3)], #[
    #[607756],
    #[0, 632424],
    #[40648, 0, 606395],
    #[0, 0, 0, 632424]
  ])

set_option maxHeartbeats 4000000 in
private def posBlock_00_1 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (2, #[(0, 3)], #[
    #[632419]
  ])

set_option maxHeartbeats 4000000 in
def mpsCert_00 : PSDMPSChordCert where
  isLam := true
  p0 := 0
  p1 := (1 / 16)
  a0 := (93699 / 125000)
  a1 := (23983 / 1000000)
  m0 := 12
  chi := 4
  hM := #[1, 0, 0, -1]
  sigPair := #[3, 1, 2, 0]
  sigSgn := #[1, 1, -1, 1]
  plusOrbits := #[(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  minusOrbits := #[(0, 0, 2), (1, 2, 1), (2, 1, 1)]
  posBlocks := #[posBlock_00_0, posBlock_00_1]
  ARows := aRows_00
  v0Coords := #[-792069, -99990589, -792069]
  u0Coords := #[-792069, -99990589, -792069]
  qCap := (1 / 250)
  cShiftFrac := (523 / 500)
  etaV := (507 / 250000000000)
  etaU := (507 / 250000000000)
  hFHi0 := (161943 / 50000)
  hFHi1 := (3248021 / 1000000)
  scaleNum := 100000000000000
  scaleDen := 625235318519722
  chol0Plus := chol0Plus_00
  chol0Minus := chol0Minus_00

set_option maxHeartbeats 4000000 in
theorem mpsCert_00_ok : checkPSDMPSChordCert mpsCert_00 = true := by
  decide +kernel

theorem mpsCert_00_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)
    (hp0 : ((0 : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (((1 / 16) : ℚ) : ℝ)) :
    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder n_t (by omega)
        (if true then 1 else p') (if true then p' else 1) rotI).mulVec φ) +
        (((((93699 / 125000) : ℚ) : ℝ) + (((23983 / 1000000) : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  have h := psd_mps_chord_var mpsCert_00 mpsCert_00_ok n_t hn4 heven p'
  have hL : mpsCert_00.isLam = true := rfl
  have hP0 : mpsCert_00.p0 = 0 := rfl
  have hP1 : mpsCert_00.p1 = (1 / 16) := rfl
  have hA0 : mpsCert_00.a0 = (93699 / 125000) := rfl
  have hA1 : mpsCert_00.a1 = (23983 / 1000000) := rfl
  rw [hL, hP0, hP1, hA0, hA1] at h
  exact h hp0 hp1

end LadderSpin12.MPSCerts.Chord_00
