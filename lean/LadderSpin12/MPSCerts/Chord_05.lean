import LadderSpin12.LadderPSDMPSCheck

/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `A6` (`#05`). -/

set_option maxRecDepth 32768

namespace LadderSpin12.MPSCerts.Chord_05

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck

set_option maxHeartbeats 4000000 in
private def aRows_05 : Array (Array (Array ℤ)) := #[
    #[
      #[801, 0, 0, 0],
      #[0, 4930, 0, 0],
      #[0, 0, 801, 0],
      #[0, 0, 0, 801]
    ],
    #[
      #[0, 1544, 0, 0],
      #[0, 0, 0, -1544],
      #[0, 0, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[0, 0, -1544, 0],
      #[0, -1544, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[-1544, 0, 0, 0],
      #[0, 0, 0, 0],
      #[0, 1544, 0, 0]
    ]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Plus_05 : Array (Array ℤ) := #[
    #[3672586],
    #[-93210, 2245229],
    #[2732, -76120, 2594778]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Minus_05 : Array (Array ℤ) := #[
    #[3669916],
    #[0, 1843066],
    #[0, -1633878, 852838]
  ]

set_option maxHeartbeats 4000000 in
private def posBlock_05_0 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (1, #[(0, 1), (0, 2), (1, 3), (2, 3)], #[
    #[1843066],
    #[0, 2595019],
    #[1633878, 0, 852838],
    #[0, 0, 0, 2595019]
  ])

set_option maxHeartbeats 4000000 in
private def posBlock_05_1 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (2, #[(0, 3)], #[
    #[2594896]
  ])

set_option maxHeartbeats 4000000 in
def mpsCert_05 : PSDMPSChordCert where
  isLam := true
  p0 := (5 / 16)
  p1 := (3 / 8)
  a0 := (695457 / 1000000)
  a1 := (76439 / 250000)
  m0 := 12
  chi := 4
  hM := #[1, 0, 0, -1]
  sigPair := #[3, 1, 2, 0]
  sigSgn := #[1, 1, -1, 1]
  plusOrbits := #[(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  minusOrbits := #[(0, 0, 2), (1, 2, 1), (2, 1, 1)]
  posBlocks := #[posBlock_05_0, posBlock_05_1]
  ARows := aRows_05
  v0Coords := #[-9647449, -98594017, -9647449]
  u0Coords := #[-9647449, -98594017, -9647449]
  qCap := (17 / 250)
  cShiftFrac := (491 / 500)
  etaV := (8593 / 1000000000000)
  etaU := (8593 / 1000000000000)
  hFHi0 := (434759 / 125000)
  hFHi1 := (3583901 / 1000000)
  scaleNum := 100000000000000
  scaleDen := 625235333118212
  chol0Plus := chol0Plus_05
  chol0Minus := chol0Minus_05

set_option maxHeartbeats 4000000 in
theorem mpsCert_05_ok : checkPSDMPSChordCert mpsCert_05 = true := by
  decide +kernel

theorem mpsCert_05_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)
    (hp0 : (((5 / 16) : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (((3 / 8) : ℚ) : ℝ)) :
    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder n_t (by omega)
        (if true then 1 else p') (if true then p' else 1) rotI).mulVec φ) +
        (((((695457 / 1000000) : ℚ) : ℝ) + (((76439 / 250000) : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  have h := psd_mps_chord_var mpsCert_05 mpsCert_05_ok n_t hn4 heven p'
  have hL : mpsCert_05.isLam = true := rfl
  have hP0 : mpsCert_05.p0 = (5 / 16) := rfl
  have hP1 : mpsCert_05.p1 = (3 / 8) := rfl
  have hA0 : mpsCert_05.a0 = (695457 / 1000000) := rfl
  have hA1 : mpsCert_05.a1 = (76439 / 250000) := rfl
  rw [hL, hP0, hP1, hA0, hA1] at h
  exact h hp0 hp1

end LadderSpin12.MPSCerts.Chord_05
