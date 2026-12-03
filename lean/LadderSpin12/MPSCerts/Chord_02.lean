import LadderSpin12.LadderPSDMPSCheck

/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `A3` (`#02`). -/

set_option maxRecDepth 32768

namespace LadderSpin12.MPSCerts.Chord_02

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck

set_option maxHeartbeats 4000000 in
private def aRows_02 : Array (Array (Array ℤ)) := #[
    #[
      #[-386, 0, 0, 0],
      #[0, 4987, 0, 0],
      #[0, 0, 386, 0],
      #[0, 0, 0, -386]
    ],
    #[
      #[0, -1022, 0, 0],
      #[0, 0, 0, -1022],
      #[0, 0, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[0, 0, -1022, 0],
      #[0, -1022, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[-1022, 0, 0, 0],
      #[0, 0, 0, 0],
      #[0, -1022, 0, 0]
    ]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Plus_02 : Array (Array ℤ) := #[
    #[1902598],
    #[140628, 2227819],
    #[7138, 59599, 1341438]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Minus_02 : Array (Array ℤ) := #[
    #[1895484],
    #[0, 1016186],
    #[0, -633054, 794907]
  ]

set_option maxHeartbeats 4000000 in
private def posBlock_02_0 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (1, #[(0, 1), (0, 2), (1, 3), (2, 3)], #[
    #[1016186],
    #[0, 1340302],
    #[633054, 0, 794907],
    #[0, 0, 0, 1340302]
  ])

set_option maxHeartbeats 4000000 in
private def posBlock_02_1 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (2, #[(0, 3)], #[
    #[1340250]
  ])

set_option maxHeartbeats 4000000 in
def mpsCert_02 : PSDMPSChordCert where
  isLam := true
  p0 := (1 / 8)
  p1 := (3 / 16)
  a0 := (739501 / 1000000)
  a1 := (129963 / 1000000)
  m0 := 12
  chi := 4
  hM := #[1, 0, 0, -1]
  sigPair := #[3, 1, 2, 0]
  sigSgn := #[1, 1, -1, 1]
  plusOrbits := #[(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  minusOrbits := #[(0, 0, 2), (1, 2, 1), (2, 1, 1)]
  posBlocks := #[posBlock_02_0, posBlock_02_1]
  ARows := aRows_02
  v0Coords := #[-4191581, -99736112, -4191581]
  u0Coords := #[-4191581, -99736112, -4191581]
  qCap := (9 / 500)
  cShiftFrac := (129 / 125)
  etaV := (849 / 125000000000)
  etaU := (849 / 125000000000)
  hFHi0 := (3276003 / 1000000)
  hFHi1 := (830921 / 250000)
  scaleNum := 100000000000000
  scaleDen := 625092887310690
  chol0Plus := chol0Plus_02
  chol0Minus := chol0Minus_02

set_option maxHeartbeats 4000000 in
theorem mpsCert_02_ok : checkPSDMPSChordCert mpsCert_02 = true := by
  decide +kernel

theorem mpsCert_02_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)
    (hp0 : (((1 / 8) : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (((3 / 16) : ℚ) : ℝ)) :
    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder n_t (by omega)
        (if true then 1 else p') (if true then p' else 1) rotI).mulVec φ) +
        (((((739501 / 1000000) : ℚ) : ℝ) + (((129963 / 1000000) : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  have h := psd_mps_chord_var mpsCert_02 mpsCert_02_ok n_t hn4 heven p'
  have hL : mpsCert_02.isLam = true := rfl
  have hP0 : mpsCert_02.p0 = (1 / 8) := rfl
  have hP1 : mpsCert_02.p1 = (3 / 16) := rfl
  have hA0 : mpsCert_02.a0 = (739501 / 1000000) := rfl
  have hA1 : mpsCert_02.a1 = (129963 / 1000000) := rfl
  rw [hL, hP0, hP1, hA0, hA1] at h
  exact h hp0 hp1

end LadderSpin12.MPSCerts.Chord_02
