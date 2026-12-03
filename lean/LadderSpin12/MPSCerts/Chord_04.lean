import LadderSpin12.LadderPSDMPSCheck

/-! Pure-kernel PSD 2-site RP integer MPS certificate for chord `A5` (`#04`). -/

set_option maxRecDepth 32768

namespace LadderSpin12.MPSCerts.Chord_04

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian LadderSpin12.LadderPSDMPSCheck

set_option maxHeartbeats 4000000 in
private def aRows_04 : Array (Array (Array ℤ)) := #[
    #[
      #[-672, 0, 0, 0],
      #[0, 4954, 0, 0],
      #[0, 0, 672, 0],
      #[0, 0, 0, -672]
    ],
    #[
      #[0, -1392, 0, 0],
      #[0, 0, 0, -1392],
      #[0, 0, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[0, 0, -1392, 0],
      #[0, -1392, 0, 0],
      #[0, 0, 0, 0]
    ],
    #[
      #[0, 0, 0, 0],
      #[-1392, 0, 0, 0],
      #[0, 0, 0, 0],
      #[0, -1392, 0, 0]
    ]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Plus_04 : Array (Array ℤ) := #[
    #[3095586],
    #[10012, 2235118],
    #[7815, 6898, 2186066]
  ]

set_option maxHeartbeats 4000000 in
private def chol0Minus_04 : Array (Array ℤ) := #[
    #[3087833],
    #[0, 1557614],
    #[0, -1325139, 818638]
  ]

set_option maxHeartbeats 4000000 in
private def posBlock_04_0 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (1, #[(0, 1), (0, 2), (1, 3), (2, 3)], #[
    #[1557614],
    #[0, 2183423],
    #[1325139, 0, 818638],
    #[0, 0, 0, 2183423]
  ])

set_option maxHeartbeats 4000000 in
private def posBlock_04_1 : ℤ × Array (ℕ × ℕ) × Array (Array ℤ) := (2, #[(0, 3)], #[
    #[2183323]
  ])

set_option maxHeartbeats 4000000 in
def mpsCert_04 : PSDMPSChordCert where
  isLam := true
  p0 := (1 / 4)
  p1 := (5 / 16)
  a0 := (713893 / 1000000)
  a1 := (123373 / 500000)
  m0 := 12
  chi := 4
  hM := #[1, 0, 0, -1]
  sigPair := #[3, 1, 2, 0]
  sigSgn := #[1, 1, -1, 1]
  plusOrbits := #[(0, 0, 2), (1, 1, 1), (2, 2, 1)]
  minusOrbits := #[(0, 0, 2), (1, 2, 1), (2, 1, 1)]
  posBlocks := #[posBlock_04_0, posBlock_04_1]
  ARows := aRows_04
  v0Coords := #[-7820195, -99078422, -7820195]
  u0Coords := #[-7820195, -99078422, -7820195]
  qCap := (6 / 125)
  cShiftFrac := (501 / 500)
  etaV := (1029 / 250000000000)
  etaU := (1029 / 250000000000)
  hFHi0 := (1695537 / 500000)
  hFHi1 := (695611 / 200000)
  scaleNum := 100000000000000
  scaleDen := 625046584230876
  chol0Plus := chol0Plus_04
  chol0Minus := chol0Minus_04

set_option maxHeartbeats 4000000 in
theorem mpsCert_04_ok : checkPSDMPSChordCert mpsCert_04 = true := by
  decide +kernel

theorem mpsCert_04_var (n_t : ℕ) (hn4 : 4 ≤ n_t) (heven : Even n_t) (p' : ℝ)
    (hp0 : (((1 / 4) : ℚ) : ℝ) ≤ p') (hp1 : p' ≤ (((5 / 16) : ℚ) : ℝ)) :
    ∃ φ : LadderCfg n_t → ℝ, 0 < dotProduct φ φ ∧
      dotProduct φ ((H_RP_ladder n_t (by omega)
        (if true then 1 else p') (if true then p' else 1) rotI).mulVec φ) +
        (((((713893 / 1000000) : ℚ) : ℝ) + (((123373 / 500000) : ℚ) : ℝ) * p') * (n_t : ℝ)) * dotProduct φ φ ≤ 0 := by
  have h := psd_mps_chord_var mpsCert_04 mpsCert_04_ok n_t hn4 heven p'
  have hL : mpsCert_04.isLam = true := rfl
  have hP0 : mpsCert_04.p0 = (1 / 4) := rfl
  have hP1 : mpsCert_04.p1 = (5 / 16) := rfl
  have hA0 : mpsCert_04.a0 = (713893 / 1000000) := rfl
  have hA1 : mpsCert_04.a1 = (123373 / 500000) := rfl
  rw [hL, hP0, hP1, hA0, hA1] at h
  exact h hp0 hp1

end LadderSpin12.MPSCerts.Chord_04
