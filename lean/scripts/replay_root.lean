import LadderSpin12

/-!
# Independent Root Signature Replay Check for `LadderSpin12`

Replays all five headline theorem types explicitly against fresh type signatures so any
silent weakening of quantifiers, bounds, hypotheses, or Hamiltonian definitions fails
immediately at typecheck time.
-/

open PurityBootstrap.Spin1Hamiltonian
open LadderSpin12.LadderHamiltonian
open LadderSpin12.LadderAnchorData
open LadderSpin12.LadderRayCertificate

/-- Check 1: Isotropic Dagotto–Rice point (`Jp = Jl = 1`), RP-gauged ladder, even `L ≥ 80`, gap `> log 20 / 60`. -/
example (enc : LadderRayEnclosures) {L : ℕ} (hLeven : Even L) (hL : 80 ≤ L) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        Real.log 20 / (60 : ℝ) <
          (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) 1 1 rotI).eigenvalues k₀) :=
  isotropic_ladder_spectral_gap enc hLeven hL

/-- Check 2: Isotropic Dagotto–Rice point (`Jp = Jl = 1`), concrete textbook `2^(2L)×2^(2L)` Pauli ladder. -/
example (enc : LadderRayEnclosures) {L : ℕ} (hLeven : Even L) (hL : 80 ≤ L) :
    ∃ k₀ : LadderPhysCfg L,
      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k₀ ≤
        (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k) ∧
      (∀ k : LadderPhysCfg L, k ≠ k₀ →
        Real.log 20 / (60 : ℝ) <
          (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k -
          (H_ladder_phys_isHermitian_even (by omega) hLeven 1 1).eigenvalues k₀) :=
  isotropic_ladder_phys_spectral_gap enc hLeven hL

/-- Check 3: Semi-infinite ray (`Jl > 0, Jp ≥ (3/4)*Jl`), RP-gauged ladder, even `L ≥ 480`, gap `> (log 20 / 336)*Jl`. -/
example (enc : LadderRayEnclosures) {Jp Jl : ℝ} (hJl : 0 < Jl) (hray : (3 / 4 : ℝ) * Jl ≤ Jp)
    {L : ℕ} (hLeven : Even L) (hL : 480 ≤ L) :
    ∃ k₀ : LadderCfg L,
      (∀ k : LadderCfg L, (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀ ≤
        (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k) ∧
      (∀ k : LadderCfg L, k ≠ k₀ →
        (Real.log 20 / (336 : ℝ)) * Jl <
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k -
          (H_RP_ladder_isHermitian L (by omega) Jp Jl rotI).eigenvalues k₀) :=
  ladder_semi_infinite_ray_spectral_gap enc hJl hray hLeven hL

/-- Check 4: Semi-infinite ray (`Jl > 0, Jp ≥ (3/4)*Jl`), concrete textbook `2^(2L)×2^(2L)` Pauli ladder. -/
example (enc : LadderRayEnclosures) {Jp Jl : ℝ} (hJl : 0 < Jl) (hray : (3 / 4 : ℝ) * Jl ≤ Jp)
    {L : ℕ} (hLeven : Even L) (hL : 480 ≤ L) :
    ∃ k₀ : LadderPhysCfg L,
      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k₀ ≤
        (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k) ∧
      (∀ k : LadderPhysCfg L, k ≠ k₀ →
        (Real.log 20 / (336 : ℝ)) * Jl <
          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k -
          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp Jl).eigenvalues k₀) :=
  ladder_semi_infinite_ray_phys_spectral_gap enc hJl hray hLeven hL

/-- Check 5: UNCONDITIONAL decoupled limit (`Jl = 0, Jp > 0`, NO `LadderRayEnclosures`), concrete Pauli ladder. -/
example {Jp : ℝ} (hJp : 0 < Jp) {L : ℕ} (hLeven : Even L) (hL : 4 ≤ L) :
    ∃ k₀ : LadderPhysCfg L,
      (∀ k : LadderPhysCfg L, (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k₀ ≤
        (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k) ∧
      (∀ k : LadderPhysCfg L, k ≠ k₀ →
        Jp ≤ (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k -
          (H_ladder_phys_isHermitian_even (by omega) hLeven Jp 0).eigenvalues k₀) :=
  decoupled_ladder_phys_exact_gap hJp hLeven hL
