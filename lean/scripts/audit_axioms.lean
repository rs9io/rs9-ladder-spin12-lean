import LadderSpin12

/-!
# Axiom Footprint Audit for `LadderSpin12`

Prints `#print axioms` for every exported headline theorem and supporting pillar so
`verify_all.sh` can mechanically verify that every proof depends strictly on the
standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

#print axioms LadderSpin12.LadderAnchorData.lam0_A1_b7_enclosed
#print axioms LadderSpin12.LadderAnchorData.lam0_A1_b11_enclosed
#print axioms LadderSpin12.LadderHamiltonian.decoupled_ladder_exact_gap
#print axioms LadderSpin12.LadderHamiltonian.H_ladder_phys_even_unitary_RP
#print axioms LadderSpin12.LadderHamiltonian.H_ladder_phys_charpoly_eq_RP
#print axioms LadderSpin12.LadderPSDMPSCheck.RP_downward_var
#print axioms LadderSpin12.LadderPSDMPSCheck.psd_mps_chord_var
#print axioms LadderSpin12.LadderIntervalFilter.ladder_subchord_gap_of_var
#print axioms LadderSpin12.LadderRayCertificate.H_ladder_phys_isHermitian_even
#print axioms LadderSpin12.LadderRayCertificate.isotropic_ladder_spectral_gap
#print axioms LadderSpin12.LadderRayCertificate.isotropic_ladder_phys_spectral_gap
#print axioms LadderSpin12.LadderRayCertificate.ladder_semi_infinite_ray_spectral_gap
#print axioms LadderSpin12.LadderRayCertificate.ladder_semi_infinite_ray_phys_spectral_gap
#print axioms LadderSpin12.LadderRayCertificate.decoupled_ladder_phys_exact_gap
