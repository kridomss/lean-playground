module

public import YauEigenZero.MetricAndLevels
public import YauEigenZero.TorusCounterexample
public import YauEigenZero.ProjectiveLineCounterexample

/-!
# Axiom Audit for `YauEigenZero`

Run `lake env lean YauEigenZero/VerifyAxioms.lean` to verify that every main theorem in
`YauEigenZero` depends exclusively on Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms YauEigenZero.hasDerivAt_F
#print axioms YauEigenZero.hasDerivAt_FDeriv1
#print axioms YauEigenZero.continuous_FDeriv2
#print axioms YauEigenZero.gB_xx_ge
#print axioms YauEigenZero.lemma1_regular_levels
#print axioms YauEigenZero.exists_4N_monotone_intervals

#print axioms YauEigenZero.boxB_mode1
#print axioms YauEigenZero.boxB_mode2
#print axioms YauEigenZero.boxM_sectionSt
#print axioms YauEigenZero.boxM_sectionEndpoint
#print axioms YauEigenZero.sectionSt_periodic_torusB
#print axioms YauEigenZero.sectionSt_transverse
#print axioms YauEigenZero.sectionEndpoint_transverse
#print axioms YauEigenZero.sectionEndpoint_zeroSet_eq_slices
#print axioms YauEigenZero.graphPullbackGram_det_eq_sheetDensity_sq
#print axioms YauEigenZero.graphVolumeElem_const_slice
#print axioms YauEigenZero.endpointZeroSetVolume_eq
#print axioms YauEigenZero.isPathConnected_zeroSet_sectionSt
#print axioms YauEigenZero.isPathConnected_zeroSet_sectionStTorusB
#print axioms YauEigenZero.fubiniStudy_unitDisc_area
#print axioms YauEigenZero.sheetDensity_le_dom
#print axioms YauEigenZero.continuousOn_zeroSetVolume
#print axioms YauEigenZero.tendsto_zeroSetVolume_zero
#print axioms YauEigenZero.zeroSetVolume_ge_unbounded
#print axioms YauEigenZero.theorem1_every_larger_volume
#print axioms YauEigenZero.theorem1_half_line_range
#print axioms YauEigenZero.theorem1_explicit_family_half_line
#print axioms YauEigenZero.disproof_yau_2019004_upper
#print axioms YauEigenZero.disproof_yau_2019004_lower
#print axioms YauEigenZero.disproof_yau_2019004_power_ratio

#print axioms YauEigenZero.realJac_eq_norm_sq_sub
#print axioms YauEigenZero.curvature_Om_pos
#print axioms YauEigenZero.cp1Section_homogeneous
#print axioms YauEigenZero.boxCP1_cp1Section
#print axioms YauEigenZero.boxCP1_chart2_cp1Section
#print axioms YauEigenZero.cp1_cover
#print axioms YauEigenZero.cp1Section_zero_in_discs
#print axioms YauEigenZero.disc1_zero_pos_jac
#print axioms YauEigenZero.disc2_zero_neg_jac
#print axioms YauEigenZero.disc1_zeros_ncard
#print axioms YauEigenZero.disc2_zeros_ncard
#print axioms YauEigenZero.cp1ZeroSet_ncard
#print axioms YauEigenZero.theorem2_projective_line
#print axioms YauEigenZero.cp1_zero_count_ratio_le
#print axioms YauEigenZero.disproof_lower_bound_linear_CP1
