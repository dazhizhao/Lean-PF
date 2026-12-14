import LeanPF

-- LeanPF/Examples/Algebra.lean
#print axioms LeanPF.square_add

-- LeanPF/Examples/Damage.lean
#print axioms LeanPF.damage_irreversible
#print axioms LeanPF.updateDamage_mem_Icc

-- LeanPF/Examples/Elasticity.lean
#print axioms LeanPF.stress_pos
#print axioms LeanPF.strainEnergy_nonneg
#print axioms LeanPF.strainEnergy_hasDerivAt

-- LeanPF/Examples/PhaseField.lean
#print axioms LeanPF.alpha_zero
#print axioms LeanPF.alpha_one
#print axioms LeanPF.alpha_monotoneOn
#print axioms LeanPF.alpha_mem_Icc
#print axioms LeanPF.alpha_hasDerivAt

-- LeanPF/Foundations/Integrals.lean
#print axioms LeanPF.Wu.normalization_integrable
#print axioms LeanPF.Wu.normalization
#print axioms LeanPF.Wu.opening_denom_pos
#print axioms LeanPF.Wu.opening_integrable
#print axioms LeanPF.Wu.opening_primitive
#print axioms LeanPF.Wu.opening_integral
#print axioms LeanPF.Wu.lorentzian_area
#print axioms LeanPF.Wu.opening_improper
#print axioms LeanPF.Wu.opening_change_of_variables
#print axioms LeanPF.Wu.opening_tendsto_one
#print axioms LeanPF.Wu.opening_tendsto_atTop
#print axioms LeanPF.Wu.weighted_opening_tendsto
#print axioms LeanPF.Wu.opening_not_integrable_at_zero
#print axioms LeanPF.Wu.kernel_continuous
#print axioms LeanPF.Wu.scaled_integrable
#print axioms LeanPF.Wu.scaled_integral

-- LeanPF/PhaseField/HigherOrder.lean
#print axioms LeanPF.Wu.secantP_one
#print axioms LeanPF.Wu.secantP_eq
#print axioms LeanPF.Wu.secantP_pos_of_pos
#print axioms LeanPF.Wu.secantP_pos
#print axioms LeanPF.Wu.secantP_continuous_of_pos
#print axioms LeanPF.Wu.secantP_continuous
#print axioms LeanPF.Wu.secantP_strictMono
#print axioms LeanPF.Wu.widthRatio_mem
#print axioms LeanPF.Wu.widthRatio_mono
#print axioms LeanPF.Wu.widthRatio_at_end
#print axioms LeanPF.Wu.widthDensity_eq
#print axioms LeanPF.Wu.widthDensity_continuous_of_pos
#print axioms LeanPF.Wu.widthDensity_continuous
#print axioms LeanPF.Wu.widthDensity_integrable
#print axioms LeanPF.Wu.transformedWidth_linear
#print axioms LeanPF.Wu.transformedWidth_strictAnti
#print axioms LeanPF.Wu.transformedWidth_antitone
#print axioms LeanPF.Wu.transformedWidth_endpoints
#print axioms LeanPF.Wu.width_radicand_pos_of_pos
#print axioms LeanPF.Wu.width_radicand_pos
#print axioms LeanPF.Wu.widthOriginal_eq_density_of_pos
#print axioms LeanPF.Wu.widthOriginal_eq_density
#print axioms LeanPF.Wu.width_change_pos
#print axioms LeanPF.Wu.width_change
#print axioms LeanPF.Wu.InverseBand.full_integral
#print axioms LeanPF.Wu.InverseBand.power_width
#print axioms LeanPF.Wu.higher_ordered
#print axioms LeanPF.Wu.transformedWidth_continuous

-- LeanPF/PhaseField/InverseExistence.lean
#print axioms LeanPF.Wu.inverseBand_exists
#print axioms LeanPF.Wu.higher_inverse_exists
#print axioms LeanPF.Wu.InverseBand.active
#print axioms LeanPF.Wu.higher_active_exists

-- LeanPF/PhaseField/Ordering.lean
#print axioms LeanPF.Wu.ordered_iff_width
#print axioms LeanPF.Wu.geometric_shape
#print axioms LeanPF.Wu.geometric_crossing

-- LeanPF/PhaseField/Perturbation.lean
#print axioms LeanPF.Wu.perturbed_strict
#print axioms LeanPF.Wu.perturbed_jump
#print axioms LeanPF.Wu.curve_derivative
#print axioms LeanPF.Wu.curve_strict
#print axioms LeanPF.Wu.curve_work
#print axioms LeanPF.Wu.equal_work_different_jump

-- LeanPF/PhaseField/PowerThreshold.lean
#print axioms LeanPF.Wu.secantP_strictAnti
#print axioms LeanPF.Wu.transformedWidth_strictMono
#print axioms LeanPF.Wu.width_threshold
#print axioms LeanPF.Wu.power_inverse_exists
#print axioms LeanPF.Wu.pointwise_threshold

-- LeanPF/PhaseField/WidthExample.lean
#print axioms LeanPF.Wu.WidthExample.q_lower
#print axioms LeanPF.Wu.WidthExample.q_secant
#print axioms LeanPF.Wu.WidthExample.r_strict
#print axioms LeanPF.Wu.WidthExample.R_zero
#print axioms LeanPF.Wu.WidthExample.R_one
#print axioms LeanPF.Wu.WidthExample.R_continuous
#print axioms LeanPF.Wu.WidthExample.width_endpoints
#print axioms LeanPF.Wu.WidthExample.R_gt_one
#print axioms LeanPF.Wu.WidthExample.width_gt
#print axioms LeanPF.Wu.WidthExample.width_continuous
#print axioms LeanPF.Wu.WidthExample.radicand_pos
#print axioms LeanPF.Wu.WidthExample.width_change
#print axioms LeanPF.Wu.WidthExample.shrinking_pair
#print axioms LeanPF.Wu.WidthExample.band_exists
#print axioms LeanPF.Wu.WidthExample.healing

-- LeanPF/Wu2018/Bar.lean
#print axioms LeanPF.Wu.Band.extension_eq
#print axioms LeanPF.Wu.Band.total
#print axioms LeanPF.Wu.delta_deriv
#print axioms LeanPF.Wu.displacement_iff
#print axioms LeanPF.Wu.homogeneous
#print axioms LeanPF.Wu.Band.exterior
#print axioms LeanPF.Wu.plateau

-- LeanPF/Wu2018/Constitutive.lean
#print axioms LeanPF.Wu.omega_deriv
#print axioms LeanPF.Wu.omega_strict
#print axioms LeanPF.Wu.omega_limit
#print axioms LeanPF.Wu.phi_limit
#print axioms LeanPF.Wu.joint_midpoint_violation
#print axioms LeanPF.Wu.zero_field_edge_identity
#print axioms LeanPF.Wu.printed_order_fails
#print axioms LeanPF.Wu.corrected_order
#print axioms LeanPF.Wu.growth_obstruction

-- LeanPF/Wu2018/Displacement.lean
#print axioms LeanPF.Wu.compact_order
#print axioms LeanPF.Wu.rod_factor_pos
#print axioms LeanPF.Wu.rod_delta
#print axioms LeanPF.Wu.rod_compliance
#print axioms LeanPF.Wu.rod_compliance_pos
#print axioms LeanPF.Wu.rod_compatibility
#print axioms LeanPF.Wu.rod_elastic_energy
#print axioms LeanPF.Wu.displacement_gap
#print axioms LeanPF.Wu.displacement_strict
#print axioms LeanPF.Wu.displacement_descent
#print axioms LeanPF.Wu.displacement_flat
#print axioms LeanPF.Wu.displacement_family_min_iff

-- LeanPF/Wu2018/Endpoint.lean
#print axioms LeanPF.Wu.sampled_endpoint
#print axioms LeanPF.Wu.endpoint_refinement
#print axioms LeanPF.Wu.noncommuting
#print axioms LeanPF.Wu.joint_refinement

-- LeanPF/Wu2018/GridLimit.lean
#print axioms LeanPF.Wu.p1_compliance
#print axioms LeanPF.Wu.sampled_error
#print axioms LeanPF.Wu.sampled_tendsto

-- LeanPF/Wu2018/Model.lean
#print axioms LeanPF.Wu.convention
#print axioms LeanPF.Wu.omega_bounds
#print axioms LeanPF.Wu.compliance
#print axioms LeanPF.Wu.omega_endpoints
#print axioms LeanPF.Wu.phi_hasDerivAt
#print axioms LeanPF.Wu.active_iff
#print axioms LeanPF.Wu.calibrated_pos
#print axioms LeanPF.Wu.strength_pos
#print axioms LeanPF.Wu.strength_sq
#print axioms LeanPF.Wu.strength_iff
#print axioms LeanPF.Wu.strength_calibrated
#print axioms LeanPF.Wu.uniform_stress

-- LeanPF/Wu2018/Profile.lean
#print axioms LeanPF.Wu.profile_radicand
#print axioms LeanPF.Wu.profile_mem_Icc
#print axioms LeanPF.Wu.profile_lt_one
#print axioms LeanPF.Wu.profile_sq
#print axioms LeanPF.Wu.profile_alpha
#print axioms LeanPF.Wu.profile_center
#print axioms LeanPF.Wu.profile_tip
#print axioms LeanPF.Wu.profile_even
#print axioms LeanPF.Wu.bandProfile_order
#print axioms LeanPF.Wu.bandProfile_pos_iff
#print axioms LeanPF.Wu.profile_hasDerivAt
#print axioms LeanPF.Wu.profile_deriv_center
#print axioms LeanPF.Wu.profile_deriv_tip
#print axioms LeanPF.Wu.profile_first_integral
#print axioms LeanPF.Wu.profile_ode
#print axioms LeanPF.Wu.profile_balance
#print axioms LeanPF.Wu.ActiveBalance.first_integral
#print axioms LeanPF.Wu.ActiveBalance.peak
#print axioms LeanPF.Wu.ActiveBalance.eq_profile
#print axioms LeanPF.Wu.ActiveBalance.width
#print axioms LeanPF.Wu.profile_peak_hasDerivAt
#print axioms LeanPF.Wu.profile_peak_deriv_bounds
#print axioms LeanPF.Wu.profile_loading_rate
#print axioms LeanPF.Wu.profile_rate_counterexample
#print axioms LeanPF.Wu.ActiveBalance.width_counterexample
#print axioms LeanPF.Wu.profile_tip_data
#print axioms LeanPF.Wu.bandProfile_hasDerivAt
#print axioms LeanPF.Wu.bandProfile_C1
#print axioms LeanPF.Wu.profile_full
#print axioms LeanPF.Wu.bandProfile_cusp

-- LeanPF/Wu2018/Resolution.lean
#print axioms LeanPF.Wu.central_defect
#print axioms LeanPF.Wu.unresolved_defect
#print axioms LeanPF.Wu.resolution_necessary
#print axioms LeanPF.Wu.resolution_iff

-- LeanPF/Wu2018/Response.lean
#print axioms LeanPF.Wu.Band.balance
#print axioms LeanPF.Wu.Band.height
#print axioms LeanPF.Wu.Band.traction
#print axioms LeanPF.Wu.profile_is_band
#print axioms LeanPF.Wu.Band.span_eq
#print axioms LeanPF.Wu.Band.excess
#print axioms LeanPF.Wu.Band.excess_integrable
#print axioms LeanPF.Wu.Band.jump
#print axioms LeanPF.Wu.linear_response

-- LeanPF/Wu2018/Sampling.lean

-- LeanPF/Wu2018/Scale.lean
#print axioms LeanPF.Wu.locus_iff
#print axioms LeanPF.Wu.peak_sup
#print axioms LeanPF.Wu.locus_scale_iff
#print axioms LeanPF.Wu.fracture_work
#print axioms LeanPF.Wu.jump_limit
#print axioms LeanPF.Wu.energy_not_peak
#print axioms LeanPF.Wu.witness

-- LeanPF/Wu2018/Sensitivity.lean
#print axioms LeanPF.Wu.sampled_differentiable
#print axioms LeanPF.Wu.sensitivity_spike

-- LeanPF/Wu2018/Surface.lean
#print axioms LeanPF.Wu.profile_zero_right
#print axioms LeanPF.Wu.profile_zero_right_derivative
#print axioms LeanPF.Wu.profile_cusp
#print axioms LeanPF.Wu.surface_density_split
#print axioms LeanPF.Wu.surface_density_zero
#print axioms LeanPF.Wu.surface_integrable
#print axioms LeanPF.Wu.surface_integral
#print axioms LeanPF.Wu.surface_work_split

-- LeanPF/Wu2018/Variation.lean
#print axioms LeanPF.Wu.FieldPair.perturb
#print axioms LeanPF.Wu.surfacePath_integrable
#print axioms LeanPF.Wu.surfacePath_expansion
#print axioms LeanPF.Wu.surfacePath_derivative
#print axioms LeanPF.Wu.surface_first_variation
#print axioms LeanPF.Wu.surface_neumann_iff
#print axioms LeanPF.Wu.Band.weak_balance
#print axioms LeanPF.Wu.dead_load_reduction
#print axioms LeanPF.Wu.deadPotential_integrable
#print axioms LeanPF.Wu.phi_tangent_remainder
#print axioms LeanPF.Wu.cosine_direction
#print axioms LeanPF.Wu.Band.cosine_admissible
#print axioms LeanPF.Wu.Band.cosine_surface
#print axioms LeanPF.Wu.Band.dead_load_descent
#print axioms LeanPF.Wu.Band.no_dead_load_local_min

-- LeanPF/Wu2018/Resolution.lean
#print axioms LeanPF.Wu.polar_coordinates
#print axioms LeanPF.Wu.end_node
#print axioms LeanPF.Wu.grid_point
#print axioms LeanPF.Wu.sine_increment

-- LeanPF/Wu2018/Harmonics.lean
#print axioms LeanPF.Wu.mass_eq
#print axioms LeanPF.Wu.mass_pos
#print axioms LeanPF.Wu.mesh_sin_pos
#print axioms LeanPF.Wu.angle_first
#print axioms LeanPF.Wu.angle_last
#print axioms LeanPF.Wu.mass_sum
#print axioms LeanPF.Wu.exact_moments
#print axioms LeanPF.Wu.mass_gradient
#print axioms LeanPF.Wu.sampled_gradient

-- LeanPF/Wu2018/Slope.lean
#print axioms LeanPF.Wu.angular_bounds
#print axioms LeanPF.Wu.ratio_pos
#print axioms LeanPF.Wu.slope_certificate

-- LeanPF/Wu2018/Joint.lean
#print axioms LeanPF.Wu.phase_ratio_zero
#print axioms LeanPF.Wu.slope_limit
#print axioms LeanPF.Wu.slope_asymptotic
#print axioms LeanPF.Wu.resolved_of_cubic
#print axioms LeanPF.Wu.joint_slope_iff
#print axioms LeanPF.Wu.critical_slope

-- LeanPF/Wu2018/Value.lean
#print axioms LeanPF.Wu.value_certificate
#print axioms LeanPF.Wu.value_asymptotic

-- LeanPF/Wu2018/Branches.lean
#print axioms LeanPF.Wu.continuumRoot_spec
#print axioms LeanPF.Wu.sampledLoad_differentiable
#print axioms LeanPF.Wu.sampledLoad_one
#print axioms LeanPF.Wu.sampledLoad_endpoint
#print axioms LeanPF.Wu.branch_bracket
#print axioms LeanPF.Wu.two_roots
#print axioms LeanPF.Wu.root_product_bound
#print axioms LeanPF.Wu.inner_root_bound
#print axioms LeanPF.Wu.outer_root_bound
#print axioms LeanPF.Wu.inner_roots_tendsto
#print axioms LeanPF.Wu.outer_roots_tendsto

-- LeanPF/Wu2018/BranchSensitivity.lean
#print axioms LeanPF.Wu.sampledLoad_hasDerivAt
#print axioms LeanPF.Wu.regular_loads
#print axioms LeanPF.Wu.regular_two_roots
#print axioms LeanPF.Wu.sampled_CD
#print axioms LeanPF.Wu.material_inverse
#print axioms LeanPF.Wu.opposite_gradients

-- LeanPF/Wu2018/Recovery.lean
#print axioms LeanPF.Wu.fitted_exact
#print axioms LeanPF.Wu.fitted_slope
#print axioms LeanPF.Wu.critical_path
#print axioms LeanPF.Wu.moving_material
#print axioms LeanPF.Wu.negative_bias

-- LeanPF/Wu2018/Calibration.lean
#print axioms LeanPF.Wu.calibrand_continuous
#print axioms LeanPF.Wu.calibrand_sq
#print axioms LeanPF.Wu.calibration_integral
#print axioms LeanPF.Wu.calibration_bound_ac
#print axioms LeanPF.Wu.calibration_eliminate
#print axioms LeanPF.Wu.calibration_bound
#print axioms LeanPF.Wu.intact_rod_bound_ac
#print axioms LeanPF.Wu.surface_lower_bound
#print axioms LeanPF.Wu.intact_rod_bound
#print axioms LeanPF.Wu.intact_rod_integrable
#print axioms LeanPF.Wu.separated_rod_bound_ac

-- LeanPF/Wu2018/Global.lean
#print axioms LeanPF.Wu.scalar_gap
#print axioms LeanPF.Wu.displacement_gap_ac
#print axioms LeanPF.Wu.displacement_bound_ac
#print axioms LeanPF.Wu.displacement_global_ac
#print axioms LeanPF.Wu.equilibriumY_range
#print axioms LeanPF.Wu.equilibriumY_regularity
#print axioms LeanPF.Wu.equilibriumY_cost
#print axioms LeanPF.Wu.equilibriumY_attains
#print axioms LeanPF.Wu.localStiff_zero
#print axioms LeanPF.Wu.localStiff_continuousOn
#print axioms LeanPF.Wu.localFlex_pos
#print axioms LeanPF.Wu.localStiff_reciprocal
#print axioms LeanPF.Wu.localFlex_integral
#print axioms LeanPF.Wu.elasticCost_integrable
#print axioms LeanPF.Wu.elastic_lower_bound
#print axioms LeanPF.Wu.global_minimum_ac
#print axioms LeanPF.Wu.equilibriumV_regularity
#print axioms LeanPF.Wu.equilibrium_attains

-- LeanPF/Wu2018/Front.lean
#print axioms LeanPF.Wu.centre_B
#print axioms LeanPF.Wu.endpoint_B
#print axioms LeanPF.Wu.refined_endpoint_B
#print axioms LeanPF.Wu.average_bound
#print axioms LeanPF.Wu.centre_obstruction

-- LeanPF/Wu2018/Certificate.lean
#print axioms LeanPF.Wu.gap_identity
#print axioms LeanPF.Wu.stress_gap
#print axioms LeanPF.Wu.stress_gap_ac
#print axioms LeanPF.Wu.material_truncation
#print axioms LeanPF.Wu.gradient_certificate

-- LeanPF/Wu2018/Inner.lean
#print axioms LeanPF.Wu.inner_polynomial
#print axioms LeanPF.Wu.inner_tan_cubic
#print axioms LeanPF.Wu.inner_angle
#print axioms LeanPF.Wu.inner_first_deriv
#print axioms LeanPF.Wu.inner_first_cell

-- LeanPF/Gamma/BV.lean
#print axioms LeanPF.Gamma.sample_increment
#print axioms LeanPF.Gamma.partition_bv
#print axioms LeanPF.Gamma.partition_le_variation
#print axioms LeanPF.Gamma.partition_finite_iff
#print axioms LeanPF.Gamma.target_finite_iff

-- LeanPF/Gamma/Band.lean
#print axioms LeanPF.Gamma.rescaled_energy
#print axioms LeanPF.Gamma.cell_band
#print axioms LeanPF.Gamma.cell_elastic

-- LeanPF/Gamma/Bulk.lean
#print axioms LeanPF.Gamma.elasticPart_stress
#print axioms LeanPF.Gamma.bulk_dual_value
#print axioms LeanPF.Gamma.bulk_at_elasticPart
#print axioms LeanPF.Gamma.bulk_gap
#print axioms LeanPF.Gamma.bulk_isLeast
#print axioms LeanPF.Gamma.bulk_eq_iff
#print axioms LeanPF.Gamma.bulk_lt_elastic_iff
#print axioms LeanPF.Gamma.bulk_isGreatest
#print axioms LeanPF.Gamma.bulk_recession

-- LeanPF/Gamma/Cantor.lean
#print axioms LeanPF.Gamma.target_affine
#print axioms LeanPF.Gamma.slopeCap_range
#print axioms LeanPF.Gamma.slopeCap_lsc
#print axioms LeanPF.Gamma.slopeCap_vanishes
#print axioms LeanPF.Gamma.slopeCap_integral
#print axioms LeanPF.Gamma.partition_staircase
#print axioms LeanPF.Gamma.target_staircase
#print axioms LeanPF.Gamma.cantor_limit
#print axioms LeanPF.Gamma.cantor_uniform
#print axioms LeanPF.Gamma.cantor_continuous
#print axioms LeanPF.Gamma.cantor_monotone
#print axioms LeanPF.Gamma.cantor_left
#print axioms LeanPF.Gamma.cantor_right
#print axioms LeanPF.Gamma.cantor_fixed
#print axioms LeanPF.Gamma.cantor_deriv_ae
#print axioms LeanPF.Gamma.target_cantor
#print axioms LeanPF.Gamma.cantor_no_jump
#print axioms LeanPF.Gamma.cantor_not_ac
#print axioms LeanPF.Gamma.cantor_charge_gap

-- LeanPF/Gamma/Cell.lean
#print axioms LeanPF.Gamma.surface_quadratic
#print axioms LeanPF.Gamma.surface_saturated
#print axioms LeanPF.Gamma.surface_zero
#print axioms LeanPF.Gamma.surface_mono
#print axioms LeanPF.Gamma.surface_nonneg
#print axioms LeanPF.Gamma.surface_le_one
#print axioms LeanPF.Gamma.compliance_gap
#print axioms LeanPF.Gamma.cost_le_compliance
#print axioms LeanPF.Gamma.compliance_tendsto_one
#print axioms LeanPF.Gamma.cost_compliance_isGLB
#print axioms LeanPF.Gamma.cost_le_one
#print axioms LeanPF.Gamma.cost_le_elastic
#print axioms LeanPF.Gamma.cost_nonneg
#print axioms LeanPF.Gamma.cost_zero
#print axioms LeanPF.Gamma.cost_le_split
#print axioms LeanPF.Gamma.cost_le_opening
#print axioms LeanPF.Gamma.opening_optimal
#print axioms LeanPF.Gamma.cost_opening_isLeast
#print axioms LeanPF.Gamma.cost_opening_isGLB
#print axioms LeanPF.Gamma.surface_increment
#print axioms LeanPF.Gamma.cost_mono
#print axioms LeanPF.Gamma.cost_antitone
#print axioms LeanPF.Gamma.cost_increment
#print axioms LeanPF.Gamma.cost_reduction
#print axioms LeanPF.Gamma.cost_lipschitz
#print axioms LeanPF.Gamma.cost_tendsto

-- LeanPF/Gamma/CellBound.lean
#print axioms LeanPF.Gamma.surface_support
#print axioms LeanPF.Gamma.cost_dual_bound
#print axioms LeanPF.Gamma.potential_continuous
#print axioms LeanPF.Gamma.potential_integral
#print axioms LeanPF.Gamma.potential_tail
#print axioms LeanPF.Gamma.pointwise_calibration
#print axioms LeanPF.Gamma.cell_lower_bound
#print axioms LeanPF.Gamma.Admissible.cell_bound
#print axioms LeanPF.Gamma.Admissible.cell_bound_intact

-- LeanPF/Gamma/CellLimit.lean
#print axioms LeanPF.Gamma.surface_subadditive
#print axioms LeanPF.Gamma.cost_subadditive
#print axioms LeanPF.Gamma.cost_refine
#print axioms LeanPF.Gamma.cost_surface_error
#print axioms LeanPF.Gamma.cost_surface_limit
#print axioms LeanPF.Gamma.cost_bulk_error
#print axioms LeanPF.Gamma.cost_bulk_limit
#print axioms LeanPF.Gamma.cost_bulk_limit_signed
#print axioms LeanPF.Gamma.surface_units
#print axioms LeanPF.Gamma.bulk_units
#print axioms LeanPF.Gamma.physical_surface_limit
#print axioms LeanPF.Gamma.physical_bulk_limit

-- LeanPF/Gamma/Classification.lean
#print axioms LeanPF.Gamma.scaled_convergence
#print axioms LeanPF.Gamma.scale_compatible
#print axioms LeanPF.Gamma.classification
#print axioms LeanPF.Gamma.prescribed_iff
#print axioms LeanPF.Gamma.cluster_classification
#print axioms LeanPF.Gamma.oscillation

-- LeanPF/Gamma/Compact.lean
#print axioms LeanPF.Gamma.damage_control
#print axioms LeanPF.Gamma.intact_of_limit
#print axioms LeanPF.Gamma.liminf_fields

-- LeanPF/Gamma/Confined.lean
#print axioms LeanPF.Gamma.confined_minimum
#print axioms LeanPF.Gamma.confined_lower
#print axioms LeanPF.Gamma.confined_recovery
#print axioms LeanPF.Gamma.confined_saturated

-- LeanPF/Gamma/Convergence.lean
#print axioms LeanPF.Gamma.target_finite_info
#print axioms LeanPF.Gamma.positive_convergence
#print axioms LeanPF.Gamma.restrict_variation
#print axioms LeanPF.Gamma.brittle_recovery
#print axioms LeanPF.Gamma.brittle_convergence
#print axioms LeanPF.Gamma.vanishing_convergence

-- LeanPF/Gamma/Correspondence.lean
#print axioms LeanPF.Gamma.ACF.Q_at_integrity
#print axioms LeanPF.Gamma.ACF.potential_at_integrity
#print axioms LeanPF.Gamma.ACF.Q_pos
#print axioms LeanPF.Gamma.ACF.base_mono
#print axioms LeanPF.Gamma.ACF.endpoints
#print axioms LeanPF.Gamma.ACF.regular_sq
#print axioms LeanPF.Gamma.ACF.gamma_ratio
#print axioms LeanPF.Gamma.ACF.gamma_fixed
#print axioms LeanPF.Gamma.ACF.degradation_eq_weight
#print axioms LeanPF.Gamma.ACF.density_eq
#print axioms LeanPF.Gamma.ACF.energy_eq
#print axioms LeanPF.Gamma.ACF.ratio_limit
#print axioms LeanPF.Gamma.ACF.phi_at_infinity
#print axioms LeanPF.Gamma.ACF.phi_at_origin
#print axioms LeanPF.Gamma.ACF.phi_mono
#print axioms LeanPF.Gamma.ACF.shape_hypotheses
#print axioms LeanPF.Gamma.ACF.phi_domain
#print axioms LeanPF.Gamma.ACF.physical_strength
#print axioms LeanPF.Gamma.corrected_scale
#print axioms LeanPF.Gamma.corrected_scale_strictMono
#print axioms LeanPF.Gamma.corrected_scale_tendsto
#print axioms LeanPF.Gamma.corrected_convergence

-- LeanPF/Gamma/Degenerate.lean
#print axioms LeanPF.Gamma.diffuse_weight
#print axioms LeanPF.Gamma.diffuse_bound
#print axioms LeanPF.Gamma.degenerate_recovery

-- LeanPF/Gamma/Distortion.lean
#print axioms LeanPF.Gamma.effective_strength_pos
#print axioms LeanPF.Gamma.effective_strength_anti
#print axioms LeanPF.Gamma.surface_scale
#print axioms LeanPF.Gamma.fee_opening_isLeast
#print axioms LeanPF.Gamma.fee_antitone
#print axioms LeanPF.Gamma.fee_distortion
#print axioms LeanPF.Gamma.target_antitone
#print axioms LeanPF.Gamma.target_distortion
#print axioms LeanPF.Gamma.family_antitone
#print axioms LeanPF.Gamma.jump_tangent
#print axioms LeanPF.Gamma.distortion_isLeast
#print axioms LeanPF.Gamma.saturated_pair

-- LeanPF/Gamma/Energy.lean
#print axioms LeanPF.Gamma.denominator
#print axioms LeanPF.Gamma.density_nonneg
#print axioms LeanPF.Gamma.Admissible.integrable

-- LeanPF/Gamma/Envelopes.lean
#print axioms LeanPF.Gamma.Compatible.reindex
#print axioms LeanPF.Gamma.Compatible.converges_iff
#print axioms LeanPF.Gamma.Compatible.subsequence_iff
#print axioms LeanPF.Gamma.Compatible.cluster_iff
#print axioms LeanPF.Gamma.gammaLower_reindex
#print axioms LeanPF.Gamma.gammaUpper_reindex
#print axioms LeanPF.Gamma.Converges.lower_eq
#print axioms LeanPF.Gamma.Converges.upper_eq
#print axioms LeanPF.Gamma.Compatible.lower_eq
#print axioms LeanPF.Gamma.Compatible.upper_recovery
#print axioms LeanPF.Gamma.Compatible.upper_eq

-- LeanPF/Gamma/Functional.lean
#print axioms LeanPF.Gamma.rep_unique
#print axioms LeanPF.Gamma.phase_eval
#print axioms LeanPF.Gamma.raw_nonneg
#print axioms LeanPF.Gamma.get_rep
#print axioms LeanPF.Gamma.phase_antitone
#print axioms LeanPF.Gamma.phase_factor

-- LeanPF/Gamma/Glue.lean
#print axioms LeanPF.Gamma.ac_trans
#print axioms LeanPF.Gamma.Admissible.congr
#print axioms LeanPF.Gamma.density_congr
#print axioms LeanPF.Gamma.joinAt_left
#print axioms LeanPF.Gamma.joinAt_right
#print axioms LeanPF.Gamma.glue_two
#print axioms LeanPF.Gamma.Segment.join
#print axioms LeanPF.Gamma.constant_intact
#print axioms LeanPF.Gamma.glue_finite

-- LeanPF/Gamma/Griffith.lean
#print axioms LeanPF.Gamma.fee_le_griffith
#print axioms LeanPF.Gamma.fee_eq_griffith
#print axioms LeanPF.Gamma.Grid.eventually_griffithBill
#print axioms LeanPF.Gamma.target_le_griffith
#print axioms LeanPF.Gamma.family_zero_eq_griffith
#print axioms LeanPF.Gamma.griffith_jump
#print axioms LeanPF.Gamma.griffith_single_jump

-- LeanPF/Gamma/Identify.lean
#print axioms LeanPF.Gamma.family_separate
#print axioms LeanPF.Gamma.family_injective

-- LeanPF/Gamma/Jacobi.lean
#print axioms LeanPF.Gamma.jacobi

-- LeanPF/Gamma/Mesh.lean
#print axioms LeanPF.Gamma.good_interior
#print axioms LeanPF.Gamma.fine_grid
#print axioms LeanPF.Gamma.Grid.bracket

-- LeanPF/Gamma/Microcracks.lean
#print axioms LeanPF.Gamma.crackNodes_card
#print axioms LeanPF.Gamma.crackNodes_interior
#print axioms LeanPF.Gamma.micro_affine_off
#print axioms LeanPF.Gamma.micro_regular
#print axioms LeanPF.Gamma.micro_jump
#print axioms LeanPF.Gamma.micro_jump_set
#print axioms LeanPF.Gamma.micro_error
#print axioms LeanPF.Gamma.micro_integrable
#print axioms LeanPF.Gamma.micro_same
#print axioms LeanPF.Gamma.micro_L1_error
#print axioms LeanPF.Gamma.micro_L1
#print axioms LeanPF.Gamma.micro_hasSum
#print axioms LeanPF.Gamma.micro_sharp
#print axioms LeanPF.Gamma.micro_sharp_limit
#print axioms LeanPF.Gamma.micro_relaxation
#print axioms LeanPF.Gamma.sharp_lsc_upper_affine
#print axioms LeanPF.Gamma.sharp_not_lsc
#print axioms LeanPF.Gamma.uniformState_tendsto
#print axioms LeanPF.Gamma.uniform_represents
#print axioms LeanPF.Gamma.uniformIntegrity_mem
#print axioms LeanPF.Gamma.uniform_phase
#print axioms LeanPF.Gamma.uniform_optimal
#print axioms LeanPF.Gamma.affine_recovery

-- LeanPF/Gamma/Partition.lean
#print axioms LeanPF.Gamma.fee_nonneg
#print axioms LeanPF.Gamma.fee_limit
#print axioms LeanPF.Gamma.Grid.sum_le
#print axioms LeanPF.Gamma.Grid.limit_le
#print axioms LeanPF.Gamma.gamma_liminf

-- LeanPF/Gamma/Probe.lean
#print axioms LeanPF.Gamma.jump_meas
#print axioms LeanPF.Gamma.jump_displacement
#print axioms LeanPF.Gamma.jump_intact
#print axioms LeanPF.Gamma.target_jump
#print axioms LeanPF.Gamma.jump_positive
#print axioms LeanPF.Gamma.jump_strict
#print axioms LeanPF.Gamma.distinguish_scales
#print axioms LeanPF.Gamma.jump_supremum
#print axioms LeanPF.Gamma.distinguish_brittle
#print axioms LeanPF.Gamma.jump_at_infty
#print axioms LeanPF.Gamma.jump_infimum

-- LeanPF/Gamma/Recovery.lean
#print axioms LeanPF.Gamma.cell_recovery
#print axioms LeanPF.Gamma.Grid.recover
#print axioms LeanPF.Gamma.Grid.bill_limit
#print axioms LeanPF.Gamma.local_upper

-- LeanPF/Gamma/Regulated.lean
#print axioms LeanPF.Gamma.truncate_le
#print axioms LeanPF.Gamma.Grid.extend_bill
#print axioms LeanPF.Gamma.history_zero
#print axioms LeanPF.Gamma.history_bound
#print axioms LeanPF.Gamma.control_increment
#print axioms LeanPF.Gamma.control_abs
#print axioms LeanPF.Gamma.regular_points
#print axioms LeanPF.Gamma.bounded_samples

-- LeanPF/Gamma/Relaxation.lean
#print axioms LeanPF.Gamma.Converges.lsc
#print axioms LeanPF.Gamma.partition_lsc
#print axioms LeanPF.Gamma.relaxation
#print axioms LeanPF.Gamma.sharp_convergence

-- LeanPF/Gamma/Rotation.lean
#print axioms LeanPF.Gamma.rotation_square
#print axioms LeanPF.Gamma.window_integrable
#print axioms LeanPF.Gamma.rotation

-- LeanPF/Gamma/Sampling.lean
#print axioms LeanPF.Gamma.l1_dist
#print axioms LeanPF.Gamma.to_state
#print axioms LeanPF.Gamma.sample_close

-- LeanPF/Gamma/Saturation.lean
#print axioms LeanPF.Gamma.half_waves
#print axioms LeanPF.Gamma.broken_core
#print axioms LeanPF.Gamma.cell_fractured
#print axioms LeanPF.Gamma.cell_saturated

-- LeanPF/Gamma/ScaleSpace.lean
#print axioms LeanPF.Gamma.family_finite
#print axioms LeanPF.Gamma.family_zero
#print axioms LeanPF.Gamma.family_top

-- LeanPF/Gamma/Sequential.lean
#print axioms LeanPF.Gamma.recovery_of_local
#print axioms LeanPF.Gamma.recovery_iff_local
#print axioms LeanPF.Gamma.lower_iff_local
#print axioms LeanPF.Gamma.Converges.unique
#print axioms LeanPF.Gamma.Converges.reindex
#print axioms LeanPF.Gamma.Converges.subseq

-- LeanPF/Gamma/SharpLower.lean
#print axioms LeanPF.Gamma.fee_jump
#print axioms LeanPF.Gamma.fee_refine
#print axioms LeanPF.Gamma.fee_piece
#print axioms LeanPF.Gamma.Broken.control
#print axioms LeanPF.Gamma.sharp_lower
#print axioms LeanPF.Gamma.partition_le_sharp

-- LeanPF/Gamma/SharpUpper.lean
#print axioms LeanPF.Gamma.Broken.restrict_eq
#print axioms LeanPF.Gamma.Broken.intervalIntegrable
#print axioms LeanPF.Gamma.sharp_piece
#print axioms LeanPF.Gamma.Grid.sharp_interpolant
#print axioms LeanPF.Gamma.sharp_recover

-- LeanPF/Gamma/Support.lean
#print axioms LeanPF.Gamma.short_obstruction
#print axioms LeanPF.Gamma.short_support_physical
#print axioms LeanPF.Gamma.short_support
#print axioms LeanPF.Gamma.short_separation

-- LeanPF/Gamma/Window.lean
#print axioms LeanPF.Gamma.window_bound
#print axioms LeanPF.Gamma.window_candidate
#print axioms LeanPF.Gamma.window_liminf
#print axioms LeanPF.Gamma.window_shrink
#print axioms LeanPF.Gamma.window_saturated

-- LeanPF/Gamma/WindowBreak.lean
#print axioms LeanPF.Gamma.window_normalization
#print axioms LeanPF.Gamma.window_break_value
#print axioms LeanPF.Gamma.window_break

-- LeanPF/Gamma/WindowFull.lean
#print axioms LeanPF.Gamma.finiteSeparation_start
#print axioms LeanPF.Gamma.finiteSeparation_end
#print axioms LeanPF.Gamma.finiteSeparation_strictMono
#print axioms LeanPF.Gamma.finiteSeparation_inverse
#print axioms LeanPF.Gamma.windowAngle_strictMono
#print axioms LeanPF.Gamma.confined_elastic
#print axioms LeanPF.Gamma.window_full_isLeast
#print axioms LeanPF.Gamma.window_full_isGLB
#print axioms LeanPF.Gamma.windowAngle_limit
#print axioms LeanPF.Gamma.window_limit

-- LeanPF/Gamma/WindowLaw.lean
#print axioms LeanPF.Gamma.turn_start
#print axioms LeanPF.Gamma.turn_end
#print axioms LeanPF.Gamma.separation_start
#print axioms LeanPF.Gamma.separation_end
#print axioms LeanPF.Gamma.confined_start
#print axioms LeanPF.Gamma.separation_continuous
#print axioms LeanPF.Gamma.turn_hasDerivAt
#print axioms LeanPF.Gamma.separation_hasDerivAt
#print axioms LeanPF.Gamma.confined_hasDerivAt
#print axioms LeanPF.Gamma.separation_deriv_pos
#print axioms LeanPF.Gamma.separation_strictMono
#print axioms LeanPF.Gamma.separation_range
#print axioms LeanPF.Gamma.separation_inverse
#print axioms LeanPF.Gamma.turn_gt_linear
#print axioms LeanPF.Gamma.confined_gt_surface
#print axioms LeanPF.Gamma.turn_hardening
#print axioms LeanPF.Gamma.turn_softening
#print axioms LeanPF.Gamma.turn_peak
#print axioms LeanPF.Gamma.hardening_iff

-- LeanPF/Gamma/WindowProfile.lean
#print axioms LeanPF.Gamma.Window.p_eq
#print axioms LeanPF.Gamma.Window.X_pos
#print axioms LeanPF.Gamma.Window.v_sq
#print axioms LeanPF.Gamma.Window.v_endpoints
#print axioms LeanPF.Gamma.Window.v_range
#print axioms LeanPF.Gamma.Window.θ_eq
#print axioms LeanPF.Gamma.Window.θ_endpoints
#print axioms LeanPF.Gamma.Window.polar
#print axioms LeanPF.Gamma.Window.θ_derivative
#print axioms LeanPF.Gamma.Window.action_eq
#print axioms LeanPF.Gamma.Window.action_integral
#print axioms LeanPF.Gamma.Window.v_derivative
#print axioms LeanPF.Gamma.Window.u_derivative
#print axioms LeanPF.Gamma.Window.admissible
#print axioms LeanPF.Gamma.Window.density_eq
#print axioms LeanPF.Gamma.Window.attains
#print axioms LeanPF.Gamma.Window.u_strictMonoOn

-- LeanPF/PlaneStress/Compatibility.lean
#print axioms LeanPF.PlaneStress.UniaxialSlices.transverse_affine
#print axioms LeanPF.PlaneStress.uniaxial_compatibility
#print axioms LeanPF.PlaneStress.uniaxial_compatibility_second
#print axioms LeanPF.PlaneStress.uniaxial_compatibility_iff
#print axioms LeanPF.PlaneStress.UniaxialSlices.mirror
#print axioms LeanPF.PlaneStress.band_center_strict
#print axioms LeanPF.PlaneStress.band_strain_obstruction
#print axioms LeanPF.PlaneStress.uniaxial_stress_iff
#print axioms LeanPF.PlaneStress.free_side_embedding_obstruction
#print axioms LeanPF.PlaneStress.free_side_embedding_iff
#print axioms LeanPF.PlaneStress.FreeSideEquilibrium.uniaxial
#print axioms LeanPF.PlaneStress.free_side_uniform_axial_obstruction

-- LeanPF/PlaneStress/Constitutive.lean
#print axioms LeanPF.PlaneStress.q_pos
#print axioms LeanPF.PlaneStress.intact_stiffness
#print axioms LeanPF.PlaneStress.principal_max
#print axioms LeanPF.PlaneStress.constraint_stress
#print axioms LeanPF.PlaneStress.principal_order
#print axioms LeanPF.PlaneStress.constrained_rankine_reduction
#print axioms LeanPF.PlaneStress.variational_rankine_comparison
#print axioms LeanPF.PlaneStress.uniaxial_strain

-- LeanPF/PlaneStress/Equivalence.lean
#print axioms LeanPF.PlaneStress.traction_from_balance
#print axioms LeanPF.PlaneStress.constrained_graph
#print axioms LeanPF.PlaneStress.constrained_traction_law
#print axioms LeanPF.PlaneStress.line_identification
#print axioms LeanPF.PlaneStress.constrained_scale_iff
#print axioms LeanPF.PlaneStress.barenblatt_equivalence_iff
#print axioms LeanPF.PlaneStress.constrained_traction_work
#print axioms LeanPF.PlaneStress.simultaneous_matching_impossible
#print axioms LeanPF.PlaneStress.constrained_separation_limit

-- LeanPF/PlaneStress/FreeRankine.lean
#print axioms LeanPF.PlaneStress.rankine_stress_level
#print axioms LeanPF.PlaneStress.active_axial_bound
#print axioms LeanPF.PlaneStress.free_rankine_resultant
#print axioms LeanPF.PlaneStress.FreeSideEquilibrium.resultant_eq
#print axioms LeanPF.PlaneStress.free_rankine_all_sections

-- LeanPF/PlaneStress/Profile.lean
#print axioms LeanPF.PlaneStress.DamageTest.of_contDiff
#print axioms LeanPF.PlaneStress.D_regular
#print axioms LeanPF.PlaneStress.D_range
#print axioms LeanPF.PlaneStress.D_center
#print axioms LeanPF.PlaneStress.D_support
#print axioms LeanPF.PlaneStress.D_intact
#print axioms LeanPF.PlaneStress.D_first_integral
#print axioms LeanPF.PlaneStress.D_ode
#print axioms LeanPF.PlaneStress.D_active
#print axioms LeanPF.PlaneStress.D_inactive
#print axioms LeanPF.PlaneStress.D_weak_active
#print axioms LeanPF.PlaneStress.D_weak_slice
#print axioms LeanPF.PlaneStress.damage_balance

-- LeanPF/PlaneStress/Strip.lean
#print axioms LeanPF.PlaneStress.axial_continuous
#print axioms LeanPF.PlaneStress.axial_derivative
#print axioms LeanPF.PlaneStress.strip_strain
#print axioms LeanPF.PlaneStress.strip_stress
#print axioms LeanPF.PlaneStress.strip_drive
#print axioms LeanPF.PlaneStress.equilibrium_2D
#print axioms LeanPF.PlaneStress.opening_transfer
#print axioms LeanPF.PlaneStress.constrained_opening
#print axioms LeanPF.PlaneStress.constrained_profile
#print axioms LeanPF.PlaneStress.constrained_embedding
#print axioms LeanPF.PlaneStress.zero_poisson_embedding

-- LeanPF/PlaneStress/Variational.lean
#print axioms LeanPF.PlaneStress.variational_drive
#print axioms LeanPF.PlaneStress.variational_embedding
#print axioms LeanPF.PlaneStress.variational_opening
#print axioms LeanPF.PlaneStress.variational_response
#print axioms LeanPF.PlaneStress.variational_original_scale
#print axioms LeanPF.PlaneStress.variational_recalibration

-- LeanPF/PlaneStress/Work.lean
#print axioms LeanPF.PlaneStress.end_displacement
#print axioms LeanPF.PlaneStress.stored_eq
#print axioms LeanPF.PlaneStress.path_rate
#print axioms LeanPF.PlaneStress.work_minus_storage
#print axioms LeanPF.PlaneStress.partial_work
#print axioms LeanPF.PlaneStress.poisson_loss
#print axioms LeanPF.PlaneStress.poisson_decrease

-- LeanPF/PlaneStress/FreeBoundary.lean
#print axioms LeanPF.PlaneStress.free_boundary_propagation

-- LeanPF/PlaneStress/Obstruction.lean
#print axioms LeanPF.PlaneStress.active_determinant
#print axioms LeanPF.PlaneStress.free_profile_impossible

-- LeanPF/Wu2018/OneCell.lean
#print axioms LeanPF.Wu.one_cell_opening_exact
#print axioms LeanPF.Wu.one_cell_derivative_exact
#print axioms LeanPF.Wu.one_cell_higher_derivatives
#print axioms LeanPF.Wu.fixed_grid_endpoint_lt
#print axioms LeanPF.Wu.fixed_grid_endpoint_iff
#print axioms LeanPF.Wu.fixed_grid_graph_exact_iff

-- LeanPF/PlaneStress/Curvature.lean
#print axioms LeanPF.PlaneStress.band_strain_formula
#print axioms LeanPF.PlaneStress.band_strain_curvature_fixed_stress
#print axioms LeanPF.PlaneStress.band_strain_curvature_active_branch
#print axioms LeanPF.PlaneStress.band_strain_curvature_positive
#print axioms LeanPF.PlaneStress.band_strain_nonaffine

-- LeanPF/PlaneStress/BoundaryPotential.lean
#print axioms LeanPF.PlaneStress.uniform_boundary_strip
#print axioms LeanPF.PlaneStress.boundaryPotential_dx
#print axioms LeanPF.PlaneStress.boundary_potential_strip

-- LeanPF/PlaneStress/MovingMaximum.lean
#print axioms LeanPF.PlaneStress.shrinking_maximum

-- LeanPF/PlaneStress/LocalCompatibility.lean
#print axioms LeanPF.PlaneStress.local_uniaxial_obstruction

-- LeanPF/PlaneStress/FreeBoundaryRigidity.lean
#print axioms LeanPF.PlaneStress.PotentialStrip.axial_patch
#print axioms LeanPF.PlaneStress.free_uniaxial_patch
#print axioms LeanPF.PlaneStress.free_rankine_all_sections_impossible
