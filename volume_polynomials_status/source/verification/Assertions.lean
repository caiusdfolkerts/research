module

import Solution
import TauCeti.Analysis.Contour.Cycle.Winding

/-! # Named proof checks

These imports are independent of Challenge. The winding lemma is an internal
transitive dependency and is imported directly to make its name visible.
The first block contains every
compared declaration, followed by checks on supporting arguments. Audit.lean
does the exhaustive dependency traversal, including private declarations. -/

/-! ## Public results -/

#print axioms HeineShephard.Entry.Results.minkowski
#print axioms HeineShephard.Entry.Results.elementary
#print axioms HeineShephard.Entry.Results.binary
#print axioms HeineShephard.Entry.Results.simplex_witness
#print axioms HeineShephard.Entry.Results.planar
#print axioms HeineShephard.Entry.Results.planar_array
#print axioms HeineShephard.Entry.Results.fifteen
#print axioms HeineShephard.Entry.Results.semialgebraic
#print axioms HeineShephard.Entry.Results.ordered_field
#print axioms HeineShephard.Entry.Results.predicate_alone
#print axioms HeineShephard.Entry.Results.analytic_threshold
#print axioms HeineShephard.Entry.Results.one_function
#print axioms HeineShephard.Entry.Results.obstruction
#print axioms HeineShephard.Entry.Results.convolution_and_exp
#print axioms HeineShephard.Entry.Results.leading_root
#print axioms HeineShephard.Entry.Results.oscillatory_term
#print axioms HeineShephard.Entry.Results.quadratics
#print axioms HeineShephard.Entry.Results.uniform_enumeration
#print axioms HeineShephard.Entry.Results.covers_all_balls
#print axioms HeineShephard.Entry.Results.covers_all_arrays
#print axioms HeineShephard.Entry.Results.small_decision
#print axioms HeineShephard.Entry.Results.membership
#print axioms HeineShephard.Entry.Results.cubic_threshold
#print axioms HeineShephard.Entry.Results.covers_all_polynomials
#print axioms HeineShephard.Entry.Results.hilbert
#print axioms HeineShephard.Entry.Results.hierarchy
#print axioms HeineShephard.Entry.Results.linear_positivity
#print axioms HeineShephard.Entry.Results.linear_ball
#print axioms HeineShephard.Entry.Results.linear_rejection

/-! ## Elementary criteria and certificates -/

#print axioms HeineShephard.elementary_cases
#print axioms HeineShephard.binary_criterion
#print axioms HeineShephard.binary_simplices
#print axioms HeineShephard.ordered_gram_and_rank
#print axioms HeineShephard.Planar.four_body_bound
#print axioms HeineShephard.semialgebraic_iff
#print axioms HeineShephard.ordered_field_iff
#print axioms HeineShephard.Certificates.certified_iff
#print axioms HeineShephard.Curvature.Tables.certificate_iff_positive
#print axioms HeineShephard.Certificates.linear_certificate_iff

/-! ## Normalization, enumeration and reductions -/

#print axioms HeineShephard.normalize_summands
#print axioms HeineShephard.block_degree
#print axioms HeineShephard.equation_1_2
#print axioms HeineShephard.Uniform.exterior_balls_re
#print axioms HeineShephard.Arithmetic.emit_reduction
#print axioms HeineShephard.Arithmetic.coRE_complete
#print axioms MvPolynomial.rePred_iff_isIntDiophantine

/-! ## Completion, positivity and integer equations -/

#print axioms HeineShephard.Curvature.curvature_completion
#print axioms HeineShephard.curvature_criterion
#print axioms HeineShephard.curvature_certificate_iff
#print axioms HeineShephard.rational_nonmember_iff
#print axioms HeineShephard.certified_ball_iff
#print axioms HeineShephard.hilbert_equivalence
#print axioms HeineShephard.Hilbert.polynomial_surjective
#print axioms HeineShephard.anExp_small
#print axioms HeineShephard.anExp_ominimal
#print axioms HeineShephard.integers_of_late_lattice
#print axioms HeineShephard.Oscillation.lateDifferences_eq

/-! ## Definability and the leading poles -/

#print axioms HeineShephard.Arithmetic.defines_integers
#print axioms HeineShephard.predicate_defines_integers
#print axioms HeineShephard.no_ominimal_four
#print axioms HeineShephard.not_anExp_four
#print axioms HeineShephard.integers_of_expansion
#print axioms HeineShephard.Poles.exists_leading_pair
#print axioms HeineShephard.Spectral.symbol_second

/-! ## Planar strata, the slice and the scaling limit -/

#print axioms HeineShephard.Planar.ordered_gram_criterion
#print axioms HeineShephard.Planar.ordered_gram_locus
#print axioms HeineShephard.Planar.OrderedGram.polygon_rank
#print axioms HeineShephard.Planar.OrderedGram.polygon
#print axioms HeineShephard.Planar.cumulative_lengths
#print axioms HeineShephard.Planar.planar_semialgebraic_Q
#print axioms HeineShephard.Planar.planar_semialgebraic
#print axioms HeineShephard.Planar.heine
#print axioms HeineShephard.Planar.heine_three
#print axioms HeineShephard.Planar.four_singular
#print axioms HeineShephard.Planar.four_equality
#print axioms HeineShephard.Planar.signature_test
#print axioms HeineShephard.Planar.three_segments
#print axioms HeineShephard.Planar.parallel_probes
#print axioms HeineShephard.Planar.two_probes
#print axioms HeineShephard.Planar.six_off_diagonal
#print axioms HeineShephard.Planar.four_sign_table
#print axioms HeineShephard.Planar.matrix_sign_table
#print axioms HeineShephard.Interaction.signedCS
#print axioms HeineShephard.Interaction.signed_fourier
#print axioms HeineShephard.Interaction.Tangent.unique
#print axioms HeineShephard.Interaction.tangent_add
#print axioms HeineShephard.Interaction.continuous_tangent
#print axioms HeineShephard.Interaction.corners_polygon
#print axioms HeineShephard.Interaction.corners_add
#print axioms HeineShephard.Interaction.admissible_iff
#print axioms HeineShephard.Interaction.corners_self
#print axioms HeineShephard.Interaction.corners_mixed
#print axioms HeineShephard.Interaction.interaction_law
#print axioms HeineShephard.Interaction.J_attained
#print axioms HeineShephard.Interaction.Admissible.totalTail
#print axioms HeineShephard.Interaction.Admissible.totalMass
#print axioms HeineShephard.Interaction.admissible_closed
#print axioms HeineShephard.Interaction.interaction_limit
#print axioms HeineShephard.Interaction.cubic_iff
#print axioms HeineShephard.Interaction.slice_upper
#print axioms HeineShephard.Interaction.integral_slice_iff
#print axioms HeineShephard.Interaction.J_cluster
#print axioms HeineShephard.Interaction.J_definable
#print axioms HeineShephard.Interaction.scaling_upper
#print axioms HeineShephard.Scaling.scaling_lower
#print axioms HeineShephard.Interaction.scaling_limit
#print axioms HeineShephard.Interaction.diagonal_limit
#print axioms HeineShephard.Interaction.B_limit
#print axioms HeineShephard.Interaction.derivative_identity
#print axioms HeineShephard.Interaction.exp_definable
#print axioms HeineShephard.Interaction.Λ_definable
#print axioms HeineShephard.Interaction.lam_definable
#print axioms HeineShephard.Planar.heine_signature
#print axioms HeineShephard.Planar.heine_hessian
#print axioms HeineShephard.Planar.heine_obstruction
#print axioms HeineShephard.Planar.heine_zonotope
#print axioms HeineShephard.Planar.offDiagonal_Q
#print axioms HeineShephard.Planar.offDiagonal_semialgebraic
#print axioms HeineShephard.Planar.Probes.ThreeWidths.supports
#print axioms HeineShephard.Planar.Probes.ThreeWidths.bounds
#print axioms HeineShephard.Planar.Probes.centralHex_eq_strips
#print axioms HeineShephard.Planar.Probes.centralHex_maximum
#print axioms HeineShephard.Planar.Probes.minimizer
#print axioms HeineShephard.Planar.Probes.between_attains

/-! ## Curvature, coefficient bounds and analytic perturbation -/

#print axioms HeineShephard.Curvature.classical_formula
#print axioms HeineShephard.Curvature.Tables.Compatible.recovery
#print axioms HeineShephard.Curvature.IsCurvatureMeasure.eq_iff_translate
#print axioms HeineShephard.Curvature.isCurvatureMeasure_iff_distributional
#print axioms HeineShephard.Curvature.Data.query_computable
#print axioms HeineShephard.Curvature.Data.multiplier_computable
#print axioms HeineShephard.Curvature.Data.effective_curvature_completion
#print axioms HeineShephard.Curvature.Checker.compile_computable
#print axioms HeineShephard.Curvature.Checker.verifier_primitive
#print axioms HeineShephard.Curvature.Checker.test_positivity
#print axioms HeineShephard.Curvature.Checker.exterior_balls_re
#print axioms HeineShephard.Curvature.Checker.rational_nonmembership_re
#print axioms HeineShephard.Curvature.Checker.oneVariableTrial_iff
#print axioms HeineShephard.Spectral.exists_factorization
#print axioms HeineShephard.Spectral.symbol_laws
#print axioms HeineShephard.Spectral.base_transform
#print axioms HeineShephard.Spectral.expansion_of_pointwise
#print axioms HeineShephard.Spectral.eventually_objective
#print axioms HeineShephard.Curvature.Difference.coefficient
#print axioms HeineShephard.Curvature.Difference.abs_sum_normalized
#print axioms HeineShephard.Curvature.volume_shell
#print axioms HeineShephard.Curvature.Difference.volume_bound

/-! ## The convolution expansion -/

#print axioms HeineShephard.first_root_unique
#print axioms HeineShephard.convolution_asymptotics

/-! ## Extremizers and operator estimates -/

#print axioms HeineShephard.Spectral.Joint.equation
#print axioms HeineShephard.Spectral.Joint.equations
#print axioms HeineShephard.Spectral.extremal_profiles
#print axioms HeineShephard.Spectral.maximizing_pair_all
#print axioms HeineShephard.Spectral.objective_bound_all
#print axioms HeineShephard.Spectral.maximizing_objective_all
#print axioms HeineShephard.Spectral.objective_maximum_all
#print axioms HeineShephard.Spectral.Joint.WeakLimit.value
#print axioms HeineShephard.Spectral.Joint.wrap_bound
#print axioms HeineShephard.Spectral.Joint.sequence
#print axioms HeineShephard.Spectral.Joint.ball_attainment
#print axioms HeineShephard.Spectral.Joint.attainment
#print axioms HeineShephard.Spectral.Principal.analytic_family
#print axioms HeineShephard.Spectral.Variation.along
#print axioms HeineShephard.Spectral.Variation.line_limit
#print axioms HeineShephard.Spectral.Variation.change_line
#print axioms HeineShephard.Spectral.Variation.line_eval
#print axioms HeineShephard.Spectral.Variation.synthesis_line
#print axioms HeineShephard.Spectral.eigenvalues_subset_general
#print axioms HeineShephard.Spectral.top_eigenvalue
#print axioms HeineShephard.Spectral.centered_top_all
#print axioms HeineShephard.Spectral.changeMap_ae
#print axioms HeineShephard.Spectral.changeMap_norm_sq
#print axioms HeineShephard.Spectral.mixed_convolution
#print axioms HeineShephard.Spectral.mixedForm
#print axioms HeineShephard.Spectral.mixedOperator
#print axioms HeineShephard.Spectral.mixed_apply
#print axioms HeineShephard.Spectral.mixed_pairing
#print axioms HeineShephard.Spectral.mixed_integral
#print axioms HeineShephard.Spectral.mixed_flip
#print axioms HeineShephard.Spectral.mixed_symmetry
#print axioms HeineShephard.Spectral.variation_mixed
#print axioms HeineShephard.Spectral.Q_kernel
#print axioms HeineShephard.Spectral.Q_symmetry
#print axioms HeineShephard.Spectral.centered_equation_iff
#print axioms HeineShephard.Spectral.Principal.simple_top
#print axioms HeineShephard.Spectral.SquareRoot.norm_bound
#print axioms HeineShephard.Spectral.SquareRoot.compressed
#print axioms HeineShephard.Spectral.SquareRoot.compression
#print axioms HeineShephard.Spectral.SquareRoot.compressed_symm
#print axioms HeineShephard.Spectral.SquareRoot.norm_compressed
#print axioms HeineShephard.Spectral.SquareRoot.sqrt_B
#print axioms HeineShephard.Spectral.SquareRoot.sqrt_inverse
#print axioms HeineShephard.Spectral.mixed_factorization
#print axioms HeineShephard.Spectral.Variation.derivative_relation
#print axioms HeineShephard.Spectral.Variation.eigenvalue_deriv
#print axioms HeineShephard.Spectral.Variation.vector_deriv
#print axioms HeineShephard.Spectral.small.transform_bounds
#print axioms HeineShephard.Spectral.small.frequency_bounds
#print axioms HeineShephard.Spectral.frequency_uniform
#print axioms HeineShephard.Spectral.B_coercive
#print axioms HeineShephard.Spectral.inverseB
#print axioms HeineShephard.Spectral.inverseB_apply
#print axioms HeineShephard.Spectral.Principal.reduced_form
#print axioms HeineShephard.Spectral.Principal.reduced_bounds
#print axioms HeineShephard.Spectral.GeneralPeak.applyKernel
#print axioms HeineShephard.Spectral.GeneralPeak.pairing
#print axioms HeineShephard.Spectral.GeneralPeak.kernel_norm
#print axioms HeineShephard.Spectral.GeneralPeak.max_equation
#print axioms HeineShephard.Spectral.GeneralPeak.eigen_equation
#print axioms HeineShephard.Spectral.GeneralPeak.constrained_eigen
#print axioms HeineShephard.Spectral.DoubleWindow.copyDiff
#print axioms HeineShephard.Spectral.DoubleWindow.window
#print axioms HeineShephard.Spectral.DoubleWindow.mean_zero
#print axioms HeineShephard.Spectral.DoubleWindow.norm_sq
#print axioms HeineShephard.Spectral.DoubleWindow.conv_eq
#print axioms HeineShephard.Spectral.DoubleWindow.loss_eq
#print axioms HeineShephard.Spectral.DoubleWindow.lower
#print axioms HeineShephard.Spectral.small.sharp_first
#print axioms HeineShephard.Spectral.first_level_uniform
#print axioms HeineShephard.Spectral.Variation.analytic_objective
#print axioms HeineShephard.Spectral.Variation.mass_line
#print axioms HeineShephard.Spectral.Variation.twice_inner_line
#print axioms HeineShephard.Spectral.Variation.mass_first
#print axioms HeineShephard.Spectral.Variation.mass_second
#print axioms HeineShephard.Spectral.absolute_profile
#print axioms HeineShephard.Spectral.modulus_peak
#print axioms HeineShephard.Spectral.objective_modulus
#print axioms HeineShephard.Spectral.Joint.integral_lower
#print axioms HeineShephard.Spectral.Joint.integral_upper
#print axioms HeineShephard.Spectral.Joint.close_integrals
#print axioms HeineShephard.Spectral.Joint.off_origin
#print axioms HeineShephard.Spectral.mixed_polarization
#print axioms HeineShephard.Spectral.mixed_form_bound
#print axioms HeineShephard.Spectral.Principal.projected_form
#print axioms HeineShephard.Spectral.Principal.reduced_term
#print axioms HeineShephard.Spectral.offPrincipal
#print axioms HeineShephard.Spectral.offPrincipal_apply
#print axioms HeineShephard.Spectral.offPrincipal_fix
#print axioms HeineShephard.Spectral.offPrincipal_selfAdjoint
#print axioms HeineShephard.Spectral.Principal.off_inner
#print axioms HeineShephard.Spectral.Principal.off_J
#print axioms HeineShephard.Spectral.Principal.orthogonal_estimate
#print axioms HeineShephard.Spectral.reduced
#print axioms HeineShephard.Spectral.Principal.reduced_orthogonal
#print axioms HeineShephard.Spectral.Principal.reduced_equation
#print axioms HeineShephard.Spectral.Principal.reduced_symmetric
#print axioms HeineShephard.Spectral.Principal.reduced_unique
#print axioms HeineShephard.Spectral.Principal.reduced_projected
#print axioms HeineShephard.Spectral.Schwarz.integrand_nonneg
#print axioms HeineShephard.Spectral.Schwarz.nonneg
#print axioms HeineShephard.Spectral.Schwarz.triple
#print axioms HeineShephard.Spectral.Schwarz.riesz
#print axioms HeineShephard.Spectral.Schwarz.improves
#print axioms HeineShephard.Spectral.Schwarz.symmetric_reduction
#print axioms HeineShephard.Spectral.Robin.comparison_spectrum
#print axioms HeineShephard.Spectral.Robin.first_limit
#print axioms HeineShephard.Spectral.Robin.second_limit
#print axioms HeineShephard.Spectral.Robin.uniform_bounds
#print axioms HeineShephard.Spectral.Robin.greenLevel
#print axioms HeineShephard.Spectral.Robin.mode_window
#print axioms HeineShephard.Spectral.Robin.vector
#print axioms HeineShephard.Spectral.Robin.greenLevel_positive
#print axioms HeineShephard.Spectral.Robin.greenLevel_antitone
#print axioms HeineShephard.Spectral.Robin.vector_ae
#print axioms HeineShephard.Spectral.Robin.vector_nonzero
#print axioms HeineShephard.Spectral.Robin.vector_eq
#print axioms HeineShephard.Spectral.Robin.vector_orthogonal
#print axioms HeineShephard.Spectral.Robin.operator_eigen
#print axioms HeineShephard.Spectral.Robin.compare_window
#print axioms HeineShephard.Spectral.Robin.first_bound
#print axioms HeineShephard.Spectral.Robin.first_mode_even
#print axioms HeineShephard.Spectral.Robin.second_admissible
#print axioms HeineShephard.Spectral.Robin.odd_bound
#print axioms HeineShephard.Spectral.Robin.firstTest
#print axioms HeineShephard.Spectral.Robin.centered_pair
#print axioms HeineShephard.Spectral.Robin.second_plane
#print axioms HeineShephard.Spectral.Robin.exclude_one
#print axioms HeineShephard.Spectral.Robin.second_bound
#print axioms HeineShephard.Spectral.Robin.reflected
#print axioms HeineShephard.Spectral.Robin.norm_reflected
#print axioms HeineShephard.Spectral.Robin.inner_reflected
#print axioms HeineShephard.Spectral.Robin.operator_form
#print axioms HeineShephard.Spectral.Robin.weak_quadratic
#print axioms HeineShephard.Spectral.Robin.Admissible
#print axioms HeineShephard.Spectral.Robin.vector_admissible
#print axioms HeineShephard.Spectral.Robin.Admissible.smul
#print axioms HeineShephard.Spectral.Robin.Admissible.add
#print axioms HeineShephard.Spectral.Robin.Admissible.sub
#print axioms HeineShephard.Spectral.Robin.Admissible.invariant
#print axioms HeineShephard.Spectral.Robin.values
#print axioms HeineShephard.Spectral.Robin.values_compact
#print axioms HeineShephard.Spectral.Robin.tail
#print axioms HeineShephard.Spectral.Robin.tail_limit
#print axioms HeineShephard.Spectral.Robin.real_error
#print axioms HeineShephard.Spectral.Robin.symbol_error
#print axioms HeineShephard.Spectral.Robin.finite_compare
#print axioms HeineShephard.Spectral.Robin.comparison
#print axioms HeineShephard.Spectral.Robin.small_compare
#print axioms HeineShephard.Spectral.Robin.small_minmax
#print axioms HeineShephard.Spectral.Robin.weighted_local
#print axioms HeineShephard.Spectral.Robin.continuous_transport
#print axioms HeineShephard.Spectral.Robin.continuous_response
#print axioms HeineShephard.Spectral.Robin.continuous_rate
#print axioms HeineShephard.Spectral.Robin.derivative_transport
#print axioms HeineShephard.Spectral.Robin.derivative_transport_ae
#print axioms HeineShephard.Spectral.Robin.derivative_transport_of_continuous
#print axioms HeineShephard.Spectral.Robin.green_equation
#print axioms HeineShephard.Spectral.Robin.green_equation_ae
#print axioms HeineShephard.Spectral.Robin.green_equation_continuous
#print axioms HeineShephard.Spectral.Robin.left_condition
#print axioms HeineShephard.Spectral.Robin.right_condition
#print axioms HeineShephard.Spectral.Robin.Eigen
#print axioms HeineShephard.Spectral.Robin.Problem
#print axioms HeineShephard.Spectral.Robin.equation_iff
#print axioms HeineShephard.Spectral.Robin.zero_derivative
#print axioms HeineShephard.Spectral.Robin.nonzero_of_window
#print axioms HeineShephard.Spectral.Robin.Eigen.exceptional
#print axioms HeineShephard.Spectral.Robin.Eigen.regularity
#print axioms HeineShephard.Spectral.Robin.eigenvalues
#print axioms HeineShephard.Spectral.Robin.frequency_mode
#print axioms HeineShephard.Spectral.Robin.Eigen.enumerate
#print axioms HeineShephard.Spectral.Robin.eigenvalue_iff
#print axioms HeineShephard.Spectral.Robin.simple
#print axioms HeineShephard.Spectral.Robin.first_two
#print axioms HeineShephard.Spectral.Robin.frequency_limit
#print axioms HeineShephard.Spectral.Robin.scaled_frequency_limit
#print axioms HeineShephard.Spectral.Robin.scaled_level_limit
#print axioms HeineShephard.Spectral.Robin.integrable_decay
#print axioms HeineShephard.Spectral.Robin.integrable_green
#print axioms HeineShephard.Spectral.Robin.integrable_phase
#print axioms HeineShephard.Spectral.Robin.hat_green
#print axioms HeineShephard.Spectral.Robin.integrable_conv
#print axioms HeineShephard.Spectral.Robin.hat_conv
#print axioms HeineShephard.Spectral.Robin.hat_multiplier
#print axioms HeineShephard.Spectral.Robin.frequency
#print axioms HeineShephard.Spectral.Robin.level
#print axioms HeineShephard.Spectral.Robin.angle_mono
#print axioms HeineShephard.Spectral.Robin.frequency_eq
#print axioms HeineShephard.Spectral.Robin.frequency_unique
#print axioms HeineShephard.Spectral.Robin.frequency_strictMono
#print axioms HeineShephard.Spectral.Robin.frequency_zero
#print axioms HeineShephard.Spectral.Robin.frequency_pos
#print axioms HeineShephard.Spectral.Robin.frequency_nonneg
#print axioms HeineShephard.Spectral.Robin.frequency_bounds
#print axioms HeineShephard.Spectral.Robin.frequency_sin
#print axioms HeineShephard.Spectral.Robin.frequency_of_sin
#print axioms HeineShephard.Spectral.Robin.symbol_mono
#print axioms HeineShephard.Spectral.Robin.level_strictMono
#print axioms HeineShephard.Spectral.Robin.green
#print axioms HeineShephard.Spectral.Robin.transport
#print axioms HeineShephard.Spectral.Robin.response
#print axioms HeineShephard.Spectral.Robin.rate
#print axioms HeineShephard.Spectral.Robin.multiplier
#print axioms HeineShephard.Spectral.Robin.compression
#print axioms HeineShephard.Spectral.Robin.continuous_green
#print axioms HeineShephard.Spectral.Robin.omit_truncation
#print axioms HeineShephard.Spectral.Robin.compression_eq
#print axioms HeineShephard.Spectral.Robin.transport_eq
#print axioms HeineShephard.Spectral.Robin.conv_eq
#print axioms HeineShephard.Spectral.Robin.response_congr
#print axioms HeineShephard.Spectral.Robin.ball_bound
#print axioms HeineShephard.Spectral.Robin.cross_equality
#print axioms HeineShephard.Spectral.Robin.maximizing_eigen
#print axioms HeineShephard.Spectral.Robin.best_green
#print axioms HeineShephard.Spectral.Robin.minmax
#print axioms HeineShephard.Spectral.Robin.exact_mode
#print axioms HeineShephard.Spectral.Robin.angle
#print axioms HeineShephard.Spectral.Robin.wave
#print axioms HeineShephard.Spectral.Robin.velocity
#print axioms HeineShephard.Spectral.Robin.wave_derivatives
#print axioms HeineShephard.Spectral.Robin.wave_left
#print axioms HeineShephard.Spectral.Robin.wave_positive
#print axioms HeineShephard.Spectral.Robin.wave_right_iff
#print axioms HeineShephard.Spectral.Robin.wave_problem
#print axioms HeineShephard.Spectral.Robin.Problem.multiple
#print axioms HeineShephard.Spectral.Robin.Problem.characterization
#print axioms HeineShephard.Spectral.Robin.Space
#print axioms HeineShephard.Spectral.Robin.cutoff
#print axioms HeineShephard.Spectral.Robin.cutoff_window
#print axioms HeineShephard.Spectral.Robin.cutoff_even
#print axioms HeineShephard.Spectral.Robin.cutoff_conv
#print axioms HeineShephard.Spectral.Robin.applyGreen
#print axioms HeineShephard.Spectral.Robin.green_pairing
#print axioms HeineShephard.Spectral.Robin.green_symmetric
#print axioms HeineShephard.Spectral.Robin.operator
#print axioms HeineShephard.Spectral.Robin.symmetric
#print axioms HeineShephard.Spectral.Robin.operator_ae
#print axioms HeineShephard.Spectral.Robin.operator_eq_iff
#print axioms HeineShephard.Spectral.Robin.compression_on_space
#print axioms HeineShephard.Spectral.Robin.hat_sum
#print axioms HeineShephard.Spectral.Robin.sq_sum
#print axioms HeineShephard.Spectral.Robin.norm_identity
#print axioms HeineShephard.Spectral.Robin.green_parseval
#print axioms HeineShephard.Spectral.Robin.truncated_parseval
#print axioms HeineShephard.Spectral.Robin.loss_parseval
#print axioms HeineShephard.Spectral.Robin.monotone_of_slopes
#print axioms HeineShephard.Spectral.Robin.constant_of_zero
#print axioms HeineShephard.Spectral.Robin.Problem.negative
#print axioms HeineShephard.Spectral.Robin.Eigen.bounds
#print axioms HeineShephard.Spectral.Robin.symbolValue
#print axioms HeineShephard.Spectral.Robin.mode
#print axioms HeineShephard.Spectral.Robin.Problem.green
#print axioms HeineShephard.Spectral.Robin.truncate_nonzero
#print axioms HeineShephard.Spectral.Robin.Problem.eigen
#print axioms HeineShephard.Spectral.Robin.mode_eigen
#print axioms HeineShephard.Spectral.Robin.Eigen.is_mode
#print axioms HeineShephard.Spectral.Schwarz.nn
#print axioms HeineShephard.Spectral.Schwarz.rearrange
#print axioms HeineShephard.Spectral.Schwarz.measurable
#print axioms HeineShephard.Spectral.Schwarz.nn_rearrange
#print axioms HeineShephard.Spectral.Schwarz.unimodal
#print axioms HeineShephard.Spectral.Schwarz.outside
#print axioms HeineShephard.Spectral.Schwarz.mass
#print axioms HeineShephard.Spectral.Schwarz.window
#print axioms HeineShephard.Spectral.Schwarz.norm
#print axioms HeineShephard.Spectral.Schwarz.unit
#print axioms HeineShephard.Spectral.Principal.second_eigenfunction
#print axioms HeineShephard.Spectral.lossEigenvalues
#print axioms HeineShephard.Spectral.Principal.lower_second
#print axioms HeineShephard.Spectral.Principal.first_two
#print axioms HeineShephard.Spectral.Variation.second_relation
#print axioms HeineShephard.Spectral.Variation.projected_term
#print axioms HeineShephard.Spectral.Variation.eigenvalue_second
#print axioms HeineShephard.Spectral.long.strict_test
#print axioms HeineShephard.Spectral.maximizing_mean
#print axioms HeineShephard.Spectral.maximizing_localized
#print axioms HeineShephard.Spectral.SquareRoot.Symm
#print axioms HeineShephard.Spectral.SquareRoot.ball
#print axioms HeineShephard.Spectral.SquareRoot.step
#print axioms HeineShephard.Spectral.SquareRoot.complete_ball
#print axioms HeineShephard.Spectral.SquareRoot.step_symm
#print axioms HeineShephard.Spectral.SquareRoot.step_ball
#print axioms HeineShephard.Spectral.SquareRoot.step_lipschitz
#print axioms HeineShephard.Spectral.SquareRoot.exists_step
#print axioms HeineShephard.Spectral.SquareRoot.exists_positive_root
#print axioms HeineShephard.Spectral.Principal.tangent_derivative
#print axioms HeineShephard.Spectral.objective_support
#print axioms HeineShephard.Spectral.objective_strongly_concave
#print axioms HeineShephard.Spectral.objective_strictly_concave
#print axioms HeineShephard.Spectral.objective_superlevel
#print axioms HeineShephard.Spectral.weak_search_compact
#print axioms HeineShephard.Spectral.weak_superlevel_compact
#print axioms HeineShephard.Spectral.small.odd_bound
#print axioms HeineShephard.Spectral.constant_sine_test
#print axioms HeineShephard.Spectral.constant_sine_lower
#print axioms HeineShephard.Spectral.constant_profile_bound
#print axioms HeineShephard.Spectral.objective_le_all
#print axioms HeineShephard.Spectral.Variation.objective_interval
#print axioms HeineShephard.Spectral.Variation.offset_bound
#print axioms HeineShephard.Spectral.Variation.divide_mass
#print axioms HeineShephard.Spectral.Variation.objective_derivative_bound
#print axioms HeineShephard.Spectral.Variation.objective_second_bound
#print axioms HeineShephard.Spectral.tiny.hessian_bound
#print axioms HeineShephard.Spectral.hessian_on_every_ball
#print axioms HeineShephard.Spectral.Principal.variations
#print axioms HeineShephard.Spectral.unitVector
#print axioms HeineShephard.Spectral.Principal.unit_norm
#print axioms HeineShephard.Spectral.Principal.derivative_formulas
#print axioms HeineShephard.Spectral.Principal.derivative_estimates
#print axioms HeineShephard.Spectral.GeneralPeak.weak_subsequence
#print axioms HeineShephard.Spectral.GeneralPeak.value
#print axioms HeineShephard.Spectral.GeneralPeak.conv_limit
#print axioms HeineShephard.Spectral.GeneralPeak.value_limit
#print axioms HeineShephard.Spectral.GeneralPeak.ballValues
#print axioms HeineShephard.Spectral.GeneralPeak.ballValues_compact
#print axioms HeineShephard.Spectral.GeneralPeak.value_scale
#print axioms HeineShephard.Spectral.GeneralPeak.value_zero
#print axioms HeineShephard.Spectral.GeneralPeak.constrained_max
#print axioms HeineShephard.Spectral.Joint.WeakLimit
#print axioms HeineShephard.Spectral.Joint.WeakLimit.test
#print axioms HeineShephard.Spectral.Joint.WeakLimit.point
#print axioms HeineShephard.Spectral.Joint.unit_bound
#print axioms HeineShephard.Spectral.Joint.point_bound
#print axioms HeineShephard.Spectral.Joint.WeakLimit.strong
#print axioms HeineShephard.Spectral.Joint.WeakLimit.pair
#print axioms HeineShephard.Spectral.Joint.WeakLimit.intervals

/-! ## Slope laws -/

#print axioms HeineShephard.Sections.horizontal_sections
#print axioms HeineShephard.Sections.identities
#print axioms HeineShephard.Sections.realize_law
#print axioms HeineShephard.Sections.area_formula
#print axioms HeineShephard.Sections.mixed_formula
#print axioms HeineShephard.Sections.left_add
#print axioms HeineShephard.Sections.right_add
#print axioms HeineShephard.Sections.left_shear
#print axioms HeineShephard.Sections.right_shear
#print axioms HeineShephard.Sections.Curve.distance_formula
#print axioms HeineShephard.Sections.Tracks.unique
#print axioms HeineShephard.Sections.Centered.zero_faces
#print axioms HeineShephard.Sections.cost_identity
#print axioms HeineShephard.Sections.cost_minimum_iff

/-! ## The arithmetic section and the spectral lemma -/

#print axioms HeineShephard.Arithmetic.Shear.g_phase
#print axioms HeineShephard.Arithmetic.Shear.g_derivative_right
#print axioms HeineShephard.Arithmetic.Shear.corners_image
#print axioms HeineShephard.Arithmetic.Shear.g_minimum
#print axioms HeineShephard.Arithmetic.Shear.g_concave
#print axioms HeineShephard.Arithmetic.Shear.def_g_graph
#print axioms HeineShephard.Arithmetic.Shear.def_g_corners
#print axioms HeineShephard.Arithmetic.question_two_bounds
#print axioms HeineShephard.Arithmetic.nonnegative_complete
#print axioms HeineShephard.Arithmetic.no_partial_decider
#print axioms HeineShephard.Spectral.lemma_5_6
#print axioms HeineShephard.Arithmetic.Six.automata_to_volume
#print axioms HeineShephard.Arithmetic.Six.automata_nonempty_hard
#print axioms HeineShephard.Spectral.centered_top
#print axioms HeineShephard.Spectral.centered_objective

/-! ## Rational automata and their exact geometric realization -/

#print axioms HeineShephard.Arithmetic.General.coverage
#print axioms HeineShephard.Arithmetic.General.prepare_positive
#print axioms HeineShephard.Arithmetic.General.prepare_accept
#print axioms HeineShephard.Arithmetic.General.prepare_constant
#print axioms HeineShephard.Arithmetic.General.Smoothing.conjugation
#print axioms HeineShephard.Arithmetic.General.Smoothing.column_conjugation
#print axioms HeineShephard.Arithmetic.General.direct_cubic_iff
#print axioms HeineShephard.Arithmetic.General.polynomial_substitution
#print axioms HeineShephard.Arithmetic.General.Printed.p_pos
#print axioms HeineShephard.Arithmetic.General.Printed.fiber
#print axioms HeineShephard.Arithmetic.General.Printed.aggregate
#print axioms HeineShephard.Arithmetic.General.Printed.K_eq
#print axioms HeineShephard.Arithmetic.General.Printed.K_series
#print axioms HeineShephard.Arithmetic.General.Printed.K_recurrence
#print axioms HeineShephard.Arithmetic.General.Printed.K_positive_area
#print axioms HeineShephard.Arithmetic.General.Printed.convex_deficit
#print axioms HeineShephard.Arithmetic.General.Printed.substitution
#print axioms HeineShephard.Arithmetic.General.Printed.cubic_convex_iff
#print axioms HeineShephard.Arithmetic.General.Printed.algorithm_substitution
#print axioms HeineShephard.Arithmetic.General.Printed.emission
#print axioms HeineShephard.Arithmetic.General.Printed.cubic_reduction
#print axioms HeineShephard.Arithmetic.General.Printed.rational_automata
#print axioms HeineShephard.Arithmetic.General.Printed.machine_cubic
#print axioms HeineShephard.Arithmetic.General.Printed.emit_reduction
#print axioms HeineShephard.Arithmetic.General.Printed.coRE_complete

/-! ## The threshold and decision procedures -/

#print axioms HeineShephard.Decision.polynomial
#print axioms HeineShephard.Decision.sign_test
#print axioms HeineShephard.Decision.table
#print axioms HeineShephard.Decision.matrix
#print axioms HeineShephard.Decision.planar
#print axioms HeineShephard.Decision.small_primrec
#print axioms HeineShephard.Decision.small_decidable
#print axioms HeineShephard.Decision.adjoin_point
#print axioms HeineShephard.Decision.cubic_threshold

/-! ## Summation by finite sign states -/

#print axioms HeineShephard.Sign.Source.signed_sum
#print axioms HeineShephard.Sign.Source.absolute_sum
#print axioms HeineShephard.Sign.Source.rational_pair
#print axioms HeineShephard.Sign.Source.single_abs
#print axioms HeineShephard.Sign.Source.rational_single
#print axioms HeineShephard.Sign.Source.rational_mass

/-! ## The trilinear table and the reduction in the public proof -/

#print axioms HeineShephard.Arithmetic.General.Printed.tape_evaluation
#print axioms HeineShephard.Arithmetic.General.Printed.tape_eq
#print axioms HeineShephard.Arithmetic.General.Printed.tape_iff
#print axioms HeineShephard.Arithmetic.General.Printed.algorithm_tapes
#print axioms HeineShephard.Arithmetic.General.Printed.tape_emission
#print axioms HeineShephard.Arithmetic.General.Printed.tape_machine
#print axioms HeineShephard.Arithmetic.General.Printed.signedCubic_primrec
#print axioms HeineShephard.Arithmetic.General.Printed.signedCubic_iff
#print axioms HeineShephard.Arithmetic.General.Printed.signed_codes
#print axioms HeineShephard.Arithmetic.General.Printed.signed_complete

/-! ## From words to mixed volumes -/

#print axioms HeineShephard.Curvature.repetitions_card
#print axioms HeineShephard.Curvature.words_card_factorial
#print axioms HeineShephard.Curvature.mixedVolume_word
#print axioms HeineShephard.Curvature.coefficient_multinomial
#print axioms HeineShephard.Curvature.realizes_multinomial

/-! ## Local constancy of the cycle index -/

#print axioms TauCeti.Contour.Cycle.isLocallyConstant_windingNumber

/-! ## The signed states on p. 33 and both completeness claims on p. 3 -/

#print axioms HeineShephard.Arithmetic.General.polar_eq_of_breadth_eq
#print axioms HeineShephard.Arithmetic.General.MixedData.recover
#print axioms HeineShephard.Arithmetic.General.Printed.recover_support
#print axioms HeineShephard.Arithmetic.General.Printed.recover_both
#print axioms HeineShephard.Arithmetic.General.Printed.recover_realization
#print axioms HeineShephard.hilbert_and_rejection_complete
