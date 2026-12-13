import CriticalCounting

/-! Axiom audit: run `lake env lean Audit.lean`. Every theorem below must depend only on
`propext`, `Classical.choice`, `Quot.sound`. Output is recorded in `audit/axioms.txt`. -/

open CriticalCounting CriticalCounting.Integration CriticalCounting.Ising CriticalCounting.Fourier

-- Hard-core (§2, App. D)
#print axioms angF_yStar
#print axioms angF_mem_Ico
#print axioms gap_ineq
#print axioms angF_sq_sub_le
#print axioms isIndep_iff
#print axioms hcZ_rec
#print axioms cosh_sq_hcAngle
#print axioms tanh_sq_hcAngle
#print axioms hcZ_sdiff_eq
#print axioms hcAngle_eq_angF
#print axioms card_alive_nbrs_le
#print axioms hcZ_eq_prod_cosh_sq
#print axioms cosh_sq_hcAngle_eq
#print axioms pythag_of_min
#print axioms ridge_error
#print axioms wnorm_angF_clip_le
#print axioms backward_chain
#print axioms log_factor_lipschitz
#print axioms abs_log_prod_factors_sub_le
#print axioms hcZ_ratio_eq_delFactor
#print axioms abs_sqrt_quad_sub_le
-- Appendix A / B integration and ANOVA
#print axioms IsGreedy.norm_mean_sub_le
#print axioms IsGreedy.norm_mean_sub_le'
#print axioms greedySeq_norm_mean_sub_le
#print axioms qSeq_norm_mean_sub_le
#print axioms norm_sq_sum_le_of_inner_le
#print axioms abs_div_sub_div_le
#print axioms norm_div_sub_div_le
#print axioms abs_anova_le
#print axioms sum_anova
#print axioms abs_anovaTrunc_le
#print axioms anova_orthogonal
-- Ising (§1.1–1.2)
#print axioms WeightedMultigraph.Z_ofSimpleGraph
#print axioms WeightedMultigraph.Z_expand
#print axioms WeightedMultigraph.degree_expand_le
#print axioms Z_portExpansion
#print axioms degree_portExpansion_le
#print axioms exists_subcubic_expansion
#print axioms WeightedMultigraph.Z_eq_sum_isEven
#print axioms WeightedMultigraph.degIn_eq_zero_or_two
#print axioms WeightedMultigraph.ZPoly_eq_add_sum
#print axioms WeightedMultigraph.Z_induce_eq_add_sum
#print axioms WeightedMultigraph.polymersThrough_degIn
-- Appendix B, Boolean-cube Fourier part (the 2-CNF tail `BooleanTail` itself is only stated)
#print axioms walsh_inversion
#print axioms walsh_parseval
#print axioms retained_degree_pgf
#print axioms spectralMoment_restrict
#print axioms DecisionTree.coeff_zero_of_depth_lt
#print axioms tail_le_of_restriction_budget
#print axioms tail_le_of_treeDepthMoment
-- Appendix B: the Boolean width-two CNF exponential Walsh tail (constants 4, log(129/128))
#print axioms CriticalCounting.Fourier.Switch.twoCNF_exponential_Walsh_tail
-- Hard-core ALGORITHM (§2): conditional end-to-end correctness
#print axioms exists_ridge_minimizer
#print axioms RegressionRun.err_step
#print axioms RegressionRun.err_root_of_dead
#print axioms PortNumbering.gibbs
#print axioms PortNumbering.Yt_gibbs
#print axioms PortNumbering.runF_lt_card
#print axioms PortNumbering.truePush
#print axioms PortNumbering.trueGibbs
#print axioms PortNumbering.root_error
#print axioms PortNumbering.cosh_sq_root
#print axioms PortNumbering.hcZ_eq_hcEstimate_true
#print axioms abs_log_hcEstimate_sub_le
#print axioms hardcore_algorithm_correct
-- Non-vacuity: the hypotheses of the hard-core algorithm theorem are jointly satisfiable
#print axioms PortNumbering.rootRun_exists
#print axioms hardcore_hypotheses_consistent
-- Ising ALGORITHM (§1): conditional end-to-end correctness
#print axioms eval_one_eq_mul_tsum
#print axioms WeightedMultigraph.eval_ZPolyP
#print axioms WeightedMultigraph.coeff_ZPolyP_zero
#print axioms WeightedMultigraph.ZPolyP_mul_one_add_Bser
#print axioms WeightedMultigraph.ZPoly_one_eq_mul_tsum
#print axioms WeightedMultigraph.abs_tsum_sub_sum_le
#print axioms WeightedMultigraph.ZPoly_one_pos
#print axioms WeightedMultigraph.algorithm_correct
#print axioms WeightedMultigraph.algorithm_error_le_eps
#print axioms tail_le_of_le_K
#print axioms portExpansion_algorithm_correct
#print axioms portExpansion_algorithm_eps
#print axioms WeightedMultigraph.ZPoly_one_le
#print axioms WeightedMultigraph.ZPoly_one_ge_of_flips
#print axioms portExpansion_ratio_le
#print axioms portExpansion_ratio_ge
#print axioms portExpansion_ratioLB
#print axioms portExpansion_algorithm_eps_of_coeffTail

-- Wave 2: Ising (2) and (3); hard-core product/clipping estimates, seed records, bridge.
#print axioms CriticalCounting.Ising.portExpansion_coeffTail
#print axioms CriticalCounting.Ising.portExpansion_algorithm_eps_of_oracle
#print axioms CriticalCounting.Ising.Proposal.coeffTail_expand
#print axioms CriticalCounting.Ising.Proposal.sum_trees_le
#print axioms CriticalCounting.Ising.WeightedMultigraph.coeff_succ_Bser_eq_sum_treesD
#print axioms CriticalCounting.Ising.WeightedMultigraph.rword_inj
#print axioms CriticalCounting.Ising.WeightedMultigraph.rword_decode
#print axioms CriticalCounting.Ising.WalkNorm.walkNorm
#print axioms CriticalCounting.Ising.WalkNorm.rR_le
#print axioms CriticalCounting.Ising.WalkNorm.portExpansion_walkNorm
#print axioms CriticalCounting.Product.product_estimate
#print axioms CriticalCounting.Product.clip_estimate
#print axioms CriticalCounting.Product.StepInputs.nonlin_step
#print axioms CriticalCounting.Product.nonlin_of_inputs
#print axioms CriticalCounting.Product.nonlin_of_inputs_order
#print axioms CriticalCounting.Product.stepInputs_nonempty
#print axioms CriticalCounting.Seeds.seed_path_law
#print axioms CriticalCounting.PortNumbering.seed_nomPath_law
#print axioms CriticalCounting.PortNumbering.forecastEstimate_of_card_le
#print axioms CriticalCounting.PortNumbering.seedPush
#print axioms CriticalCounting.PortNumbering.seedGibbs
#print axioms CriticalCounting.PortNumbering.seed_push_field
#print axioms CriticalCounting.PortNumbering.seedTarget_push
#print axioms CriticalCounting.PortNumbering.seedTarget_forecast_norm
#print axioms CriticalCounting.PortNumbering.regressionOfSeedTargets

-- Contributed through the Dot helper handoffs (rechecked and rebuilt here).
#print axioms CriticalCounting.Ising.WalkNorm.Loss.loss_propagation
#print axioms CriticalCounting.Ising.WalkNorm.Loss.stepMass_ball
#print axioms CriticalCounting.Ising.WalkNorm.Loss.stepMass_lipschitz
#print axioms CriticalCounting.Ising.TapeBridge.reps_le_of_shapes
#print axioms CriticalCounting.Ising.portExpansion_algorithm_eps_of_tapes
#print axioms CriticalCounting.PortNumbering.seed_eq_default_zero
#print axioms CriticalCounting.PortNumbering.seedRootError
#print axioms CriticalCounting.PortNumbering.seedRootEvalError
#print axioms CriticalCounting.PortNumbering.seedProjection_l2
#print axioms CriticalCounting.PortNumbering.seedForecast_angle
#print axioms CriticalCounting.PortNumbering.seedForecast_readout
#print axioms CriticalCounting.Product.guardedMerge_correct
#print axioms CriticalCounting.Product.pattern_budget
#print axioms CriticalCounting.Residual.hcZ_map
#print axioms CriticalCounting.Residual.angle
#print axioms CriticalCounting.Residual.forecast
#print axioms CriticalCounting.Residual.algorithm_correct
#print axioms CriticalCounting.Ising.AncestorMask.stack_iff
#print axioms CriticalCounting.Ising.AncestorMask.mem_trees_iff
#print axioms CriticalCounting.Ising.AncestorMask.prod_eq_tree_indicator
#print axioms CriticalCounting.Triangular.diff_mul
#print axioms CriticalCounting.Triangular.backward_forward
#print axioms CriticalCounting.Triangular.forward_backward
#print axioms CriticalCounting.Triangular.plus_conjugate
#print axioms CriticalCounting.Triangular.plus_mul
#print axioms CriticalCounting.Triangular.plus_truncated
#print axioms CriticalCounting.Triangular.weight_ratio
#print axioms CriticalCounting.Triangular.both_stacks
#print axioms CriticalCounting.Triangular.derivative_stacks
#print axioms CriticalCounting.Triangular.factor_adjoint
#print axioms CriticalCounting.AngularLoss.slope_gap
#print axioms CriticalCounting.AngularLoss.slope_deviation_max
#print axioms CriticalCounting.AngularLoss.slope_mean_drift
#print axioms CriticalCounting.AngularLoss.neutral_drift
#print axioms CriticalCounting.PortNumbering.stAngle_decay
#print axioms CriticalCounting.PortNumbering.angle_first_failure
#print axioms CriticalCounting.Ising.PlaneShape.code_injective
#print axioms CriticalCounting.Ising.PlaneShape.card_layer_le
#print axioms CriticalCounting.Ising.PlaneShape.coeff_by_shape
#print axioms CriticalCounting.Ising.Proposal.Batch.first_moment
#print axioms CriticalCounting.Ising.Proposal.Batch.second_moment
#print axioms CriticalCounting.Ising.Proposal.Batch.state_card
#print axioms CriticalCounting.Ising.Proposal.Batch.omitted_exp
#print axioms CriticalCounting.Ising.WalkNorm.RetainedBudget.absorbed
#print axioms CriticalCounting.Ising.WalkNorm.RetainedBudget.target_bias
#print axioms CriticalCounting.Integration.TapeInt.run_eq
#print axioms CriticalCounting.Integration.TapeInt.score_bits
#print axioms CriticalCounting.AngularLoss.Warm.warm_moment
#print axioms CriticalCounting.AngularLoss.Warm.power_concave
#print axioms CriticalCounting.Triangular.row_recur
#print axioms CriticalCounting.Triangular.StableFamily.majorize
#print axioms CriticalCounting.Triangular.scoped_envelope
#print axioms CriticalCounting.Ising.Spine.Cut.eval_Q
#print axioms CriticalCounting.Ising.Spine.Cut.eval_N
#print axioms CriticalCounting.Ising.Spine.Cut.gram_split
#print axioms CriticalCounting.Ising.Spine.Cut.replace_both
#print axioms CriticalCounting.Ising.Spine.Cut.abs_N_le_Q
