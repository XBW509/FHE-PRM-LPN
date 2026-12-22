import RMCompactHE.PaperTables
import RMCompactHE.PaperAlgorithm
import RMCompactHE.Sizes
import RMCompactHE.Observed
import RMCompactHE.LeveledReuse
import RMCompactHE.TableGrowth
import RMCompactHE.Sampling
import RMCompactHE.Learning

/-! # Correctness and conditional security of the paper's constructions

This target includes the original scheme proofs and their paper-facing refinements.
The assumptions enter through SchemeDefs. The separate research modules are
unnecessary for this target.
-/

namespace RMCompactHE.Paper
noncomputable section

example := @binary_seed_bounds
example := @prop_maj_growth_of_success
example := @prop_two_block_growth
example := @prop_two_block_widths
example := @two_block_evaluated_width
example := @prop_wallace_boot
example := @Sizes.basicSizes
example := @Sizes.actualKeys
example := @Sizes.linearKeySize
example := @Sizes.fourDepths
example := @Sizes.sparse_subtotal
example := @paper_algorithm_one
example := @prop_maj_deg_lb_paper
example := @prop_two_block_tables
example := @thm_correctness_trace
example := @thm_univ_closure_observed
example := @leveledTranscriptGood_prob_not_le
example := @thm_correctness_paper
example := @thm_univ_closure_paper
example := @thm_ind_cpa
example := @cor_fhe_cpa
example := @cor_fhe_cpa_part_a_error
example := @cor_fhe_cpa_part_b2_entry_negligible

example := @Observed.liftObservation
example := @Observed.observedBranches
example := @Observed.randomized
example := @Observed.entryExperiment
example := @leveledRun_joint
example := @ithm_lhe_joint
example := @Learning.rem_brakerski_learning

example := @dyadicDim_bounds
example := @cor_fhe_cpa_part_a_dyadic
example := @cor_fhe_cpa_part_a_dyadic_error
example := @dyadic_coin_bounds
example := @dyadic_dec
example := @sampleNoiseBit_law
example := @dyadic_pk_law
example := @dyadic_enc_law
example := @decByLength_correct

example := @rm_min_dist_exact
example := @rm_dual_code_iff
example := @relaxedLeveledHESpec_pad_and_actualEvk
example := @erm_top_degree_support
example := @ermRate_lt_quarter_of_eight_mul
example := @ermRate_calib_mem_interval
example := @prmLambdaReal_branches
example := @quasiPolyPRMLPNAssumption_iff_real
example := @eval_twoBlockXorPoly
example := @eval_twoBlockNandPoly
example := @prmHMask_mul_le_two_pow
example := @CircPRMAssumption1Paper
example := @circPRMAssumption1_imp_paper
example := @CircPRMAssumption2Paper
example := @circPRMAssumption2_imp_paper
example := @prop_binary_tables
example := @rem_brakerski_fhe
example := @Learning.no_pac_circuit
example := @Learning.no_weak_learner_eval
example := @Learning.no_pac_circuit_eval
example := @Learning.no_weak_learner_relaxed
example := @Learning.no_pac_circuit_relaxed
example := @Learning.no_weak_learner_fhe
example := @Learning.no_pac_circuit_fhe
example := @Learning.no_weak_learner_paperDec
example := @Learning.no_pac_circuit_paperDec
example := @Learning.rem_brakerski_learning_full
example := @isLinear_padToDepth
example := @linearLeveledHESpec_pad_and_circuitEvalTime
example := @balancedXorTree
example := @compileLinearForm
example := @compileLinearForm_spec
example := @cor_fhe_cpa_part_a_theta
example := @cor_fhe_cpa_part_a_paper
example := @cor_fhe_cpa_part_b2_lookup_bounds
example := @partB_lambda_growth
example := @cor_fhe_cpa_fhe_paper_domain
example := @RandomizedLeveledReuse
example := @ithm_lhe_full
example := @ithm_fhe_full

end
end RMCompactHE.Paper
