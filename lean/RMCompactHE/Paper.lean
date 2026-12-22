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

end
end RMCompactHE.Paper
