/-
  RMCompactHE/AxiomAudit.lean
  Compile-time manifest verifying that every headline definition, construction,
  lemma, proposition, theorem, and corollary across Sections 1 and 3–7 is
  present and type-checked in the `RMCompactHE` namespace.
-/
import RMCompactHE.Hardness
import RMCompactHE.Cryptanalysis
import RMCompactHE.KeyCascade
import RMCompactHE.Paper

noncomputable section

namespace RMCompactHE.Audit

-- Section 1 (Informal Theorems 1–4 and concrete circuit-model instantiations)
example := @RMCompactHE.ithm_reductions
example := @RMCompactHE.ithm_reductions_full
example := @RMCompactHE.ithm_cryptanalysis
example := @RMCompactHE.ithm_cryptanalysis_regimes
example := @RMCompactHE.ithm_lhe
example := @RMCompactHE.ithm_lhe_joint
example := @RMCompactHE.RandomizedLeveledReuse
example := @RMCompactHE.ithm_lhe_full
example := @RMCompactHE.ithm_fhe
example := @RMCompactHE.ithm_fhe_full
example := RMCompactHE.ithm_lhe RMCompactHE.ConcreteAlgCircuitModel
example := RMCompactHE.ithm_fhe RMCompactHE.ConcreteAlgCircuitModel
example := RMCompactHE.ithm_lhe_full RMCompactHE.ConcreteAlgCircuitModel (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num)
example := RMCompactHE.ithm_fhe_full RMCompactHE.ConcreteAlgCircuitModel (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num)

-- Section 3 (Preliminaries: Lemmas 3.1–3.2, Definitions 3.3 & 3.5, Assumption 3.4, adversary model)
example := @RMCompactHE.lem_lucas_maj
example := @RMCompactHE.rm_min_dist_exact
example := @RMCompactHE.rm_dual_code_iff
example := @RMCompactHE.lem_vandermonde
example := @RMCompactHE.SLPN
example := @RMCompactHE.DLPNReal
example := @RMCompactHE.DLPNUnif
example := @RMCompactHE.NormalFormDLPNReal
example := @RMCompactHE.MultiColDLPNReal
example := @RMCompactHE.MultiColDLPNUnif
example := @RMCompactHE.CompModel
example := @RMCompactHE.ConcreteAlgCircuitModel
example := @RMCompactHE.not_admissible_fullParity_of_small_time
example := @RMCompactHE.SubexpLowNoiseLPNAssumption
example := @RMCompactHE.LeveledHEScheme
example := @RMCompactHE.LeveledHESpec
example := @RMCompactHE.leveledHESpec_pad_and_circuitEvalTime
example := @RMCompactHE.RelaxedLeveledHESpec
example := @RMCompactHE.relaxedLeveledHESpec_pad_and_actualEvk
example := @RMCompactHE.isLinear_padToDepth
example := @RMCompactHE.linearLeveledHESpec_pad_and_circuitEvalTime
example := @RMCompactHE.MultiHopFHEScheme
example := @RMCompactHE.MultiHopFHESpec
example := @RMCompactHE.multiHopFHESpec_circuitEvalTime

-- Section 4 (Product Reed–Muller LPN: Definition 4.1, Assumption 4.2, Items 4.3–4.7)
example := @RMCompactHE.ERM
example := @RMCompactHE.ermRate
example := @RMCompactHE.erm_marginal_ber
example := @RMCompactHE.erm_top_degree_support
example := @RMCompactHE.ermRate_lt_quarter_of_eight_mul
example := @RMCompactHE.ermRate_calib_mem_interval
example := @RMCompactHE.SPRMLPN
example := @RMCompactHE.DPRMLPNReal
example := @RMCompactHE.DPRMLPNUnif
example := @RMCompactHE.QuasiPolyPRMLPNAssumption
example := @RMCompactHE.prmLambdaReal_branches
example := @RMCompactHE.quasiPolyPRMLPNAssumption_iff_real
example := @RMCompactHE.lem_triangular_lattice
example := @RMCompactHE.thm_search_to_decision
example := @RMCompactHE.glDim_list_bound
example := @RMCompactHE.isAffineBitKernel_buildPredChall
example := @RMCompactHE.lem_column
example := @RMCompactHE.thm_eval_query
example := @RMCompactHE.thm_eval_query_rand
example := @RMCompactHE.cor_low_deg_lpn

-- Section 5 (Cryptanalysis: Theorems 5.1, 5.3, 5.4 and Proposition 5.2)
example := @RMCompactHE.thm_top_linear_bound
example := @RMCompactHE.topLinExponent
example := @RMCompactHE.topBiasMax_le_two_rpow_neg_topLinExponent
example := @RMCompactHE.thm_top_linear_asymptotic
example := @RMCompactHE.prop_zero_slice
example := @RMCompactHE.thm_flattening
example := @RMCompactHE.thm_flattening_regimes
example := @RMCompactHE.thm_pfaffian_lpn
example := @RMCompactHE.thm_pfaffian_regime

-- Section 6 (Construction: Items 6.1–6.6 and Algorithms 1–2)
example := @RMCompactHE.prop_xor_deg
example := @RMCompactHE.lem_pigeonhole_deg
example := @RMCompactHE.prop_maj_deg_lb
example := @RMCompactHE.prop_maj_table_bound
example := @RMCompactHE.prop_maj_deg_lb_paper
example := @RMCompactHE.prop_maj_table_eventually
example := @RMCompactHE.prop_binary_tables
example := @RMCompactHE.prop_two_block
example := @RMCompactHE.eval_twoBlockXorPoly
example := @RMCompactHE.eval_twoBlockNandPoly
example := @RMCompactHE.two_block_index_width
example := @RMCompactHE.two_block_internal_vars
example := @RMCompactHE.prop_two_block_size
example := @RMCompactHE.prop_two_block_tables
example := @RMCompactHE.paperKeyGen
example := @RMCompactHE.paperEnc
example := @RMCompactHE.paperDec
example := @RMCompactHE.paperDec_on_encryption
example := @RMCompactHE.paperDec_on_evaluation
example := @RMCompactHE.paper_algorithm_one
example := @RMCompactHE.leveledKeyGen
example := @RMCompactHE.encDist
example := @RMCompactHE.decWithKey
example := @RMCompactHE.mkLeveledHEScheme
example := @RMCompactHE.binCorCfgFamily
example := @RMCompactHE.twoBCorCfgFamilyOf
example := @RMCompactHE.twoBCorCfgFamily
example := @RMCompactHE.evalRef
example := @RMCompactHE.evalXOR
example := @RMCompactHE.evalNAND
example := @RMCompactHE.leveledEval
example := @RMCompactHE.cyclicEvalHop
example := @RMCompactHE.prop_wallace_boot
example := @RMCompactHE.decryptionCircuit
example := @RMCompactHE.bootDepth
example := @RMCompactHE.mkBootFHEScheme
example := @RMCompactHE.bootEvalHop
example := @RMCompactHE.balancedXorTree
example := @RMCompactHE.compileLinearForm
example := @RMCompactHE.compileLinearForm_spec
example := @RMCompactHE.prmHMask_mul_le_two_pow
example := @RMCompactHE.CircPRMAssumption1
example := @RMCompactHE.CircPRMAssumption1Paper
example := @RMCompactHE.circPRMAssumption1_imp_paper
example := @RMCompactHE.CircPRMAssumption2
example := @RMCompactHE.CircPRMAssumption2Paper
example := @RMCompactHE.circPRMAssumption2_imp_paper

-- Section 7 (Correctness, IND-CPA Security, Key Cascade, Asymptotic Regimes: Items 7.1–7.6)
example := @RMCompactHE.rem_brakerski
example := @RMCompactHE.rem_brakerski_fhe
example := @RMCompactHE.rem_brakerski_learning
example := @RMCompactHE.no_pac_circuit
example := @RMCompactHE.no_weak_learner_eval
example := @RMCompactHE.no_pac_circuit_eval
example := @RMCompactHE.no_weak_learner_relaxed
example := @RMCompactHE.no_pac_circuit_relaxed
example := @RMCompactHE.no_weak_learner_fhe
example := @RMCompactHE.no_pac_circuit_fhe
example := @RMCompactHE.no_weak_learner_paperDec
example := @RMCompactHE.no_pac_circuit_paperDec
example := @RMCompactHE.rem_brakerski_learning_full
example := @RMCompactHE.thm_correctness
example := @RMCompactHE.thm_correctness_paper
example := @RMCompactHE.traceGate_forget
example := @RMCompactHE.traceStep_forget
example := @RMCompactHE.traceLayers_forget
example := @RMCompactHE.badCircuitProb
example := @RMCompactHE.thm_correctness_trace
example := @RMCompactHE.cyclicFHEKeyGenTranscript_forget
example := @RMCompactHE.bootFHEKeyGenTranscript_forget
example := @RMCompactHE.leveledKeyGenTranscript_forget
example := @RMCompactHE.execReuseView
example := @RMCompactHE.fullReuseView
example := @RMCompactHE.thm_univ_closure_observed
example := @RMCompactHE.leveledTranscriptGood_prob_not_le
example := @RMCompactHE.thm_univ_closure
example := @RMCompactHE.thm_univ_closure_paper
example := @RMCompactHE.UniversalClosure.leveled
example := @RMCompactHE.leveledKeyGood_prob_not_le
example := @RMCompactHE.leveledEval_prob_of_leveledKeyGood
example := @RMCompactHE.thm_ind_cpa
example := @RMCompactHE.prop_key_cascade
example := @RMCompactHE.prop_key_cascade_log_queries
example := @RMCompactHE.cor_fhe_cpa
example := @RMCompactHE.cor_fhe_cpa_part_a
example := @RMCompactHE.cor_fhe_cpa_part_a_theta
example := @RMCompactHE.cor_fhe_cpa_part_a_paper
example := @RMCompactHE.cor_fhe_cpa_part_a_error
example := @RMCompactHE.cor_fhe_cpa_part_b1
example := @RMCompactHE.cor_fhe_cpa_part_b2
example := @RMCompactHE.cor_fhe_cpa_part_b2_lookup_bounds
example := @RMCompactHE.partB_lambda_growth
example := @RMCompactHE.cor_fhe_cpa_fhe_paper_domain
example := @RMCompactHE.freshEncryptValid_sharp
example := @RMCompactHE.cor_fhe_cpa_part_b2_entry
example := @RMCompactHE.cor_fhe_cpa_part_b2_entry_bigO
example := @RMCompactHE.cor_fhe_cpa_part_b2_entry_negligible
example := RMCompactHE.cor_fhe_cpa RMCompactHE.ConcreteAlgCircuitModel

end RMCompactHE.Audit
