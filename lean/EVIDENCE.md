# Lean verification record

The checked proof sources are in commit `9da87953a87e9669b822948850be8c6ee917e3b7` (building on `b72a0d18e9355742a2648b79f371a493de61b0bb` and `de1353fb08e485ae9d205bdf66d01b216bf9bcb2`). The manuscript baseline is `c0968a988c006f6b5d41bc0ac13716d8a76efe9d`. All proof commits use Lean and Mathlib 4.33.1. A separate clean checkout shared the pinned dependency cache. The working project and the verification checkout both built successfully.

## What changed

| Label | Previous scope | New evidence |
|---|---|---|
| Proposition 6.3 | Partial | `prop_maj_deg_lb_paper` and `prop_maj_table_eventually` give the degree and the eventual table lower bound for every fixed linear width constant. |
| Proposition 6.4 | Partial | `prop_two_block_tables` covers all four table widths for any polynomial initial dimension. `two_block_internal_vars` covers the internal width, including odd exponents. |
| Algorithm 1 | Variant | `paperDec_on_encryption` and `paperDec_on_evaluation` identify the error probabilities of length-based decoding with the typed experiments for n₀ > n. |
| Theorem 7.2 | Partial | `thm_correctness_trace` exposes both inequalities through `badCircuitProb`. The trace includes both NAND refreshes and all wires. `traceLayers_forget` proves equality of the layer distributions after projection. |
| Theorem 7.3 | Variant | `thm_univ_closure_observed` and `leveledTranscriptGood_prob_not_le` refer to the actual internal matrices. `fullReuseView` reveals the fresh and converted ciphertexts together. The strategy may stop early. |

## Verification on 2026-12-22

| Check | Observed result |
|---|---|
| `lake build` | 3,226 jobs completed successfully. No Lean errors or warnings. |
| `lake env leanchecker --fresh RMCompactHE` & `bash check-paper.sh` | Exit code 0 (4,355 declarations / 3,115 theorems across 21 paper modules, plus all remaining research and audit modules). |
| `lean checks/AllAxioms.lean` in the project environment | 5,677 declarations in 27 nonempty modules. Only `propext`, `Classical.choice`, and `Quot.sound` were allowed. |
| `RMCompactHE/AxiomAudit.lean` | 159 audited declarations and 5 concrete `ConcreteAlgCircuitModel` instantiations (164 `example` checks) passed. |
| Source scan | No proof escape hatches matched the patterns in `scripts_check_no_sorry.sh`. |
| `python checks/check_correspondence.py` | All 34 paper tags and 159 declarations match the manifest and the source locations. The PDF source map contains 51 displayed names. |
| PDF inspection | All 51 source links in the PDF point to `9da87953a87e9669b822948850be8c6ee917e3b7` and the recorded declaration lines. |
| `python checks/check_paper_bridges.py` | 816 table bound cases, 2,760 dispatch cases, and 2,048 combinations of trace flags. See [recorded counts](results/checks/paper_bridges.jsonl). |

The correspondence check verifies names, tags, and locations. The semantic scope of each proof is documented in [CORRESPONDENCE.md](CORRESPONDENCE.md). Of the 34 items, 18 match under the declared conventions, 9 remain variants, and 7 remain partial. The cryptographic assumptions enter as hypotheses. Kernel replay checks the formal statements and their proofs.
