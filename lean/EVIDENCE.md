# Lean verification record

## Paper revision of 2026-12-22

The public PDF links to [proof revision b72a0d1](https://github.com/XBW509/FHE-PRM-LPN/tree/b72a0d18e9355742a2648b79f371a493de61b0bb/lean). The manuscript update changes no Lean proof files. The following checks used Lean and Mathlib 4.33.1.

| Check | Observed result |
|---|---|
| Selective build | A clean build of `RMCompactHE.Paper` reused the pinned dependency cache and compiled all 21 local modules in its import closure. |
| Axiom audit | `CheckPaper.lean` checked 3,793 declarations, including 2,650 theorem declarations. All dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`. The count includes auxiliary and generated declarations. |
| Kernel replay | The module list matched the import closure. `leanchecker` returned exit code 0 for each of the 21 modules. |
| Scope | A separate file importing only `RMCompactHE.Paper` successfully referenced the 94 manifest declarations associated with 22 paper tags. For the remaining 12 tags this run checked the source mapping only. |
| Manuscript correspondence | All 34 tags matched 107 distinct manifest declarations. The 25 mathematical results comprise 14 direct matches, five variants and six partial results. |
| PDF destinations | The 49-page public PDF contains 51 declaration links in badges, four in the conclusion and one link to the conventions. All 55 declaration destinations matched their names and line numbers at the pinned revision. Submission mode emitted no repository links. |

The [correspondence table](CORRESPONDENCE.md) describes the assumptions, models and scope of each statement. The selective build checks correctness and conditional security. The full-library results below belong to the earlier revision.

## Earlier full-library verification

The checked proof sources are in commit `de1353fb08e485ae9d205bdf66d01b216bf9bcb2`. This builds on `01da9880ece3cba43545643595d2ffd41dbfa50a`. The manuscript baseline is `c0968a988c006f6b5d41bc0ac13716d8a76efe9d`. Both proof commits use Lean and Mathlib 4.33.1. A separate clean checkout shared the pinned dependency cache. The working project and the verification checkout both built successfully.

### What changed

| Label | Previous scope | New evidence |
|---|---|---|
| Proposition 6.3 | Partial | `prop_maj_deg_lb_paper` and `prop_maj_table_eventually` give the degree and the eventual table lower bound for every fixed linear width constant. |
| Proposition 6.4 | Partial | `prop_two_block_tables` covers all four table widths for any polynomial initial dimension. `two_block_internal_vars` covers the internal width, including odd exponents. |
| Algorithm 1 | Variant | `paperDec_on_encryption` and `paperDec_on_evaluation` identify the error probabilities of length-based decoding with the typed experiments for n₀ > n. |
| Theorem 7.2 | Partial | `thm_correctness_trace` exposes both inequalities through `badCircuitProb`. The trace includes both NAND refreshes and all wires. `traceLayers_forget` proves equality of the layer distributions after projection. |
| Theorem 7.3 | Variant | `thm_univ_closure_observed` and `leveledTranscriptGood_prob_not_le` refer to the actual internal matrices. `fullReuseView` reveals the fresh and converted ciphertexts together. The strategy may stop early. |

### Verification on 2026-12-22

| Check | Observed result |
|---|---|
| `lake build` | 3,217 jobs completed successfully. No Lean errors or warnings. |
| `lake env leanchecker RMCompactHE` | Exit code 0. |
| `lean checks/AllAxioms.lean` in the project environment | 4,502 declarations in 20 nonempty modules. Only `propext`, `Classical.choice`, and `Quot.sound` were allowed. |
| `#print axioms` | 99 manifest entries and 7 supporting declarations passed. |
| Source scan | No proof escape hatches matched the patterns in `scripts_check_no_sorry.sh`. |
| `python checks/check_correspondence.py` | All 34 paper tags and 99 declarations match the manifest and the source locations. The PDF source map contains 51 displayed names. |
| PDF inspection | All 51 source links in the 49-page PDF point to the checked proof revision and the recorded declaration lines. |
| `python checks/check_paper_bridges.py` | 816 table bound cases, 2,760 dispatch cases, and 2,048 combinations of trace flags. See [recorded counts](results/checks/paper_bridges.jsonl). |

The correspondence check verifies names, tags, and locations. The semantic scope of each proof is documented in [CORRESPONDENCE.md](CORRESPONDENCE.md). Of the 34 items, 18 match under the declared conventions, 9 remain variants, and 7 remain partial. The cryptographic assumptions enter as hypotheses. Kernel replay checks the formal statements and their proofs.
