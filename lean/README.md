# `RMCompactHE`: Lean 4 Formalization of *Fully Homomorphic Encryption from Product Reed–Muller LPN*

This directory contains the machine-checked Lean 4 formalization accompanying the paper *Fully Homomorphic Encryption from Product Reed–Muller LPN*.

- **Toolchain:** `leanprover/lean4:v4.33.1` (`lean-toolchain`)
- **Mathlib:** `v4.33.1` (`lakefile.toml`)
- **Scope:** Covers **34 labelled items** across Sections 1 and 3–7 of the manuscript (Informal Theorems 1–4, Algorithms 1–2, and 28 numbered definitions, assumptions, lemmas, propositions, theorems, remarks, and corollaries), with manuscript tags for **13** direct (`plain`), **11** interface/assumption/model (`variant`), and **10** specified-part (`partial`) items. Running costs are modeled via declared algebraic cost functions, and quantum circuit semantics remain external to Lean.
- **Full-library verification criteria**
  - `lake build` compiles with **0 errors and 0 warnings**.
  - `./scripts_check_no_sorry.sh` confirms **0** `sorry`, **0** `admit`, **0** user-added `axiom`, **0** `native_decide`, **0** same-line `: Prop := True` stub definitions, and **0** bare `import Mathlib`.
  - `#print axioms` and `Lean.collectAxioms` across all compiled modules confirm that every Lean declaration depends solely on `{propext, Classical.choice, Quot.sound}`.
  - `lake env leanchecker RMCompactHE` performs Lean kernel replay across all compiled `.olean` artifacts with exit code `0`.

See [`CORRESPONDENCE.md`](CORRESPONDENCE.md) for the complete item-by-item mapping between paper labels, Lean declaration names, source locations, tag classifications (`plain`, `variant`, `partial`), and modelling conventions.

---

## Checking correctness and conditional security separately

From this directory, with the pinned dependencies available, run

```bash
./check-paper.sh --clean
```

This builds [RMCompactHE.Paper](RMCompactHE/Paper.lean) in a new directory under `.lake`, reusing the dependency cache. The script copies the selected Lean files byte for byte. It runs [CheckPaper.lean](CheckPaper.lean) on every local declaration, compares the imported modules with the replay list, and runs the Lean kernel checker on one module at a time to limit peak memory. It fails on missing modules, build errors, replay failures, or any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The working directory and log of the axiom check remain under `.lake` for inspection.

Run `./check-paper.sh` for an incremental check in this checkout. To use the theorems in another Lean file, write `import RMCompactHE.Paper`. The target excludes the separate cryptanalysis and key-recovery modules. The full library also imports this target.

The security conclusions are conditional on the stated assumptions and `CompModel`. The checker verifies the implications. It does not establish the assumptions, a quantum implementation of the model, or the running time of a particular implementation. See the [paper correspondence](CORRESPONDENCE.md#correctness-and-security-refinements) for the precise scope.

## Reproducing the Build and Verification

```bash
# 1. Fetch prebuilt Mathlib v4.33.1 oleans (if building from a fresh clone)
lake exe cache get

# 2. Build the entire RMCompactHE library (including RMCompactHE.AxiomAudit)
lake build

# 3. Run the zero-escape-hatch source check
./scripts_check_no_sorry.sh

# 4. Run Lean kernel replay using leanchecker
lake env leanchecker RMCompactHE

# 5. Exhaustive foundational-axiom audit across all compiled first-party modules
lake env lean --stdin <<'LEAN'
import Lean
import RMCompactHE

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allow : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modIdxs : Array ModuleIdx := #[]
  for idx in [:env.header.moduleNames.size] do
    if (`RMCompactHE).isPrefixOf env.header.moduleNames[idx]! then
      modIdxs := modIdxs.push idx
  let mut totalConsts := 0
  let mut totalThms := 0
  for (c, info) in env.constants.toList do
    if let some midx := env.getModuleIdxFor? c then
      if modIdxs.contains midx then
        totalConsts := totalConsts + 1
        if let .thmInfo _ := info then totalThms := totalThms + 1
        let extra := (← collectAxioms c).filter (!allow.contains ·)
        if !extra.isEmpty then throwError s!"Disallowed axioms on {c}: {extra}"
  IO.println s!"Verified {totalConsts} constants ({totalThms} theorems) across {modIdxs.size} modules: 0 disallowed axioms."

#print axioms RMCompactHE.ithm_reductions
#print axioms RMCompactHE.ithm_cryptanalysis
#print axioms RMCompactHE.ithm_lhe
#print axioms RMCompactHE.ithm_fhe
#print axioms RMCompactHE.not_admissible_fullParity_of_small_time
#print axioms RMCompactHE.thm_search_to_decision
#print axioms RMCompactHE.thm_top_linear_bound
#print axioms RMCompactHE.prop_wallace_boot
#print axioms RMCompactHE.thm_correctness_paper
#print axioms RMCompactHE.thm_univ_closure_paper
#print axioms RMCompactHE.UniversalClosure.leveled
#print axioms RMCompactHE.thm_ind_cpa
#print axioms RMCompactHE.cor_fhe_cpa
#print axioms RMCompactHE.cor_fhe_cpa_part_a_error
#print axioms RMCompactHE.freshEncryptValid_sharp
#print axioms RMCompactHE.cor_fhe_cpa_part_b2_entry
#print axioms RMCompactHE.cor_fhe_cpa_part_b2_entry_bigO
#print axioms RMCompactHE.cor_fhe_cpa_part_b2_entry_negligible
LEAN
```

*(Note: on Windows PowerShell, pass a UTF-8 no-BOM `.lean` file containing the commands above to `lake env lean <file>.lean` rather than piping a BOM-prefixed stream into `--stdin`, and ensure `git` is on `PATH` when invoking `lake env`.)*

---

## Module Architecture

| Module | Lines | Paper Section & Contents |
|---|---:|---|
| `RMCompactHE/Prob.lean` | 1,001 | Discrete probability monad `FinDist`, expectations, Bernoulli laws, Hoeffding/Chernoff bounds, and time-graded `Distinguisher` advantage calculus. |
| `RMCompactHE/ReedMuller.lean` | 1,233 | Multilinear Boolean polynomial ring `BoolPoly m`, Möbius ANF inversion, `RM(D, m)`, `M(D, m)`, dual `(2^{D+1}-1)`-wise evaluation independence, and `ExtForm D m`. |
| `RMCompactHE/Prelim.lean` | 1,753 | **Section 3:** Lucas majority identity (`lem_lucas_maj`), Vandermonde `k`-wise independent coordinate sampling (`lem_vandermonde`), circuit padding (`padToDepth`), `BitEncoding`, `CompModel`, inductive concrete circuit-and-affine model and parity separation (`ConcreteAlgCircuitModel`, `not_admissible_fullParity_of_small_time`), binary LPN definitions and assumption (`SLPN`, `DLPNReal`, `SubexpLowNoiseLPNAssumption`), and HE/FHE specifications (`LeveledHESpec`, `RelaxedLeveledHESpec`, `MultiHopFHESpec`). |
| `RMCompactHE/SchemeDefs.lean` | 568 | Shared probability laws and the assumptions used by the encryption proofs. |
| `RMCompactHE/HardnessDefs.lean` | 3,141 | **Section 4.1–4.3** covers Hamming-ball injectivity (`lem_triangular_lattice`), `CompModel`-preserving column hybrid (`lem_column`), classical and randomized bounded evaluation queries (`thm_eval_query`, `thm_eval_query_rand`), and low-degree isomorphism (`cor_low_deg_lpn`). |
| `RMCompactHE/SearchToDecision.lean` | 2,133 | **Section 4.2:** Zero-`1/M`-loss `2 × 2` codeword-mix predictor, pairwise-independent Goldreich–Levin list decoding, and worst-case search-to-decision reduction (`thm_search_to_decision`). |
| `RMCompactHE/Hardness.lean` | 109 | **Section 1 & 4 aggregator:** Bundles Informal Theorem 1 (`ithm_reductions`). |
| `RMCompactHE/LinearTests.lean` | 4,747 | **Section 5.1:** Exponential top-degree linear-test bias bound and adaptive multi-column query bound (`thm_top_linear_bound`); point-evaluation, subcube/sunflower linear tests, and degree-`L_sum d*` annihilator-syzygy bounds (`prop_zero_slice`). |
| `RMCompactHE/AlgebraicAttacks.lean` | 4,106 | **Section 5.2–5.3:** Low-degree noise and odd-`d*` catalecticant right-kernel secret recovery (`thm_flattening`); characteristic-two divided-power `γ_{L_sum+1}` annihilation, `DPRMLPN` distinguisher, and exact degree-`L_sum` optimality (`thm_pfaffian_lpn`). |
| `RMCompactHE/Cryptanalysis.lean` | 142 | **Section 1 & 5 aggregator:** Bundles Informal Theorem 2 (`ithm_cryptanalysis`). |
| `RMCompactHE/Construction.lean` | 3,180 | **Section 6.1–6.4:** Repetition-code invariant, sparse-LPN encryption, majority decryption, key-switching tables, refresh/XOR exact degree (`prop_xor_deg`), shared-randomness NAND degree (`lem_pigeonhole_deg`), uniform-randomness degree lower bound (`prop_maj_deg_lb`), exact degree-`2` two-block one-hot encoding (`prop_two_block`), Algorithms 1–2 (`leveledKeyGen`, `leveledEval`, `cyclicEvalHop`), and `CircPRMAssumption1`. |
| `RMCompactHE/WallaceBoot.lean` | 2,306 | **Section 6.4:** Explicit `O(log n)`-depth carry-save + Kogge–Stone homomorphic decryption circuit (`prop_wallace_boot`, `decryptionCircuit`), `mkBootFHEScheme`, `bootEvalHop`, and `CircPRMAssumption2`. |
| `RMCompactHE/Correctness.lean` | 6,165 | **Section 7.1** covers both bounds through ℬ_C (`thm_correctness_paper`), closure on the sampled transcripts and adaptive correctness with raw and converted inputs (`thm_univ_closure_paper`, `UniversalClosure.leveled`), and the sharper fresh tail (`freshEncryptValid_sharp`). |
| `RMCompactHE/IndCpa.lean` | 4,150 | **Section 7.1–7.2:** `GL_{n₀}(𝔽₂)` density `c_GL(n₀) > 0.288`, ACPS normal-form `DLPN` reduction, straight-line `CompModel`-preserving IND-CPA hybrid reductions (`thm_ind_cpa`), and non-affinity / Brakerski remark (`rem_brakerski`). |
| `RMCompactHE/KeyCascade.lean` | 1,489 | **Section 7.2:** Zero-ciphertext restriction to `DPRMLPN`/`SPRMLPN` and input-key recovery from one output column (`prop_key_cascade`). |
| `RMCompactHE/Security.lean` | 8,417 | **Section 1 & 7.2:** Concrete `GaloisField 2 a` instantiation (`c_ind = 8`), binomial entropy and moment bounds, exact per-level and full encoded evaluation-key bounds, polynomial-dimension (`d₀ ∈ {4, 8}`) and complexity-leveraged regimes (`cor_fhe_cpa`, `cor_fhe_cpa_part_a`, `cor_fhe_cpa_part_b1`, `cor_fhe_cpa_part_b2`), explicit circuit and entry bounds (`cor_fhe_cpa_part_a_error`, `cor_fhe_cpa_part_b2_entry`, `cor_fhe_cpa_part_b2_entry_bigO`, `cor_fhe_cpa_part_b2_entry_negligible`), and Informal Theorems 3 & 4 (`ithm_lhe`, `ithm_fhe`). |
| `RMCompactHE/Paper.lean` | 55 | Selective correctness and security imports and compile-time checks. |
| `RMCompactHE/Sizes.lean` | 164 | Exact key lengths, decryption depths and the sparse carry-save gate count. |
| `RMCompactHE/Observed.lean` | 241 | Multi-hop strategies with raw and converted observations, including randomized strategies. |
| `RMCompactHE/LeveledReuse.lean` | 193 | Joint failure bounds across adaptive leveled calls under one key. |
| `RMCompactHE/TableGrowth.lean` | 256 | Calibrated random-bit counts and general asymptotic bounds for Propositions 6.3 and 6.4. |
| `RMCompactHE/Sampling.lean` | 171 | Dyadic instantiation of Corollary 7.6(a), fair-coin laws and decryption by length. |
| `RMCompactHE/Learning.lean` | 224 | Distribution-free weak learning for the fresh-decryption family in the stated model. |
| `RMCompactHE/AxiomAudit.lean` | 113 | Compile-time manifest for the full library, including concrete model instantiations. |
