# Fully Homomorphic Encryption from Product Reed–Muller LPN

**Binwu Xiang · Sihang Pu · Hongrui Cui · Songyu Wu**

[Paper (PDF)](main.pdf) · [Current abstract](abstract.tex) · [Lean 4 project](lean/README.md) · [Paper-to-Lean correspondence](lean/CORRESPONDENCE.md) · [Verification record](lean/EVIDENCE.md)

We study public-key homomorphic encryption over bits with a classical evaluator. Fresh encryption relies on a low-noise binary variant of Learning Parity with Noise (LPN). Key switching relies on Product Reed–Muller LPN (PRM-LPN).

- **Leveled encryption** supports Boolean circuits up to a chosen polynomial depth without a circular security assumption.
- **Multi-hop fully homomorphic encryption** lets the evaluator reuse its outputs as inputs to subsequent computations. The two constructions use alternating keys or bootstrapping, each under a corresponding circular security assumption.

With complexity leveraging, both settings admit polynomial-time algorithms and evaluated ciphertexts of subpolynomial length. Without it, the leveled construction has quasi-polynomial key generation and per-gate evaluation. The concrete parameters remain too large for practical use.

## Reading the Lean proofs

In the PDF, click a Lean declaration beside a result to open its source at the [pinned proof revision](https://github.com/XBW509/FHE-PRM-LPN/tree/9da87953a87e9669b822948850be8c6ee917e3b7/lean). The [correspondence table](lean/CORRESPONDENCE.md#3-complete-item-by-item-correspondence-table) explains the hypotheses and scope of each statement.

| PDF tag | Meaning | Mathematical results |
| --- | --- | ---: |
| Lean | Matches the paper under the declared conventions | 14 |
| Lean (variant) | Uses a different definition, assumption, or interface | 5 |
| Lean (partial) | Proves a specified part of the claim | 6 |

These **25 results** include the four informal theorems in the introduction. The **34 tags** also cover three definitions, three assumptions, two algorithms, and one remark.

The security proofs take the cryptographic assumptions as hypotheses and use an abstract computational model. The efficiency proofs bound explicit cost functions. Quantum circuit semantics and machine-level running times remain outside the formalization.

## Checking correctness and conditional security

The [`RMCompactHE.Paper` target](lean/RMCompactHE/Paper.lean) brings together the construction proofs. For example, [LeveledReuse.lean](lean/RMCompactHE/LeveledReuse.lean) bounds the probability of any failure across adaptive calls with the same evaluation key. [Observed.lean](lean/RMCompactHE/Observed.lean) treats multi-hop strategies that see both fresh and converted ciphertexts.

With Git, Bash, and the Lean toolchain manager `elan` installed, run the following from the repository root. The project pins Lean and Mathlib to 4.33.1.

```bash
cd lean
lake exe cache get
bash check-paper.sh --clean
```

The script builds the selected modules in a fresh directory, audits their axiom dependencies, and replays each module with `leanchecker`. For an incremental check, omit `--clean`.

The [recorded run](lean/EVIDENCE.md) covered **21 modules** containing 136 declarations from the correspondence table, associated with **22 of the 34 tags**, alongside full-library verification across all **27 nonempty modules** and all **159 audited declarations** covering every tag.
