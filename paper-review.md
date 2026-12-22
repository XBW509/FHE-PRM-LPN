# Review of *Fully Homomorphic Encryption from Product Reed–Muller LPN*

## 1. Paper summary

The [draft](main.pdf) introduces Product Reed–Muller LPN (PRM-LPN) and uses it for key switching in public-key homomorphic encryption. A classical evaluator operates on encrypted bits over $\mathbb F_2$. Its central result is a one-hop leveled scheme that reuses the same public evaluation tables across many gates. Two multi-hop extensions let the evaluator feed outputs into later calls. All three constructions rely on computational assumptions, and the two multi-hop extensions each need a separate circular security assumption.

The trade-off is between short ciphertexts and very large public evaluation keys. Each evaluated bit occupies $2n$ bits regardless of circuit size or depth. At $n=2048$, that is **512 bytes** per ciphertext, while even the smallest seeded two-block example in [§8](eval.tex#L12) takes about **$2^{837.8}$ bytes per level**. The result establishes conditional feasibility. The experiments cover selected components and small examples.

### Results and assumptions

| Result | What the evaluator can do | What the security argument uses |
|---|---|---|
| Relaxed leveled, Corollary 7.6(a) | Choose a polynomial depth at key generation. Client operations are polynomial. Key generation and evaluation per gate are quasi-polynomial. | Low-noise binary LPN (3.4) and full-table PRM-LPN (4.2), with the larger time budget of the relaxed definition. |
| Leveled, Corollary 7.6(b) and Informal Theorem 3 | Choose a polynomial depth at key generation. The prescribed scaling makes all modeled costs polynomial. There is also an XOR-only specialization. | 3.4 and 4.2. No circular assumption. |
| Alternating keys, Informal Theorem 4 | Feed outputs into later evaluations, using two primary keys and intermediate NAND keys. | 3.4 and the joint cyclic-key assumption 6.6(1). |
| Bootstrapping, Informal Theorem 4 | Evaluate decryption homomorphically after each outer gate and return to the same working level. | 3.4 and the joint bootstrapping-key assumption 6.6(2). |

The table lists the premises of the [leveled](lean/RMCompactHE/Security.lean#L8141) and [multi-hop](lean/RMCompactHE/Security.lean#L8211) implications. In the multi-hop schemes, setup needs no depth bound. Joint correctness still requires polynomial bounds on fresh inputs, hops and cumulative circuit size.

### How the encryption works

1. **One plaintext bit has many noisy copies.** With secret matrix $S$, the phase of $(u,v)$ is $v+S^\top u=b\mathbf 1+e$ over $\mathbb F_2$. Majority recovers $b$ whenever fewer than half the entries are wrong. The scheme aims much lower, at most $15/64$ wrong on a working wire and $3/16$ after refresh. The first ciphertext has $n_0+n$ bits. An entry table converts it to $2n$ bits. All later wire ciphertexts stay at $2n$ bits.
2. **A public table performs a noisy gate and a key switch together.** It contains the coefficients of $U$ and $P=S_{\rm out}^\top U+F_{S_{\rm in}}+E$. The evaluator plugs in the ciphertext bits and fresh coins $x=(\mathrm{ct},\rho)$, then returns $(U(x),P(x))$. Taking the phase under the next key cancels the two copies of $S_{\rm out}^\top U(x)$, leaving $F_{S_{\rm in}}(x)+E(x)$. This is an exact identity, [`ctPhase_evalKeySwitchAt`](lean/RMCompactHE/Construction.lean#L327). The probability analysis concerns how many coordinates of this vector differ from the desired gate bit.
3. **The next gate only needs a bound on the number of wrong copies.** Refresh votes on 15 sampled coordinates per output coordinate. XOR combines two such votes. NAND first refreshes each input separately, then applies NAND to two 7-sample votes. The two votes can share indices. A union bound on their errors avoids assuming independence between the two input ciphertexts. This matters even for NAND of a wire with itself.

For example, at the allowed input error fractions the binomial tails for the 15- and 7-sample votes are about $0.011643$ and $0.026671$. Adding the mask error and accounting for both votes gives the following checks against the [formal bounds](lean/RMCompactHE/Security.lean#L695) for $a=\log_2 n\ge8$.

| Step | Upper bound on one coordinate's error before fixing the table | Target fraction of errors |
|---|---:|---:|
| Refresh | 0.12245 | 0.1875 |
| XOR | 0.13405 | 0.234375 |
| Raw NAND on refreshed inputs | 0.16415 | 0.234375 |

These gaps make it possible to bound the chance of exceeding the target. A small average alone cannot prove reliable decryption over many calls.

### Where Product Reed–Muller LPN enters

In ordinary binary LPN the samples have the form $As+e$, where $A$ is public and the coordinates of $e$ are independent biased bits. For a key-switching table the rows of the public matrix correspond to **monomials**. The public evaluator combines these rows whenever it evaluates a polynomial. What decryption needs is a small error probability **at each evaluation point**.

The draft generates each mask polynomial $E$ by XORing $L_{\rm sum}$ products of $h_{\rm mask}$ independently sampled Reed–Muller polynomials. At one fixed point each factor is a fair bit, so a product is 1 with probability $2^{-h_{\rm mask}}$. The probability of an odd number of successful products is

$$
p=\frac{1-(1-2^{1-h_{\rm mask}})^{L_{\rm sum}}}{2}.
$$

This calculation explains the noise level used for correctness. The coefficients of the resulting polynomial have a joint distribution. The leveled security proof needs Assumption 4.2 for the public matrices with that joint distribution. Theorem 4.6 limits the observer to a bounded number of classical point queries, and Corollary 4.7 retains only coefficients through degree $d^*$. The actual table goes through degree $h_{\rm mask}d^*$. This is why the ordinary LPN statements do not discharge the new premise.

### Correctness for a fixed circuit and for reused keys

On success the output decrypts to the exact Boolean value. Three different probability bounds explain how failures accumulate.

**Fresh encryption.** Substitution cancels the public matrix term and leaves $E_0^\top\xi+S_{\rm init}^\top e_u+e_v$. For fixed $\xi,e_u$ of combined weight $w$, the coordinates have the same independent Bernoulli law over the other sampled variables, with rate $(1-(1-2p_0)^{w+1})/2$. It depends on these selectors only through $w$. One tail bound controls $w$ and a second controls the number of wrong coordinates. This calculation averages over key generation. The guarantee for a fixed key comes from a separate argument. See [the conditional law](lean/RMCompactHE/Correctness.lean#L517) and [fresh validity](lean/RMCompactHE/Correctness.lean#L904).

**Fixed circuit, Theorem 7.2.** For one operation let $W$ count the wrong coordinates. For a suitable $s$, the proof bounds $\mathbb E\binom Ws$ by $\binom ns p_{\rm op}^s$. If the output is invalid then $\binom Ws\ge\binom{\lfloor\delta n\rfloor+1}s$. This gives the paper's tail ratio. The important detail is what the proof conditions on. In an acyclic circuit the inputs to a gate come from earlier tables. The proof bounds the event “valid inputs and invalid output” and sums over possible first failures. It does not need different calls to the same table to be independent.

**Fixed key, Theorem 7.3.** Now inputs may depend on the table. The significant change is the order of the quantifiers. With high probability over the table, **every valid internal input** has small failure probability over new evaluation coins. The proof controls the fraction of bad coins for a fixed input using a high moment across distinct evaluation points. It combines coordinate subsets by Minkowski's inequality and then takes a union bound over possible inputs. Lean proves [the moment bound](lean/RMCompactHE/Correctness.lean#L3117), [the Minkowski step](lean/RMCompactHE/Correctness.lean#L3256), and the resulting bounds for [the table predicates](lean/RMCompactHE/Correctness.lean#L3705). The generic theorem takes moment hypotheses, and the library [supplies witnesses for both actual encodings](lean/RMCompactHE/Security.lean#L117).

The entry table has a different guarantee. [`FreshInClosed`](lean/RMCompactHE/Correctness.lean#L3748) averages over honest encryption **and** conversion for each bit. The universal guarantee for internal inputs does not extend to arbitrary fresh ciphertexts presented to the entry table.

### Conditional security

The [IND-CPA proof](security.tex#L92) works backwards through the levels so that later uses of the current secret have already been replaced. XOR and NAND ending under the same output secret are replaced **jointly**, which explains the two-table case of Assumption 4.2. The entry table is removed before treating the public key and challenge using ordinary low-noise LPN. With a cycle, there is no last level for this argument. Assumption 6.6 supplies the joint replacement in one step.

### Contribution and size trade-offs

[Corrigan-Gibbs, Henzinger, Kalai and Vaikuntanathan](https://people.eecs.berkeley.edu/~henrycg/pubs/lpn-he/) gave bounded-degree evaluation using sparse LPN and linear homomorphism. [Gupte, Ragavan and Vaikuntanathan](https://hexagonmath.org/2612.02770) already have a leveled key-switching approach, complexity leveraging, and circular extensions. Their original classical route uses DCR and LPN, and their group-action route uses a quantum evaluator. Version 3 also announces a short-exponent DDH route. The [draft bibliography](refs.bib#L156) cites version 2.

The distinctive contribution here is the use of masked Reed–Muller coefficient arrays to refresh a repetition encoding repeatedly. Two features make this possible.

* **Controlling the degree that determines table size.** The exact binary refresh and XOR degree is $8a+1$ at the chosen parameters. Shared sampling gives a NAND bound of $7a+8$. The two-block construction represents an index as a row and a column, each selected by a vector with a single 1. Testing one position takes a product of two bits. The gate degree is then at most 24, at the price of many more variables. This is consistent with Proposition 6.3, whose lower bound requires uniform randomness over the entire Boolean cube. The two-block selectors occupy only a subset.
* **Reusing one collection of tables.** Theorem 7.3 controls new calls to a table sampled once at setup, even for valid internal inputs selected using earlier outputs. A simulation that draws independent noise on each call cannot demonstrate that guarantee.

The table holds $M(D,m)=\sum_{i=0}^D\binom mi$ coefficient positions per polynomial. As $a=\log_2 n$ grows, the binary and two-block encodings have $\log_2 M$ of order $a^2$ and $a\log a$ respectively. Choosing $a$ on the order of $\sqrt{\log\lambda}$ or $\log\lambda/\log\log\lambda$ makes $M$ polynomial in the external parameter $\lambda$. This is the complexity leveraging in the paper. It also explains why, with those choices, two-block encoding gives *longer* asymptotic ciphertexts at fixed $\lambda$ despite its improved table scaling at fixed $n$.

## 2. Revision suggestions

### Codex suggestions

#### Lead with the leveled result

Make [Informal Theorem 3](intro.tex#L55) the focus of the introduction to the encryption results. Explain why reuse of one sampled table matters. Then present [Informal Theorem 4](intro.tex#L71) as two ways to support further evaluation. State the extra assumption beside each construction. In the [abstract](abstract.tex#L14) and [Definition 3.5](background.tex#L85), replace “unbounded cumulative depth” or “arbitrary Boolean circuits” with wording that separates setup from the correctness guarantee.

> For the multi-hop constructions, key generation requires no depth bound. For each polynomial bound on the number of fresh inputs, the number of hops and the cumulative gate count along every execution path, all outputs decrypt correctly except with negligible joint probability.

#### Give an explicit parameter schedule and coin model

[Corollary 7.6(b)](security.tex#L127) gives size bounds for arbitrary positive real scaling constants. A uniform algorithm cannot in general compute the corresponding ceiling functions. Once the minimum cutoff is inactive, $a(\lambda)/\sqrt{\log_2\lambda}$ approximates $c_1$ within $1/\sqrt{\log_2\lambda}$. For the existence claim, give computable integer schedules. For example, let $b=\lceil\log_2(\lambda+2)\rceil$ and use $\lceil\sqrt b\rceil$ and $\lceil b/\lceil\log_2 b\rceil\rceil$ for $\lambda\ge1$, keeping the same minima. These preserve the asymptotic orders. Their correspondence to the formal schedules would need a separate argument.

For worst-case fair-bit sampling, use the [dyadic choice already in the proof](security.tex#L135) explicitly in part (a). The leveraged family in part (b) already uses $n_0=n^2$ with $n$ a power of two.

#### Put the measurement limits next to the numbers

Distinguish the [client timings](eval.tex#L17), which omit evaluation-key generation and decrypt synthetic evaluated ciphertexts, from the [toy evaluator](eval.tex#L72), which uses a modified scheme at $n=4$. The [4,096-gate simulation](scripts/verify_fhe_multihop.py#L383) computes phases with the secret keys and draws fresh mask noise. The [depth estimator](scripts/verify_fhe_multihop.py#L130) uses a different schedule from the compiled Lean circuit.

At $n=4096$ and $\kappa=128$, the earlier review independently reproduced the [composite NAND bounds](eval.tex#L39). Minimizing each operation’s bound over the permitted $s$ and adding twice the refresh bound to the raw NAND bound gives $-\log_2$ values of **115.8893** for binary and **120.0872** for two-block degree 8. At $n_0=2^{19}$, the first term alone in the generic entry bound is $2^{129}\exp(-7\sqrt{2^{19}}/1152)\approx 2^{122.65}$. That bound exceeds one and gives no information about the actual failure probability. Label the NAND estimates as single-gate results. The earlier review checked the numerical examples and source code without rerunning the benchmarks.

### Rick’s comments

**[§1.1 · Python client timings](intro.tex#L66)**

> Perhaps mentioning Python feels a bit strange. We just need to say we emperically evaluated the timing.

**[§1.2 · Rothblum citation](intro.tex#L149)**

> Why mention Rothblum? It seems like a stretch to include it here. Codex says that it is related to the 1-hop private-key construction (using Rothblum's transform makes it not one-hop).

**[§1.2 · “Opening syzygy and divided-power channels”](intro.tex#L155)**

> open xxx channels sounds unnatural.

**[§2.1 · How does $m$ depend on $n$?](overview.tex#L14)**

> Explain the relationship when $m$ first appears. Each gate polynomial has one variable per input ciphertext bit and one per bit of the encoded evaluation randomness. For example, XOR takes two $2n$-bit ciphertexts, so $m_{\mathrm{xor}} = 4n + r_{\mathrm{maj}}$. For internal gates, $m = \Theta(n)$ with [binary encoding](construction.tex#L44) and $m = \Theta(n^{3/2})$ with [two-block one-hot encoding](construction.tex#L116). [Initial conversion](construction.tex#L46) counts the $n_0+n$ bits of a fresh ciphertext, so its variable count also depends on $n_0$.

**[§2.5 · Table and Table Lookup](overview.tex#L82)**

> The usage of Table for polynomials and table lookup for polynomial evaluation seems a bit strange.


Section 1
- The introduction of RM code in the last paragraph feels abrupt. Does GRV26 introduce RM code paradigm?
-  Informal Theorem 2 (iii) is not very comprehensible.
-  

### Lean-specific findings and revisions

#### Current status after integration

The additional results are now in [the main Lean library](lean/RMCompactHE/Paper.lean). See the [updated correspondence](lean/CORRESPONDENCE.md#correctness-and-security-refinements) for the theorem names, hypotheses and [verification command](lean/README.md#checking-correctness-and-conditional-security-separately). The older review below records what the previous declarations covered. Several of its suggested qualifications are now obsolete.

- **Theorems 7.2 and 7.3.** [Correctness.lean](lean/RMCompactHE/Correctness.lean#L2334) checks the intermediate failure event. The [sampled transcript theorem](lean/RMCompactHE/Correctness.lean#L5924) and [observed strategies](lean/RMCompactHE/Observed.lean) cover the actual keys and both raw and converted observations. Each honest encryption has one committed conversion. The bound is joint over the run. Conditioning on an arbitrary observed ciphertext would be a different claim.
- **Informal Theorem 3.** [LeveledReuse.lean](lean/RMCompactHE/LeveledReuse.lean) bounds joint failure across adaptive one-hop calls under one key. The strategy can select later fresh bits using earlier observations. The bound uses predeclared budgets for fresh encryptions and cumulative gate count.
- **Corollary 7.6.** [Sampling.lean](lean/RMCompactHE/Sampling.lean) proves part (a) for the paper's dyadic schedule, including length dispatch and exact sampling laws. The [entry theorem](lean/RMCompactHE/Security.lean#L7408) and its asymptotic corollaries establish the sharper part (b)(ii) bounds. The earlier objection to the exponent concerned an older estimate.
- **Propositions 6.3–6.5.** [TableGrowth.lean](lean/RMCompactHE/TableGrowth.lean) supplies the general asymptotics. [Sizes.lean](lean/RMCompactHE/Sizes.lean) checks the sparse gate count separately from the padded circuit's functional proof.
- **Remaining model questions.** The [weak-learning result](lean/RMCompactHE/Learning.lean) applies to fresh decryption for learners whose scoring experiment is admissible in the computational model. Extending this to all polynomial-time quantum learners would require a proof of admissibility. The model and implementation costs still need an independent justification.

**Verification before the merge (`7608226`).** With Lean and Mathlib v4.33.1, the clean correctness and security build reused cached dependencies. Compilation took 153.794 seconds. The axiom audit took 6.694 seconds and checked 3,665 declarations, including 2,549 theorem declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred. Sequential kernel replay passed for all 16 modules in 79.858 seconds. The full successful run took 240.403 seconds. The separate cryptanalysis and key-recovery modules were outside this check.

<details>
<summary>Historical audit and revision suggestions before integration</summary>

**Scope of the review.** The original reading notes at `f86883b` inventoried all 34 labels. The subsequent audit compared the working draft at base revision `a05ff97` with the Lean definitions, theorem statements and proof dependencies for **22 labels**. All 38 cited names in that subset resolved. The eight plain statements matched under the draft’s conventions. Ten used a variant and four covered part of the paper statement. The other 12 labels, including the separate cryptanalysis, key-recovery and hardness results, were outside the deeper review. Computational assumptions were checked as definitions only.

The isolated correctness and security build and kernel replay passed. The audit traced 55 paths through proof bodies, checked 3,213 local declarations for unexpected axioms, and passed ten additional Lean checks. A successful build checks the Lean propositions. Comparing them with the prose still requires reading the quantifiers, definitions and conclusions.

#### Shorten §1.3 and put the qualifications beside each theorem

Keep [§1.3](intro.tex#L157) to two paragraphs. Lead with what Lean checks and what remains outside it, including the unproved hardness assumptions. Then give the tag counts and one short example per tag. The contrast between Proposition 6.5 (the decryption circuit), Theorem 7.3 (what the adaptive evaluator observes) and Theorem 7.2 (which error bound appears in the statement) is worth keeping.

The overview, alternative designs and §8 experiments fall outside the formalization. Move the full list of model conditions, parameter cutoffs and declaration names to [the correspondence guide](lean/CORRESPONDENCE.md), with a link from §1.3.

The [correspondence table](lean/CORRESPONDENCE.md#L45) gives the following **whole-draft inventory**. A plain tag on a definition means the object is defined in Lean. A variant changes the model or interface. A partial tag covers selected conclusions.

| Paper | Direct under the stated conventions (13) | Variant (11) | Partial (10) |
|---|---|---|---|
| Informal theorems | — | 3, 4 | 1, 2 |
| §3 | 3.1, 3.2, 3.3 | 3.4, 3.5 | — |
| §4 | 4.1, 4.3, 4.7 | 4.2, 4.6 | 4.4, 4.5 |
| §5 | 5.1, 5.2 | — | 5.3, 5.4 |
| §6 | 6.1, 6.2, 6.5, Algorithm 2 | 6.6, Algorithm 1 | 6.3, 6.4 |
| §7 | 7.5 | 7.3, 7.4, 7.6 | 7.1, 7.2 |

#### Highest-priority changes

1. **Narrow [Remark 7.1](security.tex#L22).** [The formal result](lean/RMCompactHE/IndCpa.lean#L4005) proves that decryption is non-affine for every key when $n\ge3$. It also gives an admissible predictor the public key, the full leveled evaluation key and one fresh encryption of a uniform bit. Success at least $1/2+\gamma/2$ implies IND-CPA advantage at least $\gamma$. Keep the [general weak-learning result](https://www.iacr.org/archive/tcc2013/77850142/77850142.pdf) as external background. Lean has no general learning experiment here, and the linear-only construction does not evaluate majority.
2. **Separate the two reuse guarantees in [Informal Theorem 3(i)](intro.tex#L59).** For each [good leveled key](lean/RMCompactHE/Security.lean#L7902), the evaluator can choose a permitted circuit and plaintexts before the current honest encryptions. The [per-evaluation bound](lean/RMCompactHE/Security.lean#L3615) is $(2\lvert C\rvert+1)\varepsilon_{\rm in}+3\lvert C\rvert\max_{\rm op}\varepsilon_{\rm univ}(\mathrm{op})$. The universal guarantee for already valid internal ciphertexts applies to individual tables. Restricting the circuit to active inputs preserves the output law without controlling all unused inputs.
3. **Describe the exact adaptive experiment in [Theorem 7.3](security.tex#L61).** The [base FHE record](lean/RMCompactHE/Prelim.lean#L1701) tests two hops with a unary second circuit. The separate [adaptive program](lean/RMCompactHE/Correctness.lean#L4464) sees each input **after full conversion**, including advancement to the working level in the bootstrapped construction. It fixes the encryption and hop counts, bounds cumulative gate count on every path and checks every stored output. Explain how unused honest encryptions pad shorter runs. The [good-key predicates](lean/RMCompactHE/Correctness.lean#L4602) assert the existence of compatible internal keys for a returned tuple. The paper refers to the actual sampled transcript.
4. **Qualify the [raw-ciphertext extension](security.tex#L76).** If the paper allows observation before conversion, commit to a single conversion for each honest encryption and charge its failure before revealing the raw sample. The joint bound over encryption and conversion does not give a conditional guarantee for each observed ciphertext. This extension needs a separate paper argument.
5. **Correct the [conclusion](conclusion.tex#L7) and [comparison table](intro.tex#L138).** Assumption 4.2 appears as a common premise in [Corollary 7.6](security.tex#L122). The [four multi-hop implications](lean/RMCompactHE/Security.lean#L8211) use 3.4 and either 6.6(1) or 6.6(2). The additional checks verified all four combinations of scheme and encoding against the packaged encryption, conversion, evaluation and decryption functions. Reserve the separate 4.2 premise for the leveled implications.
6. **Make the model explicit in [Theorem 7.4](security.tex#L89).** The [formal reduction](lean/RMCompactHE/IndCpa.lean#L3939) uses an abstract computational model. The paper supplies the quantum and advice interpretation and the bit-operation analysis. In the last sentence, specify that the $\varepsilon/4$ bound applies to the circular alternative. The low-noise alternative keeps its earlier bound.

#### Quantitative claims in Corollary 7.6

**[Part (a)](security.tex#L124).** Write “decryption errs with probability **at most**”. With $s=\lvert C\rvert$ and $\lambda\ge65536$, the [formal estimate](lean/RMCompactHE/Security.lean#L7990) and an additional Lean check give

$$
\Pr[\text{wrong output}]
\le (9s+3)2^{-\lambda/2048}
\le (5s+1)2^{-\lambda/4096}.
$$

The paper’s coefficient is justified for an upper bound. The [formal schedule](lean/RMCompactHE/Security.lean#L3814) uses $n_0=\max(256,\lambda^2)$. At $\lambda=2$, $n_0=n=256$, so fresh and evaluated ciphertexts both have 512 bits. Lean provides separate decryption entry points. [Algorithm 1](construction.tex#L149) relies on $n_0>n$ for dispatch by length. At $\lambda=17$ the Lean noise rate is $1/68$, which cannot be sampled exactly with a bounded number of fair bits. Keep the distinction between this exact probability law and the paper’s dyadic schedule.

**[Part (b)(ii)](security.tex#L141).** Keep the distinction already made in [§1.3](intro.tex#L164). Lean proves [the internal bound](lean/RMCompactHE/Security.lean#L7387) $\varepsilon_{\rm univ}\le2^{-0.014n}$ and negligible entry error. The sharper entry estimate $O(2^{-0.002n})$ uses the paper’s separate relative-entropy argument.

The [explicit expression](lean/RMCompactHE/Security.lean#L7415) used for the entry bound is $B_{\rm in}=2^{\lfloor0.002n\rfloor}(2F+2r)$, with $F=e^{-7\sqrt{n_0}/1152}+e^{-2(0.03)^2n}$ and refresh term $r\ge0$. The [Lean proof](lean/RMCompactHE/Security.lean#L7834) eventually bounds it above by $6\cdot 2^{-n/2000}$. An additional Lean check shows $B_{\rm in}\ge2^{-n/625}$. The ratio to $2^{-0.002n}$ therefore grows at least as $2^{n/2500}$. **This lower bound concerns the numerical expression alone. It gives no lower bound on actual failure.**

The [binary estimate](lean/RMCompactHE/Security.lean#L2638) uses the sufficient cutoff $a\ge65537$ in one proof. The [two-block internal estimate](lean/RMCompactHE/Security.lean#L834) holds for $a\ge9$. Neither is a minimum usable parameter or a security estimate.

#### Other statement-level checks

| Location | Suggested edit or qualification |
|---|---|
| [Lemma 3.2](background.tex#L38) | Say that the sampler uses $ka$ random bits. This is $O(n)$ for the [chosen parameters](construction.tex#L44). At $k=n$ the general [Vandermonde sampler](lean/RMCompactHE/Prelim.lean#L244) uses $n\log_2 n$ bits. |
| [Propositions 6.3](lean/RMCompactHE/Construction.lean#L1733) and [6.4](lean/RMCompactHE/Construction.lean#L2443) | Retain both partial tags. The finite degree bound and exact two-block indicator degree are formalized. The general asymptotic statements about table size go beyond the selected schedules in 7.6. |
| [Proposition 6.5](lean/RMCompactHE/WallaceBoot.lean#L1817) | Keep the plain tag. For every ciphertext and key, the circuit computes decryption with size at most $90n^2$ and depth at most $11a+17$, with a sharper depth estimate as well. The padded grid’s initialization alone has $(a+2)(2^a+1)+2$ gates. Attribute the [linear carry-save subtotal](construction.tex#L204) to the paper’s sparse construction. The Lean depths 59, 73, 87 and 91 agree with the [separate schedule listed in §8](eval.tex#L91). |
| [Theorem 7.2](lean/RMCompactHE/Correctness.lean#L2228) | Keep the partial tag. Lean proves fresh validity and the final error bound with $\mu$ fresh terms and $3\lvert C\rvert+\mu$ lookup terms. The [intermediate event $\mathcal B_C$](security.tex#L28) is absent from the theorem statement. |
| [Theorem 7.3](lean/RMCompactHE/Correctness.lean#L4647) | Retain the lookup counts $4S+t$ for cyclic evaluation and $3(\lvert C_{\rm Dec}\rvert+1)S+\mu L_{\rm boot}$ for bootstrapping. Both agree with Lean. |
| [Corollary 7.6(b)](security.tex#L127) | Define the [linear-only circuit class](lean/RMCompactHE/Security.lean#L1619) by XOR and pass gates. A circuit containing NAND can compute a linear function and still fall outside this class. The headline theorems specialize the two real scaling constants to 1. |
| [Key lengths](lean/RMCompactHE/Security.lean#L4164) | Distinguish exact storage from the upper bound that charges every table at the maximum width. With entry, XOR and level-triple lengths $E,X,B$, exact lengths are $E+LB$ for full leveled, $E+LX$ for linear, $E+2B$ for cyclic and $E+(L_{\rm boot}+1)B+2n^3$ for bootstrapping. At $L=0$ the entry table remains. |
| [Source comment](lean/RMCompactHE/Security.lean#L565) | Change $11071/100000$ to $11075/100000$ in the comment. The [downstream lemma](lean/RMCompactHE/Security.lean#L695) supports all four rounded rate bounds in the draft. |

#### Reading the proof dependencies

The original review counted 77 references to 74 distinct declarations in [AxiomAudit.lean](lean/RMCompactHE/AxiomAudit.lean) and recorded a passing [source scan](lean/scripts_check_no_sorry.sh). For readers tracing a claim from its definition to the final theorem, the following entry points supplement the checks above.

| Paper and Lean source | What to look for |
|---|---|
| [3.1](lean/RMCompactHE/Prelim.lean#L113), [3.2](lean/RMCompactHE/Prelim.lean#L244), [4.1](lean/RMCompactHE/HardnessDefs.lean#L192) | Exact majority polynomial and degree, linear selector bits and limited independence, and the mask's Bernoulli law at each fixed point. |
| [6.1](lean/RMCompactHE/Construction.lean#L850), [6.2](lean/RMCompactHE/Construction.lean#L1424), [6.3](lean/RMCompactHE/Construction.lean#L1733), [6.4](lean/RMCompactHE/Construction.lean#L2443) | Gate identities and degrees, a finite lower bound for sampled majority, and two-block selector and degree results. The table-size asymptotics for the selected parameter families appear later. |
| [Algorithm 1](lean/RMCompactHE/Construction.lean#L2866), [Algorithm 2](lean/RMCompactHE/Construction.lean#L2707), [cyclic evaluation](lean/RMCompactHE/Construction.lean#L3073), [bootstrapped gate](lean/RMCompactHE/WallaceBoot.lean#L2178) | Explicit mathematical distributions and circuit evaluation with separate fresh and evaluated decryption entry points. |
| [7.6(a)](lean/RMCompactHE/Security.lean#L4241), [7.6(b)(i)](lean/RMCompactHE/Security.lean#L6953), [7.6(b)(ii)](lean/RMCompactHE/Security.lean#L7376) | Bounds on encoded evaluation-key lengths in (a), sub-polynomial ciphertexts in (b), negligible errors and conditional security in the declared model. |
| [Informal 3](lean/RMCompactHE/Security.lean#L8141), [Informal 4](lean/RMCompactHE/Security.lean#L8211) | Explicit schemes for both encodings, with the scaling constants chosen as 1. The four separate FHE implications pair each encoding with each circular construction. |

The four computational premises are propositions defined in Lean, [3.4](lean/RMCompactHE/Prelim.lean#L1482), [4.2](lean/RMCompactHE/HardnessDefs.lean#L557), [6.6(1)](lean/RMCompactHE/Construction.lean#L3162) and [6.6(2)](lean/RMCompactHE/WallaceBoot.lean#L2287). A theorem with type $A\to B$ can pass an axiom audit because the proof takes $A$ as an argument. The audit cannot supply a proof of $A$.

The [security theorem](lean/RMCompactHE/IndCpa.lean#L3939) quantifies over [`CompModel`](lean/RMCompactHE/Prelim.lean#L1063). A [distinguisher](lean/RMCompactHE/Prob.lean#L760) consists of an acceptance probability for each classical input and a time label. An admissibility predicate restricts which pairs qualify. [The concrete instance](lean/RMCompactHE/Prelim.lean#L1450) includes randomized Boolean circuits and closes them under specified transformations. For instance, [affine preprocessing](lean/RMCompactHE/Prelim.lean#L931) bounds how many input bits each output reads. It does not charge for sampling the mixture of maps. The paper gives the quantum interpretation of its single-call reduction and justifies implementation costs separately.

For the full mapping, see [the repository’s correspondence guide](lean/CORRESPONDENCE.md). The additional local review files are in `reviews/statement-check/`. They include the item-by-item audit, extra Lean checks, dependency paths and verification results. This directory is ignored by Git.

</details>

## 3. Research directions

For this draft, the most useful next result would connect the single-gate estimates to a computation starting from honest encryptions. The adaptive experiment now has a joint proof. A useful next step is to relate the computational model to explicit implementations. The remaining questions are candidates for a follow-up paper.

### For this paper

#### Can the concrete bounds certify an entire computation?

I would start with two honest encryptions, both entry conversions and one NAND at the $n=4096$ setting discussed above. Report the probability of sampling a bad key separately from the failure bound conditional on a good key. The immediate question is whether a sharper analysis of fresh encryption and conversion can give a useful bound at the reported $n_0$. This would connect the gate estimates in §8 to a computation that begins with plaintext inputs.

#### Which computations meet the formal cost and admissibility conditions?

An explicit circuit implementation of the public experiment in [Learning.lean](lean/RMCompactHE/Learning.lean) would connect a learner's own runtime to the model's bound for the complete scoring procedure. A separate cost analysis could start with the exact random-bit counts in [Sampling.lean](lean/RMCompactHE/Sampling.lean) and the encoded sizes in [Sizes.lean](lean/RMCompactHE/Sizes.lean).

### For a follow-up paper

#### How much smaller could the evaluation key be with fixed selectors?

For a fixed acyclic circuit, consider sampling the indices once per table at key generation and folding them into the gate polynomial. Removing the selector variables leaves $n_0+n$ variables for entry, $2n$ for refresh and $4n$ for XOR and raw NAND. At $n=2048$, $n_0=2^{17}$ and the same degree cap $D^*=48$, I get the following estimates using the [draft's seeded storage formula](eval.tex#L12).

| Selector choice | Entry table, $\log_2$ bytes | One level (refresh, XOR and NAND), $\log_2$ bytes |
|---|---:|---:|
| [Two-block selectors](construction.tex#L116) | 839.7 | 837.8 |
| Fixed indices per table, hypothetical | 622.1 | 429.9 |

The entry table would dominate storage even after this substantial reduction. The first proof obligation is fixed-circuit correctness when multiple gates share the same sampled indices. With every selector fixed, a given table and ciphertext always produce the same output. Theorem 7.3 relies on fresh coins for each call, so its adaptive guarantee does not carry over. The modified key distribution would also need its own security justification.

#### How far can the proof of Theorem 5.1 extend beyond the top degree?

I would prioritize this question for a theory project. [Corollary 4.7](lean/RMCompactHE/HardnessDefs.lean#L3256) identifies the distribution through degree $d^*$ with ordinary LPN after a change of basis. [Theorem 5.1](lean/RMCompactHE/LinearTests.lean#L2038) gives a different guarantee at $D^*=h_{\rm mask}d^*$. It first bounds the bias of linear functionals of the hidden noise $E$ at that degree. Its public guarantee bounds the distinguishing advantage of an observer who sees $U$ and makes a limited number of linear queries to the top-degree coefficients of $Y$.

The [draft leaves the intermediate degrees open](cryptanalysis.tex#L33). The mathematical obstacle is that $x_i^2=x_i$ sends products with overlapping variables into lower degrees. Those terms disappear from the top degree and contribute to the very coefficients a more general theorem would need to cover.

A useful distinction is between a guarantee for each degree separately and one for several degrees observed together. Even two individually fair bits can be perfectly correlated. A joint theorem would therefore say something new even if every individual degree were understood. The fraction of coefficients covered tells us little about this distinction. A result restricted to linear queries would still leave the full-table premise of Assumption 4.2 open.
