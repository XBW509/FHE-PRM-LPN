# Reading guide and review of *Fully Homomorphic Encryption from Product Reed–Muller LPN*

I reviewed the [50-page draft](main.pdf) and its Lean sources at revision `f86883b`. I take successful compilation and the Lean proofs as given. My assessment covers functional correctness, the conditional security argument, the contribution relative to close prior work, and the scope of formalization. For the attack results I checked the inventory only. I leave the difficulty of the underlying problems and the attack estimates unassessed.

## What I would take away

**The strongest result is the one-hop leveled construction, together with the proof that a fixed evaluation table can be reused.** I found no contradiction in the encryption, gate or composition arguments I checked. The proof explains how the evaluator can keep returning a short, exactly decodable Boolean ciphertext after polynomially many gates. Each gate has some probability of failure. “Exact” describes the Boolean value on success.

The main qualification is what one has to assume about the public evaluation key. The paper introduces a new assumption on entire coefficient arrays. Its results about restricted views of those arrays do not establish the assumption used by the scheme. The two fully homomorphic variants require separate statements about joint distributions involving keys that depend on each other. I would present this as a **conditional feasibility result**. I would put the acyclic leveled theorem first in a talk.

| Result | What the evaluator can do | What the security argument uses |
|---|---|---|
| Relaxed leveled, Corollary 7.6(a) | Choose a polynomial depth at key generation. Client operations are polynomial. Key generation and evaluation per gate are quasi-polynomial. | Low-noise binary LPN (3.4) and full-table PRM-LPN (4.2), with the larger time budget of the relaxed definition. |
| Leveled, Corollary 7.6(b) and Informal Theorem 3 | Choose a polynomial depth at key generation. The prescribed scaling makes all modeled costs polynomial. There is also an XOR-only specialization. | 3.4 and 4.2. No circular assumption. |
| Alternating keys, Informal Theorem 4 | Feed outputs into later evaluations, using two primary keys and intermediate NAND keys. | 3.4 and the joint cyclic-key assumption 6.6(1). |
| Bootstrapping, Informal Theorem 4 | Evaluate decryption homomorphically after each outer gate and return to the same working level. | 3.4 and the joint bootstrapping-key assumption 6.6(2). |

The last two rows give the hypotheses of the actual Lean implications. Corollary 7.6 in the text retains 4.2 as a common hypothesis. The Lean FHE implications do not need it separately. “Unbounded depth” means the key generator needs no depth input. The correctness guarantee still quantifies over polynomial workloads.

## How the encryption works

Read pp. 28–34 first, then pp. 36–39 and 41–42. Three observations explain most of the construction.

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

This calculation explains the noise level used for correctness. The coefficients of the resulting polynomial have a joint distribution. The security proof needs Assumption 4.2 for the public matrices with that joint distribution. Theorem 4.6 limits the observer to a bounded number of classical point queries, and Corollary 4.7 retains only coefficients through degree $d^*$. The actual table goes through degree $h_{\rm mask}d^*$. This is why the ordinary LPN statements do not discharge the new premise.

## Why the correctness proof is convincing

**Fresh encryption.** Substitution cancels the public matrix term and leaves $E_0^\top\xi+S_{\rm init}^\top e_u+e_v$. For fixed $\xi,e_u$ of combined weight $w$, the coordinates have the same independent Bernoulli law over the other sampled variables, with rate $(1-(1-2p_0)^{w+1})/2$. It depends on these selectors only through $w$. One tail bound controls $w$ and a second controls the number of wrong coordinates. This calculation averages over key generation. It would require more work to apply it to a key already fixed. See [the conditional law](lean/RMCompactHE/Correctness.lean#L517) and [fresh validity](lean/RMCompactHE/Correctness.lean#L904).

**Fixed circuit, Theorem 7.2.** For one operation let $W$ count the wrong coordinates. For a suitable $s$, the proof bounds $\mathbb E\binom Ws$ by $\binom ns p_{\rm op}^s$. If the output is invalid then $\binom Ws\ge\binom{\lfloor\delta n\rfloor+1}s$. This gives the paper's tail ratio. The important detail is what the proof conditions on. In an acyclic circuit the inputs to a gate come from earlier tables. The proof bounds the event “valid inputs and invalid output” and sums over possible first failures. It does not need different calls to the same table to be independent.

**Fixed key, Theorem 7.3.** Now inputs may depend on the table. The significant change is the order of the quantifiers. With high probability over the table, **every valid internal input** has small failure probability over new evaluation coins. The proof controls the fraction of bad coins for a fixed input using a high moment across distinct evaluation points. It combines coordinate subsets by Minkowski's inequality and then takes a union bound over possible inputs. I checked that [the moment bound](lean/RMCompactHE/Correctness.lean#L3117), [Minkowski step](lean/RMCompactHE/Correctness.lean#L3256), and [universal predicates](lean/RMCompactHE/Correctness.lean#L3705) are present. The generic theorem takes moment hypotheses, and the library [supplies witnesses for both actual encodings](lean/RMCompactHE/Security.lean#L117).

The entry table has a different guarantee. [`FreshInClosed`](lean/RMCompactHE/Correctness.lean#L3748) averages over honest encryption **and** conversion for each bit. The universal guarantee for internal inputs does not extend to arbitrary fresh ciphertexts presented to the entry table.

## What the construction contributes

[Corrigan-Gibbs, Henzinger, Kalai and Vaikuntanathan](https://people.eecs.berkeley.edu/~henrycg/pubs/lpn-he/) gave bounded-degree evaluation using sparse LPN and linear homomorphism. [Gupte, Ragavan and Vaikuntanathan](https://hexagonmath.org/2612.02770) already have a leveled key-switching approach, complexity leveraging, and circular extensions. Their original classical route uses DCR and LPN, and their group-action route uses a quantum evaluator. Version 3 also announces a short-exponent DDH route. The [draft bibliography](refs.bib#L156) cites version 2.

The distinctive contribution here is how a classical evaluator over binary data can repeatedly refresh the repetition encoding using masked Reed–Muller coefficient arrays. I would emphasize two technical ideas alongside the new distribution.

* **Controlling the degree that determines table size.** The exact binary refresh and XOR degree is $8a+1$ at the chosen parameters. Shared sampling gives a NAND bound of $7a+8$. The two-block construction represents an index as a row and a column, each selected by a vector with a single 1. Testing one position takes a product of two bits. The gate degree is then at most 24, at the price of many more variables. This is consistent with Proposition 6.3, whose lower bound requires uniform randomness over the entire Boolean cube. The two-block selectors occupy only a subset.
* **Proving reuse for one sampled collection of tables.** This is the part I would prioritize for a technical discussion. It is also the reason a simulation drawing independent noise on every call cannot replace the proof.

The table holds $M(D,m)=\sum_{i=0}^D\binom mi$ coefficient positions per polynomial. At fixed $n$, the two encodings have $\log_2 M$ of order $a^2$ and $a\log a$ respectively. Choosing $a$ on the order of $\sqrt{\log\lambda}$ or $\log\lambda/\log\log\lambda$ makes $M$ polynomial in the external parameter $\lambda$. This is the complexity leveraging in the paper. It also explains why, with those choices, two-block encoding gives *longer* asymptotic ciphertexts at fixed $\lambda$ despite its improved table scaling at fixed $n$.

## How much Lean verifies

I matched the manuscript tags with the [correspondence table](lean/CORRESPONDENCE.md) and the sources. All **34** labels resolve. They include three definitions, three assumptions, two algorithms, a remark and four informal summaries. The remaining 21 are numbered lemmas, propositions, theorems and corollaries. The authors' tags describe correspondence with the text. A direct tag on a definition means that Lean defines the object. It says nothing about whether a conjecture involving it is true.

| Paper | Direct under the stated conventions (13) | Variant (11) | Partial (10) |
|---|---|---|---|
| Informal theorems | — | 3, 4 | 1, 2 |
| §3 | 3.1, 3.2, 3.3 | 3.4, 3.5 | — |
| §4 | 4.1, 4.3, 4.7 | 4.2, 4.6 | 4.4, 4.5 |
| §5 | 5.1, 5.2 | — | 5.3, 5.4 |
| §6 | 6.1, 6.2, 6.5, Algorithm 2 | 6.6, Algorithm 1 | 6.3, 6.4 |
| §7 | 7.5 | 7.3, 7.4, 7.6 | 7.1, 7.2 |

I found 77 references to 74 distinct declarations in [`AxiomAudit.lean`](lean/RMCompactHE/AxiomAudit.lean). Those examples reference already elaborated terms. They do not compare Lean with the English or prove the hypotheses. The repository's [source scan](lean/scripts_check_no_sorry.sh) passed. I did not rebuild, replay the kernel, or rerun the separate foundational-axiom audit. The overview, §5.4 discussion, and §8 experiments are outside the formalization.

### Statements worth opening

| Paper and Lean source | What the declaration establishes |
|---|---|
| [3.1](lean/RMCompactHE/Prelim.lean#L113), [3.2](lean/RMCompactHE/Prelim.lean#L244), [4.1](lean/RMCompactHE/HardnessDefs.lean#L192) | Exact majority polynomial and degree, linear selector bits and limited independence, and the mask's Bernoulli law at each fixed point. |
| [4.6](lean/RMCompactHE/HardnessDefs.lean#L1788), [randomized version](lean/RMCompactHE/HardnessDefs.lean#L3222), [4.7](lean/RMCompactHE/HardnessDefs.lean#L3256) | Equal distributions for bounded classical evaluation-query trees and for a change of basis on the low-degree projection. These are different restricted observations. The scheme publishes all coefficients. |
| [6.1](lean/RMCompactHE/Construction.lean#L850), [6.2](lean/RMCompactHE/Construction.lean#L1424), [6.3](lean/RMCompactHE/Construction.lean#L1733), [6.4](lean/RMCompactHE/Construction.lean#L2443) | Gate identities and degrees, a finite lower bound for sampled majority, and two-block selector and degree results. The table-size asymptotics for the selected parameter families appear later. |
| [Algorithm 1](lean/RMCompactHE/Construction.lean#L2866), [Algorithm 2](lean/RMCompactHE/Construction.lean#L2707), [cyclic evaluation](lean/RMCompactHE/Construction.lean#L3073), [bootstrapped gate](lean/RMCompactHE/WallaceBoot.lean#L2178) | Explicit mathematical distributions and circuit evaluation with separate types for fresh and evaluated ciphertexts. |
| [6.5](lean/RMCompactHE/WallaceBoot.lean#L1817) | For **every** ciphertext and secret key, the compiled circuit computes decryption. Size is at most $90n^2$ and depth at most $11a+17$, with a sharper additional bound. This includes ciphertexts outside the validity radius. |
| [7.1](lean/RMCompactHE/IndCpa.lean#L4005) | Non-affinity of decryption and a prediction-to-IND-CPA implication for the leveled scheme. The broader [Brakerski learning result](https://www.iacr.org/archive/tcc2013/77850142/77850142.pdf) is external. Non-affinity alone would not imply non-learnability. |
| [7.2](lean/RMCompactHE/Correctness.lean#L2228) | Fresh validity and decryption with error at most $e^{-7\sqrt{n_0}/1152}+e^{-2\gamma_0^2n}$, plus the final circuit error bound with $\mu$ fresh and at most $3\lvert C\rvert+\mu$ lookup terms. The exported statement omits the intermediate union event $\mathcal B_C$. |
| [7.3](lean/RMCompactHE/Correctness.lean#L4647), [leveled extension](lean/RMCompactHE/Security.lean#L3615) | Per-table universal closure, composite NAND, honest entry, bounds for both adaptive FHE executions, and accompanying leveled reuse lemmas. These finite correctness bounds require no computational security assumption. |
| [7.4](lean/RMCompactHE/IndCpa.lean#L3939) | A quantitative IND-CPA reduction for leveled, linear, cyclic and bootstrapped constructions. This theorem establishes the reduction before any computational assumption is invoked. |
| [7.6(a)](lean/RMCompactHE/Security.lean#L4241), [7.6(b)(i)](lean/RMCompactHE/Security.lean#L6953), [7.6(b)(ii)](lean/RMCompactHE/Security.lean#L7376) | Actual asymptotic instantiations. These include bounds on encoded evaluation-key lengths in (a), sub-polynomial ciphertexts in (b), negligible errors and conditional security in the declared model. |
| [Informal 3](lean/RMCompactHE/Security.lean#L8141), [Informal 4](lean/RMCompactHE/Security.lean#L8211) | Explicit schemes for both encodings, with the scaling constants chosen as 1. The four separate FHE implications pair each encoding with each circular construction. |

### How to read the security claim

I find the order of the [paper's hybrids](security.tex#L92) coherent. Working backwards through the levels ensures that later uses of the current secret have already been replaced. XOR and NAND ending under the same output secret are replaced **jointly**, which explains the two-table case of Assumption 4.2. The entry table is removed before treating the public key and challenge using ordinary low-noise LPN. With a cycle, there is no last level for this argument. Assumption 6.6 supplies the joint replacement in one step.

The four computational premises are propositions defined in Lean, [3.4](lean/RMCompactHE/Prelim.lean#L1482), [4.2](lean/RMCompactHE/HardnessDefs.lean#L557), [6.6(1)](lean/RMCompactHE/Construction.lean#L3162) and [6.6(2)](lean/RMCompactHE/WallaceBoot.lean#L2287). A theorem with type $A\to B$ can pass an axiom audit because the proof takes $A$ as an argument. The audit cannot supply a proof of $A$.

The security theorem quantifies over [`CompModel`](lean/RMCompactHE/Prelim.lean#L1063). A [distinguisher](lean/RMCompactHE/Prob.lean#L760) consists of an acceptance probability for each classical input and a time label. An admissibility predicate restricts which pairs qualify. [The concrete instance](lean/RMCompactHE/Prelim.lean#L1084) includes randomized Boolean circuits and closes them under specified transformations. For instance, [affine preprocessing](lean/RMCompactHE/Prelim.lean#L931) bounds how many input bits each output reads. It does not charge for sampling the mixture of maps. This is a real restriction on what the formal theorem says about computational cost. The paper's single-call reduction is a reasonable route to a quantum interpretation, but the circuit implementation and resource justification remain outside Lean.

## Clarifications I would ask for before submission

1. **Separate mathematical size bounds from uniform algorithm claims.** [Corollary 7.6(b)](security.tex#L127) allows *any* positive real scaling constants. [Lean](lean/RMCompactHE/Security.lean#L7347) takes real ceilings, and [scheme costs](lean/RMCompactHE/Construction.lean#L2989) are assigned formulas. A uniform algorithm cannot in general compute that schedule for an arbitrary real constant. Indeed $a(\lambda)/\sqrt{\log_2\lambda}$ would approximate $c_1$ to within $1/\sqrt{\log_2\lambda}$ once the minimum cutoff is inactive. I would give integer schedules for the existence claim, for example with $b=\lceil\log_2(\lambda+2)\rceil$, use $\lceil\sqrt b\rceil$ and $\lceil b/\lceil\log_2 b\rceil\rceil$ for $\lambda\ge1$, keeping the same minima. These preserve the asymptotic orders and would need their own link to the formal parameter choices. This is a repairable qualification to the generality of the statement.
2. **State the coin model explicitly.** Lean uses exact real Bernoulli laws. For the [relaxed family](lean/RMCompactHE/Security.lean#L3818) it chooses $n_0=\max(256,\lambda^2)$. Exact sampling of $1/(4\lambda)$ with a bounded number of fair coin flips is impossible for general $\lambda$. The [paper already gives a dyadic alternative](security.tex#L135), and $n_0=n^2$ makes the leveraged family dyadic. I would use these choices explicitly for strict worst-case runtime claims.
3. **Specify what the adaptive evaluator sees.** The [base FHE record](lean/RMCompactHE/Prelim.lean#L1701) tests two hops, with a unary second circuit. The stronger [adaptive program](lean/RMCompactHE/Correctness.lean#L4464) keeps all prior ciphertexts, can choose later circuits and input wires from its history, and checks every stored output. It has predetermined counts of fresh encryptions and hops and a gate budget. Its continuation sees the converted ciphertext. The [paper](security.tex#L76) also discusses seeing the raw ciphertext. In that experiment charge the failure probability for each honest encryption and its single conversion **before** observing the raw sample. An average over encryption coins is insufficient for a bound conditional on each observed sample. Also, the [good-key predicates](lean/RMCompactHE/Correctness.lean#L4602) assert existence of compatible internal keys on returned key tuples. The paper phrases the event on the actual full transcript.
4. **Keep concrete claims local to the experiment.** At $n=4096$ with $\kappa=128$, I independently obtained $-\log_2$ of the composite NAND error bound of **115.8893** for binary and **120.0872** for two-block degree 8. These agree with [§8](eval.tex#L39). The calculation minimizes each operation's bound over the allowed $s$ and adds twice the refresh bound to the raw NAND bound. At the same $n_0=2^{19}$, the first term alone of Lean's generic entry bound is $2^{129}\exp(-7\sqrt{2^{19}}/1152)\approx2^{122.65}$. That upper bound is vacuous at this setting. It says nothing adverse about the actual failure rate. It explains why the single-gate number cannot be used as a guarantee for a fresh-input computation.

Two further scale checks help put the experiments in perspective. At $n=2048$, the evaluated ciphertext is **512 bytes**, while I get about **$2^{837.8}$ bytes per level** even for the smallest seeded two-block example in the table. The [formal binary asymptotic estimate](lean/RMCompactHE/Security.lean#L2638) uses the sufficient cutoff $a\ge65537$ for one proof, whereas the [two-block internal bound](lean/RMCompactHE/Security.lean#L834) gives $2^{-0.014n}$ for $a\ge9$. Neither cutoff is a minimum usable parameter or a security estimate.

The [client benchmark](eval.tex#L17) omits evaluation-key generation and decrypts synthetic evaluated ciphertexts. The [toy evaluator](eval.tex#L72) uses a modified scheme at $n=4$. The [4,096-gate simulation](scripts/verify_fhe_multihop.py#L383) computes phases with the secret keys and draws fresh mask noise. The [depth estimator](scripts/verify_fhe_multihop.py#L130) has a separate schedule from the compiled Lean circuit. I checked the source and recomputed the numerical examples above independently. I did not rerun the benchmarks.

## Directions for further study

### 1. How far can the proof of Theorem 5.1 extend beyond the top degree?

I would prioritize this question for a theory project. [Corollary 4.7](lean/RMCompactHE/HardnessDefs.lean#L3256) identifies the distribution through degree $d^*$ with ordinary LPN after a change of basis. [Theorem 5.1](lean/RMCompactHE/LinearTests.lean#L2038) gives a different guarantee at $D^*=h_{\rm mask}d^*$. It first bounds the bias of linear functionals of the hidden noise $E$ at that degree. Its public guarantee bounds the distinguishing advantage of an observer who sees $U$ and makes a limited number of linear queries to the top-degree coefficients of $Y$.

The [draft leaves the intermediate degrees open](cryptanalysis.tex#L33). The mathematical obstacle is that $x_i^2=x_i$ sends products with overlapping variables into lower degrees. Those terms disappear from the top degree and contribute to the very coefficients a more general theorem would need to cover.

A useful distinction is between a guarantee for each degree separately and one for several degrees observed together. Even two individually fair bits can be perfectly correlated. A joint theorem would therefore say something new even if every individual degree were understood. The fraction of coefficients covered tells us little about this distinction. A result restricted to linear queries would still leave the full-table premise of Assumption 4.2 open.

### 2. How much smaller could the evaluation key be with fixed selectors?

For a fixed acyclic circuit, consider sampling the indices once per table at key generation and folding them into the gate polynomial. Removing the selector variables leaves $n_0+n$ variables for entry, $2n$ for refresh and $4n$ for XOR and raw NAND. At $n=2048$, $n_0=2^{17}$ and the same degree cap $D^*=48$, I get the following estimates using the [draft's seeded storage formula](eval.tex#L12).

| Selector choice | Entry table, $\log_2$ bytes | One level (refresh, XOR and NAND), $\log_2$ bytes |
|---|---:|---:|
| [Two-block selectors](construction.tex#L116) | 839.7 | 837.8 |
| Fixed indices per table, hypothetical | 622.1 | 429.9 |

The entry table would dominate storage even after this substantial reduction. The first proof obligation is fixed-circuit correctness when multiple gates share the same sampled indices. With every selector fixed, a given table and ciphertext always produce the same output. Theorem 7.3 relies on fresh coins for each call, so its adaptive guarantee does not carry over. The modified key distribution would also need its own security justification.

### 3. Can the concrete bounds certify an entire computation?

I would start with two honest encryptions, both entry conversions and one NAND at the $n=4096$ setting discussed above. Report the probability of sampling a bad key separately from the failure bound conditional on a good key. The immediate question is whether a sharper analysis of fresh encryption and conversion can give a useful bound at the reported $n_0$. This would connect the gate estimates in §8 to a computation that begins with plaintext inputs.

### 4. Can Lean verify the adaptive experiment as written?

The [correspondence table](lean/CORRESPONDENCE.md#L81) identifies two differences in Theorem 7.3. A focused formalization project would retain the actual internal keys sampled during setup and let the adaptive evaluator see each raw fresh ciphertext before its single conversion. The target is the same cumulative failure bound under the paper's stated budgets. This would settle precisely which observations the reuse guarantee permits.
