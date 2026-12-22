/-
  RMCompactHE/Correctness.lean
  Section 7.1 (Fixed-Circuit and Reused-Key Correctness):
  - Equation `(eq:maj-fail)` (`majFailProb`, `majFailProb_eq_and_le`, `berVec_maj_prob_mono`):
    Exact binomial sum and `choose(2h - 1, h) δ^h` upper bound for odd-arity majority failure.
  - Theorem 7.2 (`thm_correctness_paper`, `thm:correctness`):
    Fresh sparse-LPN encryption conditional error law `Ber(q_w)^n`, multiplicative Chernoff tail
    on `W = wt(ξ) + wt(e_u)`, single-lookup `s_op`-th factorial-moment tail bound under
    `k_op`-wise (binary Vandermonde) or `n`-wise (two-block one-hot) coordinate independence,
    and both bounds through the bad event ℬ_C for `SchemeLevel` and `SchemeLevelTwoB`.
  - Theorem 7.3 (`thm_univ_closure_paper`, `thm:univ-closure`):
    Dual-RM `T_ev`-wise Bernoulli independence (`T_ev = 2^{d* + 1} - 1`), `T_ev`-th moment
    bound via `T_ev`-wise independent indicator sums, discrete Minkowski `L^{T_ev}` triangle
    inequality, simultaneous universal table closure (`Item 1`), honest fresh-input conversion
    (`Item 2`), bootstrapping key `bk` validity, and adaptive multi-hop correctness for
    `SchemeFHE` and `SchemeBoot` with raw and converted observations.
  - Corollary 7.6(b)(ii) (`freshEncryptValid_sharp`): the two explicit fresh exponents.
-/
import RMCompactHE.Trace
import RMCompactHE.KeyTranscript
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

open scoped Classical

instance instFintypeLevelEvk {a n₀ : ℕ} {cfg : EncodingConfig a n₀} :
    Fintype (LevelEvk a n₀ cfg) :=
  Fintype.ofEquiv
    (KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a) ×
     KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a) ×
     KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a))
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩
      invFun := fun e => (e.K_xor, e.K_ref, e.K_nand)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma finDist_map_comp {X Y Z : Type*} (d : FinDist X) (f : X → Y) (g : Y → Z) :
    d.map (g ∘ f) = (d.map f).map g := by
  ext z
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_map, FinDist.prob_map]
  rfl

private lemma finDist_bind_assoc {α β γ : Type*} (d : FinDist α) (f : α → FinDist β)
    (g : β → FinDist γ) :
    (d.bind f).bind g = d.bind (fun a => (f a).bind g) := by
  ext c
  simp only [FinDist.pmf_bind, FinDist.expect_bind]

private lemma finDist_map_bind {α β γ : Type*} (d : FinDist α) (f : α → β)
    (g : β → FinDist γ) :
    (d.map f).bind g = d.bind (fun a => g (f a)) := by
  ext c
  simp only [FinDist.pmf_bind, FinDist.expect_map]

private lemma finDist_bind_map {α β γ : Type*} (d : FinDist α) (f : α → FinDist β)
    (g : β → γ) :
    (d.bind f).map g = d.bind (fun a => (f a).map g) := by
  ext c
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_bind, FinDist.prob_bind]
  refine FinDist.expect_congr d fun a _ => ?_
  rw [FinDist.prob_map]

private lemma finDist_bind_comm {α β γ : Type*} (d₁ : FinDist α) (d₂ : FinDist β)
    (f : α → β → FinDist γ) :
    (d₁.bind fun a => d₂.bind fun b => f a b) =
    (d₂.bind fun b => d₁.bind fun a => f a b) := by
  ext c
  simp only [FinDist.pmf_bind]
  unfold FinDist.expect Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma expect_ite_eq_prob {α : Type*} (d : FinDist α) (P : α → Prop) [DecidablePred P] :
    d.expect (fun a => if P a then (1 : ℝ) else 0) = d.prob P := by
  unfold FinDist.prob
  refine FinDist.expect_congr d fun a _ => ?_
  by_cases h : P a <;> simp [h]

private lemma ite_congr_iff_corr {P Q : Prop} {hP : Decidable P} {hQ : Decidable Q}
    {α : Type*} {a b : α} (hiff : P ↔ Q) :
    @ite α P hP a b = @ite α Q hQ a b := by
  by_cases h : P
  · rw [@if_pos P hP h, @if_pos Q hQ (hiff.mp h)]
  · rw [@if_neg P hP h, @if_neg Q hQ (fun hq => h (hiff.mpr hq))]

private lemma expect_le_const {α : Type*} (d : FinDist α) {g : α → ℝ} {C : ℝ}
    (h : ∀ a, g a ≤ C) : d.expect g ≤ C :=
  (FinDist.expect_mono d h).trans (by rw [FinDist.expect_const])

private lemma expect_le_prob_not_add {α : Type*} (d : FinDist α) (P : α → Prop)
    {g : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg1 : ∀ a, g a ≤ 1)
    (hok : ∀ a, P a → g a ≤ C) :
    d.expect g ≤ d.prob (fun a => ¬ P a) + C := by
  have hpt : ∀ a, g a ≤ (if ¬ P a then (1 : ℝ) else 0) + C := by
    intro a
    by_cases ha : P a
    · rw [if_neg (not_not.mpr ha), zero_add]; exact hok a ha
    · rw [if_pos ha]; linarith [hg1 a]
  refine (FinDist.expect_mono d hpt).trans ?_
  rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]

lemma prob_bind_le_prob_not_add {α β : Type*} {d : FinDist α} {f : α → FinDist β}
    (P : α → Prop) {Q : β → Prop} (C : ℝ) (hC : 0 ≤ C)
    (hok : ∀ a, P a → (f a).prob Q ≤ C) :
    (d.bind f).prob Q ≤ d.prob (fun a => ¬ P a) + C := by
  rw [FinDist.prob_bind]
  exact expect_le_prob_not_add d P (g := fun a => (f a).prob Q) hC
    (fun a => FinDist.prob_le_one (f a) Q) hok

private lemma prob_pure_eq {α : Type*} (a : α) (P : α → Prop) [DecidablePred P] :
    (FinDist.pure a).prob P = if P a then 1 else 0 := by
  classical
  unfold FinDist.prob
  rw [FinDist.expect_pure]
  by_cases h : P a <;> simp [h]

lemma piFin_prob_not_forall_le {α : Type*} :
    ∀ {m : ℕ} (ds : Fin m → FinDist α) (Qs : Fin m → α → Prop),
      (FinDist.piFin ds).prob (fun xs => ¬ ∀ i : Fin m, Qs i (xs i)) ≤
      ∑ i : Fin m, (ds i).prob (fun x => ¬ Qs i x)
  | 0, ds, Qs => by
      unfold FinDist.piFin
      rw [prob_pure_eq]
      simp
  | m + 1, ds, Qs => by
      unfold FinDist.piFin
      rw [FinDist.prob_bind, Fin.sum_univ_succ]
      exact expect_le_prob_not_add (ds 0) (Qs 0)
        (C := ∑ i : Fin m, (ds i.succ).prob (fun x => ¬ Qs i.succ x))
        (Finset.sum_nonneg fun _ _ => FinDist.prob_nonneg _ _)
        (fun _ => FinDist.prob_le_one _ _)
        (fun x₀ hx0 => by
          rw [FinDist.prob_map]
          refine (FinDist.prob_mono _ fun xs hnot => fun hall =>
            hnot (fun i => Fin.cases hx0 hall i)).trans ?_
          exact piFin_prob_not_forall_le (fun i => ds i.succ) (fun i => Qs i.succ))

private lemma prob_congr {α : Type*} (d : FinDist α) {P Q : α → Prop}
    (h : ∀ a, P a ↔ Q a) : d.prob P = d.prob Q :=
  le_antisymm (FinDist.prob_mono d fun a ha => (h a).mp ha)
              (FinDist.prob_mono d fun a ha => (h a).mpr ha)

/-! ## Section 7.1a: Majority Failure Probability (`eq:maj-fail`) -/

/-- Exact binomial failure probability `ε_maj(2h - 1, δ) = ∑_{ι=h}^{2h-1} choose(2h-1, ι) δ^ι (1 - δ)^{2h-1-ι}`
of a majority vote over `ℓ = 2h - 1` independent `Ber(δ)` bits (`eq:maj-fail`). -/
def majFailProb (h : ℕ) (δ : ℝ) : ℝ :=
  ∑ ι ∈ Finset.Icc h (2 * h - 1),
    ((2 * h - 1).choose ι : ℝ) * δ ^ ι * (1 - δ) ^ ((2 * h - 1) - ι)

/-- Per-coordinate output error rate bounds `p_ref`, `p_xor`, `p_nand` (`security.tex`). -/
def pRefRate (p : ℝ) (h_maj : ℕ) (δ_inv : ℝ) : ℝ :=
  p + majFailProb h_maj δ_inv

def pXorRate (p : ℝ) (h_maj : ℕ) (δ_inv : ℝ) : ℝ :=
  p + 2 * majFailProb h_maj δ_inv

def pNandRate (p : ℝ) (h' : ℕ) (δ_mid : ℝ) : ℝ :=
  p + 2 * majFailProb h' δ_mid

/-- Odd-arity majority threshold characterization: for `ℓ = 2h - 1` (`h ≥ 1`),
`majBool z = 1 ↔ h ≤ wt z`. -/
lemma majBool_eq_one_iff {h : ℕ} (hh : 1 ≤ h) (z : Fin (2 * h - 1) → F2) :
    majBool z = 1 ↔ h ≤ wt z := by
  unfold majBool
  constructor
  · intro hm
    by_contra hlt
    rw [if_neg (by omega)] at hm
    exact f2_one_ne_zero hm.symm
  · intro hge
    exact if_pos (by omega)

lemma majBool_eq_zero_iff {h : ℕ} (hh : 1 ≤ h) (z : Fin (2 * h - 1) → F2) :
    majBool z = 0 ↔ wt z < h := by
  constructor
  · intro hm
    by_contra hge
    have h1 := (majBool_eq_one_iff hh z).mpr (Nat.le_of_not_lt hge)
    exact f2_one_ne_zero (h1.symm.trans hm)
  · intro hlt
    rcases f2_eq_zero_or_one (majBool z) with h0 | h1
    · exact h0
    · exact absurd ((majBool_eq_one_iff hh z).mp h1) (Nat.not_le_of_lt hlt)

/-- Odd-arity majority commutes with constant bit shift:
`Maj_{2h-1}(b 𝟏 + e) = b + Maj_{2h-1}(e)` for every `b ∈ 𝔽₂`. -/
lemma majBool_add_const {h : ℕ} (hh : 1 ≤ h) (b : F2) (e : Fin (2 * h - 1) → F2) :
    majBool (fun t => b + e t) = b + majBool e := by
  rcases f2_eq_zero_or_one b with rfl | rfl
  · simp
  · have hsum : wt (fun t => (1 : F2) + e t) + wt e = 2 * h - 1 := by
      unfold wt
      have hpart :
          (Finset.univ.filter (fun t : Fin (2 * h - 1) => (1 : F2) + e t ≠ 0)) ∪
          (Finset.univ.filter (fun t : Fin (2 * h - 1) => e t ≠ 0)) = Finset.univ := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases f2_eq_zero_or_one (e t) with he | he <;> simp [he]
      have hdisj :
          Disjoint
            (Finset.univ.filter (fun t : Fin (2 * h - 1) => (1 : F2) + e t ≠ 0))
            (Finset.univ.filter (fun t : Fin (2 * h - 1) => e t ≠ 0)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have h1 := (Finset.mem_filter.mp ht1).2
        have h2 := (Finset.mem_filter.mp ht2).2
        rcases f2_eq_zero_or_one (e t) with he0 | he1
        · exact h2 he0
        · rw [he1] at h1; exact h1 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    by_cases hge : h ≤ wt e
    · have hm1 : majBool e = 1 := (majBool_eq_one_iff hh e).mpr hge
      have hm0 : majBool (fun t => (1 : F2) + e t) = 0 :=
        (majBool_eq_zero_iff hh _).mpr (by omega)
      rw [hm1, hm0]; decide
    · have hm0 : majBool e = 0 := (majBool_eq_zero_iff hh e).mpr (Nat.lt_of_not_ge hge)
      have hm1 : majBool (fun t => (1 : F2) + e t) = 1 :=
        (majBool_eq_one_iff hh _).mpr (by omega)
      rw [hm0, hm1, add_zero]

/-- Point mass of `Ber(δ)^ℓ` at `z : Fin ℓ → 𝔽₂`. -/
lemma berVec_pmf {ℓ : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Fin ℓ → F2) :
    (FinDist.berVec ℓ δ hδ0 hδ1).pmf z = δ ^ (wt z) * (1 - δ) ^ (ℓ - wt z) := by
  unfold FinDist.berVec
  rw [FinDist.pmf_piFintype]
  let S₁ := Finset.univ.filter (fun t : Fin ℓ => z t ≠ 0)
  let S₀ := Finset.univ.filter (fun t : Fin ℓ => z t = 0)
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext t; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ne_or_eq (z t) 0
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro t ht1 ht0
    exact (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht0).2
  have hcard1 : S₁.card = wt z := rfl
  have hcard0 : S₀.card = ℓ - wt z := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard1] at hc
    omega
  rw [← hunion, Finset.prod_union hdisj]
  have hp1 : (∏ t ∈ S₁, (FinDist.ber δ hδ0 hδ1).pmf (z t)) = δ ^ S₁.card := by
    have hcongr : ∀ t ∈ S₁, (FinDist.ber δ hδ0 hδ1).pmf (z t) = δ := by
      intro t ht
      have hne := (Finset.mem_filter.mp ht).2
      rcases f2_eq_zero_or_one (z t) with h0 | h1
      · exact (hne h0).elim
      · rw [h1, FinDist.pmf_ber_one]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  have hp0 : (∏ t ∈ S₀, (FinDist.ber δ hδ0 hδ1).pmf (z t)) = (1 - δ) ^ S₀.card := by
    have hcongr : ∀ t ∈ S₀, (FinDist.ber δ hδ0 hδ1).pmf (z t) = 1 - δ := by
      intro t ht
      rw [(Finset.mem_filter.mp ht).2, FinDist.pmf_ber_zero]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  rw [hp1, hp0, hcard1, hcard0]

/-- Number of binary vectors in `𝔽₂^ℓ` of Hamming weight `ι` is `choose(ℓ, ι)`. -/
lemma card_wt_eq (ℓ ι : ℕ) :
    (Finset.univ.filter (fun z : Fin ℓ → F2 => wt z = ι)).card = ℓ.choose ι := by
  have hbij :
      (Finset.univ.filter (fun z : Fin ℓ → F2 => wt z = ι)).card =
        ((Finset.univ : Finset (Fin ℓ)).powersetCard ι).card := by
    refine Finset.card_bij
      (fun z _ => Finset.univ.filter (fun t : Fin ℓ => z t ≠ 0))
      (fun z hz => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun z₁ _ z₂ _ hEq => by
        ext t
        have hmem : (t ∈ Finset.univ.filter (fun i => z₁ i ≠ 0)) ↔
                    (t ∈ Finset.univ.filter (fun i => z₂ i ≠ 0)) := by rw [hEq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases f2_eq_zero_or_one (z₁ t) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (z₂ t) with h2 | h2
        · rw [h1, h2]
        · exfalso; exact (hmem.mpr (by rw [h2]; exact f2_one_ne_zero)) h1
        · exfalso; exact (hmem.mp (by rw [h1]; exact f2_one_ne_zero)) h2
        · rw [h1, h2])
      (fun S hS => by
        have hSc : S.card = ι := (Finset.mem_powersetCard.mp hS).2
        have hfilt : Finset.univ.filter (fun t : Fin ℓ => indVec S t ≠ 0) = S := by
          ext t; by_cases ht : t ∈ S <;> simp [indVec, ht]
        refine ⟨indVec S, ?_, hfilt⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by unfold wt; rw [hfilt, hSc]⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Equation `(eq:maj-fail)`:**
For `h ≥ 1`, `ℓ = 2h - 1`, and `δ ∈ [0, 1]`, the probability that a majority of `ℓ` independent
`Ber(δ)` bits equals `1` is `majFailProb h δ`, and satisfies `majFailProb h δ ≤ choose(ℓ, h) δ^h`. -/
theorem majFailProb_eq_and_le {h : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (FinDist.berVec (2 * h - 1) δ hδ0 hδ1).prob (fun z => majBool z = 1) = majFailProb h δ ∧
    majFailProb h δ ≤ ((2 * h - 1).choose h : ℝ) * δ ^ h := by
  let ℓ := 2 * h - 1
  have heq : (FinDist.berVec ℓ δ hδ0 hδ1).prob (fun z => majBool z = 1) = majFailProb h δ := by
    rw [FinDist.prob_fintype]
    have hfilt_eq :
        Finset.univ.filter (fun z : Fin ℓ → F2 => majBool z = 1) =
        (Finset.Icc h ℓ).biUnion (fun ι => Finset.univ.filter (fun z : Fin ℓ → F2 => wt z = ι)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      rw [majBool_eq_one_iff hh z]
      have hwt_le : wt z ≤ ℓ :=
        (Finset.card_le_univ _).trans (by simp [ℓ])
      exact ⟨fun hge => ⟨wt z, ⟨hge, hwt_le⟩, rfl⟩, fun ⟨_, ⟨hge, _⟩, hw⟩ => hw ▸ hge⟩
    have hdisj :
        Set.PairwiseDisjoint (↑(Finset.Icc h ℓ))
          (fun ι : ℕ => Finset.univ.filter (fun z : Fin ℓ → F2 => wt z = ι)) := by
      intro ι₁ _ ι₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact hne (((Finset.mem_filter.mp hz1).2).symm.trans (Finset.mem_filter.mp hz2).2)
    rw [hfilt_eq, Finset.sum_biUnion hdisj]
    unfold majFailProb
    refine Finset.sum_congr rfl fun ι _ => ?_
    have hconst :
        ∀ z ∈ Finset.univ.filter (fun z : Fin ℓ → F2 => wt z = ι),
          (FinDist.berVec ℓ δ hδ0 hδ1).pmf z = δ ^ ι * (1 - δ) ^ (ℓ - ι) := by
      intro z hz
      rw [berVec_pmf hδ0 hδ1 z, (Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_wt_eq, nsmul_eq_mul]
    ring
  refine ⟨heq, ?_⟩
  rw [← heq]
  have hp_eq :
      (FinDist.berVec ℓ δ hδ0 hδ1).prob (fun z => majBool z = 1) =
      (FinDist.berVec ℓ δ hδ0 hδ1).prob (fun z => h - 1 < wt z) := by
    refine prob_congr _ fun z => ?_
    rw [majBool_eq_one_iff hh z]
    omega
  rw [hp_eq]
  have hmark := FinDist.factorial_moment_markov
    (n := ℓ) (s := h) (t := h - 1)
    (FinDist.berVec ℓ δ hδ0 hδ1) (q := δ ^ h) (by omega)
    (fun J hJ => by
      have hJc : J.card = h := (Finset.mem_powersetCard.mp hJ).2
      unfold FinDist.berVec
      rw [FinDist.expect_piFintype_prod _ J (fun _ b => bitReal b)]
      simp only [FinDist.expect_ber_bitReal, Finset.prod_const, hJc, le_rfl])
  have hsub1 : h - 1 + 1 = h := by omega
  rw [hsub1, Nat.choose_self, Nat.cast_one, div_one] at hmark
  exact hmark

lemma majFailProb_nonneg {h : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ majFailProb h δ := by
  rw [← (majFailProb_eq_and_le hh hδ0 hδ1).1]
  exact FinDist.prob_nonneg _ _

/-- Monotonicity of odd-arity majority failure probability via independent product coupling:
for `0 ≤ q ≤ δ ≤ 1`, `Pr_{z ← Ber(q)^{2h-1}}[majBool z = 1] ≤ majFailProb h δ`. -/
lemma berVec_maj_prob_mono {h : ℕ} (hh : 1 ≤ h) {q δ : ℝ}
    (hq0 : 0 ≤ q) (hqδ : q ≤ δ) (hδ1 : δ ≤ 1) :
    (FinDist.berVec (2 * h - 1) q hq0 (hqδ.trans hδ1)).prob (fun z => majBool z = 1) ≤
      majFailProb h δ := by
  have hδ0 : 0 ≤ δ := hq0.trans hqδ
  by_cases hδ_zero : δ = 0
  · have hq_zero : q = 0 := le_antisymm (hqδ.trans hδ_zero.le) hq0
    subst hδ_zero; subst hq_zero
    exact (majFailProb_eq_and_le hh le_rfl (by norm_num)).1.le
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
    let r : ℝ := q / δ
    have hr0 : 0 ≤ r := div_nonneg hq0 hδ0
    have hr1 : r ≤ 1 := (div_le_one hδ_pos).mpr hqδ
    let pairDist := (FinDist.ber δ hδ0 hδ1).prod (FinDist.ber r hr0 hr1)
    have hmul_ber : pairDist.map (fun uv => uv.1 * uv.2) = FinDist.ber q hq0 (hqδ.trans hδ1) := by
      apply FinDist.eq_ber_of_expect_charF2
      rw [FinDist.expect_map, FinDist.expect_prod]
      simp only [FinDist.expect_ber, mul_zero, zero_mul, one_mul, charF2_zero, charF2_one]
      have hδr : δ * r = q := mul_div_cancel₀ q hδ_zero
      linarith
    have hfst_ber : pairDist.map Prod.fst = FinDist.ber δ hδ0 hδ1 := by
      apply FinDist.eq_ber_of_expect_charF2
      rw [FinDist.expect_map, FinDist.expect_prod]
      simp only [FinDist.expect_ber, charF2_zero, charF2_one]
      ring
    let D := FinDist.piFintype (fun _ : Fin (2 * h - 1) => pairDist)
    have hD_q :
        D.map (fun f t => (f t).1 * (f t).2) =
          FinDist.berVec (2 * h - 1) q hq0 (hqδ.trans hδ1) := by
      unfold FinDist.berVec
      rw [← hmul_ber]
      exact (piFintype_map pairDist (fun uv => uv.1 * uv.2)).symm
    have hD_δ :
        D.map (fun f t => (f t).1) = FinDist.berVec (2 * h - 1) δ hδ0 hδ1 := by
      unfold FinDist.berVec
      rw [← hfst_ber]
      exact (piFintype_map pairDist Prod.fst).symm
    rw [← (majFailProb_eq_and_le hh hδ0 hδ1).1, ← hD_q, ← hD_δ,
      FinDist.prob_map, FinDist.prob_map]
    refine FinDist.prob_mono D fun f hf => ?_
    rw [majBool_eq_one_iff hh] at hf ⊢
    refine hf.trans ?_
    unfold wt
    refine Finset.card_le_card fun t ht => ?_
    have hne := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun h0 => hne ?_⟩
    dsimp only at h0 ⊢
    rw [h0, zero_mul]

/-! ## Section 7.1b: Fresh Sparse-LPN Encryption Error Law and Tail Bound -/

/-- Conditional Bernoulli error rate `q_w = (1 - (1 - 2 p_0)^{w + 1}) / 2` of fresh encryption
given `W = wt(ξ) + wt(e_u) = w` (`security.tex`). -/
def freshCondRate (n₀ w : ℕ) : ℝ :=
  (1 - (1 - 2 * freshNoiseRate n₀) ^ (w + 1)) / 2

lemma freshCondRate_bounds {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (w : ℕ) :
    0 ≤ freshCondRate n₀ w ∧
    freshCondRate n₀ w ≤ 1 ∧
    freshCondRate n₀ w ≤ ((w + 1 : ℕ) : ℝ) * freshNoiseRate n₀ := by
  unfold freshCondRate
  have hp0 : 0 ≤ freshNoiseRate n₀ := freshNoiseRate_nonneg n₀
  have hp4 : freshNoiseRate n₀ ≤ 1 / 4 := freshNoiseRate_le_quarter hn₀
  have hbase0 : 0 ≤ 1 - 2 * freshNoiseRate n₀ := by linarith
  have hbase1 : 1 - 2 * freshNoiseRate n₀ ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - 2 * freshNoiseRate n₀) ^ (w + 1) := pow_nonneg hbase0 _
  have hpow1 : (1 - 2 * freshNoiseRate n₀) ^ (w + 1) ≤ 1 := pow_le_one₀ hbase0 hbase1
  have hlin : ∀ m : ℕ, 1 - (1 - 2 * freshNoiseRate n₀) ^ m ≤ 2 * (m : ℝ) * freshNoiseRate n₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hm0 : 0 ≤ 1 - (1 - 2 * freshNoiseRate n₀) ^ m :=
          sub_nonneg.mpr (pow_le_one₀ hbase0 hbase1)
        have hstep :
            1 - (1 - 2 * freshNoiseRate n₀) ^ (m + 1) =
              (1 - (1 - 2 * freshNoiseRate n₀) ^ m) * (1 - 2 * freshNoiseRate n₀) +
                2 * freshNoiseRate n₀ := by
          rw [pow_succ]; ring
        rw [hstep]
        have hmul_le :
            (1 - (1 - 2 * freshNoiseRate n₀) ^ m) * (1 - 2 * freshNoiseRate n₀) ≤
              (2 * (m : ℝ) * freshNoiseRate n₀) * 1 :=
          mul_le_mul ih hbase1 hbase0 (by positivity)
        push_cast
        linarith
  have hw1 := hlin (w + 1)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Re-indexing `berMat m n p` into `n` independent column distributions `berVec m p`. -/
private lemma berMat_eq_piFintype_cols (m n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist.berMat m n p hp0 hp1 =
      (FinDist.piFintype (fun _ : Fin n => FinDist.berVec m p hp0 hp1)).map
        (fun (cols : Fin n → Fin m → F2) => Matrix.of (fun i j => cols j i)) := by
  ext M
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  change ((FinDist.piFintype (fun _ : Fin m × Fin n => FinDist.ber p hp0 hp1)).map
    (fun (f : Fin m × Fin n → F2) => Matrix.of (fun i j => f (i, j)))).prob
      (fun A => A = M) = _
  unfold FinDist.berVec
  rw [FinDist.prob_map, FinDist.prob_map, FinDist.prob_fintype, FinDist.prob_fintype]
  have hf1 :
      Finset.univ.filter (fun (f : Fin m × Fin n → F2) =>
        Matrix.of (fun i j => f (i, j)) = M) =
      {(fun ij => M ij.1 ij.2)} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by ext ⟨i, j⟩; exact congrFun (congrFun h i) j,
           fun h => by subst h; rfl⟩
  have hf2 :
      Finset.univ.filter (fun (cols : Fin n → Fin m → F2) =>
        Matrix.of (fun i j => cols j i) = M) =
      {(fun j i => M i j)} := by
    ext cols
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by ext j i; exact congrFun (congrFun h i) j,
           fun h => by subst h; rfl⟩
  rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton,
    FinDist.pmf_piFintype, FinDist.pmf_piFintype]
  simp_rw [FinDist.pmf_piFintype]
  rw [Fintype.prod_prod_type, Finset.prod_comm]

/-- Character expectation of `⟨v, ξ⟩ = ∑_i v_i ξ_i` under `v ← Ber(p)^{n₀}` equals `(1 - 2p)^{wt(ξ)}`. -/
private lemma expect_charF2_dot_berVec {n₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ξ : Fin n₀ → F2) :
    (FinDist.berVec n₀ p hp0 hp1).expect (fun v => charF2 (∑ i : Fin n₀, v i * ξ i)) =
      (1 - 2 * p) ^ (wt ξ) := by
  let S := Finset.univ.filter (fun i : Fin n₀ => ξ i ≠ 0)
  have hrew : ∀ v : Fin n₀ → F2,
      charF2 (∑ i : Fin n₀, v i * ξ i) = ∏ i ∈ S, charF2 (v i) := by
    intro v
    have hsum_S : (∑ i : Fin n₀, v i * ξ i) = ∑ i ∈ S, v i := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne := (Finset.mem_filter.mp hi).2
        rcases f2_eq_zero_or_one (ξ i) with h0 | h1
        · exact (hne h0).elim
        · rw [h1, mul_one]
      · intro i _ hnot
        have h0 : ξ i = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [h0, mul_zero]
    rw [hsum_S]
    induction S using Finset.induction_on with
    | empty => simp [charF2_zero]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, charF2_add, ih]
  have hcongr :
      (FinDist.berVec n₀ p hp0 hp1).expect (fun v => charF2 (∑ i : Fin n₀, v i * ξ i)) =
      (FinDist.berVec n₀ p hp0 hp1).expect (fun v => ∏ i ∈ S, charF2 (v i)) :=
    FinDist.expect_congr _ fun v _ => hrew v
  rw [hcongr]
  unfold FinDist.berVec
  rw [FinDist.expect_piFintype_prod _ S (fun _ b => charF2 b)]
  simp only [FinDist.expect_ber_charF2, Finset.prod_const]
  rfl

/-- Exact conditional product law `(E_0ᵀ ξ + S_initᵀ e_u + e_v) = Ber(q_w)^n` for fixed `(ξ, e_u)`
with `w = wt(ξ) + wt(e_u)` (`security.tex`). -/
lemma freshErrorCondLaw {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (ξ e_u : Fin n₀ → F2) :
    let p₀ := freshNoiseRate n₀
    let hp0 := freshNoiseRate_nonneg n₀
    let hp1 := freshNoiseRate_le_one hn₀
    let hb := freshCondRate_bounds hn₀ (wt ξ + wt e_u)
    ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
      (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
        (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
          E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v) =
      FinDist.berVec n (freshCondRate n₀ (wt ξ + wt e_u)) hb.1 hb.2.1 := by
  dsimp only
  let p₀ := freshNoiseRate n₀
  let hp0 := freshNoiseRate_nonneg n₀
  let hp1 := freshNoiseRate_le_one hn₀
  let hb := freshCondRate_bounds hn₀ (wt ξ + wt e_u)
  let colDist : FinDist ((Fin n₀ → F2) × (Fin n₀ → F2) × F2) :=
    (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s_col =>
      (FinDist.berVec n₀ p₀ hp0 hp1).bind fun e_col =>
        (FinDist.ber p₀ hp0 hp1).map fun ev_b => (s_col, e_col, ev_b)
  let colBit : ((Fin n₀ → F2) × (Fin n₀ → F2) × F2) → F2 :=
    fun c => (∑ i : Fin n₀, c.2.1 i * ξ i) + (∑ i : Fin n₀, c.1 i * e_u i) + c.2.2
  have hcol_ber :
      colDist.map colBit =
        FinDist.ber (freshCondRate n₀ (wt ξ + wt e_u)) hb.1 hb.2.1 := by
    apply FinDist.eq_ber_of_expect_charF2
    dsimp [colDist, colBit]
    rw [FinDist.expect_map, FinDist.expect_bind]
    simp_rw [FinDist.expect_bind, FinDist.expect_map, charF2_add]
    have h1 : ∀ s_col e_col : Fin n₀ → F2,
        (FinDist.ber p₀ hp0 hp1).expect
          (fun ev_b => (charF2 (∑ i, e_col i * ξ i) * charF2 (∑ i, s_col i * e_u i)) * charF2 ev_b) =
        (charF2 (∑ i, e_col i * ξ i) * charF2 (∑ i, s_col i * e_u i)) * (1 - 2 * p₀) := by
      intro s_col e_col
      rw [FinDist.expect_smul, FinDist.expect_ber_charF2]
    simp_rw [h1]
    have h2 : ∀ s_col : Fin n₀ → F2,
        (FinDist.berVec n₀ p₀ hp0 hp1).expect
          (fun e_col => (charF2 (∑ i, e_col i * ξ i) * charF2 (∑ i, s_col i * e_u i)) * (1 - 2 * p₀)) =
        charF2 (∑ i, s_col i * e_u i) * ((1 - 2 * p₀) ^ (wt ξ) * (1 - 2 * p₀)) := by
      intro s_col
      have hrew :
          (fun e_col : Fin n₀ → F2 =>
            (charF2 (∑ i, e_col i * ξ i) * charF2 (∑ i, s_col i * e_u i)) * (1 - 2 * p₀)) =
          (fun e_col : Fin n₀ → F2 =>
            (charF2 (∑ i, s_col i * e_u i) * (1 - 2 * p₀)) * charF2 (∑ i, e_col i * ξ i)) := by
        ext e_col; ring
      rw [hrew, FinDist.expect_smul, expect_charF2_dot_berVec]
      ring
    simp_rw [h2]
    have hrew3 :
        (fun s_col : Fin n₀ → F2 =>
          charF2 (∑ i, s_col i * e_u i) * ((1 - 2 * p₀) ^ (wt ξ) * (1 - 2 * p₀))) =
        (fun s_col : Fin n₀ → F2 =>
          ((1 - 2 * p₀) ^ (wt ξ) * (1 - 2 * p₀)) * charF2 (∑ i, s_col i * e_u i)) := by
      ext s_col; ring
    rw [hrew3, FinDist.expect_smul, expect_charF2_dot_berVec]
    unfold freshCondRate
    have hpow_eq :
        ((1 - 2 * p₀) ^ (wt ξ) * (1 - 2 * p₀)) * (1 - 2 * p₀) ^ (wt e_u) =
        (1 - 2 * p₀) ^ (wt ξ + wt e_u + 1) := by
      rw [pow_add, pow_add, pow_one]; ring
    dsimp [p₀] at hpow_eq
    rw [hpow_eq]; ring
  -- Compare `.pmf y` on both sides directly via column factorization:
  have htriple :
      ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
        (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
          (FinDist.berVec n p₀ hp0 hp1).map fun e_v => (S_init, E₀, e_v)) =
      (FinDist.piFintype (fun _ : Fin n => colDist)).map
        (fun cols =>
          (Matrix.of (fun i j => (cols j).1 i),
           Matrix.of (fun i j => (cols j).2.1 i),
           fun j => (cols j).2.2)) := by
    simp_rw [berMat_eq_piFintype_cols, finDist_map_bind]
    ext ⟨S_init, E₀, e_v⟩
    rw [FinDist.pmf_bind]
    simp_rw [FinDist.pmf_bind, FinDist.pmf_map_fintype]
    rw [FinDist.expect_fintype]
    simp_rw [FinDist.expect_fintype]
    have huniq_rhs :
        Finset.univ.filter
          (fun (cols : Fin n → (Fin n₀ → F2) × (Fin n₀ → F2) × F2) =>
            (Matrix.of (fun i j => (cols j).1 i),
             Matrix.of (fun i j => (cols j).2.1 i),
             fun j => (cols j).2.2) =
            (S_init, E₀, e_v)) =
        {(fun j => (fun i => S_init i j, fun i => E₀ i j, e_v j))} := by
      ext cols
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hS, hE, he⟩
        ext j
        · exact congrFun (congrFun hS _) j
        · exact congrFun (congrFun hE _) j
        · exact congrFun he j
      · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
    rw [huniq_rhs, Finset.sum_singleton, FinDist.pmf_piFintype]
    rw [Finset.sum_eq_single (fun j i => S_init i j)]
    · rw [Finset.sum_eq_single (fun j i => E₀ i j)]
      · have hM_of : ∀ M : Matrix (Fin n₀) (Fin n) F2, Matrix.of (fun i j => M i j) = M :=
          fun _ => by ext; rfl
        have hev_filt :
            Finset.univ.filter
              (fun (ev : Fin n → F2) =>
                (Matrix.of (fun i j => S_init i j),
                 Matrix.of (fun i j => E₀ i j), ev) =
                (S_init, E₀, e_v)) = {e_v} := by
          ext ev; simp [hM_of]
        rw [hev_filt, Finset.sum_singleton]
        unfold FinDist.berVec
        rw [FinDist.pmf_piFintype, FinDist.pmf_piFintype, FinDist.pmf_piFintype]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [colDist]
        unfold FinDist.berVec
        rw [FinDist.pmf_bind, FinDist.expect_fintype]
        rw [Finset.sum_eq_single (fun i => S_init i j)]
        · rw [FinDist.pmf_bind, FinDist.expect_fintype]
          rw [Finset.sum_eq_single (fun i => E₀ i j)]
          · rw [FinDist.pmf_map_fintype]
            have hb_filt :
                Finset.univ.filter
                  (fun b : F2 =>
                    ((fun i => S_init i j, fun i => E₀ i j, b) :
                      (Fin n₀ → F2) × (Fin n₀ → F2) × F2) =
                    (fun i => S_init i j, fun i => E₀ i j, e_v j)) = {e_v j} := by
              ext b; simp
            rw [hb_filt, Finset.sum_singleton]
          · intro e_c _ hne
            rw [FinDist.pmf_map_fintype]
            have hemp :
                Finset.univ.filter
                  (fun b : F2 =>
                    ((fun i => S_init i j, e_c, b) :
                      (Fin n₀ → F2) × (Fin n₀ → F2) × F2) =
                    (fun i => S_init i j, fun i => E₀ i j, e_v j)) = ∅ := by
              ext b; simp [hne]
            rw [hemp, Finset.sum_empty, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        · intro s_c _ hne
          rw [FinDist.pmf_bind, FinDist.expect_fintype]
          have h0 :
              (∑ x : Fin n₀ → F2,
                (FinDist.piFintype fun _ : Fin n₀ => FinDist.ber p₀ hp0 hp1).pmf x *
                  ((FinDist.ber p₀ hp0 hp1).map fun ev_b => (s_c, x, ev_b)).pmf
                    (fun i => S_init i j, fun i => E₀ i j, e_v j)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [FinDist.pmf_map_fintype]
            have hemp :
                Finset.univ.filter
                  (fun b : F2 =>
                    ((s_c, x, b) : (Fin n₀ → F2) × (Fin n₀ → F2) × F2) =
                    (fun i => S_init i j, fun i => E₀ i j, e_v j)) = ∅ := by
              ext b; simp [hne]
            rw [hemp, Finset.sum_empty, mul_zero]
          rw [h0, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro E_c _ hne
        have hemp :
            Finset.univ.filter
              (fun (ev : Fin n → F2) =>
                (Matrix.of (fun i j => S_init i j),
                 Matrix.of (fun i j => E_c j i), ev) =
                (S_init, E₀, e_v)) = ∅ := by
          ext ev
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.notMem_empty, iff_false, not_and]
          intro _ hE_eq _
          exact hne (by ext j i; exact congrFun (congrFun hE_eq i) j)
        rw [hemp, Finset.sum_empty, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro S_c _ hne
      have h0 :
          (∑ E_c : Fin n → Fin n₀ → F2,
            (FinDist.piFintype fun _ : Fin n => FinDist.berVec n₀ p₀ hp0 hp1).pmf E_c *
              ∑ ev ∈ Finset.univ.filter (fun (ev : Fin n → F2) =>
                (Matrix.of (fun i j => S_c j i),
                 Matrix.of (fun i j => E_c j i), ev) =
                (S_init, E₀, e_v)),
                (FinDist.berVec n p₀ hp0 hp1).pmf ev) = 0 := by
        refine Finset.sum_eq_zero fun E_c _ => ?_
        have hemp :
            Finset.univ.filter
              (fun (ev : Fin n → F2) =>
                (Matrix.of (fun i j => S_c j i),
                 Matrix.of (fun i j => E_c j i), ev) =
                (S_init, E₀, e_v)) = ∅ := by
          ext ev
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
            Finset.notMem_empty, iff_false, not_and]
          intro hS_eq _ _
          exact hne (by ext j i; exact congrFun (congrFun hS_eq i) j)
        rw [hemp, Finset.sum_empty, mul_zero]
      rw [h0, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Push `(S_init, E₀, e_v) ↦ E₀ᵀ ξ + S_initᵀ e_u + e_v` forward along `htriple`:
  let combineAll :
      Matrix (Fin n₀) (Fin n) F2 × Matrix (Fin n₀) (Fin n) F2 × (Fin n → F2) → (Fin n → F2) :=
    fun t => t.2.1.transpose.mulVec ξ + t.1.transpose.mulVec e_u + t.2.2
  have hlhs_eq :
      ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
        (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
          (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
            E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v) =
      ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
        (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
          (FinDist.berVec n p₀ hp0 hp1).map fun e_v => (S_init, E₀, e_v)).map combineAll := by
    ext y
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    unfold FinDist.prob
    rw [FinDist.expect_bind, FinDist.expect_bind]
    refine FinDist.expect_congr _ fun S_init _ => ?_
    rw [FinDist.expect_bind, FinDist.expect_bind]
    refine FinDist.expect_congr _ fun E₀ _ => ?_
    rw [FinDist.expect_map, FinDist.expect_map]
  rw [hlhs_eq, htriple]
  have hmap_comp :
      ((FinDist.piFintype (fun _ : Fin n => colDist)).map
        (fun cols =>
          (Matrix.of (fun i j => (cols j).1 i),
           Matrix.of (fun i j => (cols j).2.1 i),
           fun j => (cols j).2.2))).map
        combineAll =
      (FinDist.piFintype (fun _ : Fin n => colDist)).map (fun cols j => colBit (cols j)) := by
    rw [← finDist_map_comp]
    apply congrArg (FinDist.map · _)
    ext cols j
    simp [combineAll, colBit, Matrix.mulVec, dotProduct]
  rw [hmap_comp, ← piFintype_map, hcol_ber]
  unfold FinDist.berVec
  rfl

/-- Exact generating function for the tilt used in both tails of Corollary 7.6(b)(ii). -/
private lemma berVec_tilt (n₀ : ℕ) {p₀ : ℝ} (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) :
    (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun v => (5 / 4 : ℝ) ^ wt v) =
      (1 + p₀ / 4) ^ n₀ := by
  have hprod_eq : ∀ v : Fin n₀ → F2,
      (5 / 4 : ℝ) ^ (wt v) = ∏ i ∈ (Finset.univ : Finset (Fin n₀)),
        (if v i = 0 then (1 : ℝ) else (5 / 4 : ℝ)) := by
    intro v
    let S₁ := Finset.univ.filter (fun i : Fin n₀ => v i ≠ 0)
    let S₀ := Finset.univ.filter (fun i : Fin n₀ => v i = 0)
    have hun : S₁ ∪ S₀ = Finset.univ := by
      ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq (v i) 0
    have hdisj : Disjoint S₁ S₀ := by
      rw [Finset.disjoint_left]; intro i h1 h0
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    rw [← hun, Finset.prod_union hdisj]
    have hp1_eq : (∏ i ∈ S₁, if v i = 0 then (1 : ℝ) else (5 / 4 : ℝ)) = (5 / 4 : ℝ) ^ (wt v) := by
      have hc : ∀ i ∈ S₁, (if v i = 0 then (1 : ℝ) else (5 / 4 : ℝ)) = (5 / 4 : ℝ) := by
        intro i hi; exact if_neg (Finset.mem_filter.mp hi).2
      rw [Finset.prod_congr rfl hc, Finset.prod_const]; rfl
    have hp0_eq : (∏ i ∈ S₀, if v i = 0 then (1 : ℝ) else (5 / 4 : ℝ)) = 1 :=
      Finset.prod_eq_one fun i hi => if_pos (Finset.mem_filter.mp hi).2
    rw [hp1_eq, hp0_eq, mul_one]
  have hcongr :
      (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun v => (5 / 4 : ℝ) ^ (wt v)) =
      (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun v =>
        ∏ i ∈ (Finset.univ : Finset (Fin n₀)), (if v i = 0 then (1 : ℝ) else (5 / 4 : ℝ))) :=
    FinDist.expect_congr _ fun v _ => hprod_eq v
  rw [hcongr]
  unfold FinDist.berVec
  rw [FinDist.expect_piFintype_prod _ Finset.univ
    (fun _ b => if b = 0 then (1 : ℝ) else (5 / 4 : ℝ))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, FinDist.expect_ber]
  simp only [↓reduceIte, f2_one_ne_zero]
  congr 1
  ring

-- Integer power comparisons certify the logarithms without numerical oracles.
private lemma log_tilt_lower : (28 / 87 : ℝ) * Real.log 2 ≤ Real.log (5 / 4) := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 28)
    (by norm_num : (2 : ℝ)^28 ≤ (5 / 4 : ℝ)^87)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

private lemma tilt_threshold {x : ℝ} {w : ℕ} (h : x ≤ (w : ℝ)) :
    Real.exp (x * Real.log (5/4)) ≤ (5/4 : ℝ) ^ w := by
  rw [← Real.exp_log (show (0 : ℝ) < (5/4 : ℝ)^w by positivity), Real.log_pow]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num)))

/-- The selector tail in the two-block calculation. -/
lemma freshSelectorTail_sharp {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    let p₀ := freshNoiseRate n₀
    let hp0 := freshNoiseRate_nonneg n₀
    let hp1 := freshNoiseRate_le_one hn₀
    let B := Nat.floor ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ))
    ((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1)).prob
      (fun p => B < wt p.1 + wt p.2) ≤
      (2 : ℝ) ^ (-(208 / 10000 : ℝ) * Real.sqrt (n₀ : ℝ)) := by
  dsimp only
  let p₀ := freshNoiseRate n₀
  let hp0 := freshNoiseRate_nonneg n₀
  let hp1 := freshNoiseRate_le_one hn₀
  let B := Nat.floor ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ))
  let d := (FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1)
  let g : (Fin n₀ → F2) × (Fin n₀ → F2) → ℝ :=
    fun p => ((5 / 4 : ℝ) ^ (wt p.1)) * ((5 / 4 : ℝ) ^ (wt p.2))
  have hg_pow : ∀ p, g p = (5 / 4 : ℝ) ^ (wt p.1 + wt p.2) := fun p => (pow_add _ _ _).symm
  have h1_ber :
      (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun v => (5 / 4 : ℝ) ^ (wt v)) ≤
        Real.exp (((n₀ : ℝ) * p₀) * (1 / 4 : ℝ)) := by
    rw [berVec_tilt]
    calc
      _ ≤ Real.exp (p₀ / 4) ^ n₀ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_g : d.expect g ≤ Real.exp ((1 / 8 : ℝ) * Real.sqrt (n₀ : ℝ)) := by
    dsimp [d, g]
    rw [FinDist.expect_prod]
    simp_rw [FinDist.expect_smul]
    let E₁ := (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun v => (5 / 4 : ℝ) ^ (wt v))
    change (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun x => (5 / 4 : ℝ) ^ (wt x) * E₁) ≤ _
    have hcomm : (fun x : Fin n₀ → F2 => (5 / 4 : ℝ) ^ (wt x) * E₁) =
        (fun x : Fin n₀ → F2 => E₁ * (5 / 4 : ℝ) ^ (wt x)) := by ext x; ring
    rw [hcomm, FinDist.expect_smul]
    have hE₁_nn : 0 ≤ E₁ := FinDist.expect_nonneg _ fun _ => by positivity
    have hsq_le : E₁ * E₁ ≤
        Real.exp (((n₀ : ℝ) * p₀) * (1 / 4 : ℝ)) * Real.exp (((n₀ : ℝ) * p₀) * (1 / 4 : ℝ)) :=
      mul_le_mul h1_ber h1_ber hE₁_nn (Real.exp_pos _).le
    refine hsq_le.trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (show 0 < n₀ by omega)
    have hsqrt_ne : Real.sqrt (n₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn₀_pos).ne'
    have hnp : (n₀ : ℝ) * p₀ = Real.sqrt (n₀ : ℝ) / 4 := by
      have hsq : Real.sqrt (n₀ : ℝ) * Real.sqrt (n₀ : ℝ) = (n₀ : ℝ) :=
        Real.mul_self_sqrt hn₀_pos.le
      calc
        (n₀ : ℝ) * p₀ = (n₀ : ℝ) * (1 / (4 * Real.sqrt (n₀ : ℝ))) := rfl
        _ = (Real.sqrt (n₀ : ℝ) * Real.sqrt (n₀ : ℝ)) / (4 * Real.sqrt (n₀ : ℝ)) := by
            rw [hsq, mul_one_div]
        _ = Real.sqrt (n₀ : ℝ) / 4 := by
            rw [mul_div_mul_right _ _ hsqrt_ne]
    rw [hnp]; linarith
  let thresh := Real.exp ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ) * Real.log (5 / 4))
  have hsub : d.prob (fun p => B < wt p.1 + wt p.2) ≤ d.prob (fun p => thresh ≤ g p) := by
    refine FinDist.prob_mono d fun p hgt => ?_
    rw [hg_pow]
    have hgt_real : (5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ) ≤ ((wt p.1 + wt p.2 : ℕ) : ℝ) := by
      have hfl : (5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ) < (B : ℝ) + 1 :=
        Nat.lt_floor_add_one ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ))
      have hle_nat : B + 1 ≤ wt p.1 + wt p.2 := hgt
      have hle_r : (B : ℝ) + 1 ≤ ((wt p.1 + wt p.2 : ℕ) : ℝ) := by exact_mod_cast hle_nat
      linarith
    exact tilt_threshold hgt_real
  refine hsub.trans ?_
  have hmark := FinDist.markov_ge d (g := g) (t := thresh)
    (fun p => by rw [hg_pow]; positivity) (Real.exp_pos _)
  refine hmark.trans ?_
  refine le_trans (div_le_div_of_nonneg_right hexp_g (Real.exp_pos _).le) ?_
  unfold thresh
  rw [← Real.exp_sub, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hc : (1 / 8 : ℝ) - 5 / 8 * Real.log (5 / 4) ≤ -(208 / 10000) * Real.log 2 := by
    linarith [log_tilt_lower, Real.log_two_gt_d9]
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (n₀ : ℝ))]

/-- Conditional error tail for n₀ = n² ≥ 2¹⁶. The bound on q includes the final noise bit. -/
private lemma conditionalTail_sharp (n : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≤ 161 / 1024) :
    (FinDist.berVec n q hq0 hq1).prob
      (fun e => ¬ ((wt e : ℝ) ≤ (3 / 16 : ℝ) * n)) ≤
    (2 : ℝ) ^ (-(44 / 10000 : ℝ) * n) := by
  let d := FinDist.berVec n q hq0 hq1
  let t := Real.exp ((3 / 16 : ℝ) * n * Real.log (5 / 4))
  have hm := FinDist.markov_ge d (g := fun v => (5/4 : ℝ) ^ wt v) (t := t)
    (fun _ => by positivity) (Real.exp_pos _)
  refine (FinDist.prob_mono _ (fun _ h => tilt_threshold (lt_of_not_ge h).le)).trans (hm.trans ?_)
  have hl : Real.log (1 + q/4) ≤ 9/161 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < (1 + 161/4096 : ℝ)^161)
      (by norm_num : (1 + 161/4096 : ℝ)^161 ≤ 2^9)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    refine (Real.log_le_log (by positivity) (show 1 + q/4 ≤ (1 + 161/4096 : ℝ) by linarith)).trans ?_
    linarith
  unfold d t
  rw [berVec_tilt, ← Real.exp_log (show (0 : ℝ) < (1 + q/4)^n by positivity),
    Real.log_pow, ← Real.exp_sub, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hc : Real.log (1 + q/4) - (3 / 16) * Real.log (5 / 4) ≤
      -(44 / 10000) * Real.log 2 := by
    linarith [log_tilt_lower, Real.log_two_gt_d9]
  nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

/-- Coarser estimate used in the original fixed-circuit theorem. -/
lemma freshSelectorTail {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    let p₀ := freshNoiseRate n₀
    let hp0 := freshNoiseRate_nonneg n₀
    let hp1 := freshNoiseRate_le_one hn₀
    let B := Nat.floor ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ))
    ((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1)).prob
      (fun p => B < wt p.1 + wt p.2) ≤
      Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) := by
  refine (freshSelectorTail_sharp hn₀).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Real.sqrt_nonneg (n₀ : ℝ)),
    Real.sqrt_nonneg (n₀ : ℝ)]

/-- Combine a selector tail with any tail bound uniform over the resulting
conditional Bernoulli parameters. This is shared by Theorems 7.2 and 7.6. -/
private theorem freshEncryptValid_of_cond {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {δ_mid εW εE : ℝ}
    (hW : let p₀ := freshNoiseRate n₀
          let d := FinDist.berVec n₀ p₀ (freshNoiseRate_nonneg n₀) (freshNoiseRate_le_one hn₀)
          (d.prod d).prob (fun z =>
            Nat.floor ((5/8 : ℝ) * Real.sqrt (n₀ : ℝ)) < wt z.1 + wt z.2) ≤ εW)
    (hE0 : 0 ≤ εE)
    (hE : ∀ q : ℝ, ∀ (hq0 : 0 ≤ q) (hq1 : q ≤ 1), q ≤ 5/32 + freshNoiseRate n₀ →
      (FinDist.berVec n q hq0 hq1).prob (fun e => ¬ ((wt e : ℝ) ≤ δ_mid * n)) ≤ εE)
    (b : F2) :
    ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).prob
        (fun p => ¬ ValidCt δ_mid p.1 b p.2) ≤
      εW + εE := by
  let p₀ := freshNoiseRate n₀
  let hp0 := freshNoiseRate_nonneg n₀
  let hp1 := freshNoiseRate_le_one hn₀
  let B := Nat.floor ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ))
  -- Rewrite the fresh-error distribution by commuting `(ξ, e_u)` outside `(S_init, A₀, E₀, e_v)`
  -- and canceling `A₀` via `ctError_fresh_eq`:
  have hprob_eq :
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).prob
          (fun p => ¬ ValidCt δ_mid p.1 b p.2) =
      (((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1)).bind fun ⟨ξ, e_u⟩ =>
        (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
          (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
            (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
              E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v).prob
        (fun e_fresh => ¬ ((wt e_fresh : ℝ) ≤ δ_mid * (n : ℝ))) := by
    unfold pkKeyGenDist encDist FinDist.prob
    simp only [FinDist.expect_bind, FinDist.expect_map, FinDist.expect_prod]
    -- Reorder finite expectations `(S_init, A₀, E₀, ξ, e_u, e_v)` to `(ξ, e_u, S_init, E₀, e_v)`
    -- using `expect_fintype` and `FinDist.sum_fintype` on `A₀`:
    simp_rw [FinDist.expect_fintype]
    have hinner :
        ∀ (S_init E₀ : Matrix (Fin n₀) (Fin n) F2) (A₀ : Matrix (Fin n₀) (Fin n₀) F2)
          (ξ e_u : Fin n₀ → F2) (e_v : Fin n → F2),
          ValidCt δ_mid S_init b
            (A₀.transpose.mulVec ξ + e_u,
             fun j => ((A₀ * S_init + E₀).transpose.mulVec ξ) j + e_v j + b) ↔
          ((wt (E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v) : ℝ) ≤ δ_mid * (n : ℝ)) := by
      intro S_init E₀ A₀ ξ e_u e_v
      unfold ValidCt
      rw [ctError_fresh_eq]
    have hA_elim :
        ∀ (S_init : Matrix (Fin n₀) (Fin n) F2),
          (∑ A₀ : Matrix (Fin n₀) (Fin n₀) F2,
            (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).pmf A₀ *
              ∑ E₀ : Matrix (Fin n₀) (Fin n) F2,
                (FinDist.berMat n₀ n p₀ hp0 hp1).pmf E₀ *
                  ∑ ξ : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf ξ *
                    ∑ e_u : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf e_u *
                      ∑ e_v : Fin n → F2, (FinDist.berVec n p₀ hp0 hp1).pmf e_v *
                        @ite ℝ (¬ ValidCt δ_mid S_init b
                          (A₀.transpose.mulVec ξ + e_u,
                           fun j => ((A₀ * S_init + E₀).transpose.mulVec ξ) j + e_v j + b))
                          (Classical.propDecidable _) 1 0) =
          ∑ E₀ : Matrix (Fin n₀) (Fin n) F2,
            (FinDist.berMat n₀ n p₀ hp0 hp1).pmf E₀ *
              ∑ ξ : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf ξ *
                ∑ e_u : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf e_u *
                  ∑ e_v : Fin n → F2, (FinDist.berVec n p₀ hp0 hp1).pmf e_v *
                    @ite ℝ (¬ ((wt (E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v) : ℝ) ≤
                      δ_mid * (n : ℝ))) (Classical.propDecidable _) 1 0 := by
      intro S_init
      have hconst :
          ∀ A₀ : Matrix (Fin n₀) (Fin n₀) F2,
            (∑ E₀ : Matrix (Fin n₀) (Fin n) F2,
              (FinDist.berMat n₀ n p₀ hp0 hp1).pmf E₀ *
                ∑ ξ : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf ξ *
                  ∑ e_u : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf e_u *
                    ∑ e_v : Fin n → F2, (FinDist.berVec n p₀ hp0 hp1).pmf e_v *
                      @ite ℝ (¬ ValidCt δ_mid S_init b
                        (A₀.transpose.mulVec ξ + e_u,
                         fun j => ((A₀ * S_init + E₀).transpose.mulVec ξ) j + e_v j + b))
                        (Classical.propDecidable _) 1 0) =
            ∑ E₀ : Matrix (Fin n₀) (Fin n) F2,
              (FinDist.berMat n₀ n p₀ hp0 hp1).pmf E₀ *
                ∑ ξ : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf ξ *
                  ∑ e_u : Fin n₀ → F2, (FinDist.berVec n₀ p₀ hp0 hp1).pmf e_u *
                    ∑ e_v : Fin n → F2, (FinDist.berVec n p₀ hp0 hp1).pmf e_v *
                      @ite ℝ (¬ ((wt (E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v) : ℝ) ≤
                        δ_mid * (n : ℝ))) (Classical.propDecidable _) 1 0 := by
        intro A₀
        refine Finset.sum_congr rfl fun E₀ _ => congrArg (_ * ·) <|
          Finset.sum_congr rfl fun ξ _ => congrArg (_ * ·) <|
          Finset.sum_congr rfl fun e_u _ => congrArg (_ * ·) <|
          Finset.sum_congr rfl fun e_v _ => congrArg (_ * ·) ?_
        by_cases hv : ((wt (E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v) : ℝ) ≤
            δ_mid * (n : ℝ))
        · have hv' := (hinner S_init E₀ A₀ ξ e_u e_v).mpr hv
          rw [@if_neg _ _ (not_not.mpr hv'), @if_neg _ _ (not_not.mpr hv)]
        · have hv' : ¬ ValidCt δ_mid S_init b
              (A₀.transpose.mulVec ξ + e_u,
               fun j => ((A₀ * S_init + E₀).transpose.mulVec ξ) j + e_v j + b) :=
            fun h => hv ((hinner S_init E₀ A₀ ξ e_u e_v).mp h)
          rw [@if_pos _ _ hv', @if_pos _ _ hv]
      rw [Finset.sum_congr rfl fun A₀ _ => by rw [hconst A₀]]
      rw [← Finset.sum_mul, FinDist.sum_fintype, one_mul]
    rw [Finset.sum_congr rfl fun S_init _ => by rw [hA_elim S_init]]
    -- Commute `(S_init, E₀)` with `(ξ, e_u)`:
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext S_init
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    conv_lhs =>
      arg 2; ext S_init
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e_u _ => ?_
    refine Finset.sum_congr rfl fun S_init _ => ?_
    refine Finset.sum_congr rfl fun E₀ _ => ?_
    refine Finset.sum_congr rfl fun e_v _ => ?_
    ring
  rw [hprob_eq, FinDist.prob_bind]
  -- Bound the conditional failure probability for `(ξ, e_u)` by `if B < wt ξ + wt e_u then 1 else εE`:
  let dSel := (FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1)
  have hcond_le :
      ∀ p : (Fin n₀ → F2) × (Fin n₀ → F2),
        ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
          (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
            (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
              E₀.transpose.mulVec p.1 + S_init.transpose.mulVec p.2 + e_v).prob
          (fun e_fresh => ¬ ((wt e_fresh : ℝ) ≤ δ_mid * (n : ℝ))) ≤
        (if B < wt p.1 + wt p.2 then (1 : ℝ) else 0) + εE := by
    intro ⟨ξ, e_u⟩
    dsimp only
    by_cases hgt : B < wt ξ + wt e_u
    · rw [if_pos hgt]
      have h1 := FinDist.prob_le_one
        ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
          (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
            (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
              E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v)
        (fun e_fresh => ¬ ((wt e_fresh : ℝ) ≤ δ_mid * (n : ℝ)))
      have hexp_nn : 0 ≤ εE := hE0
      linarith
    · rw [if_neg hgt, zero_add, freshErrorCondLaw hn₀ ξ e_u]
      have hw_le : (wt ξ + wt e_u : ℝ) ≤ (5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ) := by
        have hle_B : wt ξ + wt e_u ≤ B := Nat.le_of_not_lt hgt
        have hle_r : ((wt ξ + wt e_u : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle_B
        have hfl_le : (B : ℝ) ≤ (5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ) :=
          Nat.floor_le (by positivity)
        push_cast at hle_r
        linarith
      let hb := freshCondRate_bounds hn₀ (wt ξ + wt e_u)
      have hqw_le : freshCondRate n₀ (wt ξ + wt e_u) ≤ 5/32 + freshNoiseRate n₀ := by
        have h1 := hb.2.2
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (show 0 < n₀ by omega)
        have hsqrt_pos : 0 < Real.sqrt (n₀ : ℝ) := Real.sqrt_pos.mpr hn₀_pos
        have hwp :
            ((wt ξ + wt e_u + 1 : ℕ) : ℝ) * p₀ ≤ (5 / 32 : ℝ) + p₀ := by
          have hcast : ((wt ξ + wt e_u + 1 : ℕ) : ℝ) = (wt ξ + wt e_u : ℝ) + 1 := by push_cast; ring
          rw [hcast, add_mul, one_mul]
          have hprod : ((5 / 8 : ℝ) * Real.sqrt (n₀ : ℝ)) * p₀ = (5 / 32 : ℝ) := by
            dsimp [p₀, freshNoiseRate]
            field_simp [hsqrt_pos.ne']
            ring
          have hm := mul_le_mul_of_nonneg_right hw_le hp0
          linarith
        dsimp [p₀] at hwp
        linarith
      exact hE _ hb.1 hb.2.1 hqw_le
  calc
    dSel.expect (fun p =>
        ((FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
          (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun E₀ =>
            (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
              E₀.transpose.mulVec p.1 + S_init.transpose.mulVec p.2 + e_v).prob
          (fun e_fresh => ¬ ((wt e_fresh : ℝ) ≤ δ_mid * (n : ℝ))))
      ≤ dSel.expect (fun p =>
          (if B < wt p.1 + wt p.2 then (1 : ℝ) else 0) + εE) :=
        FinDist.expect_mono dSel hcond_le
    _ = dSel.prob (fun p => B < wt p.1 + wt p.2) + εE := by
        rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
    _ ≤ εW + εE := add_le_add hW le_rfl

/-- Fresh encryption error bound (`Theorem 7.2`, fresh part):
Suppose `5 / 32 + 1 / (4 √n₀) ≤ δ_mid - γ₀` with `γ₀ > 0` (`n₀ ≥ 1`). Then
`Pr_{(pk, S_init) ← pkKeyGenDist; ct₀ ← encDist pk b}[ct₀ ∉ 𝒱_{δ_mid}(S_init, b)]`
`≤ exp(-(7 / 1152) √n₀) + exp(-2 γ₀² n)`. -/
theorem freshEncryptValid_prob {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {δ_mid γ₀ : ℝ}
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (b : F2) :
    ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).prob
        (fun p => ¬ ValidCt δ_mid p.1 b p.2) ≤
      Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
        Real.exp (-2 * γ₀ ^ 2 * (n : ℝ)) := by
  refine freshEncryptValid_of_cond hn₀ (freshSelectorTail hn₀) (Real.exp_pos _).le ?_ b
  intro q hq0 hq1 hq
  refine (FinDist.prob_mono _ fun e he => ?_).trans
    (FinDist.hoeffding_berVec_ge n hq0 hq1 hγ₀.le)
  exact (mul_le_mul_of_nonneg_right (show q + γ₀ ≤ δ_mid by linarith)
    (Nat.cast_nonneg (α := ℝ) n)).trans (lt_of_not_ge he).le

/-- The two fresh-input exponents in Corollary 7.6(b)(ii), with no asymptotic slack. -/
theorem freshEncryptValid_sharp {n : ℕ} (hn : 256 ≤ n) (hn₀ : 1 ≤ n^2) (b : F2) :
    ((pkKeyGenDist (n^2) n hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b).map fun ct => (S_init, ct)).prob
        (fun p => ¬ ValidCt (3/16 : ℝ) p.1 b p.2) ≤
      (2 : ℝ) ^ (-(208/10000 : ℝ) * n) + (2 : ℝ) ^ (-(44/10000 : ℝ) * n) := by
  have hs : Real.sqrt ((n^2 : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
  have hW := freshSelectorTail_sharp hn₀
  dsimp only at hW
  conv at hW => rhs; rw [hs]
  refine freshEncryptValid_of_cond hn₀ hW (by positivity) ?_ b
  intro q hq0 hq1 hq
  apply conditionalTail_sharp n hq0 hq1
  unfold freshNoiseRate at hq
  rw [hs] at hq
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 / (4 * (n : ℝ)) ≤ 1/1024 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-! ## Section 7.1c: Validated `EncodingConfig` Specification and Both Concrete Instances -/

/-- Raw key-switching table operators `{ref, xor, nand}` in Theorems 7.2 & 7.3. -/
inductive TableOp
  | ref
  | xor
  | nand
  deriving DecidableEq

instance : Fintype TableOp where
  elems := {.ref, .xor, .nand}
  complete x := by cases x <;> simp

/-- Ciphertext input-dimension multiplier `d_op ∈ {2, 4}` (`security.tex`). -/
def tableOpDim : TableOp → ℕ
  | .ref => 2
  | .xor => 4
  | .nand => 4

/-- Target validity radius `δ_op` (`δ_mid` for `ref`, `δ_inv` for `xor` and `nand`). -/
def tableOpDelta (δ_mid δ_inv : ℝ) : TableOp → ℝ
  | .ref => δ_mid
  | .xor => δ_inv
  | .nand => δ_inv

/-- Per-coordinate noise bound `p_op` (`security.tex`). -/
def tableOpRate (p : ℝ) (h_maj h' : ℕ) (δ_mid δ_inv : ℝ) : TableOp → ℝ
  | .ref => pRefRate p h_maj δ_inv
  | .xor => pXorRate p h_maj δ_inv
  | .nand => pNandRate p h' δ_mid

/-- Single-lookup factorial-moment bound `choose(n, s_op) p_op^{s_op} / choose(⌊δ_op n⌋ + 1, s_op)`
from Theorem 7.2 (`security.tex`). -/
def gateLookupErr (n : ℕ) (s_op : TableOp → ℕ) (p : ℝ) (h_maj h' : ℕ) (δ_mid δ_inv : ℝ)
    (op : TableOp) : ℝ :=
  let s := s_op op
  let δ := tableOpDelta δ_mid δ_inv op
  let p_o := tableOpRate p h_maj h' δ_mid δ_inv op
  ((n.choose s : ℝ) * p_o ^ s) / (((Nat.floor (δ * (n : ℝ)) + 1).choose s : ℝ))

/-- Maximum of `gateLookupErr` across `op ∈ {ref, xor, nand}` (`Theorem 7.2`). -/
def maxGateLookupErr (n : ℕ) (s_op : TableOp → ℕ) (p : ℝ) (h_maj h' : ℕ) (δ_mid δ_inv : ℝ) : ℝ :=
  max (gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref)
      (max (gateLookupErr n s_op p h_maj h' δ_mid δ_inv .xor)
           (gateLookupErr n s_op p h_maj h' δ_mid δ_inv .nand))

/-- Universal per-table conditional failure bound `ε_univ(op)` from Theorem 7.3 (`security.tex`). -/
def univTableErr (n T_ev κ : ℕ) (N_op s_op : TableOp → ℕ)
    (p : ℝ) (h_maj h' : ℕ) (δ_mid δ_inv : ℝ) (op : TableOp) : ℝ :=
  let s := s_op op
  let δ := tableOpDelta δ_mid δ_inv op
  let p_o := tableOpRate p h_maj h' δ_mid δ_inv op
  (2 : ℝ) ^ (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) *
    (((n.choose s : ℝ) * (p_o ^ s + (T_ev : ℝ) * ((N_op op : ℝ))⁻¹)) /
      (((Nat.floor (δ * (n : ℝ)) + 1).choose s : ℝ)))

def maxUnivTableErr (n T_ev κ : ℕ) (N_op s_op : TableOp → ℕ)
    (p : ℝ) (h_maj h' : ℕ) (δ_mid δ_inv : ℝ) : ℝ :=
  max (univTableErr n T_ev κ N_op s_op p h_maj h' δ_mid δ_inv .ref)
      (max (univTableErr n T_ev κ N_op s_op p h_maj h' δ_mid δ_inv .xor)
           (univTableErr n T_ev κ N_op s_op p h_maj h' δ_mid δ_inv .nand))

/-- Verified correctness specification for an `EncodingConfig a n₀` (satisfied by both
`binaryEncodingConfig` and `twoBlockEncodingConfig`), capturing the uniform evaluation-randomness
domains and `k_op`-wise coordinate-error moment bounds. -/
structure EncodingCorrectnessSpec {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (h_maj h' k_maj k_nand : ℕ) (δ_mid δ_inv : ℝ) where
  hh_mask : 2 ≤ cfg.h_mask
  hh_maj : 1 ≤ h_maj
  hh' : 1 ≤ h'
  DomMaj : Type
  fintypeDomMaj : Fintype DomMaj
  nonemptyDomMaj : Nonempty DomMaj
  embMaj : DomMaj ↪ (Fin cfg.r_maj → F2)
  randMaj_eq : cfg.randMajDist = (@FinDist.unifType DomMaj fintypeDomMaj nonemptyDomMaj).map embMaj
  DomNand : Type
  fintypeDomNand : Fintype DomNand
  nonemptyDomNand : Nonempty DomNand
  embNand : DomNand ↪ (Fin cfg.r_nand → F2)
  randNand_eq : cfg.randNandDist = (@FinDist.unifType DomNand fintypeDomNand nonemptyDomNand).map embNand
  mom_in :
    ∀ (S_init : Matrix (Fin n₀) (Fin (2 ^ a)) F2) (b : F2) (ct : Ct n₀ (2 ^ a)),
      ValidCt δ_inv S_init b ct →
      ∀ J : Finset (Fin (2 ^ a)), J.card ≤ min k_maj (2 ^ a) →
        cfg.randMajDist.expect (fun ρ =>
          ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
            bitReal ((cfg.F_in S_init j).1.eval (packRefVars ct ρ) + b))) ≤
          (pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card
  mom_ref :
    ∀ (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (b : F2) (ct : Ct (2 ^ a) (2 ^ a)),
      ValidCt δ_inv S b ct →
      ∀ J : Finset (Fin (2 ^ a)), J.card ≤ min k_maj (2 ^ a) →
        cfg.randMajDist.expect (fun ρ =>
          ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
            bitReal ((cfg.F_ref S j).1.eval (packRefVars ct ρ) + b))) ≤
          (pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card
  mom_xor :
    ∀ (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
      ValidCt δ_inv S b₀ ct₀ → ValidCt δ_inv S b₁ ct₁ →
      ∀ J : Finset (Fin (2 ^ a)), J.card ≤ min k_maj (2 ^ a) →
        cfg.randMajDist.expect (fun ρ =>
          ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
            bitReal ((cfg.F_xor S j).1.eval (packTwoCtVars ct₀ ct₁ ρ) + (b₀ + b₁)))) ≤
          (pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card
  mom_nand :
    ∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
      ValidCt δ_mid S_mid b₀ ct₀ → ValidCt δ_mid S_mid b₁ ct₁ →
      ∀ J : Finset (Fin (2 ^ a)), J.card ≤ min k_nand (2 ^ a) →
        cfg.randNandDist.expect (fun ρ =>
          ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
            bitReal ((cfg.F_nand S_mid j).1.eval (packTwoCtVars ct₀ ct₁ ρ) + (1 + b₀ * b₁)))) ≤
          (pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid) ^ J.card

attribute [instance] EncodingCorrectnessSpec.fintypeDomMaj EncodingCorrectnessSpec.nonemptyDomMaj
attribute [instance] EncodingCorrectnessSpec.fintypeDomNand EncodingCorrectnessSpec.nonemptyDomNand

/-- Randomness domain cardinality `N_op = |ℛ_op|` of an `EncodingCorrectnessSpec`. -/
def EncodingCorrectnessSpec.N_op {a n₀ : ℕ} {cfg : EncodingConfig a n₀}
    {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv) : TableOp → ℕ
  | .ref => Fintype.card spec.DomMaj
  | .xor => Fintype.card spec.DomMaj
  | .nand => Fintype.card spec.DomNand

/-- Independence arity `k_op` of an `EncodingCorrectnessSpec`. -/
def EncodingCorrectnessSpec.k_op {a n₀ : ℕ} {cfg : EncodingConfig a n₀}
    {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (_spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv) : TableOp → ℕ
  | .ref => k_maj
  | .xor => k_maj
  | .nand => k_nand

/-- Uniform coordinate lookup from a valid ciphertext `ct ∈ 𝒱_δ(S, b)` produces a `Ber(q)` error bit
with `0 ≤ q ≤ δ`. -/
private lemma unif_coord_error_ber {n_in a : ℕ} {δ : ℝ} (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (b : F2) {ct : Ct n_in (2 ^ a)}
    (hv : ValidCt δ S b ct) :
    ∃ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      q ≤ δ ∧
      (FinDist.unifType (Fin (2 ^ a))).map (fun i => ctError S b ct i) =
        FinDist.ber q hq0 hq1 := by
  let e := ctError S b ct
  let q : ℝ := (wt e : ℝ) / ((2 ^ a : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos (n := a) (by decide : 0 < 2))
  have hwt_le : (wt e : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
    have h1 : wt e ≤ 2 ^ a := (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast h1
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hq1 : q ≤ 1 := (div_le_one hn_pos).mpr hwt_le
  have hqδ : q ≤ δ := by
    dsimp [q, e]
    rw [div_le_iff₀ hn_pos]
    exact hv
  refine ⟨q, hq0, hq1, hqδ, ?_⟩
  apply FinDist.eq_ber_of_expect_charF2
  rw [FinDist.expect_map, FinDist.expect_fintype]
  simp only [FinDist.pmf_unifType, Fintype.card_fin]
  have hchar : ∀ i : Fin (2 ^ a), charF2 (e i) = 1 - 2 * bitReal (e i) := by
    intro i; linarith [bitReal_eq_half_sub_char (e i)]
  rw [Finset.sum_congr rfl fun i _ => by rw [hchar i]]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, ← wt_eq_sum_bitReal]
  dsimp [q]
  field_simp [hn_pos.ne']

/-- Helper: under `sel ← unifType (Fin (2h - 1) → Fin (2^a))`, single, XOR, and NAND majority error
expectations on valid ciphertexts are bounded by `ε_maj`, `2 ε_maj`, and `2 ε_maj`. -/
private lemma unif_tuple_maj_bounds {h a : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    -- (1) Refresh / input single majority:
    (∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (b : F2) (ct : Ct n_in (2 ^ a)),
      ValidCt δ S b ct →
      (FinDist.unifType (Fin (2 * h - 1) → Fin (2 ^ a))).expect
        (fun sel => bitReal (majBool (fun t => ctPhase S ct (sel t)) + b)) ≤
      majFailProb h δ) ∧
    -- (2) XOR sum of two majorities sharing `sel`:
    (∀ (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
      ValidCt δ S b₀ ct₀ → ValidCt δ S b₁ ct₁ →
      (FinDist.unifType (Fin (2 * h - 1) → Fin (2 ^ a))).expect
        (fun sel =>
          bitReal ((majBool (fun t => ctPhase S ct₀ (sel t)) +
                    majBool (fun t => ctPhase S ct₁ (sel t))) + (b₀ + b₁))) ≤
      2 * majFailProb h δ) ∧
    -- (3) NAND product of two majorities sharing `sel`:
    (∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
      ValidCt δ S_mid b₀ ct₀ → ValidCt δ S_mid b₁ ct₁ →
      (FinDist.unifType (Fin (2 * h - 1) → Fin (2 ^ a))).expect
        (fun sel =>
          bitReal ((1 + majBool (fun t => ctPhase S_mid ct₀ (sel t)) *
                        majBool (fun t => ctPhase S_mid ct₁ (sel t))) + (1 + b₀ * b₁))) ≤
      2 * majFailProb h δ) := by
  let ℓ := 2 * h - 1
  let U := FinDist.unifType (Fin ℓ → Fin (2 ^ a))
  have hbit_prob : ∀ g : (Fin ℓ → Fin (2 ^ a)) → F2,
      U.expect (fun sel => bitReal (g sel)) = U.prob (fun sel => g sel = 1) := by
    intro g
    unfold FinDist.prob
    refine FinDist.expect_congr U fun sel _ => ?_
    rcases f2_eq_zero_or_one (g sel) with h | h <;> simp [h, bitReal_zero, bitReal_one]
  have hsingle :
      ∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (b : F2) (ct : Ct n_in (2 ^ a)),
        ValidCt δ S b ct →
        U.prob (fun sel => majBool (fun t => ctError S b ct (sel t)) = 1) ≤ majFailProb h δ := by
    intro n_in S b ct hv
    obtain ⟨q, hq0, hq1, hqδ, hber⟩ := unif_coord_error_ber hδ0 hδ1 S b hv
    have hvec :
        U.map (fun sel t => ctError S b ct (sel t)) = FinDist.berVec ℓ q hq0 hq1 := by
      dsimp [U]
      rw [← FinDist.piFintype_unifType, ← piFintype_map, hber]
      rfl
    have hp :
        U.prob (fun sel => majBool (fun t => ctError S b ct (sel t)) = 1) =
        (FinDist.berVec ℓ q hq0 hq1).prob (fun z => majBool z = 1) := by
      rw [← hvec, FinDist.prob_map]
    rw [hp]
    exact berVec_maj_prob_mono hh hq0 hqδ hδ1
  refine ⟨?_, ?_, ?_⟩
  · intro n_in S b ct hv
    rw [hbit_prob]
    have hrew : ∀ sel : Fin ℓ → Fin (2 ^ a),
        majBool (fun t => ctPhase S ct (sel t)) + b =
          majBool (fun t => ctError S b ct (sel t)) := by
      intro sel
      have h1 : (fun t => ctPhase S ct (sel t)) = (fun t => b + ctError S b ct (sel t)) := by
        ext t; exact ctPhase_eq_bit_add_error S b ct (sel t)
      rw [h1, majBool_add_const hh b]
      rw [add_comm b, add_assoc, f2_add_self, add_zero]
    rw [prob_congr _ fun sel => by rw [hrew sel]]
    exact hsingle S b ct hv
  · intro S b₀ b₁ ct₀ ct₁ hv₀ hv₁
    rw [hbit_prob]
    have hsub :
        U.prob (fun sel =>
          (majBool (fun t => ctPhase S ct₀ (sel t)) +
           majBool (fun t => ctPhase S ct₁ (sel t))) + (b₀ + b₁) = 1) ≤
        U.prob (fun sel =>
          majBool (fun t => ctError S b₀ ct₀ (sel t)) = 1 ∨
          majBool (fun t => ctError S b₁ ct₁ (sel t)) = 1) := by
      refine FinDist.prob_mono U fun sel h1 => ?_
      have hp₀ : (fun t => ctPhase S ct₀ (sel t)) = (fun t => b₀ + ctError S b₀ ct₀ (sel t)) :=
        funext fun t => ctPhase_eq_bit_add_error S b₀ ct₀ (sel t)
      have hp₁ : (fun t => ctPhase S ct₁ (sel t)) = (fun t => b₁ + ctError S b₁ ct₁ (sel t)) :=
        funext fun t => ctPhase_eq_bit_add_error S b₁ ct₁ (sel t)
      rw [hp₀, hp₁, majBool_add_const hh b₀, majBool_add_const hh b₁] at h1
      set m₀ := majBool (fun t => ctError S b₀ ct₀ (sel t))
      set m₁ := majBool (fun t => ctError S b₁ ct₁ (sel t))
      have hcancel : ((b₀ + m₀) + (b₁ + m₁)) + (b₀ + b₁) = m₀ + m₁ := by
        calc
          ((b₀ + m₀) + (b₁ + m₁)) + (b₀ + b₁)
            = (b₀ + b₀) + (b₁ + b₁) + (m₀ + m₁) := by ring
          _ = m₀ + m₁ := by rw [f2_add_self, f2_add_self, zero_add, zero_add]
      rw [hcancel] at h1
      by_contra hnor
      push Not at hnor
      rcases f2_eq_zero_or_one m₀ with hm₀ | hm₀
      · rcases f2_eq_zero_or_one m₁ with hm₁ | hm₁
        · rw [hm₀, hm₁, add_zero] at h1; exact f2_one_ne_zero h1.symm
        · exact hnor.2 hm₁
      · exact hnor.1 hm₀
    calc
      U.prob _ ≤ _ := hsub
      _ ≤ U.prob (fun sel => majBool (fun t => ctError S b₀ ct₀ (sel t)) = 1) +
            U.prob (fun sel => majBool (fun t => ctError S b₁ ct₁ (sel t)) = 1) :=
          FinDist.prob_or_le _ _ _
      _ ≤ majFailProb h δ + majFailProb h δ :=
          add_le_add (hsingle S b₀ ct₀ hv₀) (hsingle S b₁ ct₁ hv₁)
      _ = 2 * majFailProb h δ := by ring
  · intro S_mid b₀ b₁ ct₀ ct₁ hv₀ hv₁
    rw [hbit_prob]
    have hsub :
        U.prob (fun sel =>
          (1 + majBool (fun t => ctPhase S_mid ct₀ (sel t)) *
               majBool (fun t => ctPhase S_mid ct₁ (sel t))) + (1 + b₀ * b₁) = 1) ≤
        U.prob (fun sel =>
          majBool (fun t => ctError S_mid b₀ ct₀ (sel t)) = 1 ∨
          majBool (fun t => ctError S_mid b₁ ct₁ (sel t)) = 1) := by
      refine FinDist.prob_mono U fun sel h1 => ?_
      have hp₀ : (fun t => ctPhase S_mid ct₀ (sel t)) =
          (fun t => b₀ + ctError S_mid b₀ ct₀ (sel t)) :=
        funext fun t => ctPhase_eq_bit_add_error S_mid b₀ ct₀ (sel t)
      have hp₁ : (fun t => ctPhase S_mid ct₁ (sel t)) =
          (fun t => b₁ + ctError S_mid b₁ ct₁ (sel t)) :=
        funext fun t => ctPhase_eq_bit_add_error S_mid b₁ ct₁ (sel t)
      rw [hp₀, hp₁, majBool_add_const hh b₀, majBool_add_const hh b₁] at h1
      set m₀ := majBool (fun t => ctError S_mid b₀ ct₀ (sel t))
      set m₁ := majBool (fun t => ctError S_mid b₁ ct₁ (sel t))
      by_contra hnor
      push Not at hnor
      rcases f2_eq_zero_or_one m₀ with hm₀ | hm₀
      · rcases f2_eq_zero_or_one m₁ with hm₁ | hm₁
        · rw [hm₀, hm₁, add_zero, add_zero] at h1
          have hzero : ((1 : F2) + b₀ * b₁) + (1 + b₀ * b₁) = 0 := f2_add_self _
          exact f2_one_ne_zero (h1.symm.trans hzero)
        · exact hnor.2 hm₁
      · exact hnor.1 hm₀
    calc
      U.prob _ ≤ _ := hsub
      _ ≤ U.prob (fun sel => majBool (fun t => ctError S_mid b₀ ct₀ (sel t)) = 1) +
            U.prob (fun sel => majBool (fun t => ctError S_mid b₁ ct₁ (sel t)) = 1) :=
          FinDist.prob_or_le _ _ _
      _ ≤ majFailProb h δ + majFailProb h δ :=
          add_le_add (hsingle S_mid b₀ ct₀ hv₀) (hsingle S_mid b₁ ct₁ hv₁)
      _ = 2 * majFailProb h δ := by ring

/-- Concrete `EncodingCorrectnessSpec` for `binaryEncodingConfig` (`SchemeLevel`, `SchemeLHE`,
binary `SchemeFHE`, and binary `SchemeBoot`). -/
def binaryEncodingCorrectnessSpec {a r r' k_maj k_nand : ℕ} (n₀ : ℕ)
    (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (h2 : 2 * (2 ^ (r' - 1)) ≤ 2 ^ (r - 1)) (ha : 2 ^ (r - 1) - 1 ≤ a)
    {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    {δ_mid δ_inv : ℝ} (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid1 : δ_mid ≤ 1)
    (hδ_inv0 : 0 ≤ δ_inv) (hδ_inv1 : δ_inv ≤ 1) :
    EncodingCorrectnessSpec (binaryEncodingConfig (k_maj := k_maj) (k_nand := k_nand)
      n₀ hr hr' h2 ha phi theta idxEquiv)
      (2 ^ (r - 1)) (2 ^ (r' - 1)) k_maj k_nand δ_mid δ_inv := by
  let ℓ := 2 ^ r - 1
  let h_maj := 2 ^ (r - 1)
  let ℓ' := 2 ^ r' - 1
  let h' := 2 ^ (r' - 1)
  let cfg := binaryEncodingConfig (k_maj := k_maj) (k_nand := k_nand)
    n₀ hr hr' h2 ha phi theta idxEquiv
  have hh_mask : 2 ≤ cfg.h_mask := by
    change 2 ≤ prmHMask a
    unfold prmHMask; omega
  have hh_maj : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
  have hh' : 1 ≤ h' := Nat.one_le_pow _ _ (by decide)
  have hℓ_eq : 2 * h_maj - 1 = ℓ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    dsimp [ℓ, h_maj]; omega
  have hℓ'_eq : 2 * h' - 1 = ℓ' := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr'
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    dsimp [ℓ', h']; omega
  -- Helper: under `ρ ← unifType (Fin (ℓ_op * (k_op * a)) → F2)`, for any `J ⊆ Fin (2^a)` with
  -- `J.card ≤ min k_op (2^a)`, the sampled index tuples `j : J ↦ (fun t => idxEquiv.symm (vandermondeIdx ...))`
  -- are jointly uniform in `J → (Fin ℓ_op → Fin (2^a))`!
  have hvand_joint :
      ∀ (ℓ_op k_op : ℕ) (J : Finset (Fin (2 ^ a))), J.card ≤ min k_op (2 ^ a) →
        (FinDist.unifType (Fin (ℓ_op * (k_op * a)) → F2)).map
          (fun ρ (j : {x // x ∈ J}) (t : Fin ℓ_op) =>
            idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1)) =
        FinDist.piFintype (fun _ : {x // x ∈ J} => FinDist.unifType (Fin ℓ_op → Fin (2 ^ a))) := by
    intro ℓ_op k_op J hJ
    -- Bijection `(Fin (ℓ_op * (k_op * a)) → F2) ≃ (Fin ℓ_op → Fin (k_op * a) → F2)` via `seedBlock`:
    let eSeed : (Fin (ℓ_op * (k_op * a)) → F2) ≃ (Fin ℓ_op → Fin (k_op * a) → F2) :=
      { toFun := seedBlock
        invFun := fun f r => f (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
        left_inv := fun ρ => by
          ext r
          simp only [seedBlock, Prod.mk.eta]
          exact congrArg ρ (finProdFinEquiv.apply_symm_apply r)
        right_inv := fun f => by ext t r; simp [seedBlock] }
    let eFinJ : Fin J.card ≃ {x // x ∈ J} := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let selEmb : Fin J.card ↪ Fin (2 ^ a) :=
      ⟨fun u => (eFinJ u).1, fun u₁ u₂ h => eFinJ.injective (Subtype.ext h)⟩
    have h1_seed :
        (FinDist.unifType (Fin (k_op * a) → F2)).map
          (fun α (j : {x // x ∈ J}) => idxEquiv.symm (vandermondeIdx phi theta α j.1)) =
        FinDist.unifType ({x // x ∈ J} → Fin (2 ^ a)) := by
      have hv := (lem_vandermonde k_op phi theta).2.2 hJ selEmb
      let eIdx : (Fin J.card → (Fin a → F2)) ≃ ({x // x ∈ J} → Fin (2 ^ a)) :=
        Equiv.arrowCongr eFinJ idxEquiv.symm
      have hbij_idx := FinDist.map_bijective_unifType eIdx eIdx.bijective
      rw [← hbij_idx, ← hv, ← finDist_map_comp]
      congr 1
      funext α j
      change idxEquiv.symm (vandermondeIdx phi theta α ↑j) =
        idxEquiv.symm (vandermondeIdx phi theta α ↑(eFinJ (eFinJ.symm j)))
      rw [Equiv.apply_symm_apply]
    -- Map across all `t : Fin ℓ_op`, then transpose `(Fin ℓ_op → J → Fin (2^a)) ≃ (J → Fin ℓ_op → Fin (2^a))`:
    have hbij_seed := FinDist.map_bijective_unifType eSeed.symm eSeed.symm.bijective
    let eFlip : (Fin ℓ_op → {x // x ∈ J} → Fin (2 ^ a)) ≃ ({x // x ∈ J} → Fin ℓ_op → Fin (2 ^ a)) :=
      { toFun := fun f j t => f t j
        invFun := fun g t j => g j t
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hstep :
        (FinDist.unifType (Fin (ℓ_op * (k_op * a)) → F2)).map
          (fun ρ (j : {x // x ∈ J}) (t : Fin ℓ_op) =>
            idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1)) =
        ((FinDist.piFintype (fun _ : Fin ℓ_op => FinDist.unifType (Fin (k_op * a) → F2))).map
          (fun blocks t (j : {x // x ∈ J}) => idxEquiv.symm (vandermondeIdx phi theta (blocks t) j.1))).map
          eFlip := by
      rw [FinDist.piFintype_unifType, ← hbij_seed, ← finDist_map_comp, ← finDist_map_comp]
      congr 1
      ext blocks j t
      have hs : seedBlock (eSeed.symm blocks) t = blocks t :=
        congrFun (eSeed.apply_symm_apply blocks) t
      dsimp [Function.comp, eFlip]
      rw [hs]
    have hpi_map := piFintype_map (ι := Fin ℓ_op) (FinDist.unifType (Fin (k_op * a) → F2))
      (fun α (j : {x // x ∈ J}) => idxEquiv.symm (vandermondeIdx phi theta α j.1))
    rw [hstep, ← hpi_map, h1_seed, FinDist.piFintype_unifType,
      FinDist.map_bijective_unifType eFlip eFlip.bijective, FinDist.piFintype_unifType]
  have hp_nn : 0 ≤ ermRate cfg.h_mask cfg.L_sum :=
    ermRate_nonneg (le_trans (by decide) hh_mask) cfg.L_sum
  have hmaj_bnds_inv := unif_tuple_maj_bounds (a := a) hh_maj hδ_inv0 hδ_inv1
  have hmaj_bnds_mid := unif_tuple_maj_bounds (a := a) hh' hδ_mid0 hδ_mid1
  refine
    { hh_mask := hh_mask
      hh_maj := hh_maj
      hh' := hh'
      DomMaj := Fin cfg.r_maj → F2
      fintypeDomMaj := inferInstance
      nonemptyDomMaj := ⟨0⟩
      embMaj := Function.Embedding.refl _
      randMaj_eq := by
        dsimp [cfg, binaryEncodingConfig]
        exact (FinDist.map_bijective_unifType id Function.bijective_id).symm
      DomNand := Fin cfg.r_nand → F2
      fintypeDomNand := inferInstance
      nonemptyDomNand := ⟨0⟩
      embNand := Function.Embedding.refl _
      randNand_eq := by
        dsimp [cfg, binaryEncodingConfig]
        exact (FinDist.map_bijective_unifType id Function.bijective_id).symm
      mom_in := ?_
      mom_ref := ?_
      mom_xor := ?_
      mom_nand := ?_ }
  · -- `mom_in`:
    intro S_init b ct hv J hJ
    dsimp [cfg, binaryEncodingConfig]
    have href_ev : ∀ (j : Fin (2 ^ a)) (ρ : Fin (ℓ * (k_maj * a)) → F2),
        (refreshGatePoly h_maj phi theta idxEquiv S_init j).eval (packRefVars ct ρ) =
          majBool (fun t : Fin ℓ =>
            ctPhase S_init ct (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) := by
      intro j ρ
      unfold refreshGatePoly
      simp_rw [BoolPoly.eval_finset_sum, BoolPoly.eval_finset_prod, eval_sampledZPoly]
      exact ((lem_lucas_maj hr).1 _).symm
    dsimp only [h_maj, ℓ] at href_ev
    simp_rw [href_ev]
    let gJ : (Fin ℓ → Fin (2 ^ a)) → ℝ :=
      fun sel => ermRate cfg.h_mask cfg.L_sum +
        bitReal (majBool (fun t : Fin ℓ => ctPhase S_init ct (sel t)) + b)
    have hprod_attach : ∀ ρ : Fin (ℓ * (k_maj * a)) → F2,
        (∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) =
        ∏ j : {x // x ∈ J},
          gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1)) :=
      fun _ => (Finset.prod_coe_sort J _).symm
    change (FinDist.unifType (Fin (ℓ * (k_maj * a)) → F2)).expect
      (fun ρ => ∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) ≤ _
    simp_rw [hprod_attach]
    have hmap := hvand_joint ℓ k_maj J hJ
    have hexp_pull :
        (FinDist.unifType (Fin (ℓ * (k_maj * a)) → F2)).expect
          (fun ρ => ∏ j : {x // x ∈ J},
            gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1))) =
        (FinDist.piFintype (fun _ : {x // x ∈ J} => FinDist.unifType (Fin ℓ → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ (Finset.univ : Finset {x // x ∈ J}), gJ (sels j)) := by
      rw [← hmap, FinDist.expect_map]
    rw [hexp_pull, FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ ≤
        pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
      dsimp [gJ, pRefRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      -- Cast `Fin ℓ` to `Fin (2 * h_maj - 1)` via `hℓ_eq`:
      let eL : (Fin (2 * h_maj - 1) → Fin (2 ^ a)) ≃ (Fin ℓ → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ sel : Fin (2 * h_maj - 1) → Fin (2 ^ a),
          majBool (fun t : Fin ℓ => ctPhase S_init ct (eL sel t)) =
          majBool (fun t : Fin (2 * h_maj - 1) => ctPhase S_init ct (sel t)) := by
        intro sel
        unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ => ctPhase S_init ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h_maj - 1) => ctPhase S_init ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ_eq.symm t)
            (fun t ht => by
              have hne := (Finset.mem_filter.mp ht).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              simpa [eL, Equiv.arrowCongr] using hne)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_inv.1 S_init b ct hv
    calc
      (∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
          (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
            pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
            refine Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card := by
            simp
  · -- `mom_ref`:
    intro S b ct hv J hJ
    dsimp [cfg, binaryEncodingConfig]
    have href_ev : ∀ (j : Fin (2 ^ a)) (ρ : Fin (ℓ * (k_maj * a)) → F2),
        (refreshGatePoly h_maj phi theta idxEquiv S j).eval (packRefVars ct ρ) =
          majBool (fun t : Fin ℓ =>
            ctPhase S ct (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) := by
      intro j ρ
      unfold refreshGatePoly
      simp_rw [BoolPoly.eval_finset_sum, BoolPoly.eval_finset_prod, eval_sampledZPoly]
      exact ((lem_lucas_maj hr).1 _).symm
    dsimp only [h_maj, ℓ] at href_ev
    simp_rw [href_ev]
    let gJ : (Fin ℓ → Fin (2 ^ a)) → ℝ :=
      fun sel => ermRate cfg.h_mask cfg.L_sum +
        bitReal (majBool (fun t : Fin ℓ => ctPhase S ct (sel t)) + b)
    have hprod_attach : ∀ ρ : Fin (ℓ * (k_maj * a)) → F2,
        (∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) =
        ∏ j : {x // x ∈ J},
          gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1)) :=
      fun _ => (Finset.prod_coe_sort J _).symm
    change (FinDist.unifType (Fin (ℓ * (k_maj * a)) → F2)).expect
      (fun ρ => ∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) ≤ _
    simp_rw [hprod_attach]
    have hmap := hvand_joint ℓ k_maj J hJ
    rw [show (FinDist.unifType (Fin (ℓ * (k_maj * a)) → F2)).expect
          (fun ρ => ∏ j : {x // x ∈ J},
            gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1))) =
        (FinDist.piFintype (fun _ : {x // x ∈ J} => FinDist.unifType (Fin ℓ → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ (Finset.univ : Finset {x // x ∈ J}), gJ (sels j)) by
        rw [← hmap, FinDist.expect_map],
      FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ ≤
        pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
      dsimp [gJ, pRefRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h_maj - 1) → Fin (2 ^ a)) ≃ (Fin ℓ → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ sel : Fin (2 * h_maj - 1) → Fin (2 ^ a),
          majBool (fun t : Fin ℓ => ctPhase S ct (eL sel t)) =
          majBool (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t)) := by
        intro sel
        unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ => ctPhase S ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_inv.1 S b ct hv
    calc
      (∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
          (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
            pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
            refine Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card := by
            simp
  · -- `mom_xor`:
    intro S b₀ b₁ ct₀ ct₁ hv₀ hv₁ J hJ
    dsimp [cfg, binaryEncodingConfig]
    have hxor_ev : ∀ (j : Fin (2 ^ a)) (ρ : Fin (ℓ * (k_maj * a)) → F2),
        (xorGatePoly h_maj phi theta idxEquiv S j).eval (packTwoCtVars ct₀ ct₁ ρ) =
          majBool (fun t : Fin ℓ =>
            ctPhase S ct₀ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) +
          majBool (fun t : Fin ℓ =>
            ctPhase S ct₁ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) := by
      intro j ρ
      unfold xorGatePoly
      rw [BoolPoly.eval_add, eval_pullbackPoly, eval_pullbackPoly,
        packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb]
      unfold refreshGatePoly
      simp_rw [BoolPoly.eval_finset_sum, BoolPoly.eval_finset_prod, eval_sampledZPoly]
      congr 1 <;> exact ((lem_lucas_maj hr).1 _).symm
    dsimp only [h_maj, ℓ] at hxor_ev
    simp_rw [hxor_ev]
    let gJ : (Fin ℓ → Fin (2 ^ a)) → ℝ :=
      fun sel => ermRate cfg.h_mask cfg.L_sum +
        bitReal ((majBool (fun t : Fin ℓ => ctPhase S ct₀ (sel t)) +
                  majBool (fun t : Fin ℓ => ctPhase S ct₁ (sel t))) + (b₀ + b₁))
    have hprod_attach : ∀ ρ : Fin (ℓ * (k_maj * a)) → F2,
        (∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) =
        ∏ j : {x // x ∈ J},
          gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1)) :=
      fun _ => (Finset.prod_coe_sort J _).symm
    change (FinDist.unifType (Fin (ℓ * (k_maj * a)) → F2)).expect
      (fun ρ => ∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) ≤ _
    simp_rw [hprod_attach]
    have hmap := hvand_joint ℓ k_maj J hJ
    rw [show (FinDist.unifType (Fin (ℓ * (k_maj * a)) → F2)).expect
          (fun ρ => ∏ j : {x // x ∈ J},
            gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1))) =
        (FinDist.piFintype (fun _ : {x // x ∈ J} => FinDist.unifType (Fin ℓ → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ (Finset.univ : Finset {x // x ∈ J}), gJ (sels j)) by
        rw [← hmap, FinDist.expect_map],
      FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ ≤
        pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
      dsimp [gJ, pXorRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h_maj - 1) → Fin (2 ^ a)) ≃ (Fin ℓ → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ (ct : Ct (2 ^ a) (2 ^ a)) (sel : Fin (2 * h_maj - 1) → Fin (2 ^ a)),
          majBool (fun t : Fin ℓ => ctPhase S ct (eL sel t)) =
          majBool (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t)) := by
        intro ct sel
        unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ => ctPhase S ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_inv.2.1 S b₀ b₁ ct₀ ct₁ hv₀ hv₁
    calc
      (∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
          (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
            pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
            refine Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card := by
            simp
  · -- `mom_nand`:
    intro S_mid b₀ b₁ ct₀ ct₁ hv₀ hv₁ J hJ
    dsimp [cfg, binaryEncodingConfig]
    have hnand_ev : ∀ (j : Fin (2 ^ a)) (ρ : Fin (ℓ' * (k_nand * a)) → F2),
        (nandGatePoly h' phi theta idxEquiv S_mid j).eval (packTwoCtVars ct₀ ct₁ ρ) =
          1 +
            majBool (fun t : Fin ℓ' =>
              ctPhase S_mid ct₀ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) *
            majBool (fun t : Fin ℓ' =>
              ctPhase S_mid ct₁ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) := by
      intro j ρ
      unfold nandGatePoly
      rw [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_mul,
        eval_pullbackPoly, eval_pullbackPoly,
        packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb]
      unfold refreshGatePoly
      simp_rw [BoolPoly.eval_finset_sum, BoolPoly.eval_finset_prod, eval_sampledZPoly]
      congr 1; congr 1 <;> exact ((lem_lucas_maj hr').1 _).symm
    dsimp only [h', ℓ'] at hnand_ev
    simp_rw [hnand_ev]
    let gJ : (Fin ℓ' → Fin (2 ^ a)) → ℝ :=
      fun sel => ermRate cfg.h_mask cfg.L_sum +
        bitReal ((1 + majBool (fun t : Fin ℓ' => ctPhase S_mid ct₀ (sel t)) *
                      majBool (fun t : Fin ℓ' => ctPhase S_mid ct₁ (sel t))) + (1 + b₀ * b₁))
    have hprod_attach : ∀ ρ : Fin (ℓ' * (k_nand * a)) → F2,
        (∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) =
        ∏ j : {x // x ∈ J},
          gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1)) :=
      fun _ => (Finset.prod_coe_sort J _).symm
    change (FinDist.unifType (Fin (ℓ' * (k_nand * a)) → F2)).expect
      (fun ρ => ∏ j ∈ J, gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) ≤ _
    simp_rw [hprod_attach]
    have hmap := hvand_joint ℓ' k_nand J hJ
    rw [show (FinDist.unifType (Fin (ℓ' * (k_nand * a)) → F2)).expect
          (fun ρ => ∏ j : {x // x ∈ J},
            gJ (fun t => idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j.1))) =
        (FinDist.piFintype (fun _ : {x // x ∈ J} => FinDist.unifType (Fin ℓ' → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ (Finset.univ : Finset {x // x ∈ J}), gJ (sels j)) by
        rw [← hmap, FinDist.expect_map],
      FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ' → Fin (2 ^ a))).expect gJ ≤
        pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid := by
      dsimp [gJ, pNandRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h' - 1) → Fin (2 ^ a)) ≃ (Fin ℓ' → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ'_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ (ct : Ct (2 ^ a) (2 ^ a)) (sel : Fin (2 * h' - 1) → Fin (2 ^ a)),
          majBool (fun t : Fin ℓ' => ctPhase S_mid ct (eL sel t)) =
          majBool (fun t : Fin (2 * h' - 1) => ctPhase S_mid ct (sel t)) := by
        intro ct sel
        unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ' => ctPhase S_mid ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h' - 1) => ctPhase S_mid ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ'_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ'_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ'_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_mid.2.2 S_mid b₀ b₁ ct₀ ct₁ hv₀ hv₁
    calc
      (∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
          (FinDist.unifType (Fin ℓ' → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ (Finset.univ : Finset {x // x ∈ J}),
            pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid := by
            refine Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid) ^ J.card := by
            simp

/-- Concrete `EncodingCorrectnessSpec` for `twoBlockEncodingConfig` (`SchemeLevelTwoB`,
two-block `SchemeFHE`, and two-block `SchemeBoot`), achieving full `2^a`-wise coordinate
independence (`k_maj = k_nand = 2^a`, `Proposition 6.4`). -/
def twoBlockEncodingCorrectnessSpec {a r r' : ℕ} (n₀ d₀ : ℕ)
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hd₀ : d₀ = 4 ∨ d₀ = 8)
    {δ_mid δ_inv : ℝ} (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid1 : δ_mid ≤ 1)
    (hδ_inv0 : 0 ≤ δ_inv) (hδ_inv1 : δ_inv ≤ 1) :
    EncodingCorrectnessSpec (twoBlockEncodingConfig (a := a) (r := r) (r' := r') n₀ d₀ hd₀)
      (2 ^ (r - 1)) (2 ^ (r' - 1)) (2 ^ a) (2 ^ a) δ_mid δ_inv := by
  let ℓ := 2 ^ r - 1
  let h_maj := 2 ^ (r - 1)
  let ℓ' := 2 ^ r' - 1
  let h' := 2 ^ (r' - 1)
  let cfg := twoBlockEncodingConfig (a := a) (r := r) (r' := r') n₀ d₀ hd₀
  have hh_mask : 2 ≤ cfg.h_mask := by
    change 2 ≤ prmHMask a; unfold prmHMask; omega
  have hh_maj : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
  have hh' : 1 ≤ h' := Nat.one_le_pow _ _ (by decide)
  have hℓ_eq : 2 * h_maj - 1 = ℓ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    dsimp [ℓ, h_maj]; omega
  have hℓ'_eq : 2 * h' - 1 = ℓ' := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr'
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    dsimp [ℓ', h']; omega
  have h2b := prop_two_block a
  -- Bijection `(Fin ℓ_op × Fin (2^a) → Fin (2^a)) ≃ (Fin (2^a) → Fin ℓ_op → Fin (2^a))`:
  have h2b_joint : ∀ ℓ_op : ℕ,
      (FinDist.unifType (Fin ℓ_op × Fin (2 ^ a) → Fin (2 ^ a))).map
        (fun sel (j : Fin (2 ^ a)) (t : Fin ℓ_op) => sel (t, j)) =
      FinDist.piFintype (fun _ : Fin (2 ^ a) => FinDist.unifType (Fin ℓ_op → Fin (2 ^ a))) := by
    intro ℓ_op
    let eCur : (Fin ℓ_op × Fin (2 ^ a) → Fin (2 ^ a)) ≃ (Fin (2 ^ a) → Fin ℓ_op → Fin (2 ^ a)) :=
      { toFun := fun sel j t => sel (t, j)
        invFun := fun g p => g p.2 p.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [FinDist.piFintype_unifType]
    exact FinDist.map_bijective_unifType eCur eCur.bijective
  have hp_nn : 0 ≤ ermRate cfg.h_mask cfg.L_sum :=
    ermRate_nonneg (le_trans (by decide) hh_mask) cfg.L_sum
  have hmaj_bnds_inv := unif_tuple_maj_bounds (a := a) hh_maj hδ_inv0 hδ_inv1
  have hmaj_bnds_mid := unif_tuple_maj_bounds (a := a) hh' hδ_mid0 hδ_mid1
  have hpos_2a : 0 < 2 ^ a := Nat.pow_pos (by decide)
  refine
    { hh_mask := hh_mask
      hh_maj := hh_maj
      hh' := hh'
      DomMaj := Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a)
      fintypeDomMaj := inferInstance
      nonemptyDomMaj := ⟨fun _ => ⟨0, hpos_2a⟩⟩
      embMaj := ⟨encodeTwoBlockOneHot, encodeTwoBlockOneHot_injective ℓ a⟩
      randMaj_eq := rfl
      DomNand := Fin ℓ' × Fin (2 ^ a) → Fin (2 ^ a)
      fintypeDomNand := inferInstance
      nonemptyDomNand := ⟨fun _ => ⟨0, hpos_2a⟩⟩
      embNand := ⟨encodeTwoBlockOneHot, encodeTwoBlockOneHot_injective ℓ' a⟩
      randNand_eq := rfl
      mom_in := ?_
      mom_ref := ?_
      mom_xor := ?_
      mom_nand := ?_ }
  · intro S_init b ct hv J _
    dsimp [cfg, twoBlockEncodingConfig, twoBlockRandDist]
    rw [FinDist.expect_map]
    have hev := h2b.2.2.2.2.2.1 hr S_init
    simp_rw [hev]
    let gJ : (Fin ℓ → Fin (2 ^ a)) → ℝ :=
      fun sel_j => ermRate cfg.h_mask cfg.L_sum +
        bitReal (majBool (fun t : Fin ℓ => ctPhase S_init ct (sel_j t)) + b)
    have hpull :
        (FinDist.unifType (Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a))).expect
          (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) =
        (FinDist.piFintype (fun _ : Fin (2 ^ a) => FinDist.unifType (Fin ℓ → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ J, gJ (sels j)) := by
      rw [← h2b_joint ℓ, FinDist.expect_map]
    change (FinDist.unifType (Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a))).expect
      (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) ≤ _
    rw [hpull, FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ ≤
        pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
      dsimp [gJ, pRefRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h_maj - 1) → Fin (2 ^ a)) ≃ (Fin ℓ → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ sel : Fin (2 * h_maj - 1) → Fin (2 ^ a),
          majBool (fun t : Fin ℓ => ctPhase S_init ct (eL sel t)) =
          majBool (fun t : Fin (2 * h_maj - 1) => ctPhase S_init ct (sel t)) := by
        intro sel; unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ => ctPhase S_init ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h_maj - 1) => ctPhase S_init ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_inv.1 S_init b ct hv
    calc
      (∏ _j ∈ J, (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ J, pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv :=
            Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card := by simp
  · intro S b ct hv J _
    dsimp [cfg, twoBlockEncodingConfig, twoBlockRandDist]
    rw [FinDist.expect_map]
    have hev := h2b.2.2.2.2.2.1 hr S
    simp_rw [hev]
    let gJ : (Fin ℓ → Fin (2 ^ a)) → ℝ :=
      fun sel_j => ermRate cfg.h_mask cfg.L_sum +
        bitReal (majBool (fun t : Fin ℓ => ctPhase S ct (sel_j t)) + b)
    change (FinDist.unifType (Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a))).expect
      (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) ≤ _
    rw [show (FinDist.unifType (Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a))).expect
          (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) =
        (FinDist.piFintype (fun _ : Fin (2 ^ a) => FinDist.unifType (Fin ℓ → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ J, gJ (sels j)) by
        rw [← h2b_joint ℓ, FinDist.expect_map],
      FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ ≤
        pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
      dsimp [gJ, pRefRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h_maj - 1) → Fin (2 ^ a)) ≃ (Fin ℓ → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ sel : Fin (2 * h_maj - 1) → Fin (2 ^ a),
          majBool (fun t : Fin ℓ => ctPhase S ct (eL sel t)) =
          majBool (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t)) := by
        intro sel; unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ => ctPhase S ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_inv.1 S b ct hv
    calc
      (∏ _j ∈ J, (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ J, pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv :=
            Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pRefRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card := by simp
  · intro S b₀ b₁ ct₀ ct₁ hv₀ hv₁ J _
    dsimp [cfg, twoBlockEncodingConfig, twoBlockRandDist]
    rw [FinDist.expect_map]
    have hxor_ev : ∀ (j : Fin (2 ^ a)) (sel : Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a)),
        (twoBlockXorPoly h_maj S j).eval (packTwoCtVars ct₀ ct₁ (encodeTwoBlockOneHot sel)) =
          majBool (fun t : Fin ℓ => ctPhase S ct₀ (sel (t, j))) +
          majBool (fun t : Fin ℓ => ctPhase S ct₁ (sel (t, j))) := by
      intro j sel
      unfold twoBlockXorPoly
      rw [BoolPoly.eval_add, eval_pullbackPoly, eval_pullbackPoly,
        packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb,
        h2b.2.2.2.2.2.1 hr S j ct₀ sel, h2b.2.2.2.2.2.1 hr S j ct₁ sel]
    dsimp only [h_maj, ℓ] at hxor_ev
    simp_rw [hxor_ev]
    let gJ : (Fin ℓ → Fin (2 ^ a)) → ℝ :=
      fun sel_j => ermRate cfg.h_mask cfg.L_sum +
        bitReal ((majBool (fun t : Fin ℓ => ctPhase S ct₀ (sel_j t)) +
                  majBool (fun t : Fin ℓ => ctPhase S ct₁ (sel_j t))) + (b₀ + b₁))
    change (FinDist.unifType (Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a))).expect
      (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) ≤ _
    rw [show (FinDist.unifType (Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a))).expect
          (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) =
        (FinDist.piFintype (fun _ : Fin (2 ^ a) => FinDist.unifType (Fin ℓ → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ J, gJ (sels j)) by
        rw [← h2b_joint ℓ, FinDist.expect_map],
      FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ ≤
        pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv := by
      dsimp [gJ, pXorRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h_maj - 1) → Fin (2 ^ a)) ≃ (Fin ℓ → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ (ct : Ct (2 ^ a) (2 ^ a)) (sel : Fin (2 * h_maj - 1) → Fin (2 ^ a)),
          majBool (fun t : Fin ℓ => ctPhase S ct (eL sel t)) =
          majBool (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t)) := by
        intro ct sel; unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ => ctPhase S ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h_maj - 1) => ctPhase S ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_inv.2.1 S b₀ b₁ ct₀ ct₁ hv₀ hv₁
    calc
      (∏ _j ∈ J, (FinDist.unifType (Fin ℓ → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ J, pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv :=
            Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pXorRate (ermRate cfg.h_mask cfg.L_sum) h_maj δ_inv) ^ J.card := by simp
  · intro S_mid b₀ b₁ ct₀ ct₁ hv₀ hv₁ J _
    dsimp [cfg, twoBlockEncodingConfig, twoBlockRandDist]
    rw [FinDist.expect_map]
    have hnand_ev : ∀ (j : Fin (2 ^ a)) (sel : Fin ℓ' × Fin (2 ^ a) → Fin (2 ^ a)),
        (twoBlockNandPoly h' S_mid j).eval (packTwoCtVars ct₀ ct₁ (encodeTwoBlockOneHot sel)) =
          1 + majBool (fun t : Fin ℓ' => ctPhase S_mid ct₀ (sel (t, j))) *
              majBool (fun t : Fin ℓ' => ctPhase S_mid ct₁ (sel (t, j))) := by
      intro j sel
      unfold twoBlockNandPoly
      rw [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_mul,
        eval_pullbackPoly, eval_pullbackPoly,
        packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb,
        h2b.2.2.2.2.2.1 hr' S_mid j ct₀ sel, h2b.2.2.2.2.2.1 hr' S_mid j ct₁ sel]
    dsimp only [h', ℓ'] at hnand_ev
    simp_rw [hnand_ev]
    let gJ : (Fin ℓ' → Fin (2 ^ a)) → ℝ :=
      fun sel_j => ermRate cfg.h_mask cfg.L_sum +
        bitReal ((1 + majBool (fun t : Fin ℓ' => ctPhase S_mid ct₀ (sel_j t)) *
                      majBool (fun t : Fin ℓ' => ctPhase S_mid ct₁ (sel_j t))) + (1 + b₀ * b₁))
    change (FinDist.unifType (Fin ℓ' × Fin (2 ^ a) → Fin (2 ^ a))).expect
      (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) ≤ _
    rw [show (FinDist.unifType (Fin ℓ' × Fin (2 ^ a) → Fin (2 ^ a))).expect
          (fun sel => ∏ j ∈ J, gJ (fun t => sel (t, j))) =
        (FinDist.piFintype (fun _ : Fin (2 ^ a) => FinDist.unifType (Fin ℓ' → Fin (2 ^ a)))).expect
          (fun sels => ∏ j ∈ J, gJ (sels j)) by
        rw [← h2b_joint ℓ', FinDist.expect_map],
      FinDist.expect_piFintype_prod]
    have h1_le : (FinDist.unifType (Fin ℓ' → Fin (2 ^ a))).expect gJ ≤
        pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid := by
      dsimp [gJ, pNandRate]
      rw [FinDist.expect_add, FinDist.expect_const]
      refine add_le_add le_rfl ?_
      let eL : (Fin (2 * h' - 1) → Fin (2 ^ a)) ≃ (Fin ℓ' → Fin (2 ^ a)) :=
        Equiv.arrowCongr (finCongr hℓ'_eq) (Equiv.refl _)
      rw [← FinDist.map_bijective_unifType eL eL.bijective, FinDist.expect_map]
      have hmaj_cast : ∀ (ct : Ct (2 ^ a) (2 ^ a)) (sel : Fin (2 * h' - 1) → Fin (2 ^ a)),
          majBool (fun t : Fin ℓ' => ctPhase S_mid ct (eL sel t)) =
          majBool (fun t : Fin (2 * h' - 1) => ctPhase S_mid ct (sel t)) := by
        intro ct sel; unfold majBool wt
        have hcard_eq :
            (Finset.univ.filter (fun t : Fin ℓ' => ctPhase S_mid ct (eL sel t) ≠ 0)).card =
            (Finset.univ.filter (fun t : Fin (2 * h' - 1) => ctPhase S_mid ct (sel t) ≠ 0)).card := by
          refine Finset.card_bij (fun t _ => Fin.cast hℓ'_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hℓ'_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [eL, Equiv.arrowCongr] using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hcard_eq, ← hℓ'_eq]
      simp_rw [hmaj_cast]
      exact hmaj_bnds_mid.2.2 S_mid b₀ b₁ ct₀ ct₁ hv₀ hv₁
    calc
      (∏ _j ∈ J, (FinDist.unifType (Fin ℓ' → Fin (2 ^ a))).expect gJ)
        ≤ ∏ _j ∈ J, pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid :=
            Finset.prod_le_prod
              (fun _ _ => FinDist.expect_nonneg _ fun _ =>
                add_nonneg hp_nn (by unfold bitReal; split_ifs <;> norm_num))
              (fun _ _ => h1_le)
      _ = (pNandRate (ermRate cfg.h_mask cfg.L_sum) h' δ_mid) ^ J.card := by simp

/-! ## Section 7.1d: Single-Lookup Factorial-Moment Bound and Theorem 7.2 (`thm:correctness`) -/

/-- For fixed evaluation point `x` and deterministic bits `B_j ∈ 𝔽₂`, averaging over independent
mask columns `E ← (ℰ_RM)^n` satisfies
`𝔼_E[∏_{j ∈ J} bitReal(B_j + E_j(x))] ≤ ∏_{j ∈ J} (p + bitReal B_j)`. -/
lemma erm_mask_subset_moment {dStar m h_mask L_sum n : ℕ} (hh : 2 ≤ h_mask)
    (x : Fin m → F2) (B : Fin n → F2) (J : Finset (Fin n)) :
    (FinDist.piFintype (fun _ : Fin n => ERM dStar m h_mask L_sum)).expect
      (fun E => ∏ j ∈ J, bitReal (B j + (E j).1.eval x)) ≤
      ∏ j ∈ J, (ermRate h_mask L_sum + bitReal (B j)) := by
  let p := ermRate h_mask L_sum
  have hp0 : 0 ≤ p := ermRate_nonneg (by omega) L_sum
  have hp1 : p ≤ 1 := ermRate_le_one hh L_sum
  have hprod := FinDist.expect_piFintype_prod
    (fun _ : Fin n => ERM dStar m h_mask L_sum) J
    (fun j (E_j : RM (h_mask * dStar) m) => bitReal (B j + E_j.1.eval x))
  rw [hprod]
  refine Finset.prod_le_prod
    (fun j _ => FinDist.expect_nonneg _ fun _ => by unfold bitReal; split_ifs <;> norm_num)
    fun j _ => ?_
  have hmarg := erm_marginal_ber dStar m hh L_sum x
  have hexp :
      (ERM dStar m h_mask L_sum).expect (fun E_j => bitReal (B j + E_j.1.eval x)) =
      (FinDist.ber p hp0 hp1).expect (fun e => bitReal (B j + e)) := by
    rw [← hmarg, FinDist.expect_map]
  rw [hexp, FinDist.expect_ber]
  rcases f2_eq_zero_or_one (B j) with h0 | h1
  · rw [h0]; simp only [zero_add, bitReal_zero, bitReal_one]; linarith
  · rw [h1]
    have h11 : (1 : F2) + 1 = 0 := by decide
    rw [add_zero, h11, bitReal_one, bitReal_zero]
    linarith

/-- Generic single key-switching lookup tail bound from `FinDist.factorial_moment_markov`:
for fixed `S_out`, `F_gate`, target bit `b_out`, evaluation point map `pt : Fin r_op → Fin m → F2`,
and randomness distribution `randDist`, if
`randDist.expect (fun ρ => ∏ j ∈ J, (p + bitReal ((F_gate j).1.eval (pt ρ) + b_out))) ≤ p_o^s`
for every `s`-subset `J ⊆ [n]` (`1 ≤ s ≤ ⌊δ n⌋`), then
`Pr_{K ← sampleKeySwitchKey S_out F_gate; ρ ← randDist}[ct' ∉ 𝒱_δ(S_out, b_out)]`
`≤ choose(n, s) p_o^s / choose(⌊δ n⌋ + 1, s)`. -/
lemma single_lookup_tail_bound {dStar m h_mask L_sum n r_op s : ℕ}
    (hh : 2 ≤ h_mask) {δ p_o : ℝ} (hδ0 : 0 ≤ δ)
    (hs_le : s ≤ Nat.floor (δ * (n : ℝ)))
    (S_out : Matrix (Fin n) (Fin n) F2)
    (F_gate : Fin n → RM (h_mask * dStar) m)
    (b_out : F2)
    (randDist : FinDist (Fin r_op → F2))
    (pt : (Fin r_op → F2) → (Fin m → F2))
    (hmom : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      randDist.expect (fun ρ =>
        ∏ j ∈ J, (ermRate h_mask L_sum + bitReal ((F_gate j).1.eval (pt ρ) + b_out))) ≤
      p_o ^ s) :
    ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_gate).bind
      fun K => randDist.map fun ρ => evalKeySwitchAt K (pt ρ)).prob
        (fun ct' => ¬ ValidCt δ S_out b_out ct') ≤
      ((n.choose s : ℝ) * p_o ^ s) / (((Nat.floor (δ * (n : ℝ)) + 1).choose s : ℝ)) := by
  let t := Nat.floor (δ * (n : ℝ))
  -- Map `(K, ρ) ↦ ctError S_out b_out ct'`, noting `U_op` cancels identically by `ctPhase_evalKeySwitchAt`:
  let errDist : FinDist (Fin n → F2) :=
    ((FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).bind fun E_op =>
      randDist.map fun ρ j => ((F_gate j).1.eval (pt ρ) + b_out) + (E_op j).1.eval (pt ρ))
  have hprob_le :
      ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_gate).bind
        fun K => randDist.map fun ρ => evalKeySwitchAt K (pt ρ)).prob
          (fun ct' => ¬ ValidCt δ S_out b_out ct') ≤
      errDist.prob (fun χ => t < wt χ) := by
    have hEq_prob :
        ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_gate).bind
          fun K => randDist.map fun ρ => evalKeySwitchAt K (pt ρ)).prob
            (fun ct' => ¬ ValidCt δ S_out b_out ct') =
        errDist.prob (fun χ => ¬ ((wt χ : ℝ) ≤ δ * (n : ℝ))) := by
      unfold sampleKeySwitchKey errDist FinDist.prob
      simp only [FinDist.expect_bind, FinDist.expect_map]
      have hphase : ∀ (U_op E_op : Fin n → RM (h_mask * dStar) m) (ρ : Fin r_op → F2),
          ctError S_out b_out (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_gate) (pt ρ)) =
            (fun j => ((F_gate j).1.eval (pt ρ) + b_out) + (E_op j).1.eval (pt ρ)) := by
        intro U_op E_op ρ
        ext j
        unfold ctError
        rw [ctPhase_evalKeySwitchAt]
        ring
      have hU_const : ∀ U_op : Fin n → RM (h_mask * dStar) m,
          (FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).expect (fun E_op =>
            randDist.expect (fun ρ =>
              @ite ℝ (¬ ValidCt δ S_out b_out
                (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_gate) (pt ρ)))
                (Classical.propDecidable _) 1 0)) =
          (FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).expect (fun E_op =>
            randDist.expect (fun ρ =>
              @ite ℝ (¬ ((wt (fun j => ((F_gate j).1.eval (pt ρ) + b_out) + (E_op j).1.eval (pt ρ)) : ℝ) ≤
                δ * (n : ℝ))) (Classical.propDecidable _) 1 0)) := by
        intro U_op
        refine FinDist.expect_congr _ fun E_op _ => FinDist.expect_congr _ fun ρ _ => ?_
        unfold ValidCt
        rw [hphase U_op E_op ρ]
      simp_rw [hU_const]
      rw [FinDist.expect_const]
    rw [hEq_prob]
    refine FinDist.prob_mono errDist fun χ hnot => ?_
    have hgt : δ * (n : ℝ) < (wt χ : ℝ) := lt_of_not_ge hnot
    exact Nat.floor_lt (mul_nonneg hδ0 (Nat.cast_nonneg n)) |>.mpr hgt
  refine hprob_le.trans ?_
  refine FinDist.factorial_moment_markov errDist (Nat.le_succ_of_le hs_le) fun J hJ => ?_
  dsimp [errDist]
  rw [FinDist.expect_bind]
  simp_rw [FinDist.expect_map]
  -- Commute finite expectations over `E_op` and `ρ` via `expect_fintype`:
  have hcomm :
      (FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).expect (fun E_op =>
        randDist.expect (fun ρ =>
          ∏ j ∈ J, bitReal (((F_gate j).1.eval (pt ρ) + b_out) + (E_op j).1.eval (pt ρ)))) =
      randDist.expect (fun ρ =>
        (FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).expect (fun E_op =>
          ∏ j ∈ J, bitReal (((F_gate j).1.eval (pt ρ) + b_out) + (E_op j).1.eval (pt ρ)))) := by
    simp_rw [FinDist.expect_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun E_op _ => by ring
  rw [hcomm]
  refine (FinDist.expect_mono randDist fun ρ =>
    erm_mask_subset_moment hh (pt ρ) (fun j => (F_gate j).1.eval (pt ρ) + b_out) J).trans
    (hmom J hJ)

/-! ### The fixed-circuit bad event of Theorem 7.2

Trace flags live in Prop and never influence the ciphertext computation. The
projection lemmas below identify its marginal with Algorithm 2, for every key. -/

alias traceGate_fst := traceGate_forget
alias traceLayers_fst := traceLayers_forget

abbrev LayerTrace := TraceLayer
abbrev LayerTrace.Valid {n w : ℕ} := @traceOK n w

/-- The fixed circuit experiment. We commute independent draws so that fresh
encryptions precede the independent level keys, and the entry calls precede
the independent internal tables. All calls at a layer share its sampled triple. -/
def fixedCircuitTrace {a n₀ μ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv : ℝ) (C : LayeredCircuit μ L) (b : Fin μ → F2) :
    FinDist (FullSecKey n₀ (2^a) × LayerTrace (2^a) (C.width (Fin.last L)) × Prop) :=
  let n := 2 ^ a
  let dFreshAll :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (FinDist.piFin fun i : Fin μ => encDist hn₀ pk (b i)).map fun freshCts => (S_init, freshCts)
  dFreshAll.bind fun ⟨S_init, freshCts⟩ =>
    (FinDist.unifType (Fin (L + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
      (FinDist.unifType (Fin L → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
        ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          FinDist.piFin fun i => evalRef cfg K_in (freshCts i)).bind fun cts₀ =>
          ((FinDist.piFin fun τ : Fin L =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
              ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
            fun lvls =>
              traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ (Fin.last L)).map fun finalLayer =>
            ((S_init, S_lvl (Fin.last L)), finalLayer,
             (∀ i, ValidCt δ_mid S_init (b i) (freshCts i)) ∧
             (∀ i, ValidCt δ_mid (S_lvl 0) (b i) (cts₀ i)))

/-- ℬ_C. Either a fresh input or entry conversion missed δ_mid, an earlier
gate missed δ_inv, a NAND refresh missed δ_mid, or a final wire missed δ_inv. -/
def badCircuitEvent {n₀ n μ L : ℕ} (δ_inv : ℝ) (C : LayeredCircuit μ L) (b : Fin μ → F2)
    (r : FullSecKey n₀ n × LayerTrace n (C.width (Fin.last L)) × Prop) : Prop :=
  ¬ (r.2.2 ∧ LayerTrace.Valid δ_inv r.1.2 (C.layerVals b (Fin.last L)) r.2.1)

/-- **Theorem 7.2 (`thm:correctness`, Correctness for a Fixed Circuit):**
Under the margin hypotheses `5 / 32 + 1 / (4 √n₀) ≤ δ_mid - γ₀` (`γ₀ > 0`),
`0 ≤ δ_mid ≤ δ_inv < 1 / 2`, and `1 ≤ s_op ≤ min(k_op, ⌊δ_op n⌋)` (`n = 2^a`, `n₀ ≥ 1`):
1. Each fresh ciphertext `ct₀ ← Enc(pk, b)` lies in `𝒱_{δ_mid}(S_init, b)` and decrypts to `b`
   except with probability at most `exp(-(7 / 1152) √n₀) + exp(-2 γ₀² n)`.
2. For every fixed layered Boolean circuit `C : 𝔽₂^μ → 𝔽₂` of depth `L` and size `|C|`
   evaluated by `SchemeLevel` or `SchemeLevelTwoB` (`spec : EncodingCorrectnessSpec ...`) on `μ`
   fresh encryptions of `b ∈ 𝔽₂^μ`,
   `Pr[Dec(sk, ct_C) ≠ C(b)] ≤ Pr[ℬ_C] ≤ μ * (exp(-(7/1152) √n₀) + exp(-2 γ₀² n))`
   `+ (3 |C| + μ) * max_{op ∈ {ref, xor, nand}} choose(n, s_op) p_op^{s_op} / choose(⌊δ_op n⌋ + 1, s_op)`. -/
theorem thm_correctness_paper {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ))) :
    let n : ℕ := 2 ^ a
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errGateMax := maxGateLookupErr n s_op p h_maj h' δ_mid δ_inv
    (∀ b : F2,
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).prob
          (fun q => ¬ ValidCt δ_mid q.1 b q.2 ∨ decWithKey q.1 q.2 ≠ b) ≤ errFresh) ∧
    (∀ {μ L : ℕ} (C : LayeredCircuit μ L) (b : Fin μ → F2),
      ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => encDist hn₀ pk (b i)).bind fun freshCts =>
          (leveledEval cfg evk C freshCts).map fun ct_C => (sk, ct_C)).prob
            (fun q => decWithKey q.1.2 q.2 ≠ C.eval b) ≤
            (fixedCircuitTrace hn₀ cfg δ_mid δ_inv C b).prob (badCircuitEvent δ_inv C b) ∧
        (fixedCircuitTrace hn₀ cfg δ_mid δ_inv C b).prob (badCircuitEvent δ_inv C b) ≤
        (μ : ℝ) * errFresh + ((3 * C.size + μ : ℕ) : ℝ) * errGateMax) := by
  dsimp only
  let n : ℕ := 2 ^ a
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hδ_mid0 : 0 ≤ δ_mid := by
    have := freshNoiseRate_nonneg n₀
    linarith
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  have hδ_mid_lt : δ_mid < 1 / 2 := hδ_mid_le.trans_lt hδ_inv_lt
  let p := ermRate cfg.h_mask cfg.L_sum
  let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                  Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
  let errOp := gateLookupErr n s_op p h_maj h' δ_mid δ_inv
  let errGateMax := maxGateLookupErr n s_op p h_maj h' δ_mid δ_inv
  have herr_ref_le : errOp .ref ≤ errGateMax := le_max_left _ _
  have herr_xor_le : errOp .xor ≤ errGateMax := (le_max_left _ _).trans (le_max_right _ _)
  have herr_nand_le : errOp .nand ≤ errGateMax := (le_max_right _ _).trans (le_max_right _ _)
  have herrMax_nn : 0 ≤ errGateMax := by
    refine le_trans ?_ herr_ref_le
    unfold errOp gateLookupErr
    dsimp only [tableOpDelta, tableOpRate, pRefRate]
    have hp_nn : 0 ≤ p := ermRate_nonneg (le_trans (by decide) spec.hh_mask) cfg.L_sum
    have hm_nn : 0 ≤ majFailProb h_maj δ_inv :=
      majFailProb_nonneg spec.hh_maj hδ_inv0 (hδ_inv_lt.le.trans (by norm_num))
    have hden_pos : (0 : ℝ) < (((Nat.floor (δ_mid * (n : ℝ)) + 1).choose (s_op .ref) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl .ref)))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg hp_nn hm_nn) _)) hden_pos.le
  refine ⟨?_, ?_⟩
  · -- Part 1: Fresh encryption validity and decryption:
    intro b
    refine (FinDist.prob_mono _ fun q h => ?_).trans (freshEncryptValid_prob hn₀ hγ₀ hmargin b)
    rcases h with hnv | hnd
    · exact hnv
    · intro hv
      exact hnd (decWithKey_of_validCt hδ_mid_lt hn_pos q.1 b hv)
  · -- Part 2: Fixed layered Boolean circuit correctness:
    intro μ L C b
    have _ := hs_pos -- records `1 ≤ s_op op` from theorem hypotheses
    -- Single-gate conditional failure bound at level `τ` given valid layer-`τ` ciphertexts:
    have hlevel_step :
        ∀ {w_prev w_next : ℕ}
          (S_in S_mid_τ S_out : Matrix (Fin n) (Fin n) F2)
          (prevVals : Fin w_prev → F2) (prevCts : Fin w_prev → Ct n n)
          (_hprev : ∀ i : Fin w_prev, ValidCt δ_inv S_in (prevVals i) (prevCts i))
          (gates_τ : Fin w_next → GateOp w_prev),
          (((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S_out (cfg.F_xor S_in)).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S_mid_τ (cfg.F_ref S_in)).bind fun K_ref =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S_out (cfg.F_nand S_mid_τ)).map fun K_nand =>
              ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
            fun evk_τ =>
              FinDist.piFin fun j : Fin w_next =>
                traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
            (fun nextCts =>
              ¬ ∀ j : Fin w_next,
                  (nextCts j).2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) (nextCts j).1) ≤
          3 * (w_next : ℝ) * errGateMax := by
      intro w_prev w_next S_in S_mid_τ S_out prevVals prevCts hprev gates_τ
      let dEvk :=
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_out (cfg.F_xor S_in)).bind fun K_xor =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_mid_τ (cfg.F_ref S_in)).bind fun K_ref =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_out (cfg.F_nand S_mid_τ)).map fun K_nand =>
          ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)
      -- By union bound (`prob_exists_finset_le`) over `j : Fin w_next`:
      have hunion :
          (dEvk.bind fun evk_τ =>
            FinDist.piFin fun j : Fin w_next => traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
              (fun nextCts =>
                ¬ ∀ j : Fin w_next,
                    (nextCts j).2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) (nextCts j).1) ≤
          ∑ j : Fin w_next,
            (dEvk.bind fun evk_τ => traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
              (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) ct_j.1)) := by
        -- First bound `¬ ∀ j, P j (nextCts j)` inside `dEvk.bind` using `expect_mono`:
        rw [FinDist.prob_bind]
        have hpt : ∀ evk_τ : LevelEvk a n₀ cfg,
            (FinDist.piFin fun j : Fin w_next => traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
              (fun nextCts =>
                ¬ ∀ j : Fin w_next,
                    (nextCts j).2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) (nextCts j).1) ≤
            ∑ j : Fin w_next,
              (traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
                (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) ct_j.1)) := by
          intro evk_τ
          exact piFin_prob_not_forall_le _ (fun (j : Fin w_next) (z : Ct n n × Prop) =>
            z.2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) z.1)
        refine (FinDist.expect_mono dEvk hpt).trans ?_
        rw [FinDist.expect_finset_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [FinDist.prob_bind]
      refine hunion.trans ?_
      -- Bound each single gate `j : Fin w_next` by `3 * errGateMax`:
      have hgate_each : ∀ j : Fin w_next,
          (dEvk.bind fun evk_τ => traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
            (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) ct_j.1)) ≤
          3 * errGateMax := by
        intro j
        cases hg : gates_τ j with
        | pass i =>
            dsimp only [LayeredCircuit.evalGate, traceGate]
            -- Marginalize `K_ref` and `K_nand` out of `dEvk`:
            have hmarg_xor :
                (dEvk.bind fun evk_τ => evalXOR cfg evk_τ.K_xor (prevCts i) (zeroCt n n)) =
                ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  S_out (cfg.F_xor S_in)).bind fun K_xor =>
                  evalXOR cfg K_xor (prevCts i) (zeroCt n n)) := by
              ext ct_out
              dsimp [dEvk]
              rw [FinDist.pmf_bind, FinDist.pmf_bind, FinDist.expect_bind]
              refine FinDist.expect_congr _ fun K_xor _ => ?_
              rw [FinDist.expect_bind]
              simp_rw [FinDist.expect_map, FinDist.expect_const]
            simp only [evalGateHom]
            rw [← finDist_bind_map, hmarg_xor, FinDist.prob_map]
            simp only [true_and]
            have hzero_v : ValidCt δ_inv S_in 0 (zeroCt n n) := validCt_zeroCt hδ_inv0 S_in
            have hxor_bnd := single_lookup_tail_bound spec.hh_mask hδ_inv0 (hs_fl .xor)
              S_out (cfg.F_xor S_in) (prevVals i + 0) cfg.randMajDist
              (packTwoCtVars (prevCts i) (zeroCt n n))
              (fun J hJ => by
                have hJc : J.card = s_op .xor := (Finset.mem_powersetCard.mp hJ).2
                have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .xor
                simpa [hJc, tableOpRate] using spec.mom_xor S_in (prevVals i) 0 (prevCts i)
                  (zeroCt n n) (hprev i) hzero_v J hJ_le)
            rw [add_zero] at hxor_bnd
            change _ ≤ errOp .xor at hxor_bnd
            exact hxor_bnd.trans (by linarith [herr_xor_le, herrMax_nn])
        | xorGate i₀ i₁ =>
            dsimp only [LayeredCircuit.evalGate, traceGate]
            have hmarg_xor :
                (dEvk.bind fun evk_τ => evalXOR cfg evk_τ.K_xor (prevCts i₀) (prevCts i₁)) =
                ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  S_out (cfg.F_xor S_in)).bind fun K_xor =>
                  evalXOR cfg K_xor (prevCts i₀) (prevCts i₁)) := by
              ext ct_out
              dsimp [dEvk]
              rw [FinDist.pmf_bind, FinDist.pmf_bind, FinDist.expect_bind]
              refine FinDist.expect_congr _ fun K_xor _ => ?_
              rw [FinDist.expect_bind]
              simp_rw [FinDist.expect_map, FinDist.expect_const]
            simp only [evalGateHom]
            rw [← finDist_bind_map, hmarg_xor, FinDist.prob_map]
            simp only [true_and]
            have hxor_bnd := single_lookup_tail_bound spec.hh_mask hδ_inv0 (hs_fl .xor)
              S_out (cfg.F_xor S_in) (prevVals i₀ + prevVals i₁) cfg.randMajDist
              (packTwoCtVars (prevCts i₀) (prevCts i₁))
              (fun J hJ => by
                have hJc : J.card = s_op .xor := (Finset.mem_powersetCard.mp hJ).2
                have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .xor
                simpa [hJc, tableOpRate] using spec.mom_xor S_in (prevVals i₀) (prevVals i₁)
                  (prevCts i₀) (prevCts i₁) (hprev i₀) (hprev i₁) J hJ_le)
            change _ ≤ errOp .xor at hxor_bnd
            exact hxor_bnd.trans (by linarith [herr_xor_le, herrMax_nn])
        | nandGate i₀ i₁ =>
            dsimp only [LayeredCircuit.evalGate]
            -- Marginalize `K_xor`, then sample `(ct'₀, ct'₁)` from `K_ref` BEFORE `K_nand`:
            have hmarg_nand :
                (dEvk.bind fun evk_τ => traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (.nandGate i₀ i₁)) =
                (((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_mid_τ (cfg.F_ref S_in)).bind fun K_ref =>
                  (evalRef cfg K_ref (prevCts i₀)).prod (evalRef cfg K_ref (prevCts i₁))).bind
                  fun ⟨ct'₀, ct'₁⟩ =>
                    (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                      S_out (cfg.F_nand S_mid_τ)).bind fun K_nand =>
                      cfg.randNandDist.map fun ρ => (evalKeySwitchAt K_nand (packTwoCtVars ct'₀ ct'₁ ρ),
                        ValidCt δ_mid S_mid_τ (prevVals i₀) ct'₀ ∧ ValidCt δ_mid S_mid_τ (prevVals i₁) ct'₁)) := by
              ext ct_out
              dsimp [dEvk, traceGate]
              simp only [FinDist.pmf_bind, FinDist.expect_bind, FinDist.expect_map,
                FinDist.expect_prod, FinDist.expect_const]
              refine FinDist.expect_congr _ fun K_ref _ => ?_
              simp_rw [FinDist.expect_fintype, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ct'₀ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ct'₁ _ => Finset.sum_congr rfl fun K_nand _ => by ring
            rw [hmarg_nand, FinDist.prob_bind]
            let dRefs :=
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S_mid_τ (cfg.F_ref S_in)).bind fun K_ref =>
                (evalRef cfg K_ref (prevCts i₀)).prod (evalRef cfg K_ref (prevCts i₁))
            have href0 :
                dRefs.prob (fun p => ¬ ValidCt δ_mid S_mid_τ (prevVals i₀) p.1) ≤ errOp .ref := by
              have hfst : dRefs.map Prod.fst =
                  ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_mid_τ (cfg.F_ref S_in)).bind fun K_ref => evalRef cfg K_ref (prevCts i₀)) := by
                dsimp [dRefs]
                rw [finDist_bind_map]
                refine congrArg (FinDist.bind _) (funext fun K_ref => ?_)
                ext x
                rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
                unfold FinDist.prob
                rw [FinDist.expect_prod]
                refine FinDist.expect_congr _ fun a _ =>
                  (FinDist.expect_congr _ fun _ _ => ?_).trans (FinDist.expect_const _ _)
                exact ite_congr_iff_corr Iff.rfl
              have hp_eq : dRefs.prob (fun p => ¬ ValidCt δ_mid S_mid_τ (prevVals i₀) p.1) =
                  (dRefs.map Prod.fst).prob (fun ct'₀ => ¬ ValidCt δ_mid S_mid_τ (prevVals i₀) ct'₀) := by
                rw [FinDist.prob_map]
              rw [hp_eq, hfst]
              exact single_lookup_tail_bound spec.hh_mask hδ_mid0 (hs_fl .ref)
                S_mid_τ (cfg.F_ref S_in) (prevVals i₀) cfg.randMajDist (packRefVars (prevCts i₀))
                (fun J hJ => by
                  have hJc : J.card = s_op .ref := (Finset.mem_powersetCard.mp hJ).2
                  have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .ref
                  simpa [hJc, tableOpRate] using spec.mom_ref S_in (prevVals i₀) (prevCts i₀)
                    (hprev i₀) J hJ_le)
            have href1 :
                dRefs.prob (fun p => ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) p.2) ≤ errOp .ref := by
              have hsnd : dRefs.map Prod.snd =
                  ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_mid_τ (cfg.F_ref S_in)).bind fun K_ref => evalRef cfg K_ref (prevCts i₁)) := by
                dsimp [dRefs]
                rw [finDist_bind_map]
                refine congrArg (FinDist.bind _) (funext fun K_ref => ?_)
                ext x
                rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
                unfold FinDist.prob
                rw [FinDist.expect_prod]
                refine (FinDist.expect_congr
                  (g₂ := fun _ => (evalRef cfg K_ref (prevCts i₁)).prob (fun y => y = x))
                  _ fun _ _ =>
                  FinDist.expect_congr _ fun b _ => ?_).trans (FinDist.expect_const _ _)
                exact ite_congr_iff_corr Iff.rfl
              have hp_eq : dRefs.prob (fun p => ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) p.2) =
                  (dRefs.map Prod.snd).prob (fun ct'₁ => ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) ct'₁) := by
                rw [FinDist.prob_map]
              rw [hp_eq, hsnd]
              exact single_lookup_tail_bound spec.hh_mask hδ_mid0 (hs_fl .ref)
                S_mid_τ (cfg.F_ref S_in) (prevVals i₁) cfg.randMajDist (packRefVars (prevCts i₁))
                (fun J hJ => by
                  have hJc : J.card = s_op .ref := (Finset.mem_powersetCard.mp hJ).2
                  have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .ref
                  simpa [hJc, tableOpRate] using spec.mom_ref S_in (prevVals i₁) (prevCts i₁)
                    (hprev i₁) J hJ_le)
            have hcond_nand :
                ∀ pair : Ct n n × Ct n n,
                  ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_out (cfg.F_nand S_mid_τ)).bind fun K_nand =>
                    cfg.randNandDist.map fun ρ =>
                      (evalKeySwitchAt K_nand (packTwoCtVars pair.1 pair.2 ρ),
                        ValidCt δ_mid S_mid_τ (prevVals i₀) pair.1 ∧ ValidCt δ_mid S_mid_τ (prevVals i₁) pair.2)).prob
                    (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (1 + prevVals i₀ * prevVals i₁) ct_j.1)) ≤
                  (if ¬ ValidCt δ_mid S_mid_τ (prevVals i₀) pair.1 then (1 : ℝ) else 0) +
                  (if ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) pair.2 then (1 : ℝ) else 0) +
                  errOp .nand := by
              intro ⟨ct'₀, ct'₁⟩
              dsimp only
              by_cases hv₀ : ValidCt δ_mid S_mid_τ (prevVals i₀) ct'₀
              · rw [if_neg (not_not.mpr hv₀), zero_add]
                by_cases hv₁ : ValidCt δ_mid S_mid_τ (prevVals i₁) ct'₁
                · rw [if_neg (not_not.mpr hv₁), zero_add]
                  have hb := single_lookup_tail_bound spec.hh_mask hδ_inv0 (hs_fl .nand)
                    S_out (cfg.F_nand S_mid_τ) (1 + prevVals i₀ * prevVals i₁) cfg.randNandDist
                    (packTwoCtVars ct'₀ ct'₁)
                    (fun J hJ => by
                      have hJc : J.card = s_op .nand := (Finset.mem_powersetCard.mp hJ).2
                      have hJ_le : J.card ≤ min k_nand (2 ^ a) := hJc ▸ hs_k .nand
                      simpa [hJc, tableOpRate] using spec.mom_nand S_mid_τ (prevVals i₀) (prevVals i₁)
                        ct'₀ ct'₁ hv₀ hv₁ J hJ_le)
                  simpa only [FinDist.prob_bind, FinDist.prob_map, hv₀, hv₁, true_and, errOp, gateLookupErr, tableOpRate, tableOpDelta, n, p] using hb
                · rw [if_pos hv₁]
                  have h1 := FinDist.prob_le_one
                    ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                      S_out (cfg.F_nand S_mid_τ)).bind fun K_nand =>
                      cfg.randNandDist.map fun ρ =>
                        (evalKeySwitchAt K_nand (packTwoCtVars ct'₀ ct'₁ ρ),
                        ValidCt δ_mid S_mid_τ (prevVals i₀) ct'₀ ∧ ValidCt δ_mid S_mid_τ (prevVals i₁) ct'₁))
                    (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (1 + prevVals i₀ * prevVals i₁) ct_j.1))
                  have hnn : 0 ≤ errOp .nand := by
                    unfold errOp gateLookupErr
                    dsimp only [tableOpDelta, tableOpRate, pNandRate]
                    have hp_nn : 0 ≤ p := ermRate_nonneg (le_trans (by decide) spec.hh_mask) cfg.L_sum
                    have hm_nn : 0 ≤ majFailProb h' δ_mid :=
                      majFailProb_nonneg spec.hh' hδ_mid0 (hδ_mid_lt.le.trans (by norm_num))
                    have hden_pos :
                        (0 : ℝ) < (((Nat.floor (δ_inv * (n : ℝ)) + 1).choose (s_op .nand) : ℕ) : ℝ) :=
                      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl .nand)))
                    exact div_nonneg
                      (mul_nonneg (Nat.cast_nonneg _)
                        (pow_nonneg (add_nonneg hp_nn (mul_nonneg (by norm_num) hm_nn)) _))
                      hden_pos.le
                  linarith
              · rw [if_pos hv₀]
                have h1 := FinDist.prob_le_one
                  ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_out (cfg.F_nand S_mid_τ)).bind fun K_nand =>
                    cfg.randNandDist.map fun ρ =>
                      (evalKeySwitchAt K_nand (packTwoCtVars ct'₀ ct'₁ ρ),
                        ValidCt δ_mid S_mid_τ (prevVals i₀) ct'₀ ∧ ValidCt δ_mid S_mid_τ (prevVals i₁) ct'₁))
                  (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (1 + prevVals i₀ * prevVals i₁) ct_j.1))
                have h2 : 0 ≤ (if ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) ct'₁ then (1 : ℝ) else 0) := by
                  split_ifs <;> norm_num
                have hnn : 0 ≤ errOp .nand := by
                  unfold errOp gateLookupErr
                  dsimp only [tableOpDelta, tableOpRate, pNandRate]
                  have hp_nn : 0 ≤ p := ermRate_nonneg (le_trans (by decide) spec.hh_mask) cfg.L_sum
                  have hm_nn : 0 ≤ majFailProb h' δ_mid :=
                    majFailProb_nonneg spec.hh' hδ_mid0 (hδ_mid_lt.le.trans (by norm_num))
                  have hden_pos :
                      (0 : ℝ) < (((Nat.floor (δ_inv * (n : ℝ)) + 1).choose (s_op .nand) : ℕ) : ℝ) :=
                    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl .nand)))
                  exact div_nonneg
                    (mul_nonneg (Nat.cast_nonneg _)
                      (pow_nonneg (add_nonneg hp_nn (mul_nonneg (by norm_num) hm_nn)) _))
                    hden_pos.le
                linarith
            calc
              dRefs.expect _
                ≤ dRefs.expect (fun pair =>
                    (if ¬ ValidCt δ_mid S_mid_τ (prevVals i₀) pair.1 then (1 : ℝ) else 0) +
                    (if ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) pair.2 then (1 : ℝ) else 0) +
                    errOp .nand) := FinDist.expect_mono dRefs hcond_nand
              _ = dRefs.prob (fun p => ¬ ValidCt δ_mid S_mid_τ (prevVals i₀) p.1) +
                  dRefs.prob (fun p => ¬ ValidCt δ_mid S_mid_τ (prevVals i₁) p.2) +
                  errOp .nand := by
                    rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_const,
                      expect_ite_eq_prob, expect_ite_eq_prob]
              _ ≤ errOp .ref + errOp .ref + errOp .nand :=
                    add_le_add (add_le_add href0 href1) le_rfl
              _ ≤ 3 * errGateMax := by linarith [herr_ref_le, herr_nand_le]
      calc
        (∑ j : Fin w_next,
            (dEvk.bind fun evk_τ => traceGate cfg δ_mid S_mid_τ prevVals evk_τ prevCts (gates_τ j)).prob
              (fun ct_j => ¬ (ct_j.2 ∧ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals (gates_τ j)) ct_j.1)))
          ≤ ∑ _j : Fin w_next, (3 * errGateMax) := Finset.sum_le_sum fun j _ => hgate_each j
        _ = 3 * (w_next : ℝ) * errGateMax := by simp; ring
    -- Layer-by-layer induction for fixed `(S_lvl, S_mid)` and any valid level-`0` ciphertexts `cts₀`:
    have hlayers_ind :
        ∀ (S_lvl : Fin (L + 1) → Matrix (Fin n) (Fin n) F2)
          (S_mid : Fin L → Matrix (Fin n) (Fin n) F2)
          (cts₀ : Fin μ → Ct n n)
          (_hcts₀ : ∀ i : Fin μ, ValidCt δ_inv (S_lvl 0) (b i) (cts₀ i))
          (t : ℕ) (ht : t ≤ L),
          ((FinDist.piFin fun τ : Fin L =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
            fun lvls =>
              traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨t, Nat.lt_succ_of_le ht⟩).prob
            (fun z => ¬ LayerTrace.Valid δ_inv (S_lvl ⟨t, Nat.lt_succ_of_le ht⟩) (C.layerVals b ⟨t, Nat.lt_succ_of_le ht⟩) z) ≤
          (∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < t),
            3 * (C.width τ.succ : ℝ) * errGateMax) := by
      intro S_lvl S_mid cts₀ hcts₀ t
      induction t with
      | zero =>
          intro _
          have hemp : Finset.univ.filter (fun τ : Fin L => τ.1 < 0) = ∅ := by ext τ; simp
          rw [hemp, Finset.sum_empty]
          rw [FinDist.prob_bind]
          have h0 : ∀ lvls : Fin L → LevelEvk a n₀ cfg,
              (traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨0, Nat.zero_lt_succ L⟩).prob
                (fun z => ¬ LayerTrace.Valid δ_inv (S_lvl ⟨0, Nat.zero_lt_succ L⟩) (C.layerVals b ⟨0, Nat.zero_lt_succ L⟩) z) = 0 := by
            intro lvls
            simp only [traceLayers, LayeredCircuit.layerVals]
            rw [prob_pure_eq]
            have hall : ∀ w : Fin (C.width 0),
                ValidCt δ_inv (S_lvl 0) (b (Fin.cast C.width_zero w))
                  (cts₀ (Fin.cast C.width_zero w)) :=
              fun w => hcts₀ (Fin.cast C.width_zero w)
            exact if_neg (not_not.mpr ⟨trivial, hall⟩)
          simp_rw [h0]
          rw [FinDist.expect_const]
      | succ t ih =>
          intro htL
          have ht_lt : t < L := htL
          let τ_cur : Fin L := ⟨t, ht_lt⟩
          -- Note `evalLayersHom ... ⟨t, _⟩` does NOT depend on `lvls τ_cur`, and layer `t + 1`
          -- uses ONLY `lvls τ_cur`!
          let dLvls := fun τ : Fin L =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
              ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)
          -- Helper: `traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨t, _⟩` depends only on `lvls` at indices `< t`:
          have heval_indep : ∀ (lvls₁ lvls₂ : Fin L → LevelEvk a n₀ cfg),
              (∀ τ : Fin L, τ.1 < t → lvls₁ τ = lvls₂ τ) →
              traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls₁ C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩ =
              traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls₂ C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩ := by
            have hgen : ∀ (k : ℕ) (hk : k ≤ t) (lvls₁ lvls₂ : Fin L → LevelEvk a n₀ cfg),
                (∀ τ : Fin L, τ.1 < k → lvls₁ τ = lvls₂ τ) →
                traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls₁ C cts₀ ⟨k, Nat.lt_succ_of_le (hk.trans (le_of_lt ht_lt))⟩ =
                traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls₂ C cts₀ ⟨k, Nat.lt_succ_of_le (hk.trans (le_of_lt ht_lt))⟩ := by
              intro k
              induction k with
              | zero => intros; simp only [traceLayers]
              | succ k ihk =>
                  intro hk lvls₁ lvls₂ heq
                  simp only [traceLayers]
                  rw [ihk (le_of_lt hk) lvls₁ lvls₂ (fun τ hτ => heq τ (Nat.lt_succ_of_lt hτ))]
                  refine congrArg (FinDist.bind _) (funext fun prev => ?_)
                  rw [heq ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (le_of_lt ht_lt))⟩
                    (Nat.lt_succ_self k)]
            exact fun l₁ l₂ h => hgen t le_rfl l₁ l₂ h
          -- Also prove `FinDist.piFin dLvls = FinDist.piFintype dLvls` so we can re-sample `lvls τ_cur`
          -- freshly without affecting `lvls` at `< t`!
          have hpiFin_eq_piFintype :
              ∀ {m : ℕ} (ds : Fin m → FinDist (LevelEvk a n₀ cfg)),
                FinDist.piFin ds = FinDist.piFintype ds := by
            intro m
            induction m with
            | zero =>
                intro ds; ext f
                unfold FinDist.piFin
                have hf : f = Fin.elim0 := by ext i; exact Fin.elim0 i
                subst hf
                rw [← FinDist.prob_eq_pmf, prob_pure_eq, if_pos rfl, FinDist.pmf_piFintype]
                simp
            | succ m ihm =>
                intro ds; ext f
                unfold FinDist.piFin
                rw [FinDist.pmf_bind, ihm (fun i => ds i.succ), FinDist.pmf_piFintype,
                  Fin.prod_univ_succ, FinDist.expect_fintype]
                rw [Finset.sum_eq_single (f 0)]
                · congr 1
                  rw [FinDist.pmf_map_fintype]
                  have hfilt :
                      Finset.univ.filter (fun xs : Fin m → LevelEvk a n₀ cfg => Fin.cons (f 0) xs = f) =
                      {Fin.tail f} := by
                    ext xs
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    constructor
                    · intro h; ext i; have := congrFun h i.succ; simpa [Fin.tail] using this
                    · intro h; subst h; exact Fin.cons_self_tail f
                  rw [hfilt, Finset.sum_singleton, FinDist.pmf_piFintype]
                  rfl
                · intro x₀ _ hne
                  rw [FinDist.pmf_map_fintype]
                  have hemp :
                      Finset.univ.filter (fun xs : Fin m → LevelEvk a n₀ cfg => Fin.cons x₀ xs = f) = ∅ := by
                    ext xs
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                      iff_false]
                    intro h; exact hne (congrFun h 0)
                  rw [hemp, Finset.sum_empty, mul_zero]
                · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          -- Replace `lvls τ_cur` at step `t + 1` by a fresh independent draw `evk_cur ← dLvls τ_cur`:
          have hdecouple :
              ((FinDist.piFin dLvls).bind fun lvls =>
                traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨t + 1, Nat.lt_succ_of_le htL⟩) =
              (((FinDist.piFin dLvls).bind fun lvls =>
                traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩).bind
                fun prev =>
                  (dLvls τ_cur).bind fun evk_cur =>
                    traceStep cfg δ_mid δ_inv (S_lvl τ_cur.castSucc) (S_mid τ_cur)
                    (C.layerVals b τ_cur.castSucc) (C.gates τ_cur) evk_cur prev) := by
            rw [hpiFin_eq_piFintype dLvls]
            simp only [traceLayers]
            -- Using `(piFintype dLvls)` = `(piFintype dLvls).bind fun lvls => (dLvls τ_cur).map (Function.update lvls τ_cur)`:
            have hresample :
                FinDist.piFintype dLvls =
                ((FinDist.piFintype dLvls).bind fun lvls =>
                  (dLvls τ_cur).map fun evk_cur => Function.update lvls τ_cur evk_cur) := by
              ext f
              rw [FinDist.pmf_bind, FinDist.expect_fintype]
              simp_rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
              -- Sum over `lvls` that agree with `f` outside `τ_cur`:
              have hterm : ∀ lvls : Fin L → LevelEvk a n₀ cfg,
                  (Finset.univ.filter (fun e => Function.update lvls τ_cur e = f)) =
                  if (∀ τ ≠ τ_cur, lvls τ = f τ) then {f τ_cur} else ∅ := by
                intro lvls
                by_cases hag : ∀ τ ≠ τ_cur, lvls τ = f τ
                · rw [if_pos hag]
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro h; have := congrFun h τ_cur; simpa using this
                  · intro h; subst h; ext τ
                    by_cases hτ : τ = τ_cur
                    · subst hτ; simp
                    · simp [hτ, hag τ hτ]
                · rw [if_neg hag]
                  push Not at hag
                  obtain ⟨τ₁, hne₁, hdiff⟩ := hag
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false]
                  intro h
                  have := congrFun h τ₁
                  simp [hne₁] at this
                  exact hdiff this
              have hval : ∀ lvls : Fin L → LevelEvk a n₀ cfg,
                  (∑ x ∈ Finset.univ.filter (fun e => Function.update lvls τ_cur e = f),
                    (dLvls τ_cur).pmf x) =
                  if (∀ τ ≠ τ_cur, lvls τ = f τ) then (dLvls τ_cur).pmf (f τ_cur) else 0 := by
                intro lvls
                rw [hterm lvls]
                split_ifs <;> simp
              simp_rw [hval]
              -- Factor `(dLvls τ_cur).pmf (f τ_cur)` out, and sum `(dLvls τ_cur).pmf (lvls τ_cur) = 1`:
              have hsplit_prod :
                  (∑ lvls : Fin L → LevelEvk a n₀ cfg,
                    (∏ i : Fin L, (dLvls i).pmf (lvls i)) *
                      (if ∀ τ ≠ τ_cur, lvls τ = f τ then (dLvls τ_cur).pmf (f τ_cur) else 0)) =
                  (∏ i ∈ Finset.univ.erase τ_cur, (dLvls i).pmf (f i)) *
                    (dLvls τ_cur).pmf (f τ_cur) *
                    (∑ e : LevelEvk a n₀ cfg, (dLvls τ_cur).pmf e) := by
                have hsum_e :
                    (∑ e : LevelEvk a n₀ cfg,
                      (∏ i : Fin L, (dLvls i).pmf (Function.update f τ_cur e i)) *
                        (dLvls τ_cur).pmf (f τ_cur)) =
                    ∑ lvls : Fin L → LevelEvk a n₀ cfg,
                      (∏ i : Fin L, (dLvls i).pmf (lvls i)) *
                        (if ∀ τ ≠ τ_cur, lvls τ = f τ then (dLvls τ_cur).pmf (f τ_cur) else 0) := by
                  have hite : ∀ lvls : Fin L → LevelEvk a n₀ cfg,
                      (∏ i : Fin L, (dLvls i).pmf (lvls i)) *
                        (if ∀ τ ≠ τ_cur, lvls τ = f τ then (dLvls τ_cur).pmf (f τ_cur) else 0) =
                      if ∀ τ ≠ τ_cur, lvls τ = f τ then
                        (∏ i : Fin L, (dLvls i).pmf (lvls i)) * (dLvls τ_cur).pmf (f τ_cur)
                      else 0 := fun _ => by split_ifs <;> ring
                  simp_rw [hite, ← Finset.sum_filter]
                  refine Finset.sum_bij (fun e _ => Function.update f τ_cur e)
                    (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun τ hτ => by simp [hτ]⟩)
                    (fun e₁ _ e₂ _ h => by have := congrFun h τ_cur; simpa using this)
                    (fun lvls hlvls => by
                      have hag := (Finset.mem_filter.mp hlvls).2
                      refine ⟨lvls τ_cur, Finset.mem_univ _, ?_⟩
                      ext τ
                      by_cases hτ : τ = τ_cur
                      · subst hτ; simp
                      · simp [hτ, (hag τ hτ).symm])
                    (fun _ _ => rfl)
                rw [← hsum_e]
                have hprod_upd : ∀ e : LevelEvk a n₀ cfg,
                    (∏ i : Fin L, (dLvls i).pmf (Function.update f τ_cur e i)) =
                    (dLvls τ_cur).pmf e * ∏ i ∈ Finset.univ.erase τ_cur, (dLvls i).pmf (f i) := by
                  intro e
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ_cur)]
                  simp only [Function.update_self]
                  congr 1
                  refine Finset.prod_congr rfl fun i hi => ?_
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
                simp_rw [hprod_upd]
                rw [← Finset.sum_mul]
                have : (∑ e : LevelEvk a n₀ cfg,
                    (dLvls τ_cur).pmf e * ∏ i ∈ Finset.univ.erase τ_cur, (dLvls i).pmf (f i)) =
                    (∑ e : LevelEvk a n₀ cfg, (dLvls τ_cur).pmf e) *
                    (∏ i ∈ Finset.univ.erase τ_cur, (dLvls i).pmf (f i)) :=
                  (Finset.sum_mul _ _ _).symm
                rw [this]; ring
              rw [hsplit_prod, (dLvls τ_cur).sum_fintype, mul_one, mul_comm,
                Finset.mul_prod_erase Finset.univ (fun i => (dLvls i).pmf (f i))
                  (Finset.mem_univ τ_cur)]
            conv_lhs => rw [hresample]
            simp only [finDist_bind_assoc, finDist_map_bind]
            refine congrArg (FinDist.bind _) (funext fun lvls => ?_)
            have hstep_eq : ∀ evk_cur : LevelEvk a n₀ cfg,
                ((traceLayers cfg δ_mid δ_inv S_lvl S_mid b (Function.update lvls τ_cur evk_cur) C cts₀
                  ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩).bind fun prev =>
                  traceStep cfg δ_mid δ_inv (S_lvl τ_cur.castSucc) (S_mid τ_cur)
                    (C.layerVals b τ_cur.castSucc) (C.gates τ_cur) (Function.update lvls τ_cur evk_cur τ_cur) prev) =
                ((traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀
                  ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩).bind fun prev =>
                  traceStep cfg δ_mid δ_inv (S_lvl τ_cur.castSucc) (S_mid τ_cur)
                    (C.layerVals b τ_cur.castSucc) (C.gates τ_cur) evk_cur prev) := by
              intro evk_cur
              have hprev_eq :
                  traceLayers cfg δ_mid δ_inv S_lvl S_mid b (Function.update lvls τ_cur evk_cur) C cts₀
                    ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩ =
                  traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀
                    ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩ := by
                refine heval_indep _ _ fun τ hτ => ?_
                have hne : τ ≠ τ_cur := fun h => by rw [h] at hτ; exact lt_irrefl t hτ
                exact Function.update_of_ne hne _ _
              rw [hprev_eq]
              refine congrArg (FinDist.bind _) (funext fun prev => ?_)
              rw [Function.update_self]
            exact (congrArg (FinDist.bind _) (funext hstep_eq)).trans (finDist_bind_comm _ _ _)
          change ((FinDist.piFin dLvls).bind fun lvls =>
            traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨t + 1, Nat.lt_succ_of_le htL⟩).prob _ ≤ _
          rw [hdecouple, FinDist.prob_bind]
          let dPrev := (FinDist.piFin dLvls).bind fun lvls =>
            traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt ht_lt)⟩
          let ValidPrev := LayerTrace.Valid δ_inv (S_lvl τ_cur.castSucc) (C.layerVals b τ_cur.castSucc)
          have hcond_step : ∀ prev,
              ((dLvls τ_cur).bind fun evk_cur =>
                traceStep cfg δ_mid δ_inv (S_lvl τ_cur.castSucc) (S_mid τ_cur)
                    (C.layerVals b τ_cur.castSucc) (C.gates τ_cur) evk_cur prev).prob
                (fun z => ¬ LayerTrace.Valid δ_inv (S_lvl τ_cur.succ) (C.layerVals b τ_cur.succ) z) ≤
              (if ¬ ValidPrev prev then (1 : ℝ) else 0) +
                3 * (C.width τ_cur.succ : ℝ) * errGateMax := by
            intro prev
            by_cases hvp : ValidPrev prev
            · rw [if_neg (not_not.mpr hvp), zero_add]
              unfold traceStep
              rw [← finDist_bind_map, FinDist.prob_map]
              refine (FinDist.prob_mono _ ?_).trans (hlevel_step (S_lvl τ_cur.castSucc)
                (S_mid τ_cur) (S_lvl τ_cur.succ) (C.layerVals b τ_cur.castSucc)
                prev.1 hvp.2 (C.gates τ_cur))
              intro zs hn hall
              apply hn
              refine ⟨⟨hvp, fun i => (hall i).1⟩, fun i => ?_⟩
              simp only [τ_cur, Fin.succ, LayeredCircuit.layerVals]
              exact (hall i).2
            · rw [if_pos hvp]
              have h3_nn : 0 ≤ 3 * (C.width τ_cur.succ : ℝ) * errGateMax :=
                mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) herrMax_nn
              refine (FinDist.prob_le_one _ _).trans ?_
              linarith
          have hfilt_succ :
              Finset.univ.filter (fun τ : Fin L => τ.1 < t + 1) =
              insert τ_cur (Finset.univ.filter (fun τ : Fin L => τ.1 < t)) := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hlt
              by_cases hEq : τ.1 = t
              · exact Or.inl (Fin.ext hEq)
              · exact Or.inr (by omega)
            · rintro (rfl | hlt)
              · exact Nat.lt_succ_self t
              · exact Nat.lt_succ_of_lt hlt
          have hnot_mem : τ_cur ∉ Finset.univ.filter (fun τ : Fin L => τ.1 < t) := by
            simp [τ_cur]
          calc
            dPrev.expect _
              ≤ dPrev.expect (fun prev =>
                  (if ¬ ValidPrev prev then (1 : ℝ) else 0) +
                    3 * (C.width τ_cur.succ : ℝ) * errGateMax) :=
                FinDist.expect_mono dPrev hcond_step
            _ = dPrev.prob (fun prev => ¬ ValidPrev prev) +
                  3 * (C.width τ_cur.succ : ℝ) * errGateMax := by
                rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
            _ ≤ (∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < t),
                  3 * (C.width τ.succ : ℝ) * errGateMax) +
                  3 * (C.width τ_cur.succ : ℝ) * errGateMax :=
                add_le_add (ih (le_of_lt ht_lt)) le_rfl
            _ = ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < t + 1),
                  3 * (C.width τ.succ : ℝ) * errGateMax := by
                rw [hfilt_succ, Finset.sum_insert hnot_mem, add_comm]
    -- Combine fresh encryptions (`μ * errFresh`), initial key switches `K_in` (`μ * errOp .ref`),
    -- and the `L` circuit layers (`3 * C.size * errGateMax`):
    -- Reorder `leveledKeyGen` + `freshCts` + `leveledEval` so `(pk, S_init, freshCts)` is sampled first,
    -- then `(S_lvl, S_mid)`, then `K_in` converts `freshCts → cts₀`, then `lvls` evaluates `C`:
    let dFreshAll :=
      (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (FinDist.piFin fun i : Fin μ => encDist hn₀ pk (b i)).map fun freshCts => (S_init, freshCts)
    have hfresh_all :
        dFreshAll.prob (fun p => ¬ ∀ i : Fin μ, ValidCt δ_mid p.1 (b i) (p.2 i)) ≤
        (μ : ℝ) * errFresh := by
      -- Union bound across `i : Fin μ`:
      dsimp [dFreshAll]
      rw [FinDist.prob_bind]
      have hpi_u : ∀ (pks : PubKey n₀ n × Matrix (Fin n₀) (Fin n) F2),
          ((FinDist.piFin fun i : Fin μ => encDist hn₀ pks.1 (b i)).map fun freshCts =>
            (pks.2, freshCts)).prob
            (fun p => ¬ ∀ i : Fin μ, ValidCt δ_mid p.1 (b i) (p.2 i)) ≤
          ∑ i : Fin μ,
            (encDist hn₀ pks.1 (b i)).prob (fun ct₀ => ¬ ValidCt δ_mid pks.2 (b i) ct₀) := by
        intro ⟨pk, S_init⟩
        rw [FinDist.prob_map]
        dsimp only
        exact piFin_prob_not_forall_le _ _
      refine (FinDist.expect_mono _ hpi_u).trans ?_
      rw [FinDist.expect_finset_sum]
      calc
        (∑ i : Fin μ, (pkKeyGenDist n₀ n hn₀).expect (fun pks =>
            (encDist hn₀ pks.1 (b i)).prob (fun ct₀ => ¬ ValidCt δ_mid pks.2 (b i) ct₀)))
          ≤ ∑ _i : Fin μ, errFresh := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hfi := freshEncryptValid_prob (n := n) hn₀ hγ₀ hmargin (b i)
              rw [FinDist.prob_bind] at hfi
              refine (FinDist.expect_mono _ fun ⟨pk, S_init⟩ => ?_).trans hfi
              rw [FinDist.prob_map]
        _ = (μ : ℝ) * errFresh := by simp
    -- Now rewrite the full experiment distribution in `thm_correctness`:
    have hexp_reord :
        ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => encDist hn₀ pk (b i)).bind fun freshCts =>
            (leveledEval cfg evk C freshCts).map fun ct_C => (sk, ct_C)) =
        (fixedCircuitTrace hn₀ cfg δ_mid δ_inv C b).map (fun r => (r.1, r.2.1.1 C.outWire)) := by
      unfold leveledKeyGen leveledEval fixedCircuitTrace
      simp only [finDist_bind_assoc, finDist_map_bind, finDist_bind_map]
      refine congrArg (FinDist.bind (pkKeyGenDist n₀ n hn₀)) (funext fun ⟨pk, S_init⟩ => ?_)
      dsimp only
      conv_lhs =>
        arg 2; ext S_lvl; arg 2; ext S_mid; arg 2; ext K_in
        rw [finDist_bind_comm]
      conv_lhs =>
        arg 2; ext S_lvl; arg 2; ext S_mid
        rw [finDist_bind_comm]
      conv_lhs =>
        arg 2; ext S_lvl
        rw [finDist_bind_comm]
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun freshCts => ?_)
      refine congrArg (FinDist.bind _) (funext fun S_lvl => ?_)
      refine congrArg (FinDist.bind _) (funext fun S_mid => ?_)
      refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun cts₀ => ?_)
      refine congrArg (FinDist.bind _) (funext fun lvls => ?_)
      rw [← traceLayers_fst cfg δ_mid δ_inv S_lvl S_mid b]
      simp only [← finDist_map_comp, Function.comp_def]
    constructor
    · rw [hexp_reord, FinDist.prob_map]
      exact FinDist.prob_mono _ fun r hwrong hok =>
        hwrong (decWithKey_of_validCt hδ_inv_lt hn_pos _ (C.eval b) (hok.2.2 C.outWire))
    unfold fixedCircuitTrace
    dsimp only
    rw [FinDist.prob_bind]
    -- For fixed `(S_init, freshCts)`, `S_lvl`, `S_mid`:
    -- 1. If `∀ i, ValidCt δ_mid S_init (b i) (freshCts i)`, `K_in` fails `∀ i, ValidCt δ_mid (S_lvl 0) (b i) (cts₀ i)`
    --    with probability `≤ μ * errOp .ref ≤ μ * errGateMax`;
    -- 2. Given valid `cts₀`, `hlayers_ind` at `t = L` fails with probability `≤ 3 * C.size * errGateMax`,
    --    and valid `finalLayer` implies `decWithKey (S_lvl (Fin.last L)) (finalLayer C.outWire) = C.eval b`!
    have hKin_step :
        ∀ (S_init : Matrix (Fin n₀) (Fin n) F2) (S₀ : Matrix (Fin n) (Fin n) F2)
          (freshCts : Fin μ → Ct n₀ n),
          (∀ i : Fin μ, ValidCt δ_mid S_init (b i) (freshCts i)) →
          ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₀ (cfg.F_in S_init)).bind fun K_in =>
            FinDist.piFin fun i => evalRef cfg K_in (freshCts i)).prob
            (fun cts₀ => ¬ ∀ i : Fin μ, ValidCt δ_mid S₀ (b i) (cts₀ i)) ≤
          (μ : ℝ) * errGateMax := by
      intro S_init S₀ freshCts hfv
      let dKin := sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S₀ (cfg.F_in S_init)
      rw [FinDist.prob_bind]
      have hpi_u : ∀ K_in,
          (FinDist.piFin fun i : Fin μ => evalRef cfg K_in (freshCts i)).prob
            (fun cts₀ => ¬ ∀ i : Fin μ, ValidCt δ_mid S₀ (b i) (cts₀ i)) ≤
          ∑ i : Fin μ,
            (evalRef cfg K_in (freshCts i)).prob (fun ct₀ => ¬ ValidCt δ_mid S₀ (b i) ct₀) := by
        intro K_in
        exact piFin_prob_not_forall_le _ _
      refine (FinDist.expect_mono dKin hpi_u).trans ?_
      rw [FinDist.expect_finset_sum]
      calc
        (∑ i : Fin μ, dKin.expect (fun K_in =>
            (evalRef cfg K_in (freshCts i)).prob (fun ct₀ => ¬ ValidCt δ_mid S₀ (b i) ct₀)))
          ≤ ∑ _i : Fin μ, errGateMax := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← FinDist.prob_bind]
              refine (single_lookup_tail_bound spec.hh_mask hδ_mid0 (hs_fl .ref)
                S₀ (cfg.F_in S_init) (b i) cfg.randMajDist (packRefVars (freshCts i))
                (fun J hJ => by
                  have hJc : J.card = s_op .ref := (Finset.mem_powersetCard.mp hJ).2
                  have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .ref
                  simpa [hJc, tableOpRate] using spec.mom_in S_init (b i) (freshCts i)
                    (validCt_mono hδ_mid_le S_init (b i) (hfv i)) J hJ_le)).trans herr_ref_le
        _ = (μ : ℝ) * errGateMax := by simp
    -- Put everything together across `dFreshAll`:
    have hcond_all : ∀ sf : Matrix (Fin n₀) (Fin n) F2 × (Fin μ → Ct n₀ n),
        ((FinDist.unifType (Fin (L + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
          (FinDist.unifType (Fin L → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
            ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl 0) (cfg.F_in sf.1)).bind fun K_in =>
              FinDist.piFin fun i => evalRef cfg K_in (sf.2 i)).bind fun cts₀ =>
              ((FinDist.piFin fun τ : Fin L =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                  ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
                fun lvls =>
                  traceLayers cfg δ_mid δ_inv S_lvl S_mid b lvls C cts₀ (Fin.last L)).map fun finalLayer =>
                ((sf.1, S_lvl (Fin.last L)), finalLayer,
                 (∀ i, ValidCt δ_mid sf.1 (b i) (sf.2 i)) ∧
                 (∀ i, ValidCt δ_mid (S_lvl 0) (b i) (cts₀ i)))).prob
          (badCircuitEvent δ_inv C b) ≤
        (if ¬ ∀ i : Fin μ, ValidCt δ_mid sf.1 (b i) (sf.2 i) then (1 : ℝ) else 0) +
          ((3 * C.size + μ : ℕ) : ℝ) * errGateMax := by
      intro ⟨S_init, freshCts⟩
      dsimp only
      by_cases hfv : ∀ i : Fin μ, ValidCt δ_mid S_init (b i) (freshCts i)
      · rw [if_neg (not_not.mpr hfv), zero_add, FinDist.prob_bind]
        refine expect_le_const _ fun S_lvl => ?_
        rw [FinDist.prob_bind]
        refine expect_le_const _ fun S_mid => ?_
        let dCts₀ := (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask)
          (L_sum := cfg.L_sum) (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          FinDist.piFin fun i => evalRef cfg K_in (freshCts i)
        apply le_trans
        · apply prob_bind_le_prob_not_add
            (fun cts₀ => ∀ i : Fin μ, ValidCt δ_mid (S_lvl 0) (b i) (cts₀ i))
            ((3 * (C.size : ℝ)) * errGateMax)
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) herrMax_nn)
          intro cts₀ hc_ok
          rw [FinDist.prob_map]
          have hL := hlayers_ind S_lvl S_mid cts₀ (fun i => validCt_mono hδ_mid_le _ _ (hc_ok i)) L le_rfl
          have hfilt_univ : Finset.univ.filter (fun τ : Fin L => τ.1 < L) = Finset.univ := by
            ext τ; simp
          rw [hfilt_univ] at hL
          have hsize_sum :
              (∑ τ : Fin L, 3 * (C.width τ.succ : ℝ) * errGateMax) =
              (3 * (C.size : ℝ)) * errGateMax := by
            unfold LayeredCircuit.size
            rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
          rw [hsize_sum] at hL
          refine (FinDist.prob_mono _ fun finalLayer hne hall => ?_).trans hL
          exact hne ⟨⟨hfv, hc_ok⟩, hall⟩
        · calc
            dCts₀.prob (fun cts₀ => ¬ ∀ i : Fin μ, ValidCt δ_mid (S_lvl 0) (b i) (cts₀ i)) +
                (3 * (C.size : ℝ)) * errGateMax
              ≤ (μ : ℝ) * errGateMax + (3 * (C.size : ℝ)) * errGateMax :=
                add_le_add (hKin_step S_init (S_lvl 0) freshCts hfv) le_rfl
            _ = ((3 * C.size + μ : ℕ) : ℝ) * errGateMax := by push_cast; ring
      · rw [if_pos hfv]
        refine (FinDist.prob_le_one _ _).trans ?_
        have hnn : 0 ≤ ((3 * C.size + μ : ℕ) : ℝ) * errGateMax :=
          mul_nonneg (Nat.cast_nonneg _) herrMax_nn
        linarith
    calc
      dFreshAll.expect _
        ≤ dFreshAll.expect (fun sf =>
            (if ¬ ∀ i : Fin μ, ValidCt δ_mid sf.1 (b i) (sf.2 i) then (1 : ℝ) else 0) +
              ((3 * C.size + μ : ℕ) : ℝ) * errGateMax) :=
          FinDist.expect_mono dFreshAll hcond_all
      _ = dFreshAll.prob (fun sf => ¬ ∀ i : Fin μ, ValidCt δ_mid sf.1 (b i) (sf.2 i)) +
            ((3 * C.size + μ : ℕ) : ℝ) * errGateMax := by
          rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
      _ ≤ (μ : ℝ) * errFresh + ((3 * C.size + μ : ℕ) : ℝ) * errGateMax :=
          add_le_add hfresh_all le_rfl

/-- Probability of the full trace event in Theorem 7.2. -/
def badCircuitProb {a n₀ μ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv : ℝ) (C : LayeredCircuit μ L) (b : Fin μ → F2) : ℝ :=
  (fixedCircuitTrace hn₀ cfg δ_mid δ_inv C b).prob (badCircuitEvent δ_inv C b)

theorem thm_correctness_trace {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ))) :
    let n : ℕ := 2 ^ a
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errGateMax := maxGateLookupErr n s_op p h_maj h' δ_mid δ_inv
    (∀ b : F2,
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).prob
          (fun q => ¬ ValidCt δ_mid q.1 b q.2 ∨ decWithKey q.1 q.2 ≠ b) ≤ errFresh) ∧
    (∀ {μ L : ℕ} (C : LayeredCircuit μ L) (b : Fin μ → F2),
      ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => encDist hn₀ pk (b i)).bind fun freshCts =>
          (leveledEval cfg evk C freshCts).map fun ct_C => (sk, ct_C)).prob
            (fun q => decWithKey q.1.2 q.2 ≠ C.eval b) ≤
        badCircuitProb hn₀ cfg δ_mid δ_inv C b ∧
      badCircuitProb hn₀ cfg δ_mid δ_inv C b ≤
        (μ : ℝ) * errFresh + ((3 * C.size + μ : ℕ) : ℝ) * errGateMax) :=
  thm_correctness_paper hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt s_op hs_pos hs_k hs_fl

/-- The original direct output-error estimate follows by transitivity through ℬ_C. -/
theorem thm_correctness {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ))) :
    let n : ℕ := 2 ^ a
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errGateMax := maxGateLookupErr n s_op p h_maj h' δ_mid δ_inv
    (∀ b : F2,
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).prob
          (fun q => ¬ ValidCt δ_mid q.1 b q.2 ∨ decWithKey q.1 q.2 ≠ b) ≤ errFresh) ∧
    (∀ {μ L : ℕ} (C : LayeredCircuit μ L) (b : Fin μ → F2),
      ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => encDist hn₀ pk (b i)).bind fun freshCts =>
          (leveledEval cfg evk C freshCts).map fun ct_C => (sk, ct_C)).prob
            (fun q => decWithKey q.1.2 q.2 ≠ C.eval b) ≤
        (μ : ℝ) * errFresh + ((3 * C.size + μ : ℕ) : ℝ) * errGateMax) := by
  obtain ⟨hf, hc⟩ := thm_correctness_paper hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt
    s_op hs_pos hs_k hs_fl
  exact ⟨hf, fun C b => (hc C b).1.trans (hc C b).2⟩

/-! ## Section 7.1e: Universal Correctness for Reused Keys (`Theorem 7.3`, `thm:univ-closure`) -/

/-- Moment bound for `T`-wise independent `{0, 1}`-valued indicators (`security.tex`):
if `W r a ∈ {0, 1}` (`W r a * W r a = W r a`, `0 ≤ W r a`), `∑_{r ∈ R} 𝔼[W r] ≤ M₁` (`0 ≤ M₁`),
and `𝔼[∏_{r ∈ S} W r] = ∏_{r ∈ S} 𝔼[W r]` for every `S ⊆ R` with `|S| ≤ T`, then
`𝔼[(∑_{r ∈ R} W r)^T] ≤ (M₁ + T)^T`. -/
lemma indep_indicator_moment_bound {α Ω : Type*} [DecidableEq Ω]
    (d : FinDist α) (R : Finset Ω) (W : Ω → α → ℝ) {M₁ : ℝ} {T : ℕ}
    (hM₁_nn : 0 ≤ M₁)
    (hW_nn : ∀ r ∈ R, ∀ a, 0 ≤ W r a)
    (hW_idem : ∀ r ∈ R, ∀ a, W r a * W r a = W r a)
    (hsum_le : (∑ r ∈ R, d.expect (W r)) ≤ M₁)
    (hindep : ∀ S : Finset Ω, S ⊆ R → S.card ≤ T →
      d.expect (fun a => ∏ r ∈ S, W r a) = ∏ r ∈ S, d.expect (W r)) :
    d.expect (fun a => (∑ r ∈ R, W r a) ^ T) ≤ (M₁ + (T : ℝ)) ^ T := by
  let μ : Ω → ℝ := fun r => d.expect (W r)
  have hμ_nn : ∀ r ∈ R, 0 ≤ μ r := fun r hr => FinDist.expect_nonneg d (hW_nn r hr)
  -- Strengthened induction with prefix product `∏ r ∈ S₀, W r a` for `S₀ ⊆ R`, `S₀.card + t ≤ T`:
  have hgen : ∀ (t : ℕ) (S₀ : Finset Ω), S₀ ⊆ R → S₀.card + t ≤ T →
      d.expect (fun a => (∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ t) ≤
        (∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + t : ℕ) : ℝ)) ^ t := by
    intro t
    induction t with
    | zero =>
        intro S₀ hS₀ hcard
        simp only [Nat.add_zero, pow_zero, mul_one] at hcard ⊢
        exact (hindep S₀ hS₀ hcard).le
    | succ t ih =>
        intro S₀ hS₀ hcard
        -- Expand `(∏_{r ∈ S₀} W r) * (∑_{s ∈ R} W s)^{t + 1} = ∑_{s ∈ R} (W s * ∏_{r ∈ S₀} W r) * (∑ W)^t`:
        have hexp_split :
            d.expect (fun a => (∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ (t + 1)) =
            (∑ s ∈ S₀, d.expect (fun a => (∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ t)) +
            (∑ s ∈ R \ S₀, d.expect (fun a => (∏ r ∈ insert s S₀, W r a) * (∑ r ∈ R, W r a) ^ t)) := by
          have hpt : ∀ a,
              (∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ (t + 1) =
              ∑ s ∈ R, ((W s a * ∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ t) := by
            intro a
            rw [pow_succ', ← mul_assoc, mul_comm (∏ r ∈ S₀, W r a) (∑ r ∈ R, W r a),
              Finset.sum_mul, Finset.sum_mul]
          rw [FinDist.expect_congr d fun a _ => hpt a, FinDist.expect_finset_sum]
          have hR_part : R = S₀ ∪ (R \ S₀) := (Finset.union_sdiff_of_subset hS₀).symm
          have hdisj : Disjoint S₀ (R \ S₀) := Finset.disjoint_sdiff
          conv_lhs => rw [hR_part]
          rw [Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun s hs => FinDist.expect_congr d fun a _ => ?_
            have hid : W s a * ∏ r ∈ S₀, W r a = ∏ r ∈ S₀, W r a := by
              rw [← Finset.mul_prod_erase S₀ _ hs, ← mul_assoc, hW_idem s (hS₀ hs) a]
            rw [hid, ← hR_part]
          · refine Finset.sum_congr rfl fun s hs => FinDist.expect_congr d fun a _ => ?_
            have hnot : s ∉ S₀ := (Finset.mem_sdiff.mp hs).2
            rw [Finset.prod_insert hnot, ← hR_part]
        rw [hexp_split]
        have hP_nn : 0 ≤ ∏ r ∈ S₀, μ r := Finset.prod_nonneg fun r hr => hμ_nn r (hS₀ hr)
        have hbase_le :
            (M₁ + ((S₀.card + t : ℕ) : ℝ)) ^ t ≤ (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t := by
          refine pow_le_pow_left₀ (by positivity) ?_ t
          push_cast; linarith
        have hpart1 :
            (∑ _s ∈ S₀, d.expect (fun a => (∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ t)) ≤
            (S₀.card : ℝ) * ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (ih S₀ hS₀ (by omega)).trans (mul_le_mul_of_nonneg_left hbase_le hP_nn)
        have hpart2 :
            (∑ s ∈ R \ S₀, d.expect (fun a => (∏ r ∈ insert s S₀, W r a) * (∑ r ∈ R, W r a) ^ t)) ≤
            M₁ * ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) := by
          have hterm2 : ∀ s ∈ R \ S₀,
              d.expect (fun a => (∏ r ∈ insert s S₀, W r a) * (∑ r ∈ R, W r a) ^ t) ≤
              μ s * ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) := by
            intro s hs
            have hsR : s ∈ R := (Finset.mem_sdiff.mp hs).1
            have hnot : s ∉ S₀ := (Finset.mem_sdiff.mp hs).2
            have hsub_ins : insert s S₀ ⊆ R := Finset.insert_subset hsR hS₀
            have hcard_ins : (insert s S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem hnot
            have hih_s := ih (insert s S₀) hsub_ins (by omega)
            rw [Finset.prod_insert hnot, hcard_ins] at hih_s
            have heq_n : S₀.card + 1 + t = S₀.card + (t + 1) := by omega
            rw [heq_n] at hih_s
            linarith
          calc
            (∑ s ∈ R \ S₀, d.expect (fun a => (∏ r ∈ insert s S₀, W r a) * (∑ r ∈ R, W r a) ^ t))
              ≤ ∑ s ∈ R \ S₀, μ s * ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) :=
                  Finset.sum_le_sum hterm2
            _ = (∑ s ∈ R \ S₀, μ s) *
                  ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) :=
                  (Finset.sum_mul _ _ _).symm
            _ ≤ M₁ * ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hP_nn (by positivity))
                  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                    fun r hr _ => hμ_nn r hr).trans hsum_le
        calc
          (∑ s ∈ S₀, d.expect (fun a => (∏ r ∈ S₀, W r a) * (∑ r ∈ R, W r a) ^ t)) +
            (∑ s ∈ R \ S₀, d.expect (fun a => (∏ r ∈ insert s S₀, W r a) * (∑ r ∈ R, W r a) ^ t))
            ≤ ((S₀.card : ℝ) + M₁) *
                ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) := by
                linarith [hpart1, hpart2]
          _ ≤ (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) *
                ((∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ t) := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hP_nn (by positivity))
                push_cast; linarith
          _ = (∏ r ∈ S₀, μ r) * (M₁ + ((S₀.card + (t + 1) : ℕ) : ℝ)) ^ (t + 1) := by
                rw [pow_succ']; ring
  simpa using hgen T ∅ (Finset.empty_subset R) (by simp)

/-- Elementary convexity of `u ↦ u^T` on `[0, ∞)` for `T ≥ 1`:
`((1 - α) u + α v)^T ≤ (1 - α) u^T + α v^T` for `α ∈ [0, 1]` and `u, v ≥ 0`. -/
private lemma pow_convex_nonneg {T : ℕ} (hT : 1 ≤ T)
    {α u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((1 - α) * u + α * v) ^ T ≤ (1 - α) * u ^ T + α * v ^ T := by
  induction T with
  | zero => omega
  | succ k ih_raw =>
      cases k with
      | zero => simp
      | succ T' =>
          have ih := ih_raw (by omega)
          have hcomb_nn : 0 ≤ (1 - α) * u + α * v := by nlinarith
          have hstep1 :
              ((1 - α) * u + α * v) ^ (T' + 2) ≤
                ((1 - α) * u + α * v) * ((1 - α) * u ^ (T' + 1) + α * v ^ (T' + 1)) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_left ih hcomb_nn
          refine hstep1.trans ?_
          have hdiff_id :
              ((1 - α) * u ^ (T' + 2) + α * v ^ (T' + 2)) -
                ((1 - α) * u + α * v) * ((1 - α) * u ^ (T' + 1) + α * v ^ (T' + 1)) =
              α * (1 - α) * ((u - v) * (u ^ (T' + 1) - v ^ (T' + 1))) := by
            rw [pow_succ' u (T' + 1), pow_succ' v (T' + 1)]
            ring
          have hmono_prod : 0 ≤ (u - v) * (u ^ (T' + 1) - v ^ (T' + 1)) := by
            rcases le_total u v with huv | hvu
            · have hp : u ^ (T' + 1) ≤ v ^ (T' + 1) := pow_le_pow_left₀ hu huv _
              exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv) (sub_nonpos.mpr hp)
            · have hp : v ^ (T' + 1) ≤ u ^ (T' + 1) := pow_le_pow_left₀ hv hvu _
              exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr hp)
          have hα_prod : 0 ≤ α * (1 - α) := mul_nonneg hα0 (sub_nonneg.mpr hα1)
          have hdiff_nn : 0 ≤ α * (1 - α) * ((u - v) * (u ^ (T' + 1) - v ^ (T' + 1))) :=
            mul_nonneg hα_prod hmono_prod
          linarith

/-- Discrete Minkowski `L^T` sum bound (`T ≥ 1`) without fractional powers:
if `0 ≤ X i a`, `0 ≤ U i`, and `𝔼[X i ^ T] ≤ U i ^ T` for all `i ∈ S`, then
`𝔼[(∑_{i ∈ S} X i) ^ T] ≤ (∑_{i ∈ S} U i) ^ T`. -/
lemma minkowski_pow_sum_le {α ι : Type*} (d : FinDist α) (S : Finset ι)
    (X : ι → α → ℝ) (U : ι → ℝ) {T : ℕ} (hT : 1 ≤ T)
    (hX_nn : ∀ i ∈ S, ∀ a, 0 ≤ X i a)
    (hU_nn : ∀ i ∈ S, 0 ≤ U i)
    (hmom : ∀ i ∈ S, d.expect (fun a => (X i a) ^ T) ≤ (U i) ^ T) :
    d.expect (fun a => (∑ i ∈ S, X i a) ^ T) ≤ (∑ i ∈ S, U i) ^ T := by
  classical
  -- Two-term Minkowski helper:
  have htwo : ∀ (f g : α → ℝ) (A B : ℝ),
      (∀ a, 0 ≤ f a) → (∀ a, 0 ≤ g a) → 0 ≤ A → 0 ≤ B →
      d.expect (fun a => (f a) ^ T) ≤ A ^ T →
      d.expect (fun a => (g a) ^ T) ≤ B ^ T →
      d.expect (fun a => (f a + g a) ^ T) ≤ (A + B) ^ T := by
    intro f g A B hf hg hA hB hEf hEg
    have hT_ne : T ≠ 0 := by omega
    by_cases hA0 : A = 0
    · subst hA0
      rw [zero_pow hT_ne] at hEf
      -- Since `d.pmf a * (f a)^T ≥ 0` and sums to `≤ 0`, `f a = 0` on `d.pmf.support`!
      have hf_supp : ∀ a ∈ d.pmf.support, f a = 0 := by
        intro a ha
        have hpmf_pos : 0 < d.pmf a :=
          lt_of_le_of_ne (d.nonneg a) (Ne.symm (Finsupp.mem_support_iff.mp ha))
        have hsingle : d.pmf a * (f a) ^ T ≤ d.expect (fun x => (f x) ^ T) := by
          unfold FinDist.expect Finsupp.sum
          exact Finset.single_le_sum (fun x _ => mul_nonneg (d.nonneg x) (pow_nonneg (hf x) T)) ha
        have hle0 : d.pmf a * (f a) ^ T ≤ 0 := hsingle.trans hEf
        have hge0 : 0 ≤ d.pmf a * (f a) ^ T := mul_nonneg hpmf_pos.le (pow_nonneg (hf a) T)
        have heq0 : d.pmf a * (f a) ^ T = 0 := le_antisymm hle0 hge0
        rcases mul_eq_zero.mp heq0 with hp0 | hfT0
        · exact absurd hp0 hpmf_pos.ne'
        · exact eq_zero_of_pow_eq_zero hfT0
      have heq_g : d.expect (fun a => (f a + g a) ^ T) = d.expect (fun a => (g a) ^ T) := by
        refine FinDist.expect_congr d fun a ha => ?_
        rw [hf_supp a ha, zero_add]
      rw [heq_g, zero_add]
      exact hEg
    · by_cases hB0 : B = 0
      · subst hB0
        rw [zero_pow hT_ne] at hEg
        have hg_supp : ∀ a ∈ d.pmf.support, g a = 0 := by
          intro a ha
          have hpmf_pos : 0 < d.pmf a :=
            lt_of_le_of_ne (d.nonneg a) (Ne.symm (Finsupp.mem_support_iff.mp ha))
          have hsingle : d.pmf a * (g a) ^ T ≤ d.expect (fun x => (g x) ^ T) := by
            unfold FinDist.expect Finsupp.sum
            exact Finset.single_le_sum (fun x _ => mul_nonneg (d.nonneg x) (pow_nonneg (hg x) T)) ha
          have heq0 : d.pmf a * (g a) ^ T = 0 :=
            le_antisymm (hsingle.trans hEg) (mul_nonneg hpmf_pos.le (pow_nonneg (hg a) T))
          rcases mul_eq_zero.mp heq0 with hp0 | hgT0
          · exact absurd hp0 hpmf_pos.ne'
          · exact eq_zero_of_pow_eq_zero hgT0
        have heq_f : d.expect (fun a => (f a + g a) ^ T) = d.expect (fun a => (f a) ^ T) := by
          refine FinDist.expect_congr d fun a ha => ?_
          rw [hg_supp a ha, add_zero]
        rw [heq_f, add_zero]
        exact hEf
      · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
        have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos
        let α := B / (A + B)
        have hα0 : 0 ≤ α := div_nonneg hB hAB_pos.le
        have hα1 : α ≤ 1 := (div_le_one hAB_pos).mpr (by linarith)
        have h1mα : 1 - α = A / (A + B) := by
          dsimp [α]; field_simp [hAB_pos.ne']; ring
        have hpt : ∀ a,
            ((f a + g a) / (A + B)) ^ T ≤
              (1 - α) * (f a / A) ^ T + α * (g a / B) ^ T := by
          intro a
          have hcomb : (f a + g a) / (A + B) = (1 - α) * (f a / A) + α * (g a / B) := by
            rw [h1mα]; dsimp [α]
            field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
          rw [hcomb]
          exact pow_convex_nonneg hT hα0 hα1 (div_nonneg (hf a) hA) (div_nonneg (hg a) hB)
        have hexp_div :
            d.expect (fun a => ((f a + g a) / (A + B)) ^ T) ≤ 1 := by
          refine (FinDist.expect_mono d hpt).trans ?_
          simp_rw [div_pow]
          have hrew_l : (fun a => (1 - α) * ((f a) ^ T / A ^ T)) =
              (fun a => ((1 - α) / A ^ T) * (f a) ^ T) := by ext a; ring
          have hrew_r : (fun a => α * ((g a) ^ T / B ^ T)) =
              (fun a => (α / B ^ T) * (g a) ^ T) := by ext a; ring
          rw [FinDist.expect_add, hrew_l, hrew_r, FinDist.expect_smul, FinDist.expect_smul]
          have hAT_pos : 0 < A ^ T := pow_pos hA_pos T
          have hBT_pos : 0 < B ^ T := pow_pos hB_pos T
          have h1 : ((1 - α) / A ^ T) * d.expect (fun a => (f a) ^ T) ≤
              ((1 - α) / A ^ T) * A ^ T :=
            mul_le_mul_of_nonneg_left hEf (div_nonneg (sub_nonneg.mpr hα1) hAT_pos.le)
          have h2 : (α / B ^ T) * d.expect (fun a => (g a) ^ T) ≤ (α / B ^ T) * B ^ T :=
            mul_le_mul_of_nonneg_left hEg (div_nonneg hα0 hBT_pos.le)
          rw [div_mul_cancel₀ _ hAT_pos.ne'] at h1
          rw [div_mul_cancel₀ _ hBT_pos.ne'] at h2
          linarith
        have hABT_pos : 0 < (A + B) ^ T := pow_pos hAB_pos T
        have hpull_div :
            d.expect (fun a => ((f a + g a) / (A + B)) ^ T) =
            ((A + B) ^ T)⁻¹ * d.expect (fun a => (f a + g a) ^ T) := by
          simp_rw [div_pow, div_eq_inv_mul]
          exact FinDist.expect_smul d ((A + B) ^ T)⁻¹ (fun a => (f a + g a) ^ T)
        rw [hpull_div] at hexp_div
        have hmul := mul_le_mul_of_nonneg_left hexp_div hABT_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hABT_pos.ne', one_mul, mul_one] at hmul
  induction S using Finset.induction_on with
  | empty =>
      have hT_ne : T ≠ 0 := by omega
      simp [zero_pow hT_ne, FinDist.expect_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact htwo (X i) (fun a => ∑ j ∈ s, X j a) (U i) (∑ j ∈ s, U j)
        (hX_nn i (Finset.mem_insert_self i s))
        (fun a => Finset.sum_nonneg fun j hj => hX_nn j (Finset.mem_insert_of_mem hj) a)
        (hU_nn i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj => hU_nn j (Finset.mem_insert_of_mem hj))
        (hmom i (Finset.mem_insert_self i s))
        (ih (fun j hj => hX_nn j (Finset.mem_insert_of_mem hj))
            (fun j hj => hU_nn j (Finset.mem_insert_of_mem hj))
            (fun j hj => hmom j (Finset.mem_insert_of_mem hj)))

/-- Core single-table universal closure theorem (`Theorem 7.3`, Item 1 single-table core):
Fix deterministic input/output secret keys `(S_in, S_out)` and any finite valid-input type `VIn`
with `Fintype.card VIn ≤ 2^{d_op * n}`, input point map `pt : VIn → Dom → (Fin m → F2)` that is
injective in `ω : Dom` for each `v : VIn`, and target bit map `bOut : VIn → F2`. If
`((unifType Dom).map emb).expect (fun ρ => ∏ j ∈ J, (p + bitReal ((F_gate j).1.eval ... + bOut v))) ≤ p_o^s`
for every `v : VIn` and `s`-subset `J ⊆ [n]` (`1 ≤ s ≤ ⌊δ n⌋`), then for `T_ev = 2^{dStar + 1} - 1`
and any `κ : ℕ`, with probability at least `1 - 2^{-κ}` over
`K ← sampleKeySwitchKey S_out F_gate`, EVERY `v : VIn` simultaneously satisfies
`Pr_{ω ← unifType Dom}[evalKeySwitchAt K (pt v ω) ∉ 𝒱_δ(S_out, bOut v)]`
`≤ 2^{(d_op * n + κ) / T_ev} * choose(n, s) * (p_o^s + T_ev / |Dom|) / choose(⌊δ n⌋ + 1, s)`. -/
lemma single_table_univ_closure {dStar m h_mask L_sum n d_op s κ : ℕ}
    {Dom : Type*} [Fintype Dom] [Nonempty Dom] [DecidableEq Dom]
    {VIn : Type*} [Fintype VIn]
    (hh : 2 ≤ h_mask) {δ p_o : ℝ} (hδ0 : 0 ≤ δ) (hp_o_nn : 0 ≤ p_o)
    (hs_n : s ≤ n)
    (hs_le : s ≤ Nat.floor (δ * (n : ℝ)))
    (hcard_vin : Fintype.card VIn ≤ 2 ^ (d_op * n))
    (S_out : Matrix (Fin n) (Fin n) F2)
    (F_gate : Fin n → RM (h_mask * dStar) m)
    (pt : VIn → Dom → (Fin m → F2))
    (hpt_inj : ∀ v : VIn, Function.Injective (pt v))
    (bOut : VIn → F2)
    (hmom : ∀ (v : VIn) (J : Finset (Fin n)), J.card = s →
      (FinDist.unifType Dom).expect (fun ω =>
        ∏ j ∈ J, (ermRate h_mask L_sum + bitReal ((F_gate j).1.eval (pt v ω) + bOut v))) ≤
      p_o ^ s) :
    let T_ev : ℕ := 2 ^ (dStar + 1) - 1
    let N : ℕ := Fintype.card Dom
    let eps_univ :=
      (2 : ℝ) ^ (((d_op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) *
        (((n.choose s : ℝ) * (p_o ^ s + (T_ev : ℝ) * (N : ℝ)⁻¹)) /
          (((Nat.floor (δ * (n : ℝ)) + 1).choose s : ℝ)))
    (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_gate).prob
      (fun K => ∃ v : VIn,
        eps_univ <
          (FinDist.unifType Dom).prob
            (fun ω => ¬ ValidCt δ S_out (bOut v) (evalKeySwitchAt K (pt v ω)))) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
  dsimp only
  let T_ev := 2 ^ (dStar + 1) - 1
  have hTev_pos : 1 ≤ T_ev := by
    have : 2 ≤ 2 ^ (dStar + 1) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ dStar := Nat.one_le_pow _ _ (by decide)
      omega
    dsimp [T_ev]; omega
  have hTev_rpos : (0 : ℝ) < (T_ev : ℝ) := by exact_mod_cast hTev_pos
  let N := Fintype.card Dom
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let t_fl := Nat.floor (δ * (n : ℝ))
  let denom := ((t_fl + 1).choose s : ℝ)
  have hden_pos : 0 < denom := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le hs_le))
  let U := p_o ^ s + (T_ev : ℝ) * (N : ℝ)⁻¹
  have hU_pos : 0 < U := by
    have h1 : 0 ≤ p_o ^ s := pow_nonneg hp_o_nn s
    have h2 : 0 < (T_ev : ℝ) * (N : ℝ)⁻¹ := mul_pos hTev_rpos (inv_pos.mpr hN_pos)
    dsimp [U]; linarith
  let mult := (2 : ℝ) ^ (((d_op * n + κ : ℕ) : ℝ) / (T_ev : ℝ))
  let eps_univ := mult * (((n.choose s : ℝ) * U) / denom)
  let dMask := FinDist.piFintype (fun _ : Fin n => ERM dStar m h_mask L_sum)
  -- First eliminate `U_op` from `sampleKeySwitchKey` via `ctPhase_evalKeySwitchAt`:
  let χ (E_op : Fin n → RM (h_mask * dStar) m) (v : VIn) (ω : Dom) : Fin n → F2 :=
    fun j => ((F_gate j).1.eval (pt v ω) + bOut v) + (E_op j).1.eval (pt v ω)
  have herr_cancel :
      ∀ (U_op E_op : Fin n → RM (h_mask * dStar) m) (v : VIn) (ω : Dom),
        ctError S_out (bOut v)
          (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_gate) (pt v ω)) =
        χ E_op v ω := by
    intro U_op E_op v ω; ext j
    unfold ctError; rw [ctPhase_evalKeySwitchAt]; ring
  -- Bound `(unifType Dom).prob (¬ ValidCt ...)` by `Ψ_v(E_op) / denom`:
  let Φ (v : VIn) (J : Finset (Fin n)) (E_op : Fin n → RM (h_mask * dStar) m) : ℝ :=
    (N : ℝ)⁻¹ * ∑ ω : Dom, ∏ j ∈ J, bitReal (χ E_op v ω j)
  let Ψ (v : VIn) (E_op : Fin n → RM (h_mask * dStar) m) : ℝ :=
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s, Φ v J E_op
  have hprob_le_Ψ :
      ∀ (U_op E_op : Fin n → RM (h_mask * dStar) m) (v : VIn),
        (FinDist.unifType Dom).prob
          (fun ω => ¬ ValidCt δ S_out (bOut v)
            (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_gate) (pt v ω))) ≤
        Ψ v E_op / denom := by
    intro U_op E_op v
    have h1 :
        (FinDist.unifType Dom).prob
          (fun ω => ¬ ValidCt δ S_out (bOut v)
            (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_gate) (pt v ω))) ≤
        (FinDist.unifType Dom).prob (fun ω => t_fl < wt (χ E_op v ω)) := by
      refine FinDist.prob_mono _ fun ω hnv => ?_
      unfold ValidCt at hnv
      rw [herr_cancel U_op E_op v ω] at hnv
      exact (Nat.floor_lt (mul_nonneg hδ0 (Nat.cast_nonneg n))).mpr (lt_of_not_ge hnv)
    refine h1.trans ?_
    -- Direct 3-line Markov on `(wt (χ E_op v ω)).choose s`:
    have hsub2 :
        (FinDist.unifType Dom).prob (fun ω => t_fl < wt (χ E_op v ω)) ≤
        (FinDist.unifType Dom).prob (fun ω => denom ≤ ((wt (χ E_op v ω)).choose s : ℝ)) :=
      FinDist.prob_mono _ fun ω hlt => Nat.cast_le.mpr (Nat.choose_le_choose s hlt)
    refine hsub2.trans ((FinDist.markov_ge (FinDist.unifType Dom)
      (fun _ => Nat.cast_nonneg _) hden_pos).trans ?_)
    gcongr
    rw [FinDist.expect_fintype]
    simp only [FinDist.pmf_unifType]
    simp_rw [FinDist.choose_wt_eq_sum_powersetCard]
    dsimp [Ψ, Φ, N]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  -- Now prove `dMask.expect (fun E_op => (Φ v J E_op) ^ T_ev) ≤ U ^ T_ev` for every `v : VIn`
  -- and `J ∈ powersetCard s`:
  have hΦ_mom :
      ∀ (v : VIn) (J : Finset (Fin n)), J ∈ (Finset.univ : Finset (Fin n)).powersetCard s →
        dMask.expect (fun E_op => (Φ v J E_op) ^ T_ev) ≤ U ^ T_ev := by
    intro v J hJ
    have hJc : J.card = s := (Finset.mem_powersetCard.mp hJ).2
    let W : Dom → (Fin n → RM (h_mask * dStar) m) → ℝ :=
      fun ω E_op => ∏ j ∈ J, bitReal (χ E_op v ω j)
    have hW_nn : ∀ ω ∈ (Finset.univ : Finset Dom), ∀ E_op, 0 ≤ W ω E_op :=
      fun _ _ _ => Finset.prod_nonneg fun _ _ => by unfold bitReal; split_ifs <;> norm_num
    have hW_idem : ∀ ω ∈ (Finset.univ : Finset Dom), ∀ E_op, W ω E_op * W ω E_op = W ω E_op := by
      intro ω _ E_op
      dsimp [W]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases f2_eq_zero_or_one (χ E_op v ω j) with h | h <;> simp [h, bitReal_zero, bitReal_one]
    have hsum_W : (∑ ω ∈ (Finset.univ : Finset Dom), dMask.expect (W ω)) ≤ (N : ℝ) * p_o ^ s := by
      have h1 : ∀ ω : Dom,
          dMask.expect (W ω) ≤
            ∏ j ∈ J, (ermRate h_mask L_sum + bitReal ((F_gate j).1.eval (pt v ω) + bOut v)) :=
        fun ω => erm_mask_subset_moment hh (pt v ω) (fun j => (F_gate j).1.eval (pt v ω) + bOut v) J
      calc
        (∑ ω : Dom, dMask.expect (W ω))
          ≤ ∑ ω : Dom, ∏ j ∈ J,
              (ermRate h_mask L_sum + bitReal ((F_gate j).1.eval (pt v ω) + bOut v)) :=
            Finset.sum_le_sum fun ω _ => h1 ω
        _ = (N : ℝ) * (FinDist.unifType Dom).expect (fun ω =>
              ∏ j ∈ J, (ermRate h_mask L_sum + bitReal ((F_gate j).1.eval (pt v ω) + bOut v))) := by
            rw [FinDist.expect_fintype]
            simp only [FinDist.pmf_unifType, ← Finset.mul_sum]
            dsimp [N]
            rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
        _ ≤ (N : ℝ) * p_o ^ s :=
            mul_le_mul_of_nonneg_left (hmom v J hJc) hN_pos.le
    -- `T_ev`-wise independence of `{W ω}_{ω ∈ S}` over `dMask` for `S.card ≤ T_ev`:
    have hindep_W :
        ∀ S : Finset Dom, S ⊆ Finset.univ → S.card ≤ T_ev →
          dMask.expect (fun E_op => ∏ ω ∈ S, W ω E_op) = ∏ ω ∈ S, dMask.expect (W ω) := by
      intro S _ hSc
      -- Exchange `∏ ω ∈ S, ∏ j ∈ J` to `∏ j ∈ J, ∏ ω ∈ S` and use `dMask = piFintype`:
      have hswap : ∀ E_op : Fin n → RM (h_mask * dStar) m,
          (∏ ω ∈ S, W ω E_op) =
            ∏ j ∈ J, (∏ ω ∈ S, bitReal (χ E_op v ω j)) := by
        intro E_op; dsimp [W]; exact Finset.prod_comm
      rw [FinDist.expect_congr dMask fun E_op _ => hswap E_op]
      dsimp [dMask]
      have hprod_J := FinDist.expect_piFintype_prod
        (fun _ : Fin n => ERM dStar m h_mask L_sum) J
        (fun j (E_j : RM (h_mask * dStar) m) =>
          ∏ ω ∈ S, bitReal (((F_gate j).1.eval (pt v ω) + bOut v) + E_j.1.eval (pt v ω)))
      rw [hprod_J]
      -- Also factor RHS `∏ ω ∈ S, dMask.expect (W ω)` into `∏ ω ∈ S, ∏ j ∈ J` = `∏ j ∈ J, ∏ ω ∈ S`:
      have hrhs : ∀ ω : Dom,
          (FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).expect (W ω) =
          ∏ j ∈ J, (ERM dStar m h_mask L_sum).expect
            (fun E_j => bitReal (((F_gate j).1.eval (pt v ω) + bOut v) + E_j.1.eval (pt v ω))) := by
        intro ω; dsimp [W, χ]
        exact FinDist.expect_piFintype_prod
          (fun _ : Fin n => ERM dStar m h_mask L_sum) J
          (fun j (E_j : RM (h_mask * dStar) m) =>
            bitReal (((F_gate j).1.eval (pt v ω) + bOut v) + E_j.1.eval (pt v ω)))
      simp_rw [hrhs]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      -- Use `erm_dual_indep_ber` on the `S.card ≤ T_ev` distinct points `{pt v ω}_{ω ∈ S}`!
      let eFinS : Fin S.card ≃ {x // x ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let pts : Fin S.card → (Fin m → F2) := fun r => pt v (eFinS r).1
      have hpts_inj : Function.Injective pts := fun r₁ r₂ h =>
        eFinS.injective (Subtype.ext (hpt_inj v h))
      have hdual := erm_dual_indep_ber (dStar := dStar) (L_sum := L_sum) hh pts hpts_inj hSc
      -- Rewrite `∏ ω ∈ S` via `eFinS`:
      have hlhs_S : ∀ E_j : RM (h_mask * dStar) m,
          (∏ ω ∈ S, bitReal (((F_gate j).1.eval (pt v ω) + bOut v) + E_j.1.eval (pt v ω))) =
          ∏ r : Fin S.card,
            bitReal (((F_gate j).1.eval (pts r) + bOut v) + E_j.1.eval (pts r)) := by
        intro E_j
        rw [← Finset.prod_coe_sort S]
        exact (Fintype.prod_equiv eFinS _ _ (fun _ => rfl)).symm
      have hrhs_S :
          (∏ ω ∈ S, (ERM dStar m h_mask L_sum).expect
            (fun E_j => bitReal (((F_gate j).1.eval (pt v ω) + bOut v) + E_j.1.eval (pt v ω)))) =
          ∏ r : Fin S.card, (ERM dStar m h_mask L_sum).expect
            (fun E_j => bitReal (((F_gate j).1.eval (pts r) + bOut v) + E_j.1.eval (pts r))) := by
        rw [← Finset.prod_coe_sort S]
        exact (Fintype.prod_equiv eFinS _ _ (fun _ => rfl)).symm
      rw [FinDist.expect_congr _ fun E_j _ => hlhs_S E_j, hrhs_S]
      have hber_prod :
          (ERM dStar m h_mask L_sum).expect
            (fun E_j => ∏ r : Fin S.card,
              bitReal (((F_gate j).1.eval (pts r) + bOut v) + E_j.1.eval (pts r))) =
          (FinDist.berVec S.card (ermRate h_mask L_sum)
            (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)).expect
            (fun es => ∏ r ∈ (Finset.univ : Finset (Fin S.card)),
              bitReal (((F_gate j).1.eval (pts r) + bOut v) + es r)) := by
        rw [← hdual, FinDist.expect_map]
      rw [hber_prod]
      unfold FinDist.berVec
      have hp_ber := FinDist.expect_piFintype_prod
        (fun _ : Fin S.card => FinDist.ber (ermRate h_mask L_sum)
          (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum))
        (Finset.univ : Finset (Fin S.card))
        (fun r (e : F2) => bitReal (((F_gate j).1.eval (pts r) + bOut v) + e))
      rw [hp_ber]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hmarg := erm_marginal_ber dStar m hh L_sum (pts r)
      rw [← hmarg, FinDist.expect_map]
    have hmom_sum := indep_indicator_moment_bound dMask Finset.univ W
      (M₁ := (N : ℝ) * p_o ^ s) (T := T_ev)
      (mul_nonneg hN_pos.le (pow_nonneg hp_o_nn s))
      hW_nn hW_idem hsum_W hindep_W
    -- Divide by `N ^ T_ev`:
    have hΦ_pow : ∀ E_op, (Φ v J E_op) ^ T_ev = ((N : ℝ) ^ T_ev)⁻¹ * (∑ ω : Dom, W ω E_op) ^ T_ev := by
      intro E_op; dsimp [Φ, W]; rw [mul_pow, inv_pow]
    rw [FinDist.expect_congr dMask fun E_op _ => hΦ_pow E_op, FinDist.expect_smul]
    have hNT_pos : 0 < (N : ℝ) ^ T_ev := pow_pos hN_pos T_ev
    calc
      ((N : ℝ) ^ T_ev)⁻¹ * dMask.expect (fun E_op => (∑ ω : Dom, W ω E_op) ^ T_ev)
        ≤ ((N : ℝ) ^ T_ev)⁻¹ * ((N : ℝ) * p_o ^ s + (T_ev : ℝ)) ^ T_ev :=
          mul_le_mul_of_nonneg_left hmom_sum (inv_nonneg.mpr hNT_pos.le)
      _ = (((N : ℝ)⁻¹ * ((N : ℝ) * p_o ^ s + (T_ev : ℝ)))) ^ T_ev := by
          rw [mul_pow, inv_pow]
      _ = U ^ T_ev := by
          dsimp [U]; congr 1; field_simp [hN_pos.ne']
  -- By Minkowski's `L^{T_ev}` inequality, `dMask.expect (Ψ v ^ T_ev) ≤ ((n.choose s) * U) ^ T_ev`:
  have hΨ_mom : ∀ v : VIn,
      dMask.expect (fun E_op => (Ψ v E_op) ^ T_ev) ≤ ((n.choose s : ℝ) * U) ^ T_ev := by
    intro v
    have hm := minkowski_pow_sum_le dMask
      ((Finset.univ : Finset (Fin n)).powersetCard s)
      (fun J E_op => Φ v J E_op) (fun _ => U) hTev_pos
      (fun J _ E_op => mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by
          unfold bitReal; split_ifs <;> norm_num))
      (fun _ _ => hU_pos.le)
      (fun J hJ => hΦ_mom v J hJ)
    simpa using hm
  -- Markov + union bound across all `v : VIn` (`|VIn| ≤ 2^{d_op * n}`):
  have hK_to_mask :
      (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_gate).prob
        (fun K => ∃ v : VIn,
          eps_univ <
            (FinDist.unifType Dom).prob
              (fun ω => ¬ ValidCt δ S_out (bOut v) (evalKeySwitchAt K (pt v ω)))) ≤
      dMask.prob (fun E_op => ∃ v ∈ (Finset.univ : Finset VIn),
        mult * ((n.choose s : ℝ) * U) ≤ Ψ v E_op) := by
    unfold sampleKeySwitchKey
    rw [FinDist.prob_bind]
    have hU_indep : ∀ U_op : Fin n → RM (h_mask * dStar) m,
        (dMask.map fun E_op => makeKeySwitchKey U_op E_op S_out F_gate).prob
          (fun K => ∃ v : VIn,
            eps_univ <
              (FinDist.unifType Dom).prob
                (fun ω => ¬ ValidCt δ S_out (bOut v) (evalKeySwitchAt K (pt v ω)))) ≤
        dMask.prob (fun E_op => ∃ v ∈ (Finset.univ : Finset VIn),
          mult * ((n.choose s : ℝ) * U) ≤ Ψ v E_op) := by
      intro U_op
      rw [FinDist.prob_map]
      refine FinDist.prob_mono dMask fun E_op ⟨v, hlt⟩ => ⟨v, Finset.mem_univ v, ?_⟩
      have hle_Ψ := hprob_le_Ψ U_op E_op v
      have hlt' : eps_univ < Ψ v E_op / denom := hlt.trans_le hle_Ψ
      dsimp [eps_univ] at hlt'
      rw [mul_div_assoc', lt_div_iff₀ hden_pos] at hlt'
      have hden_cancel : mult * ((n.choose s : ℝ) * U) / denom * denom = mult * ((n.choose s : ℝ) * U) :=
        div_mul_cancel₀ _ hden_pos.ne'
      -- Wait: `eps_univ = mult * (((n.choose s) * U) / denom) = (mult * ((n.choose s) * U)) / denom`!
      linarith
    refine (FinDist.expect_mono _ hU_indep).trans ?_
    rw [FinDist.expect_const]
  refine hK_to_mask.trans
    ((FinDist.prob_exists_finset_le dMask Finset.univ
      (fun v E_op => mult * ((n.choose s : ℝ) * U) ≤ Ψ v E_op)).trans ?_)
  -- Bound each `v : VIn` by `2^{-(d_op * n + κ)}` using Markov on `(Ψ v E_op) ^ T_ev`:
  have hchoose_pos' : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs_n)
  have hthresh_pos : 0 < (mult * ((n.choose s : ℝ) * U)) ^ T_ev :=
    pow_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hchoose_pos' hU_pos)) T_ev
  have hv_each : ∀ v : VIn,
      dMask.prob (fun E_op => mult * ((n.choose s : ℝ) * U) ≤ Ψ v E_op) ≤
      (2 : ℝ) ^ (-((d_op * n + κ : ℕ) : ℝ)) := by
    intro v
    have hpow_mono :
        dMask.prob (fun E_op => mult * ((n.choose s : ℝ) * U) ≤ Ψ v E_op) ≤
        dMask.prob (fun E_op => (mult * ((n.choose s : ℝ) * U)) ^ T_ev ≤ (Ψ v E_op) ^ T_ev) :=
      FinDist.prob_mono dMask fun E_op hle =>
        pow_le_pow_left₀ (by positivity) hle T_ev
    refine hpow_mono.trans ((FinDist.markov_ge dMask
      (fun E_op => pow_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr hN_pos.le)
        (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by
          unfold bitReal; split_ifs <;> norm_num)) T_ev)
      hthresh_pos).trans ?_)
    have hmult_pow : mult ^ T_ev = (2 : ℝ) ^ ((d_op * n + κ : ℕ) : ℝ) := by
      dsimp [mult]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      exact div_mul_cancel₀ _ hTev_rpos.ne'
    have hcu_pos : 0 < ((n.choose s : ℝ) * U) ^ T_ev := pow_pos (mul_pos hchoose_pos' hU_pos) T_ev
    calc
      dMask.expect (fun E_op => (Ψ v E_op) ^ T_ev) / (mult * ((n.choose s : ℝ) * U)) ^ T_ev
        ≤ (((n.choose s : ℝ) * U) ^ T_ev) / (mult * ((n.choose s : ℝ) * U)) ^ T_ev :=
            div_le_div_of_nonneg_right (hΨ_mom v) hthresh_pos.le
      _ = (mult ^ T_ev)⁻¹ := by
            have hden_pow :
                (mult * ((n.choose s : ℝ) * U)) ^ T_ev =
                ((n.choose s : ℝ) * U) ^ T_ev * mult ^ T_ev := by
              rw [mul_pow, mul_comm]
            rw [hden_pow, ← div_div, div_self hcu_pos.ne', one_div]
      _ = (2 : ℝ) ^ (-((d_op * n + κ : ℕ) : ℝ)) := by
            rw [hmult_pow, Real.rpow_neg (by norm_num)]
  calc
    (∑ v ∈ (Finset.univ : Finset VIn),
        dMask.prob (fun E_op => mult * ((n.choose s : ℝ) * U) ≤ Ψ v E_op))
      ≤ ∑ _v ∈ (Finset.univ : Finset VIn), (2 : ℝ) ^ (-((d_op * n + κ : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun v _ => hv_each v
    _ = (Fintype.card VIn : ℝ) * (2 : ℝ) ^ (-((d_op * n + κ : ℕ) : ℝ)) := by simp
    _ ≤ ((2 ^ (d_op * n) : ℕ) : ℝ) * (2 : ℝ) ^ (-((d_op * n + κ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_vin)
            (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(κ : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
            ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring

/-! ### Typed Internal Table Closure, Honest Fresh Conversion, `bk` Validity, and Adaptive Multi-Hop Correctness -/

/-- Typed universal closure predicate for a refresh table `K_ref : S_in → S_out`
(`Theorem 7.3`, Item 1, `op = ref`). -/
def RefTableClosed {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (δ_inv δ_mid eps : ℝ)
    (S_in S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a)) : Prop :=
  ∀ (b : F2) (ct : Ct (2 ^ a) (2 ^ a)),
    ValidCt δ_inv S_in b ct →
    (evalRef cfg K_ref ct).prob (fun ct' => ¬ ValidCt δ_mid S_out b ct') ≤ eps

/-- Typed universal closure predicate for an XOR table `K_xor : S_in → S_out`
(`Theorem 7.3`, Item 1, `op = xor`). -/
def XorTableClosed {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (δ_inv eps : ℝ)
    (S_in S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (K_xor : KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a)) : Prop :=
  ∀ (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
    ValidCt δ_inv S_in b₀ ct₀ → ValidCt δ_inv S_in b₁ ct₁ →
    (evalXOR cfg K_xor ct₀ ct₁).prob (fun ct' => ¬ ValidCt δ_inv S_out (b₀ + b₁) ct') ≤ eps

/-- Typed universal closure predicate for a raw NAND table `K_nand : S_mid → S_out`
(`Theorem 7.3`, Item 1, `op = nand`). -/
def NandTableClosed {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps : ℝ)
    (S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)) : Prop :=
  ∀ (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
    ValidCt δ_mid S_mid b₀ ct₀ → ValidCt δ_mid S_mid b₁ ct₁ →
    (cfg.randNandDist.map fun ρ => evalKeySwitchAt K_nand (packTwoCtVars ct₀ ct₁ ρ)).prob
      (fun ct' => ¬ ValidCt δ_inv S_out (1 + b₀ * b₁) ct') ≤ eps

/-- Simultaneous typed universal closure of all three tables `(K_xor, K_ref, K_nand)` in a
single level `LevelEvk a n₀ cfg` switching `(S_in, S_mid, S_out)`. -/
def LevelEvkClosed {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv epsRef epsXor epsNand : ℝ)
    (S_in S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (evk : LevelEvk a n₀ cfg) : Prop :=
  RefTableClosed cfg δ_inv δ_mid epsRef S_in S_mid evk.K_ref ∧
  XorTableClosed cfg δ_inv epsXor S_in S_out evk.K_xor ∧
  NandTableClosed cfg δ_mid δ_inv epsNand S_mid S_out evk.K_nand

/-- Honest fresh-input conversion predicate (`Theorem 7.3`, Item 2, `security.tex`):
every `b ∈ 𝔽₂` satisfies `Pr[EvalRef(K_in, Enc(pk, b)) ∉ 𝒱_{δ_mid}(S_star, b)] ≤ eps_in`. -/
def FreshInClosed {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (hn₀ : 1 ≤ n₀)
    (δ_mid eps_in : ℝ)
    (pk : PubKey n₀ (2 ^ a))
    (S_star : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (K_in : KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)) : Prop :=
  ∀ b : F2,
    ((encDist hn₀ pk b).bind (evalRef cfg K_in)).prob
      (fun ct => ¬ ValidCt δ_mid S_star b ct) ≤ eps_in

/-- Validity predicate for the `n²`-ciphertext bootstrapping key `bk` of `SchemeBoot`
(`Theorem 7.3`, `security.tex`). -/
def BootKeyValid {a : ℕ} (δ_mid : ℝ)
    (S₀ S_gate : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (bk : Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a)) : Prop :=
  ∀ k : Fin (2 ^ a * 2 ^ a), ValidCt δ_mid S₀ (flattenKey S_gate k) (bk k)

/-- Maximum compiled decryption-circuit gate count `|C_Dec| = max_{ct} |C_{Dec, ct}|`
(`Theorem 7.3`, `security.tex`). -/
def maxDecCircuitSize (a : ℕ) (ha : 1 ≤ a) : ℕ :=
  (Finset.univ : Finset (Ct (2 ^ a) (2 ^ a))).sup (fun ct => (decryptionCircuit a ha ct).size)

lemma le_maxDecCircuitSize (a : ℕ) (ha : 1 ≤ a) (ct : Ct (2 ^ a) (2 ^ a)) :
    (decryptionCircuit a ha ct).size ≤ maxDecCircuitSize a ha :=
  Finset.le_sup (f := fun c => (decryptionCircuit a ha c).size) (Finset.mem_univ ct)

lemma maxDecCircuitSize_le (a : ℕ) (ha : 1 ≤ a) :
    maxDecCircuitSize a ha ≤ 90 * (2 ^ a * 2 ^ a) :=
  Finset.sup_le fun ct _ => (prop_wallace_boot a ha ct).2.2.2

private lemma card_ct_eq (n : ℕ) : Fintype.card (Ct n n) = 2 ^ (2 * n) := by
  unfold Ct
  rw [Fintype.card_prod, Fintype.card_pi]
  simp only [F2, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add, ← two_mul]

private lemma card_ct_pair_eq (n : ℕ) : Fintype.card (Ct n n × Ct n n) = 2 ^ (4 * n) := by
  rw [Fintype.card_prod, card_ct_eq, ← pow_add]
  have h24 : 2 * n + 2 * n = 4 * n := by omega
  rw [h24]

private lemma tableOpRate_nonneg {a n₀ : ℕ} {cfg : EncodingConfig a n₀}
    {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (op : TableOp) :
    0 ≤ tableOpRate (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv op := by
  have hp_nn : 0 ≤ ermRate cfg.h_mask cfg.L_sum :=
    ermRate_nonneg (le_trans (by decide) spec.hh_mask) cfg.L_sum
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  have hδ_mid1 : δ_mid ≤ 1 := (hδ_mid_le.trans_lt hδ_inv_lt).le.trans (by norm_num)
  have hδ_inv1 : δ_inv ≤ 1 := hδ_inv_lt.le.trans (by norm_num)
  cases op
  · unfold tableOpRate pRefRate
    exact add_nonneg hp_nn (majFailProb_nonneg spec.hh_maj hδ_inv0 hδ_inv1)
  · unfold tableOpRate pXorRate
    exact add_nonneg hp_nn (mul_nonneg (by norm_num) (majFailProb_nonneg spec.hh_maj hδ_inv0 hδ_inv1))
  · unfold tableOpRate pNandRate
    exact add_nonneg hp_nn (mul_nonneg (by norm_num) (majFailProb_nonneg spec.hh' hδ_mid0 hδ_mid1))

private lemma univTableErr_nonneg {a n₀ : ℕ} {cfg : EncodingConfig a n₀}
    {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (T_ev κ : ℕ) (op : TableOp) :
    0 ≤ univTableErr (2 ^ a) T_ev κ spec.N_op s_op
          (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv op := by
  unfold univTableErr
  dsimp only
  have hp_o := tableOpRate_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt op
  have hden : (0 : ℝ) < (((Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)) + 1).choose
      (s_op op) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl op)))
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (pow_nonneg hp_o _) (mul_nonneg (Nat.cast_nonneg _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))))) hden.le)

/-- Single-table universal closure for `K_ref : S_in → S_out` (`Theorem 7.3`, Item 1, `op = ref`). -/
lemma ref_table_univ_closure {a n₀ : ℕ}
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (κ : ℕ) (S_in S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    let eps_ref := univTableErr (2 ^ a) (2 ^ (cfg.dStar + 1) - 1) κ spec.N_op s_op
      (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv .ref
    (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
      S_out (cfg.F_ref S_in)).prob
      (fun K_ref => ¬ RefTableClosed cfg δ_inv δ_mid eps_ref S_in S_out K_ref) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
  classical
  dsimp only
  let n := 2 ^ a
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  let VIn := { ct : Ct n n // ValidCt δ_inv S_in (decWithKey S_in ct) ct }
  have hcard : Fintype.card VIn ≤ 2 ^ (tableOpDim .ref * n) :=
    (Fintype.card_subtype_le _).trans (by simpa [tableOpDim] using (card_ct_eq n).le)
  let pt : VIn → spec.DomMaj → (Fin (n + n + cfg.r_maj) → F2) :=
    fun v ω => packRefVars v.1 (spec.embMaj ω)
  have hpt_inj : ∀ v : VIn, Function.Injective (pt v) := by
    intro v ω₁ ω₂ h
    apply spec.embMaj.injective
    ext r
    have hr := congrFun h (Fin.natAdd (n + n) r)
    simpa [pt, packRefVars, Fin.append_right] using hr
  let bOut : VIn → F2 := fun v => decWithKey S_in v.1
  have hmom : ∀ (v : VIn) (J : Finset (Fin n)), J.card = s_op .ref →
      (FinDist.unifType spec.DomMaj).expect (fun ω =>
        ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
          bitReal ((cfg.F_ref S_in j).1.eval (pt v ω) + bOut v))) ≤
      (tableOpRate (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv .ref) ^ (s_op .ref) := by
    intro v J hJc
    have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .ref
    have hm := spec.mom_ref S_in (bOut v) v.1 v.2 J hJ_le
    rw [spec.randMaj_eq, FinDist.expect_map] at hm
    simpa [hJc, pt, tableOpRate] using hm
  have hcore := single_table_univ_closure
    (dStar := cfg.dStar) (m := n + n + cfg.r_maj) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
    (n := n) (d_op := tableOpDim .ref) (s := s_op .ref) (κ := κ)
    (Dom := spec.DomMaj) (VIn := VIn)
    spec.hh_mask hδ_mid0 (tableOpRate_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt .ref)
    ((hs_k .ref).trans (Nat.min_le_right _ _)) (hs_fl .ref)
    hcard S_out (cfg.F_ref S_in) pt hpt_inj bOut hmom
  refine (FinDist.prob_mono _ fun K_ref hnot => ?_).trans hcore
  unfold RefTableClosed at hnot
  push Not at hnot
  obtain ⟨b, ct, hv, hgt⟩ := hnot
  have hb : decWithKey S_in ct = b := decWithKey_of_validCt hδ_inv_lt hn_pos S_in b hv
  let v : VIn := ⟨ct, by rwa [hb]⟩
  refine ⟨v, ?_⟩
  unfold evalRef at hgt
  rw [spec.randMaj_eq, FinDist.prob_map, FinDist.prob_map] at hgt
  dsimp only [v, bOut, pt, univTableErr, EncodingCorrectnessSpec.N_op] at hgt ⊢
  rwa [hb]

/-- Single-table universal closure for `K_xor : S_in → S_out` (`Theorem 7.3`, Item 1, `op = xor`). -/
lemma xor_table_univ_closure {a n₀ : ℕ}
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (κ : ℕ) (S_in S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    let eps_xor := univTableErr (2 ^ a) (2 ^ (cfg.dStar + 1) - 1) κ spec.N_op s_op
      (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv .xor
    (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
      S_out (cfg.F_xor S_in)).prob
      (fun K_xor => ¬ XorTableClosed cfg δ_inv eps_xor S_in S_out K_xor) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
  classical
  dsimp only
  let n := 2 ^ a
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  let VIn := { p : Ct n n × Ct n n //
    ValidCt δ_inv S_in (decWithKey S_in p.1) p.1 ∧ ValidCt δ_inv S_in (decWithKey S_in p.2) p.2 }
  have hcard : Fintype.card VIn ≤ 2 ^ (tableOpDim .xor * n) :=
    (Fintype.card_subtype_le _).trans (by simpa [tableOpDim] using (card_ct_pair_eq n).le)
  let pt : VIn → spec.DomMaj → (Fin ((n + n) + (n + n) + cfg.r_maj) → F2) :=
    fun v ω => packTwoCtVars v.1.1 v.1.2 (spec.embMaj ω)
  have hpt_inj : ∀ v : VIn, Function.Injective (pt v) := by
    intro v ω₁ ω₂ h
    apply spec.embMaj.injective
    ext r
    have hr := congrFun h (Fin.natAdd ((n + n) + (n + n)) r)
    simpa [pt, packTwoCtVars, Fin.append_right] using hr
  let bOut : VIn → F2 := fun v => decWithKey S_in v.1.1 + decWithKey S_in v.1.2
  have hmom : ∀ (v : VIn) (J : Finset (Fin n)), J.card = s_op .xor →
      (FinDist.unifType spec.DomMaj).expect (fun ω =>
        ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
          bitReal ((cfg.F_xor S_in j).1.eval (pt v ω) + bOut v))) ≤
      (tableOpRate (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv .xor) ^ (s_op .xor) := by
    intro v J hJc
    have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .xor
    have hm := spec.mom_xor S_in (decWithKey S_in v.1.1) (decWithKey S_in v.1.2)
      v.1.1 v.1.2 v.2.1 v.2.2 J hJ_le
    rw [spec.randMaj_eq, FinDist.expect_map] at hm
    simpa [hJc, pt, bOut, tableOpRate] using hm
  have hcore := single_table_univ_closure
    (dStar := cfg.dStar) (m := (n + n) + (n + n) + cfg.r_maj) (h_mask := cfg.h_mask)
    (L_sum := cfg.L_sum) (n := n) (d_op := tableOpDim .xor) (s := s_op .xor) (κ := κ)
    (Dom := spec.DomMaj) (VIn := VIn)
    spec.hh_mask hδ_inv0 (tableOpRate_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt .xor)
    ((hs_k .xor).trans (Nat.min_le_right _ _)) (hs_fl .xor)
    hcard S_out (cfg.F_xor S_in) pt hpt_inj bOut hmom
  refine (FinDist.prob_mono _ fun K_xor hnot => ?_).trans hcore
  unfold XorTableClosed at hnot
  push Not at hnot
  obtain ⟨b₀, b₁, ct₀, ct₁, hv₀, hv₁, hgt⟩ := hnot
  have hb₀ : decWithKey S_in ct₀ = b₀ := decWithKey_of_validCt hδ_inv_lt hn_pos S_in b₀ hv₀
  have hb₁ : decWithKey S_in ct₁ = b₁ := decWithKey_of_validCt hδ_inv_lt hn_pos S_in b₁ hv₁
  let v : VIn := ⟨(ct₀, ct₁), ⟨by rwa [hb₀], by rwa [hb₁]⟩⟩
  refine ⟨v, ?_⟩
  unfold evalXOR at hgt
  rw [spec.randMaj_eq, FinDist.prob_map, FinDist.prob_map] at hgt
  dsimp only [v, bOut, pt, univTableErr, EncodingCorrectnessSpec.N_op] at hgt ⊢
  rwa [hb₀, hb₁]

/-- Single-table universal closure for raw `K_nand : S_mid → S_out` (`Theorem 7.3`, Item 1, `op = nand`). -/
lemma nand_table_univ_closure {a n₀ : ℕ}
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (κ : ℕ) (S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    let eps_nand := univTableErr (2 ^ a) (2 ^ (cfg.dStar + 1) - 1) κ spec.N_op s_op
      (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv .nand
    (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
      S_out (cfg.F_nand S_mid)).prob
      (fun K_nand => ¬ NandTableClosed cfg δ_mid δ_inv eps_nand S_mid S_out K_nand) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
  classical
  dsimp only
  let n := 2 ^ a
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  have hδ_mid_lt : δ_mid < 1 / 2 := hδ_mid_le.trans_lt hδ_inv_lt
  let VIn := { p : Ct n n × Ct n n //
    ValidCt δ_mid S_mid (decWithKey S_mid p.1) p.1 ∧ ValidCt δ_mid S_mid (decWithKey S_mid p.2) p.2 }
  have hcard : Fintype.card VIn ≤ 2 ^ (tableOpDim .nand * n) :=
    (Fintype.card_subtype_le _).trans (by simpa [tableOpDim] using (card_ct_pair_eq n).le)
  let pt : VIn → spec.DomNand → (Fin ((n + n) + (n + n) + cfg.r_nand) → F2) :=
    fun v ω => packTwoCtVars v.1.1 v.1.2 (spec.embNand ω)
  have hpt_inj : ∀ v : VIn, Function.Injective (pt v) := by
    intro v ω₁ ω₂ h
    apply spec.embNand.injective
    ext r
    have hr := congrFun h (Fin.natAdd ((n + n) + (n + n)) r)
    simpa [pt, packTwoCtVars, Fin.append_right] using hr
  let bOut : VIn → F2 := fun v => 1 + decWithKey S_mid v.1.1 * decWithKey S_mid v.1.2
  have hmom : ∀ (v : VIn) (J : Finset (Fin n)), J.card = s_op .nand →
      (FinDist.unifType spec.DomNand).expect (fun ω =>
        ∏ j ∈ J, (ermRate cfg.h_mask cfg.L_sum +
          bitReal ((cfg.F_nand S_mid j).1.eval (pt v ω) + bOut v))) ≤
      (tableOpRate (ermRate cfg.h_mask cfg.L_sum) h_maj h' δ_mid δ_inv .nand) ^ (s_op .nand) := by
    intro v J hJc
    have hJ_le : J.card ≤ min k_nand (2 ^ a) := hJc ▸ hs_k .nand
    have hm := spec.mom_nand S_mid (decWithKey S_mid v.1.1) (decWithKey S_mid v.1.2)
      v.1.1 v.1.2 v.2.1 v.2.2 J hJ_le
    rw [spec.randNand_eq, FinDist.expect_map] at hm
    simpa [hJc, pt, bOut, tableOpRate] using hm
  have hcore := single_table_univ_closure
    (dStar := cfg.dStar) (m := (n + n) + (n + n) + cfg.r_nand) (h_mask := cfg.h_mask)
    (L_sum := cfg.L_sum) (n := n) (d_op := tableOpDim .nand) (s := s_op .nand) (κ := κ)
    (Dom := spec.DomNand) (VIn := VIn)
    spec.hh_mask hδ_inv0 (tableOpRate_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt .nand)
    ((hs_k .nand).trans (Nat.min_le_right _ _)) (hs_fl .nand)
    hcard S_out (cfg.F_nand S_mid) pt hpt_inj bOut hmom
  refine (FinDist.prob_mono _ fun K_nand hnot => ?_).trans hcore
  unfold NandTableClosed at hnot
  push Not at hnot
  obtain ⟨b₀, b₁, ct₀, ct₁, hv₀, hv₁, hgt⟩ := hnot
  have hb₀ : decWithKey S_mid ct₀ = b₀ := decWithKey_of_validCt hδ_mid_lt hn_pos S_mid b₀ hv₀
  have hb₁ : decWithKey S_mid ct₁ = b₁ := decWithKey_of_validCt hδ_mid_lt hn_pos S_mid b₁ hv₁
  let v : VIn := ⟨(ct₀, ct₁), ⟨by rwa [hb₀], by rwa [hb₁]⟩⟩
  refine ⟨v, ?_⟩
  rw [spec.randNand_eq, FinDist.prob_map, FinDist.prob_map] at hgt
  dsimp only [v, bOut, pt, univTableErr, EncodingCorrectnessSpec.N_op] at hgt ⊢
  rwa [hb₀, hb₁]

/-- Composite `EvalNAND` universal closure bound (`Theorem 7.3`, Item 1, `security.tex`):
given fixed `(K_ref, K_nand)` satisfying typed table closure, `evalNAND` maps every valid input pair
`(ct₀, ct₁)` (including `ct₀ = ct₁`) into `𝒱_{δ_inv}(S_out, 1 + b₀ b₁)` except with probability
at most `2 * epsRef + epsNand`. -/
lemma evalNAND_of_closed {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    {δ_mid δ_inv epsRef epsNand : ℝ} (hepsNand_nn : 0 ≤ epsNand)
    {S_in S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2}
    {K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a)}
    {K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)}
    (hRef : RefTableClosed cfg δ_inv δ_mid epsRef S_in S_mid K_ref)
    (hNand : NandTableClosed cfg δ_mid δ_inv epsNand S_mid S_out K_nand)
    {b₀ b₁ : F2} {ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)}
    (hv₀ : ValidCt δ_inv S_in b₀ ct₀) (hv₁ : ValidCt δ_inv S_in b₁ ct₁) :
    (evalNAND cfg K_ref K_nand ct₀ ct₁).prob
      (fun ct' => ¬ ValidCt δ_inv S_out (1 + b₀ * b₁) ct') ≤
      2 * epsRef + epsNand := by
  unfold evalNAND
  rw [FinDist.prob_bind]
  have href1_nn : 0 ≤ epsRef := (FinDist.prob_nonneg _ _).trans (hRef b₁ ct₁ hv₁)
  have hstep0 := expect_le_prob_not_add (evalRef cfg K_ref ct₀)
    (fun ct'₀ => ValidCt δ_mid S_mid b₀ ct'₀)
    (C := epsRef + epsNand) (by linarith)
    (fun ct'₀ => FinDist.prob_le_one _ _)
    (fun ct'₀ hv'₀ => by
      rw [FinDist.prob_bind]
      refine le_trans (expect_le_prob_not_add (evalRef cfg K_ref ct₁)
        (fun ct'₁ => ValidCt δ_mid S_mid b₁ ct'₁)
        (C := epsNand) hepsNand_nn
        (fun ct'₁ => FinDist.prob_le_one _ _)
        (fun ct'₁ hv'₁ => hNand b₀ b₁ ct'₀ ct'₁ hv'₀ hv'₁)) ?_
      exact add_le_add (hRef b₁ ct₁ hv₁) le_rfl)
  linarith [hstep0, hRef b₀ ct₀ hv₀]

/-- Union-bound helper for a `LevelEvk` triple (`3 * 2^{-κ}`). -/
private lemma levelEvk_univ_closure {a n₀ : ℕ}
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (κ : ℕ) (S_in S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let epsOp := univTableErr (2 ^ a) T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    (((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_xor S_in)).bind fun K_xor =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_mid (cfg.F_ref S_in)).bind fun K_ref =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_nand S_mid)).map fun K_nand =>
        ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg))).prob
      (fun evk => ¬ LevelEvkClosed cfg δ_mid δ_inv (epsOp .ref) (epsOp .xor) (epsOp .nand)
        S_in S_mid S_out evk) ≤
      3 * (2 : ℝ) ^ (-(κ : ℝ)) := by
  dsimp only
  let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
  let p := ermRate cfg.h_mask cfg.L_sum
  let epsOp := univTableErr (2 ^ a) T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
  have hxor := xor_table_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_in S_out
  have href := ref_table_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_in S_mid
  have hnand := nand_table_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_mid S_out
  have h2nn : 0 ≤ (2 : ℝ) ^ (-(κ : ℝ)) := Real.rpow_nonneg (by norm_num) _
  apply le_trans
  · apply prob_bind_le_prob_not_add
      (fun K_xor => XorTableClosed cfg δ_inv (epsOp .xor) S_in S_out K_xor)
      (2 * (2 : ℝ) ^ (-(κ : ℝ))) (by linarith)
    intro K_xor hKx
    apply le_trans
    · apply prob_bind_le_prob_not_add
        (fun K_ref => RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_mid K_ref)
        ((2 : ℝ) ^ (-(κ : ℝ))) h2nn
      intro K_ref hKr
      rw [FinDist.prob_map]
      refine (FinDist.prob_mono _ fun K_nand hnot => ?_).trans hnand
      intro hKn; exact hnot ⟨hKr, hKx, hKn⟩
    · linarith [href]
  · linarith [hxor]

/-- A bound over the honest joint key and fresh encryption law, uniform in the bit. -/
def FreshTail {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n : ℕ) (δ err : ℝ) : Prop :=
  ∀ b : F2, ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
    (encDist hn₀ pk b).map fun ct => (S_init, ct)).prob
      (fun q => ¬ ValidCt δ q.1 b q.2) ≤ err

/-- Honest fresh-input conversion bound (`Theorem 7.3`, Item 2, `security.tex`). -/
lemma fresh_in_univ_closure_of_tail {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hmid : 0 ≤ δ_mid) {errFresh : ℝ} (herrFresh_pos : 0 < errFresh)
    (hfresh : FreshTail hn₀ (2 ^ a) δ_mid errFresh)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (κ : ℕ) (S_star : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    let n : ℕ := 2 ^ a
    let p := ermRate cfg.h_mask cfg.L_sum
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_star (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
      (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S_star q.2) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
  dsimp only
  let n : ℕ := 2 ^ a
  have hδ_mid0 : 0 ≤ δ_mid := hmid
  let p := ermRate cfg.h_mask cfg.L_sum
  let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
  have herrRef_nn : 0 ≤ errRef := by
    unfold errRef gateLookupErr
    dsimp only [tableOpDelta]
    have hp_o := tableOpRate_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt .ref
    have hden : (0 : ℝ) < (((Nat.floor (δ_mid * (n : ℝ)) + 1).choose (s_op .ref) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl .ref)))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_o _)) hden.le
  let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
  have h2pow_pos : 0 < (2 : ℝ) ^ (κ : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hbase_pos : 0 < 2 * errFresh + 2 * errRef := by linarith
  have heps_in_pos : 0 < eps_in := mul_pos h2pow_pos hbase_pos
  let dPKIn := (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
    (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
      S_star (cfg.F_in S_init)).map fun K_in => (pk, K_in)
  let F_in : PubKey n₀ n × KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + n + cfg.r_maj) n → ℝ :=
    fun q => ∑ b : F2,
      ((encDist hn₀ q.1 b).bind (evalRef cfg q.2)).prob
        (fun ct => ¬ ValidCt δ_mid S_star b ct)
  have hF_nn : ∀ q, 0 ≤ F_in q :=
    fun q => Finset.sum_nonneg fun _ _ => FinDist.prob_nonneg _ _
  have hmono :
      dPKIn.prob (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S_star q.2) ≤
      dPKIn.prob (fun q => eps_in ≤ F_in q) := by
    refine FinDist.prob_mono dPKIn fun q hnot => ?_
    unfold FreshInClosed at hnot
    push Not at hnot
    obtain ⟨b, hgt⟩ := hnot
    have hsingle :
        ((encDist hn₀ q.1 b).bind (evalRef cfg q.2)).prob
          (fun ct => ¬ ValidCt δ_mid S_star b ct) ≤ F_in q :=
      Finset.single_le_sum
        (f := fun b' : F2 =>
          ((encDist hn₀ q.1 b').bind (evalRef cfg q.2)).prob
            (fun ct => ¬ ValidCt δ_mid S_star b' ct))
        (fun _ _ => FinDist.prob_nonneg _ _) (Finset.mem_univ b)
    exact hgt.le.trans hsingle
  refine hmono.trans ((FinDist.markov_ge dPKIn hF_nn heps_in_pos).trans ?_)
  -- Bound `dPKIn.expect F_in ≤ 2 * errFresh + 2 * errRef`:
  have hper_b : ∀ b : F2,
      dPKIn.expect (fun q =>
        ((encDist hn₀ q.1 b).bind (evalRef cfg q.2)).prob
          (fun ct => ¬ ValidCt δ_mid S_star b ct)) ≤
      errFresh + errRef := by
    intro b
    have hcomm_dist :
        (dPKIn.bind fun q => (encDist hn₀ q.1 b).bind (evalRef cfg q.2)) =
        (((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).bind fun ⟨S_init, ct₀⟩ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S_star (cfg.F_in S_init)).bind fun K_in =>
            evalRef cfg K_in ct₀) := by
      dsimp [dPKIn]
      simp only [finDist_bind_assoc]
      refine congrArg (FinDist.bind _) (funext fun ⟨pk, S_init⟩ => ?_)
      simp only [finDist_map_bind]
      exact finDist_bind_comm _ _ (fun K_in ct₀ => evalRef cfg K_in ct₀)
    have hcomm :
        dPKIn.expect (fun q =>
          ((encDist hn₀ q.1 b).bind (evalRef cfg q.2)).prob
            (fun ct => ¬ ValidCt δ_mid S_star b ct)) =
        (((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)).bind fun ⟨S_init, ct₀⟩ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S_star (cfg.F_in S_init)).bind fun K_in =>
            evalRef cfg K_in ct₀).prob (fun ct => ¬ ValidCt δ_mid S_star b ct) := by
      rw [← FinDist.prob_bind, hcomm_dist]
    rw [hcomm, FinDist.prob_bind]
    let dFr := (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b).map fun ct₀ => (S_init, ct₀)
    have hcond : ∀ sc : Matrix (Fin n₀) (Fin n) F2 × Ct n₀ n,
        ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_star (cfg.F_in sc.1)).bind fun K_in =>
          evalRef cfg K_in sc.2).prob (fun ct => ¬ ValidCt δ_mid S_star b ct) ≤
        (if ¬ ValidCt δ_mid sc.1 b sc.2 then (1 : ℝ) else 0) + errRef := by
      intro ⟨S_init, ct₀⟩
      dsimp only
      by_cases hv : ValidCt δ_mid S_init b ct₀
      · rw [if_neg (not_not.mpr hv), zero_add]
        exact single_lookup_tail_bound spec.hh_mask hδ_mid0 (hs_fl .ref)
          S_star (cfg.F_in S_init) b cfg.randMajDist (packRefVars ct₀)
          (fun J hJ => by
            have hJc : J.card = s_op .ref := (Finset.mem_powersetCard.mp hJ).2
            have hJ_le : J.card ≤ min k_maj (2 ^ a) := hJc ▸ hs_k .ref
            simpa [hJc, tableOpRate] using spec.mom_in S_init b ct₀
              (validCt_mono hδ_mid_le S_init b hv) J hJ_le)
      · rw [if_pos hv]
        have h1 := FinDist.prob_le_one
          ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S_star (cfg.F_in S_init)).bind fun K_in => evalRef cfg K_in ct₀)
          (fun ct => ¬ ValidCt δ_mid S_star b ct)
        linarith
    calc
      dFr.expect _
        ≤ dFr.expect (fun sc =>
            (if ¬ ValidCt δ_mid sc.1 b sc.2 then (1 : ℝ) else 0) + errRef) :=
          FinDist.expect_mono dFr hcond
      _ = dFr.prob (fun sc => ¬ ValidCt δ_mid sc.1 b sc.2) + errRef := by
          rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
      _ ≤ errFresh + errRef := add_le_add (hfresh b) le_rfl
  have hexp_F : dPKIn.expect F_in ≤ 2 * errFresh + 2 * errRef := by
    dsimp [F_in]
    rw [FinDist.expect_finset_sum]
    calc
      (∑ b : F2, dPKIn.expect (fun q =>
          ((encDist hn₀ q.1 b).bind (evalRef cfg q.2)).prob
            (fun ct => ¬ ValidCt δ_mid S_star b ct)))
        ≤ ∑ _b : F2, (errFresh + errRef) := Finset.sum_le_sum fun b _ => hper_b b
      _ = 2 * errFresh + 2 * errRef := by
          rw [Finset.sum_const, Finset.card_univ, show Fintype.card F2 = 2 from rfl, nsmul_eq_mul]
          push_cast; ring
  calc
    dPKIn.expect F_in / eps_in
      ≤ (2 * errFresh + 2 * errRef) / ((2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)) :=
        div_le_div_of_nonneg_right hexp_F heps_in_pos.le
    _ = ((2 : ℝ) ^ (κ : ℝ))⁻¹ := by
        rw [mul_comm ((2 : ℝ) ^ (κ : ℝ)), ← div_div, div_self hbase_pos.ne', one_div]
    _ = (2 : ℝ) ^ (-(κ : ℝ)) := by rw [Real.rpow_neg (by norm_num)]

/-- Honest fresh-input conversion bound (`Theorem 7.3`, Item 2, `security.tex`). -/
lemma fresh_in_univ_closure {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    (κ : ℕ) (S_star : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    let n : ℕ := 2 ^ a
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_star (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
      (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S_star q.2) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
  exact fresh_in_univ_closure_of_tail hn₀ spec (by have := freshNoiseRate_nonneg n₀; linarith)
    (add_pos (Real.exp_pos _) (Real.exp_pos _)) (freshEncryptValid_prob hn₀ hγ₀ hmargin)
    hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_star

/-- Bootstrapping key validity bound (`Theorem 7.3`, `security.tex`):
when `p = ermRate cfg.h_mask cfg.L_sum ≤ δ_mid` (`2 ≤ cfg.h_mask`), `sampleBootKey cfg S₀ S_gate`
places every one of the `n²` ciphertexts in `𝒱_{δ_mid}(S₀, S_{gate, i, j})` except with
probability at most `n² exp(-2 (δ_mid - p)² n)`. -/
lemma sampleBootKey_valid_prob {a n₀ : ℕ}
    {cfg : EncodingConfig a n₀} (hh_mask : 2 ≤ cfg.h_mask)
    {δ_mid : ℝ} (hp_le : ermRate cfg.h_mask cfg.L_sum ≤ δ_mid)
    (S₀ S_gate : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    (sampleBootKey cfg S₀ S_gate).prob
      (fun bk => ¬ BootKeyValid δ_mid S₀ S_gate bk) ≤
      (((2 ^ a * 2 ^ a : ℕ) : ℝ)) *
        Real.exp (-2 * (δ_mid - ermRate cfg.h_mask cfg.L_sum) ^ 2 * ((2 ^ a : ℕ) : ℝ)) := by
  unfold sampleBootKey BootKeyValid
  refine (piFin_prob_not_forall_le _ _).trans ?_
  let p_bk := if 2 ≤ cfg.h_mask then ermRate cfg.h_mask cfg.L_sum else 0
  have hp_eq : p_bk = ermRate cfg.h_mask cfg.L_sum := if_pos hh_mask
  have hp : 0 ≤ p_bk ∧ p_bk ≤ 1 := by
    rw [hp_eq]
    exact ⟨ermRate_nonneg (by omega) cfg.L_sum, ermRate_le_one hh_mask cfg.L_sum⟩
  have hγ_nn : 0 ≤ δ_mid - p_bk := by rw [hp_eq]; linarith
  have hper_k : ∀ k : Fin (2 ^ a * 2 ^ a),
      ((FinDist.unifType (Fin (2 ^ a) → F2)).bind fun u_k =>
        (FinDist.berVec (2 ^ a) p_bk hp.1 hp.2).map fun e_k =>
          (u_k, fun r => (S₀.transpose.mulVec u_k) r + e_k r + flattenKey S_gate k)).prob
        (fun ct => ¬ ValidCt δ_mid S₀ (flattenKey S_gate k) ct) ≤
      Real.exp (-2 * (δ_mid - ermRate cfg.h_mask cfg.L_sum) ^ 2 * ((2 ^ a : ℕ) : ℝ)) := by
    intro k
    rw [FinDist.prob_bind]
    refine expect_le_const _ fun u_k => ?_
    rw [FinDist.prob_map]
    have herr_eq : ∀ e_k : Fin (2 ^ a) → F2,
        ctError S₀ (flattenKey S_gate k)
          (u_k, fun r => (S₀.transpose.mulVec u_k) r + e_k r + flattenKey S_gate k) = e_k := by
      intro e_k; ext r
      unfold ctError ctPhase
      dsimp only
      generalize (S₀.transpose.mulVec u_k) r = x
      generalize flattenKey S_gate k = b
      generalize e_k r = y
      calc
        (x + y + b) + x + b = (x + x) + (b + b) + y := by ring
        _ = y := by rw [f2_add_self, f2_add_self, zero_add, zero_add]
    have hhoeff := FinDist.hoeffding_berVec_ge (2 ^ a) hp.1 hp.2 hγ_nn
    refine ((FinDist.prob_mono _ fun e_k hnv => ?_).trans hhoeff).trans_eq ?_
    · unfold ValidCt at hnv
      rw [herr_eq e_k] at hnv
      have hlt : δ_mid * ((2 ^ a : ℕ) : ℝ) < (wt e_k : ℝ) := lt_of_not_ge hnv
      calc
        (p_bk + (δ_mid - p_bk)) * ((2 ^ a : ℕ) : ℝ)
          = δ_mid * ((2 ^ a : ℕ) : ℝ) := by ring
        _ ≤ (wt e_k : ℝ) := hlt.le
    · rw [hp_eq]
  calc
    (∑ k : Fin (2 ^ a * 2 ^ a),
        ((FinDist.unifType (Fin (2 ^ a) → F2)).bind fun u_k =>
          (FinDist.berVec (2 ^ a) p_bk hp.1 hp.2).map fun e_k =>
            (u_k, fun r => (S₀.transpose.mulVec u_k) r + e_k r + flattenKey S_gate k)).prob
          (fun ct => ¬ ValidCt δ_mid S₀ (flattenKey S_gate k) ct))
      ≤ ∑ _k : Fin (2 ^ a * 2 ^ a),
          Real.exp (-2 * (δ_mid - ermRate cfg.h_mask cfg.L_sum) ^ 2 * ((2 ^ a : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ => hper_k k
    _ = (((2 ^ a * 2 ^ a : ℕ) : ℝ)) *
          Real.exp (-2 * (δ_mid - ermRate cfg.h_mask cfg.L_sum) ^ 2 * ((2 ^ a : ℕ) : ℝ)) := by
          simp

/-- Single-gate evaluation failure bound for a FIXED `LevelEvk` satisfying `LevelEvkClosed`. -/
private lemma evalGateHom_of_closed {a n₀ w_prev : ℕ} (cfg : EncodingConfig a n₀)
    {δ_mid δ_inv epsRef epsXor epsNand maxU : ℝ}
    (hδ_inv0 : 0 ≤ δ_inv)
    (hepsRef : epsRef ≤ maxU) (hepsXor : epsXor ≤ maxU) (hepsNand : epsNand ≤ maxU)
    (hepsNand_nn : 0 ≤ epsNand) (_hmaxU_nn : 0 ≤ maxU)
    {S_in S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2}
    {evk : LevelEvk a n₀ cfg}
    (hClosed : LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand S_in S_mid S_out evk)
    {prevVals : Fin w_prev → F2} {prevCts : Fin w_prev → Ct (2 ^ a) (2 ^ a)}
    (hprev : ∀ i : Fin w_prev, ValidCt δ_inv S_in (prevVals i) (prevCts i))
    (op : GateOp w_prev) :
    (evalGateHom cfg evk prevCts op).prob
      (fun ct' => ¬ ValidCt δ_inv S_out (LayeredCircuit.evalGate prevVals op) ct') ≤
      3 * maxU := by
  cases op with
  | pass i =>
      dsimp only [evalGateHom, LayeredCircuit.evalGate]
      have hz : ValidCt δ_inv S_in 0 (zeroCt (2 ^ a) (2 ^ a)) := validCt_zeroCt hδ_inv0 S_in
      have h1 := hClosed.2.1 (prevVals i) 0 (prevCts i) (zeroCt (2 ^ a) (2 ^ a)) (hprev i) hz
      rw [add_zero] at h1
      linarith
  | xorGate i₀ i₁ =>
      dsimp only [evalGateHom, LayeredCircuit.evalGate]
      have h1 := hClosed.2.1 (prevVals i₀) (prevVals i₁) (prevCts i₀) (prevCts i₁)
        (hprev i₀) (hprev i₁)
      linarith
  | nandGate i₀ i₁ =>
      dsimp only [evalGateHom, LayeredCircuit.evalGate]
      have h1 := evalNAND_of_closed cfg hepsNand_nn hClosed.1 hClosed.2.2
        (hprev i₀) (hprev i₁)
      linarith

/-- Full layered-circuit evaluation failure bound for FIXED `lvls : Fin L → LevelEvk` satisfying
`LevelEvkClosed` at every level (`3 * |C| * maxU`). -/
lemma evalLayersHom_of_closed {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    {δ_mid δ_inv epsRef epsXor epsNand maxU : ℝ}
    (hδ_inv0 : 0 ≤ δ_inv)
    (hepsRef : epsRef ≤ maxU) (hepsXor : epsXor ≤ maxU) (hepsNand : epsNand ≤ maxU)
    (hepsNand_nn : 0 ≤ epsNand) (_hmaxU_nn : 0 ≤ maxU)
    (S_lvl : Fin (L + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (S_mid : Fin L → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (lvls : Fin L → LevelEvk a n₀ cfg)
    (hClosed : ∀ τ : Fin L, LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand
      (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (lvls τ))
    (C : LayeredCircuit μ L)
    (b : Fin μ → F2) (cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a))
    (hcts₀ : ∀ i : Fin μ, ValidCt δ_inv (S_lvl 0) (b i) (cts₀ i)) :
    (evalLayersHom cfg lvls C cts₀ (Fin.last L)).prob
      (fun finalLayer => ¬ ValidCt δ_inv (S_lvl (Fin.last L)) (C.eval b) (finalLayer C.outWire)) ≤
      3 * (C.size : ℝ) * maxU := by
  have hind : ∀ (t : ℕ) (ht : t ≤ L),
      (evalLayersHom cfg lvls C cts₀ ⟨t, Nat.lt_succ_of_le ht⟩).prob
        (fun layerCts =>
          ¬ ∀ w : Fin (C.width ⟨t, Nat.lt_succ_of_le ht⟩),
              ValidCt δ_inv (S_lvl ⟨t, Nat.lt_succ_of_le ht⟩)
                (C.layerVals b ⟨t, Nat.lt_succ_of_le ht⟩ w) (layerCts w)) ≤
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < t),
        3 * (C.width τ.succ : ℝ) * maxU := by
    intro t
    induction t with
    | zero =>
        intro _
        have hemp : Finset.univ.filter (fun τ : Fin L => τ.1 < 0) = ∅ := by ext τ; simp
        rw [hemp, Finset.sum_empty]
        simp only [evalLayersHom, LayeredCircuit.layerVals]
        rw [prob_pure_eq]
        exact le_of_eq (if_neg (not_not.mpr fun w => hcts₀ _))
    | succ t ih =>
        intro htL
        let τ_cur : Fin L := ⟨t, htL⟩
        simp only [evalLayersHom]
        rw [FinDist.prob_bind]
        let ValidPrev : (Fin (C.width ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩) →
            Ct (2 ^ a) (2 ^ a)) → Prop :=
          fun prev => ∀ w, ValidCt δ_inv (S_lvl ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩)
            (C.layerVals b ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩ w) (prev w)
        have hstep : ∀ prev,
            (FinDist.piFin fun j => evalGateHom cfg (lvls τ_cur) prev (C.gates τ_cur j)).prob
              (fun nextCts =>
                ¬ ∀ w : Fin (C.width ⟨t + 1, Nat.lt_succ_of_le htL⟩),
                    ValidCt δ_inv (S_lvl ⟨t + 1, Nat.lt_succ_of_le htL⟩)
                      (C.layerVals b ⟨t + 1, Nat.lt_succ_of_le htL⟩ w) (nextCts w)) ≤
            (if ¬ ValidPrev prev then (1 : ℝ) else 0) + 3 * (C.width τ_cur.succ : ℝ) * maxU := by
          intro prev
          by_cases hvp : ValidPrev prev
          · rw [if_neg (not_not.mpr hvp), zero_add]
            simp only [LayeredCircuit.layerVals]
            refine (piFin_prob_not_forall_le _ _).trans ?_
            calc
              (∑ j : Fin (C.width τ_cur.succ),
                  (evalGateHom cfg (lvls τ_cur) prev (C.gates τ_cur j)).prob
                    (fun ct' => ¬ ValidCt δ_inv (S_lvl τ_cur.succ)
                      (LayeredCircuit.evalGate
                        (C.layerVals b ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩)
                        (C.gates τ_cur j)) ct'))
                ≤ ∑ _j : Fin (C.width τ_cur.succ), (3 * maxU) :=
                    Finset.sum_le_sum fun j _ =>
                      evalGateHom_of_closed cfg hδ_inv0 hepsRef hepsXor hepsNand
                        hepsNand_nn _hmaxU_nn (hClosed τ_cur) hvp (C.gates τ_cur j)
              _ = 3 * (C.width τ_cur.succ : ℝ) * maxU := by simp; ring
          · rw [if_pos hvp]
            have h3 : 0 ≤ 3 * (C.width τ_cur.succ : ℝ) * maxU :=
              mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _hmaxU_nn
            refine (FinDist.prob_le_one _ _).trans ?_
            linarith
        have hfilt_succ :
            Finset.univ.filter (fun τ : Fin L => τ.1 < t + 1) =
            insert τ_cur (Finset.univ.filter (fun τ : Fin L => τ.1 < t)) := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            by_cases hEq : τ.1 = t
            · exact Or.inl (Fin.ext hEq)
            · exact Or.inr (by omega)
          · rintro (rfl | hlt)
            · exact Nat.lt_succ_self t
            · exact Nat.lt_succ_of_lt hlt
        have hnot_mem : τ_cur ∉ Finset.univ.filter (fun τ : Fin L => τ.1 < t) := by
          simp [τ_cur]
        calc
          (evalLayersHom cfg lvls C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩).expect _
            ≤ (evalLayersHom cfg lvls C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩).expect
                (fun prev => (if ¬ ValidPrev prev then (1 : ℝ) else 0) +
                  3 * (C.width τ_cur.succ : ℝ) * maxU) :=
                FinDist.expect_mono _ hstep
          _ = (evalLayersHom cfg lvls C cts₀ ⟨t, Nat.lt_succ_of_le (le_of_lt htL)⟩).prob
                (fun prev => ¬ ValidPrev prev) + 3 * (C.width τ_cur.succ : ℝ) * maxU := by
                rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
          _ ≤ (∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < t),
                3 * (C.width τ.succ : ℝ) * maxU) + 3 * (C.width τ_cur.succ : ℝ) * maxU :=
                add_le_add (ih (le_of_lt htL)) le_rfl
          _ = ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < t + 1),
                3 * (C.width τ.succ : ℝ) * maxU := by
                rw [hfilt_succ, Finset.sum_insert hnot_mem, add_comm]
  have hL := hind L le_rfl
  have hfilt_univ : Finset.univ.filter (fun τ : Fin L => τ.1 < L) = Finset.univ := by
    ext τ; simp
  rw [hfilt_univ] at hL
  have hsize_eq :
      (∑ τ : Fin L, 3 * (C.width τ.succ : ℝ) * maxU) = 3 * (C.size : ℝ) * maxU := by
    unfold LayeredCircuit.size
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hsize_eq] at hL
  refine (FinDist.prob_mono _ fun finalLayer hnv hall => ?_).trans hL
  exact hnv (hall C.outWire)

/-! ### Adaptive Multi-Hop Evaluation Tree and Theorem 7.3 (`thm_univ_closure`) -/

/-- Adaptive multi-hop evaluation tree (`Theorem 7.3`, `security.tex`), maintaining
`m` evaluated ciphertexts in context and budgeted for `μ` honest fresh input conversions,
`t` circuit hops, and cumulative circuit size at most `S_tot`. Because each continuation
`next : CTEval → AdaptiveMultiHop ...` is an arbitrary function of the concrete ciphertexts
generated so far, every circuit `C_r`, its wire inputs, and every fresh plaintext bit `b` may
depend adaptively on `(pk, evk)` and all previous ciphertexts. -/
inductive AdaptiveMultiHop (CTEval : Type) : ℕ → ℕ → ℕ → ℕ → Type
  | done {m μ t S_tot : ℕ} : AdaptiveMultiHop CTEval m μ t S_tot
  | encStep {m μ t S_tot : ℕ}
      (b : F2)
      (next : CTEval → AdaptiveMultiHop CTEval (m + 1) μ t S_tot) :
      AdaptiveMultiHop CTEval m (μ + 1) t S_tot
  | hopStep {m μ t arity L S_step S_rem : ℕ}
      (C : LayeredCircuit arity L)
      (hSize : C.size ≤ S_step)
      (sel : Fin arity → Fin m)
      (next : CTEval → AdaptiveMultiHop CTEval (m + 1) μ t S_rem) :
      AdaptiveMultiHop CTEval m μ (t + 1) (S_step + S_rem)

/-- Execute an `AdaptiveMultiHop` program, returning `true` iff EVERY ciphertext produced across
all hops (and converted fresh inputs) decrypts to its exact ground-truth plaintext bit. -/
def execAdaptiveMultiHop {CTEval : Type}
    (encConv : F2 → FinDist CTEval)
    (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CTEval) → FinDist CTEval)
    (dec : CTEval → F2) :
    ∀ {m μ t S_tot : ℕ},
      (Fin m → CTEval) → (Fin m → F2) →
      AdaptiveMultiHop CTEval m μ t S_tot → FinDist Bool
  | _m, _, _, _, ctxCt, ctxBit, .done =>
      FinDist.pure (decide (∀ i, dec (ctxCt i) = ctxBit i))
  | _m, _, _, _, ctxCt, ctxBit, .encStep b next =>
      (encConv b).bind fun ct =>
        execAdaptiveMultiHop encConv (@evalH) dec
          (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b) (next ct)
  | _m, _, _, _, ctxCt, ctxBit, .hopStep C _hSize sel next =>
      let inCts := fun i => ctxCt (sel i)
      let b_out := C.eval (fun i => ctxBit (sel i))
      (evalH C inCts).bind fun ct =>
        execAdaptiveMultiHop encConv (@evalH) dec
          (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b_out) (next ct)

/-- An honest input commits to one conversion. The strategy sees the raw ciphertext
and its conversion and can use both to choose every subsequent action. Only the
converted ciphertext becomes a circuit input. All three budgets are upper bounds. A strategy may stop early. -/
inductive ObservedMultiHop (Raw CT : Type) : ℕ → ℕ → ℕ → ℕ → Type
  | done {m μ t S : ℕ} : ObservedMultiHop Raw CT m μ t S
  | encStep {m μ t S : ℕ} (b : F2)
      (next : Raw → CT → ObservedMultiHop Raw CT (m+1) μ t S) :
      ObservedMultiHop Raw CT m (μ+1) t S
  | hopStep {m μ t arity L S_step S_rem : ℕ}
      (C : LayeredCircuit arity L) (hSize : C.size ≤ S_step)
      (sel : Fin arity → Fin m)
      (next : CT → ObservedMultiHop Raw CT (m+1) μ t S_rem) :
      ObservedMultiHop Raw CT m μ (t+1) (S_step + S_rem)

/-- Joint law of a raw sample and its single conversion. -/
def observeInput {Raw CT : Type} (enc : F2 → FinDist Raw)
    (conv : Raw → FinDist CT) (b : F2) : FinDist (Raw × CT) :=
  (enc b).bind fun raw => (conv raw).map fun ct => (raw, ct)

def execObservedMultiHop {Raw CTEval : Type}
    (enc : F2 → FinDist Raw) (conv : Raw → FinDist CTEval)
    (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CTEval) → FinDist CTEval)
    (dec : CTEval → F2) :
    ∀ {m μ t S_tot : ℕ},
      (Fin m → CTEval) → (Fin m → F2) →
      ObservedMultiHop Raw CTEval m μ t S_tot → FinDist Bool
  | _m, _, _, _, ctxCt, ctxBit, .done =>
      FinDist.pure (decide (∀ i, dec (ctxCt i) = ctxBit i))
  | _m, _, _, _, ctxCt, ctxBit, .encStep b next =>
      (observeInput enc conv b).bind fun ⟨raw, ct⟩ =>
        execObservedMultiHop enc conv (@evalH) dec
          (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b) (next raw ct)
  | _m, _, _, _, ctxCt, ctxBit, .hopStep C _hSize sel next =>
      let inCts := fun i => ctxCt (sel i)
      let b_out := C.eval (fun i => ctxBit (sel i))
      (evalH C inCts).bind fun ct =>
        execObservedMultiHop enc conv (@evalH) dec
          (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b_out) (next ct)

/-- The post-conversion experiment embeds by ignoring the additional observation. -/
def AdaptiveMultiHop.ignoreRaw {Raw CT : Type} :
    ∀ {m μ t S : ℕ}, AdaptiveMultiHop CT m μ t S → ObservedMultiHop Raw CT m μ t S
  | _, _, _, _, .done => .done
  | _, _, _, _, .encStep b next => .encStep b (fun _ ct => (next ct).ignoreRaw)
  | _, _, _, _, .hopStep C hs sel next => .hopStep C hs sel (fun ct => (next ct).ignoreRaw)

lemma exec_ignoreRaw {Raw CT : Type} (enc : F2 → FinDist Raw) (conv : Raw → FinDist CT)
    (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CT) → FinDist CT)
    (dec : CT → F2) {m μ t S : ℕ} (p : AdaptiveMultiHop CT m μ t S)
    (xs : Fin m → CT) (bits : Fin m → F2) :
    execObservedMultiHop enc conv (@evalH) dec xs bits p.ignoreRaw =
      execAdaptiveMultiHop (fun b => (enc b).bind conv) (@evalH) dec xs bits p := by
  induction p with
  | done => rfl
  | encStep b next ih =>
    simp only [AdaptiveMultiHop.ignoreRaw, execObservedMultiHop, execAdaptiveMultiHop,
      observeInput, finDist_bind_assoc, finDist_map_bind, ih]
  | hopStep C hs sel next ih =>
    simp only [AdaptiveMultiHop.ignoreRaw, execObservedMultiHop, execAdaptiveMultiHop, ih]

/-- Generic adaptive multi-hop failure bound conditioned on a fixed good evaluation key. -/
private lemma adaptiveMultiHop_of_stepBounds {Raw CTEval : Type}
    (Val : F2 → CTEval → Prop)
    (enc : F2 → FinDist Raw) (conv : Raw → FinDist CTEval)
    (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CTEval) → FinDist CTEval)
    (dec : CTEval → F2)
    (hValDec : ∀ b ct, Val b ct → dec ct = b)
    {B_in A_gate B_hop : ℝ}
    (hBin_nn : 0 ≤ B_in) (hAgate_nn : 0 ≤ A_gate) (hBhop_nn : 0 ≤ B_hop)
    (hEncStep : ∀ b : F2, ((enc b).bind conv).prob (fun ct => ¬ Val b ct) ≤ B_in)
    (hHopStep : ∀ {arity L S_step : ℕ} (C : LayeredCircuit arity L), C.size ≤ S_step →
      ∀ (inBits : Fin arity → F2) (inCts : Fin arity → CTEval),
        (∀ i, Val (inBits i) (inCts i)) →
        (evalH C inCts).prob (fun ct => ¬ Val (C.eval inBits) ct) ≤
          A_gate * (S_step : ℝ) + B_hop) :
    ∀ {m μ t S_tot : ℕ}
      (prog : ObservedMultiHop Raw CTEval m μ t S_tot)
      (ctxCt : Fin m → CTEval) (ctxBit : Fin m → F2),
      (∀ j : Fin m, Val (ctxBit j) (ctxCt j)) →
      (execObservedMultiHop enc conv (@evalH) dec ctxCt ctxBit prog).prob
        (fun ok => ok = false) ≤
        (μ : ℝ) * B_in + A_gate * (S_tot : ℝ) + (t : ℝ) * B_hop := by
  intro m μ t S_tot prog
  induction prog with
  | @done m μ t S =>
      intro ctxCt ctxBit hctx
      simp only [execObservedMultiHop]
      rw [prob_pure_eq]
      have hok : decide (∀ i : Fin m, dec (ctxCt i) = ctxBit i) = true :=
        decide_eq_true (fun i => hValDec (ctxBit i) (ctxCt i) (hctx i))
      simp only [hok, Bool.true_eq_false, if_false]
      positivity
  | @encStep m μ t S_tot b next ih =>
      intro ctxCt ctxBit hctx
      simp only [execObservedMultiHop]
      rw [FinDist.prob_bind]
      let remBnd := (μ : ℝ) * B_in + A_gate * (S_tot : ℝ) + (t : ℝ) * B_hop
      have hrem_nn : 0 ≤ remBnd := by positivity
      have hcond : ∀ pair : Raw × CTEval,
          (execObservedMultiHop enc conv (@evalH) dec
            (Fin.snoc ctxCt pair.2) (Fin.snoc ctxBit b) (next pair.1 pair.2)).prob (fun ok => ok = false) ≤
          (if ¬ Val b pair.2 then (1 : ℝ) else 0) + remBnd := by
        rintro ⟨raw, ct⟩
        dsimp only
        by_cases hv : Val b ct
        · rw [if_neg (not_not.mpr hv), zero_add]
          refine ih raw ct (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b) ?_
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [hv]
          · intro j₀; simp [hctx j₀]
        · rw [if_pos hv]
          have h1 := FinDist.prob_le_one
            (execObservedMultiHop enc conv (@evalH) dec
              (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b) (next raw ct))
            (fun ok => ok = false)
          linarith
      calc
        (observeInput enc conv b).expect _
          ≤ (observeInput enc conv b).expect (fun ct => (if ¬ Val b ct.2 then (1 : ℝ) else 0) + remBnd) :=
              FinDist.expect_mono _ hcond
        _ = ((enc b).bind conv).prob (fun ct => ¬ Val b ct) + remBnd := by
              rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
              unfold observeInput FinDist.prob
              simp only [FinDist.expect_bind, FinDist.expect_map]
        _ ≤ B_in + remBnd := add_le_add (hEncStep b) le_rfl
        _ = ((μ + 1 : ℕ) : ℝ) * B_in + A_gate * (S_tot : ℝ) + (t : ℝ) * B_hop := by
              dsimp [remBnd]; push_cast; ring
  | @hopStep m μ t arity L S_step S_rem C hSize sel next ih =>
      intro ctxCt ctxBit hctx
      simp only [execObservedMultiHop]
      rw [FinDist.prob_bind]
      let inCts := fun i => ctxCt (sel i)
      let inBits := fun i => ctxBit (sel i)
      let b_out := C.eval inBits
      let remBnd := (μ : ℝ) * B_in + A_gate * (S_rem : ℝ) + (t : ℝ) * B_hop
      have hrem_nn : 0 ≤ remBnd := by positivity
      have hcond : ∀ ct : CTEval,
          (execObservedMultiHop enc conv (@evalH) dec
            (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b_out) (next ct)).prob (fun ok => ok = false) ≤
          (if ¬ Val b_out ct then (1 : ℝ) else 0) + remBnd := by
        intro ct
        by_cases hv : Val b_out ct
        · rw [if_neg (not_not.mpr hv), zero_add]
          refine ih ct (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b_out) ?_
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [hv]
          · intro j₀; simp [hctx j₀]
        · rw [if_pos hv]
          have h1 := FinDist.prob_le_one
            (execObservedMultiHop enc conv (@evalH) dec
              (Fin.snoc ctxCt ct) (Fin.snoc ctxBit b_out) (next ct))
            (fun ok => ok = false)
          linarith
      have hhop := hHopStep C hSize inBits inCts (fun i => hctx (sel i))
      calc
        (evalH C inCts).expect _
          ≤ (evalH C inCts).expect (fun ct => (if ¬ Val b_out ct then (1 : ℝ) else 0) + remBnd) :=
              FinDist.expect_mono _ hcond
        _ = (evalH C inCts).prob (fun ct => ¬ Val b_out ct) + remBnd := by
              rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
        _ ≤ (A_gate * (S_step : ℝ) + B_hop) + remBnd := add_le_add hhop le_rfl
        _ = (μ : ℝ) * B_in + A_gate * ((S_step + S_rem : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ) * B_hop := by
              dsimp [remBnd]; push_cast; ring

/-- Good projected key-generation event for `SchemeFHE` (`N_key = 6`, `S_⋆ = S_1 = sk.2`). -/
def CyclicKeyGood {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps_in epsRef epsXor epsNand : ℝ)
    (q : PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a)) : Prop :=
  ∃ S₂ S_mid₁ S_mid₂ : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2,
    FreshInClosed cfg hn₀ δ_mid eps_in q.1 q.2.2.2 q.2.1.K_in ∧
    LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand q.2.2.2 S_mid₁ S₂ q.2.1.evk₁ ∧
    LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand S₂ S_mid₂ q.2.2.2 q.2.1.evk₂

/-- Good projected key-generation event for `SchemeBoot`
(`N_key = 3 (L_boot(n) + 1)`, `S_⋆ = S_0`, plus `bk` validity). -/
def BootKeyGood {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps_in epsRef epsXor epsNand : ℝ)
    (q : PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a)) : Prop :=
  let L_tot := bootDepth a + 1
  ∃ (S_lvl : Fin (L_tot + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (S_mid : Fin L_tot → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2),
    q.2.2.2 = S_lvl ⟨bootDepth a, Nat.lt_succ_of_le (Nat.le_succ _)⟩ ∧
    FreshInClosed cfg hn₀ δ_mid eps_in q.1 (S_lvl 0) q.2.1.K_in ∧
    (∀ τ : Fin L_tot, LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand
      (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (q.2.1.levels τ)) ∧
    BootKeyValid δ_mid (S_lvl 0) (S_lvl (Fin.last L_tot)) q.2.1.bk

/-- Key generation with the sampled internal matrices retained alongside the returned tuple. -/
abbrev CyclicTranscript {a n₀ : ℕ} (cfg : EncodingConfig a n₀) :=
  let n := 2 ^ a
  (PubKey n₀ n × CyclicFHEEvk a n₀ cfg × FullSecKey n₀ n) ×
    Matrix (Fin n) (Fin n) F2 × Matrix (Fin n) (Fin n) F2 × Matrix (Fin n) (Fin n) F2

abbrev cyclicTranscript {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    FinDist (CyclicTranscript cfg) :=
  cyclicFHEKeyGenTranscript hn₀ cfg

theorem cyclicTranscript_fst {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    (cyclicTranscript hn₀ cfg).map Prod.fst = cyclicFHEKeyGen hn₀ cfg :=
  cyclicFHEKeyGenTranscript_forget hn₀ cfg

/-- Key generation with the sampled internal matrices retained alongside the returned tuple. -/
abbrev BootTranscript {a n₀ : ℕ} (cfg : EncodingConfig a n₀) :=
  let n := 2 ^ a
  (PubKey n₀ n × BootFHEEvk a n₀ cfg × FullSecKey n₀ n) ×
    (Fin (bootDepth a + 1 + 1) → Matrix (Fin n) (Fin n) F2) × (Fin (bootDepth a + 1) → Matrix (Fin n) (Fin n) F2)

abbrev bootTranscript {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    FinDist (BootTranscript cfg) :=
  bootFHEKeyGenTranscript hn₀ cfg

theorem bootTranscript_fst {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    (bootTranscript hn₀ cfg).map Prod.fst = bootFHEKeyGen hn₀ cfg :=
  bootFHEKeyGenTranscript_forget hn₀ cfg

/-- Key generation with the sampled internal matrices retained alongside the returned tuple. -/
abbrev LeveledTranscript {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (L : ℕ) :=
  let n := 2 ^ a
  (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ n) ×
    (Fin (L+1) → Matrix (Fin n) (Fin n) F2) × (Fin L → Matrix (Fin n) (Fin n) F2)

abbrev leveledTranscript {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ) :
    FinDist (LeveledTranscript cfg L) :=
  leveledKeyGenTranscript hn₀ cfg L

theorem leveledTranscript_fst {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ) :
    (leveledTranscript hn₀ cfg L).map Prod.fst = leveledKeyGen hn₀ cfg L :=
  leveledKeyGenTranscript_forget hn₀ cfg L

/-- The event is tested against the matrices in this draw of key generation. -/
def CyclicTranscriptGood {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps_in epsRef epsXor epsNand : ℝ)
    (q : PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a))
    (S₂ S_mid₁ S_mid₂ : InternalMatrix a) : Prop :=
    FreshInClosed cfg hn₀ δ_mid eps_in q.1 q.2.2.2 q.2.1.K_in ∧
    LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand q.2.2.2 S_mid₁ S₂ q.2.1.evk₁ ∧
    LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand S₂ S_mid₂ q.2.2.2 q.2.1.evk₂

def BootTranscriptGood {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps_in epsRef epsXor epsNand : ℝ)
    (q : PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a))
    (S_lvl : Fin (bootDepth a + 1 + 1) → InternalMatrix a)
    (S_mid : Fin (bootDepth a + 1) → InternalMatrix a) : Prop :=
    let L_tot := bootDepth a + 1
    q.2.2.2 = S_lvl ⟨bootDepth a, Nat.lt_succ_of_le (Nat.le_succ _)⟩ ∧
    FreshInClosed cfg hn₀ δ_mid eps_in q.1 (S_lvl 0) q.2.1.K_in ∧
    (∀ τ : Fin L_tot, LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand
      (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (q.2.1.levels τ)) ∧
    BootKeyValid δ_mid (S_lvl 0) (S_lvl (Fin.last L_tot)) q.2.1.bk

def LeveledTranscriptGood {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps_in epsRef epsXor epsNand : ℝ)
    (q : PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a))
    (S_lvl : Fin (L + 1) → InternalMatrix a)
    (S_mid : Fin L → InternalMatrix a) : Prop :=
    q.2.2.2 = S_lvl (Fin.last L) ∧
    FreshInClosed cfg hn₀ δ_mid eps_in q.1 (S_lvl 0) q.2.1.K_in ∧
    ∀ τ : Fin L, LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand
      (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (q.2.1.levels τ)

private lemma prob_not_project_of_transcript {α β : Type} {d : FinDist (α × β)}
    {d' : FinDist α} (proj : d.map Prod.fst = d') {P : α → Prop} {Q : α × β → Prop}
    {e : ℝ} (h : d.prob (fun g => ¬ Q g) ≤ e) (imp : ∀ g, Q g → P g.1) :
    d'.prob (fun q => ¬ P q) ≤ e := by
  rw [← proj, FinDist.prob_map]
  exact (FinDist.prob_mono _ fun g hn hg => hn (imp g hg)).trans h

private lemma cyclicGood_of_transcript {a n₀ : ℕ} {hn₀ : 1 ≤ n₀} {cfg : EncodingConfig a n₀}
    {δ_mid δ_inv eps_in epsRef epsXor epsNand e : ℝ}
    (h : (cyclicTranscript hn₀ cfg).prob
      (fun g => ¬ CyclicTranscriptGood hn₀ cfg δ_mid δ_inv eps_in epsRef epsXor epsNand g.1 g.2.1 g.2.2.1 g.2.2.2) ≤ e) :
    (cyclicFHEKeyGen hn₀ cfg).prob
      (fun q => ¬ CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in epsRef epsXor epsNand q) ≤ e :=
  prob_not_project_of_transcript (cyclicTranscript_fst hn₀ cfg) h fun g hg => ⟨g.2.1, g.2.2.1, g.2.2.2, hg⟩

private lemma bootGood_of_transcript {a n₀ : ℕ} {hn₀ : 1 ≤ n₀} {cfg : EncodingConfig a n₀}
    {δ_mid δ_inv eps_in epsRef epsXor epsNand e : ℝ}
    (h : (bootTranscript hn₀ cfg).prob
      (fun g => ¬ BootTranscriptGood hn₀ cfg δ_mid δ_inv eps_in epsRef epsXor epsNand g.1 g.2.1 g.2.2) ≤ e) :
    (bootFHEKeyGen hn₀ cfg).prob
      (fun q => ¬ BootKeyGood hn₀ cfg δ_mid δ_inv eps_in epsRef epsXor epsNand q) ≤ e :=
  prob_not_project_of_transcript (bootTranscript_fst hn₀ cfg) h fun g hg => ⟨g.2.1, g.2.2, hg⟩

/-- Theorem 7.3 with an explicit fresh tail. The bad-key events use the complete
setup draws. Both joint experiments run the original algorithms on the returned
keys and allow dependence on raw and converted ciphertexts. -/
def UniversalClosure {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (s_op : TableOp → ℕ) (κ : ℕ) (errFresh : ℝ) : Prop :=
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    let maxUniv := maxUnivTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    -- (1) Item 1: Typed internal table closure + composite EvalNAND bound:
    (∀ S_in S_out : Matrix (Fin n) (Fin n) F2,
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_ref S_in)).prob
        (fun K_ref => ¬ RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_out K_ref) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) ∧
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_xor S_in)).prob
        (fun K_xor => ¬ XorTableClosed cfg δ_inv (epsOp .xor) S_in S_out K_xor) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) ∧
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_nand S_in)).prob
        (fun K_nand => ¬ NandTableClosed cfg δ_mid δ_inv (epsOp .nand) S_in S_out K_nand) ≤
        (2 : ℝ) ^ (-(κ : ℝ))) ∧
    (∀ (S_in S_mid S_out : Matrix (Fin n) (Fin n) F2)
       (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (n + n + cfg.r_maj) n)
       (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar) ((n + n) + (n + n) + cfg.r_nand) n),
      RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_mid K_ref →
      NandTableClosed cfg δ_mid δ_inv (epsOp .nand) S_mid S_out K_nand →
      ∀ (b₀ b₁ : F2) (ct₀ ct₁ : Ct n n),
        ValidCt δ_inv S_in b₀ ct₀ → ValidCt δ_inv S_in b₁ ct₁ →
        (evalNAND cfg K_ref K_nand ct₀ ct₁).prob
          (fun ct' => ¬ ValidCt δ_inv S_out (1 + b₀ * b₁) ct') ≤
          2 * epsOp .ref + epsOp .nand) ∧
    -- (2) Item 2: Honest fresh-input conversion bound:
    (∀ S_star : Matrix (Fin n) (Fin n) F2,
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_star (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
        (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S_star q.2) ≤
        (2 : ℝ) ^ (-(κ : ℝ))) ∧
    -- (3) `SchemeFHE` transcript event + adaptive multi-hop correctness:
    ((cyclicTranscript hn₀ cfg).prob
      (fun q => ¬ CyclicTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2.1 q.2.2.2) ≤
      (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) ∧
     ∀ {μ t C_tot : ℕ}
       (strategy : PubKey n₀ n → CyclicFHEEvk a n₀ cfg →
         ObservedMultiHop (Ct n₀ n) (Ct n n) 0 μ t C_tot),
       ((cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, sk⟩ =>
         execObservedMultiHop
           (encDist hn₀ pk) (evalRef cfg evk.K_in)
           (fun C inCts => cyclicEvalHop cfg evk C inCts)
           (decWithKey sk.2)
           Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
         (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) + (μ : ℝ) * eps_in +
           ((4 * C_tot + t : ℕ) : ℝ) * maxUniv) ∧
    -- (4) `SchemeBoot` transcript event + adaptive multi-hop correctness:
    (∀ (ha : 1 ≤ a) (_hp_le : p ≤ δ_mid),
      (bootTranscript hn₀ cfg).prob
        (fun q => ¬ BootTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2) ≤
        ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
          (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) ∧
      ∀ {μ t C_tot : ℕ}
        (strategy : PubKey n₀ n → BootFHEEvk a n₀ cfg →
          ObservedMultiHop (Ct n₀ n) (Ct n n) 0 μ t C_tot),
        ((bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, sk⟩ =>
          execObservedMultiHop
            (encDist hn₀ pk) (bootInConvert cfg evk)
            (fun C inCts => bootEvalHop ha cfg evk C inCts)
            (decWithKey sk.2)
            Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
          ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
            (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) +
            (μ : ℝ) * eps_in +
            ((3 * (maxDecCircuitSize a ha + 1) * C_tot + μ * bootDepth a : ℕ) : ℝ) * maxUniv)

/-- Simultaneous closure on the actual leveled transcript, including the entry key. -/
theorem UniversalClosure.leveled {a n₀ L : ℕ} {hn₀ : 1 ≤ n₀}
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv errFresh : ℝ}
    {spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv}
    {s_op : TableOp → ℕ} {κ : ℕ} (huniv : UniversalClosure hn₀ spec s_op κ errFresh) :
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    (leveledTranscript hn₀ cfg L).prob
      (fun q => ¬ LeveledTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2) ≤
      ((3 * L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
  dsimp only
  let n : ℕ := 2 ^ a
  let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
  let p := ermRate cfg.h_mask cfg.L_sum
  let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
  let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
  let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
  have h1 := huniv.1
  have h2 := huniv.2.2.1
  have h2neg_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(κ : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hlvl_one : ∀ (S_in S_mid S_out : Matrix (Fin n) (Fin n) F2),
      ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_xor S_in)).bind fun K_xor =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_mid (cfg.F_ref S_in)).bind fun K_ref =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S_out (cfg.F_nand S_mid)).map fun K_nand =>
            ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).prob
        (fun evk => ¬ LevelEvkClosed cfg δ_mid δ_inv
          (epsOp .ref) (epsOp .xor) (epsOp .nand) S_in S_mid S_out evk) ≤
      3 * (2 : ℝ) ^ (-(κ : ℝ)) := by
    intro S_in S_mid S_out
    apply le_trans
    · apply prob_bind_le_prob_not_add
        (fun K_xor => XorTableClosed cfg δ_inv (epsOp .xor) S_in S_out K_xor)
        (2 * (2 : ℝ) ^ (-(κ : ℝ))) (by linarith)
      intro K_xor hXor
      apply le_trans
      · apply prob_bind_le_prob_not_add
          (fun K_ref => RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_mid K_ref)
          ((2 : ℝ) ^ (-(κ : ℝ))) h2neg_nn
        intro K_ref hRef
        rw [FinDist.prob_map]
        refine (FinDist.prob_mono _ fun K_nand hnot hNand =>
          hnot ⟨hRef, hXor, hNand⟩).trans (h1 S_mid S_out).2.2
      · linarith [(h1 S_in S_mid).1]
    · linarith [(h1 S_in S_out).2.1]
  unfold leveledTranscript leveledKeyGenTranscript
  have hreord :
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (FinDist.unifType (Fin (L + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
        (FinDist.unifType (Fin L → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
        (FinDist.piFin fun τ : Fin L =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
            ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).map
          fun lvls =>
            ((pk, ({ K_in := K_in, levels := lvls } : FullLeveledEvk a n₀ cfg L),
             (S_init, S_lvl (Fin.last L))), S_lvl, S_mid)) =
      ((FinDist.unifType (Fin (L + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
        (FinDist.unifType (Fin L → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
        (((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).bind
          fun ⟨pk, S_init, K_in⟩ =>
          (FinDist.piFin fun τ : Fin L =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
              ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).map
            fun lvls =>
              ((pk, ({ K_in := K_in, levels := lvls } : FullLeveledEvk a n₀ cfg L),
               (S_init, S_lvl (Fin.last L))), S_lvl, S_mid))) := by
    rw [finDist_bind_comm]
    refine congrArg (FinDist.bind _) (funext fun S_lvl => ?_)
    rw [finDist_bind_comm]
    refine congrArg (FinDist.bind _) (funext fun S_mid => ?_)
    simp only [finDist_bind_assoc]
    refine congrArg (FinDist.bind _) (funext fun ⟨pk, S_init⟩ => ?_)
    simp only [finDist_map_bind]
  change _ ≤ _
  rw [hreord, FinDist.prob_bind]
  refine (FinDist.expect_mono _ fun S_lvl => ?_).trans (by rw [FinDist.expect_const])
  rw [FinDist.prob_bind]
  refine (FinDist.expect_mono _ fun S_mid => ?_).trans (by rw [FinDist.expect_const])
  have hprob_in :
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).prob
        (fun t => ¬ FreshInClosed cfg hn₀ δ_mid eps_in t.1 (S_lvl 0) t.2.2) ≤
      (2 : ℝ) ^ (-(κ : ℝ)) := by
    have heq :
        ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).prob
          (fun t => ¬ FreshInClosed cfg hn₀ δ_mid eps_in t.1 (S_lvl 0) t.2.2) =
        ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
          (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 (S_lvl 0) q.2) := by
      unfold FinDist.prob
      simp only [FinDist.expect_bind, FinDist.expect_map]
    rw [heq]; exact h2 (S_lvl 0)
  have hlvls :
      (FinDist.piFin fun τ : Fin L =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
          ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).prob
        (fun lvls => ¬ ∀ τ : Fin L, LevelEvkClosed cfg δ_mid δ_inv
          (epsOp .ref) (epsOp .xor) (epsOp .nand)
          (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (lvls τ)) ≤
      ((3 * L : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
    refine (piFin_prob_not_forall_le _ _).trans ?_
    calc
      (∑ τ : Fin L, _)
        ≤ ∑ _τ : Fin L, (3 * (2 : ℝ) ^ (-(κ : ℝ))) :=
            Finset.sum_le_sum fun τ _ => hlvl_one _ _ _
      _ = ((3 * L : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by simp; ring
  apply le_trans
  · apply prob_bind_le_prob_not_add
      (fun t => FreshInClosed cfg hn₀ δ_mid eps_in t.1 (S_lvl 0) t.2.2)
      (((3 * L : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)))
      (mul_nonneg (Nat.cast_nonneg _) h2neg_nn)
    rintro ⟨pk, S_init, K_in⟩ hIn
    rw [FinDist.prob_map]
    refine (FinDist.prob_mono _ fun lvls hnot hall =>
      hnot ⟨rfl, hIn, hall⟩).trans hlvls
  · push_cast; linarith [hprob_in]

theorem thm_univ_closure_of_fresh {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hmid : 0 ≤ δ_mid) {errFresh : ℝ} (herrFresh_pos : 0 < errFresh)
    (hfresh : FreshTail hn₀ (2 ^ a) δ_mid errFresh)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (_hκ : 1 ≤ κ) :
    UniversalClosure hn₀ spec s_op κ errFresh := by
  unfold UniversalClosure
  dsimp only
  have _ := hs_pos
  let n : ℕ := 2 ^ a
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hδ_mid0 : 0 ≤ δ_mid := hmid
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
  let p := ermRate cfg.h_mask cfg.L_sum
  let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
  let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
  let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
  let maxUniv := maxUnivTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
  have hepsRef_nn : 0 ≤ epsOp .ref :=
    univTableErr_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_fl T_ev κ .ref
  have hepsNand_nn : 0 ≤ epsOp .nand :=
    univTableErr_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_fl T_ev κ .nand
  have hepsRef_le : epsOp .ref ≤ maxUniv := le_max_left _ _
  have hepsXor_le : epsOp .xor ≤ maxUniv := (le_max_left _ _).trans (le_max_right _ _)
  have hepsNand_le : epsOp .nand ≤ maxUniv := (le_max_right _ _).trans (le_max_right _ _)
  have hmaxU_nn : 0 ≤ maxUniv := hepsRef_nn.trans hepsRef_le
  have heps_in_nn : 0 ≤ eps_in := by
    have herrRef_nn : 0 ≤ errRef := by
      unfold errRef gateLookupErr; dsimp only [tableOpDelta]
      have hp_o := tableOpRate_nonneg spec hδ_mid0 hδ_mid_le hδ_inv_lt .ref
      have hden : (0 : ℝ) < (((Nat.floor (δ_mid * (n : ℝ)) + 1).choose (s_op .ref) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl .ref)))
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_o _)) hden.le
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
  have h2neg_nn : 0 ≤ (2 : ℝ) ^ (-(κ : ℝ)) := Real.rpow_nonneg (by norm_num) _
  -- Prove `CyclicTranscriptGood` probability bound first (`(6 + 1) * 2^{-κ}`):
  have hCycGood :
      (cyclicTranscript hn₀ cfg).prob
        (fun q => ¬ CyclicTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2.1 q.2.2.2) ≤
      (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
    -- Reorder `S₁, S₂, S_mid₁, S_mid₂` outside `(pk, S_init)` in `cyclicTranscript`:
    unfold cyclicTranscript cyclicFHEKeyGenTranscript
    have hreord :
        ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S₁ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S₂ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid₁ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid₂ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₁ (cfg.F_in S_init)).bind fun K_in =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₂ (cfg.F_xor S₁)).bind fun K_xor₁ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S_mid₁ (cfg.F_ref S₁)).bind fun K_ref₁ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₂ (cfg.F_nand S_mid₁)).bind fun K_nand₁ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₁ (cfg.F_xor S₂)).bind fun K_xor₂ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S_mid₂ (cfg.F_ref S₂)).bind fun K_ref₂ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₁ (cfg.F_nand S_mid₂)).map fun K_nand₂ =>
            ((pk,
             ({ K_in := K_in
                evk₁ := { K_xor := K_xor₁, K_ref := K_ref₁, K_nand := K_nand₁ }
                evk₂ := { K_xor := K_xor₂, K_ref := K_ref₂, K_nand := K_nand₂ } } :
              CyclicFHEEvk a n₀ cfg),
             (S_init, S₁)), S₂, S_mid₁, S_mid₂)) =
        ((FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S₁ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S₂ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid₁ =>
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid₂ =>
          (((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₁ (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).bind
            fun ⟨pk, S_init, K_in⟩ =>
            (((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₂ (cfg.F_xor S₁)).bind fun K_xor₁ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S_mid₁ (cfg.F_ref S₁)).bind fun K_ref₁ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₂ (cfg.F_nand S_mid₁)).map fun K_nand₁ =>
                ({ K_xor := K_xor₁, K_ref := K_ref₁, K_nand := K_nand₁ } : LevelEvk a n₀ cfg)).bind
              fun evk₁ =>
              (((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  S₁ (cfg.F_xor S₂)).bind fun K_xor₂ =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  S_mid₂ (cfg.F_ref S₂)).bind fun K_ref₂ =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  S₁ (cfg.F_nand S_mid₂)).map fun K_nand₂ =>
                  ({ K_xor := K_xor₂, K_ref := K_ref₂, K_nand := K_nand₂ } : LevelEvk a n₀ cfg)).map
                fun evk₂ =>
                  ((pk, ({ K_in := K_in, evk₁ := evk₁, evk₂ := evk₂ } : CyclicFHEEvk a n₀ cfg),
                   (S_init, S₁)), S₂, S_mid₁, S_mid₂))))) := by
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun S₁ => ?_)
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun S₂ => ?_)
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun S_mid₁ => ?_)
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun S_mid₂ => ?_)
      simp only [finDist_bind_assoc]
      refine congrArg (FinDist.bind _) (funext fun ⟨pk, S_init⟩ => ?_)
      simp only [finDist_map_bind, finDist_bind_map, ← finDist_map_comp]
      rfl
    change _ ≤ _
    rw [hreord, FinDist.prob_bind]
    refine expect_le_const _ fun S₁ => ?_
    rw [FinDist.prob_bind]
    refine expect_le_const _ fun S₂ => ?_
    rw [FinDist.prob_bind]
    refine expect_le_const _ fun S_mid₁ => ?_
    rw [FinDist.prob_bind]
    refine expect_le_const _ fun S_mid₂ => ?_
    -- Now `S₁, S₂, S_mid₁, S_mid₂` are fixed; union-bound `(pk, S_init, K_in)` (`2^{-κ}`),
    -- `evk₁` (`3 * 2^{-κ}`), and `evk₂` (`3 * 2^{-κ}`):
    have hin := fresh_in_univ_closure_of_tail hn₀ spec hmid herrFresh_pos hfresh hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S₁
    have he1 := levelEvk_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S₁ S_mid₁ S₂
    have he2 := levelEvk_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S₂ S_mid₂ S₁
    have hprob_in :
        ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₁ (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).prob
          (fun t => ¬ FreshInClosed cfg hn₀ δ_mid eps_in t.1 S₁ t.2.2) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) := by
      have heq :
          ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₁ (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).prob
            (fun t => ¬ FreshInClosed cfg hn₀ δ_mid eps_in t.1 S₁ t.2.2) =
          ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₁ (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
            (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S₁ q.2) := by
        unfold FinDist.prob
        simp only [FinDist.expect_bind, FinDist.expect_map]
      rw [heq]; exact hin
    apply le_trans
    · apply prob_bind_le_prob_not_add
        (fun t => FreshInClosed cfg hn₀ δ_mid eps_in t.1 S₁ t.2.2)
        (6 * (2 : ℝ) ^ (-(κ : ℝ))) (by linarith)
      rintro ⟨pk, S_init, K_in⟩ hIn
      apply le_trans
      · apply prob_bind_le_prob_not_add
          (fun evk₁ => LevelEvkClosed cfg δ_mid δ_inv (epsOp .ref) (epsOp .xor) (epsOp .nand)
            S₁ S_mid₁ S₂ evk₁)
          (3 * (2 : ℝ) ^ (-(κ : ℝ))) (by linarith)
        intro evk₁ hE1
        rw [FinDist.prob_map]
        refine (FinDist.prob_mono _ fun evk₂ hnot => ?_).trans he2
        intro hE2; exact hnot ⟨hIn, hE1, hE2⟩
      · linarith [he1]
    · linarith [hprob_in]
  -- Prove `BootTranscriptGood` probability bound next:
  have hBootGood :
      ∀ (_ha : 1 ≤ a) (hp_le : p ≤ δ_mid),
        (bootTranscript hn₀ cfg).prob
          (fun q => ¬ BootTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
            (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2) ≤
        ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
          (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) := by
    intro _ha hp_le
    let L_tot := bootDepth a + 1
    unfold bootTranscript bootFHEKeyGenTranscript
    have hreord :
        ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
          (FinDist.unifType (Fin (L_tot + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
          (FinDist.unifType (Fin L_tot → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          (FinDist.piFin fun τ : Fin L_tot =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
              ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
            fun lvls =>
            (sampleBootKey cfg (S_lvl 0) (S_lvl (Fin.last L_tot))).map fun bk =>
              ((pk,
               ({ K_in := K_in, levels := lvls, bk := bk } : BootFHEEvk a n₀ cfg),
               (S_init, S_lvl ⟨bootDepth a, by dsimp [L_tot]; omega⟩)), S_lvl, S_mid)) =
        ((FinDist.unifType (Fin (L_tot + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
          (FinDist.unifType (Fin L_tot → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
          (((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).bind
            fun ⟨pk, S_init, K_in⟩ =>
            (FinDist.piFin fun τ : Fin L_tot =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
              fun lvls =>
              (sampleBootKey cfg (S_lvl 0) (S_lvl (Fin.last L_tot))).map fun bk =>
                ((pk,
                 ({ K_in := K_in, levels := lvls, bk := bk } : BootFHEEvk a n₀ cfg),
                 (S_init, S_lvl ⟨bootDepth a, by dsimp [L_tot]; omega⟩)), S_lvl, S_mid))) := by
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun S_lvl => ?_)
      rw [finDist_bind_comm]
      refine congrArg (FinDist.bind _) (funext fun S_mid => ?_)
      simp only [finDist_bind_assoc]
      refine congrArg (FinDist.bind _) (funext fun ⟨pk, S_init⟩ => ?_)
      simp only [finDist_map_bind]
    change _ ≤ _
    rw [hreord, FinDist.prob_bind]
    refine expect_le_const _ fun S_lvl => ?_
    rw [FinDist.prob_bind]
    refine expect_le_const _ fun S_mid => ?_
    have hin := fresh_in_univ_closure_of_tail hn₀ spec hmid herrFresh_pos hfresh hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ
      (S_lvl 0)
    have hbk := sampleBootKey_valid_prob spec.hh_mask hp_le (S_lvl 0) (S_lvl (Fin.last L_tot))
    let bkErr := (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ))
    have hbkErr_nn : 0 ≤ bkErr := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    let dLvls := FinDist.piFin fun τ : Fin L_tot =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
        ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)
    have hlvls_bnd :
        dLvls.prob (fun lvls => ¬ ∀ τ : Fin L_tot,
          LevelEvkClosed cfg δ_mid δ_inv (epsOp .ref) (epsOp .xor) (epsOp .nand)
            (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (lvls τ)) ≤
        ((3 * L_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
      refine (piFin_prob_not_forall_le _ _).trans ?_
      calc
        (∑ τ : Fin L_tot, _)
          ≤ ∑ _τ : Fin L_tot, (3 * (2 : ℝ) ^ (-(κ : ℝ))) :=
            Finset.sum_le_sum fun τ _ =>
              levelEvk_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ
                (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ)
        _ = ((3 * L_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by simp; ring
    have h3L_nn : 0 ≤ ((3 * L_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) h2neg_nn
    have hprob_in :
        ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).prob
          (fun t => ¬ FreshInClosed cfg hn₀ δ_mid eps_in t.1 (S_lvl 0) t.2.2) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) := by
      have heq :
          ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, S_init, K_in)).prob
            (fun t => ¬ FreshInClosed cfg hn₀ δ_mid eps_in t.1 (S_lvl 0) t.2.2) =
          ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl 0) (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
            (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 (S_lvl 0) q.2) := by
        unfold FinDist.prob
        simp only [FinDist.expect_bind, FinDist.expect_map]
      rw [heq]; exact hin
    have hcast_eq :
        (2 : ℝ) ^ (-(κ : ℝ)) + ((3 * L_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) =
        ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
      dsimp [L_tot]; push_cast; ring
    apply le_trans
    · apply prob_bind_le_prob_not_add
        (fun t => FreshInClosed cfg hn₀ δ_mid eps_in t.1 (S_lvl 0) t.2.2)
        (((3 * L_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) + bkErr) (by linarith)
      rintro ⟨pk, S_init, K_in⟩ hIn
      apply le_trans
      · apply prob_bind_le_prob_not_add
          (fun lvls => ∀ τ : Fin L_tot,
            LevelEvkClosed cfg δ_mid δ_inv (epsOp .ref) (epsOp .xor) (epsOp .nand)
              (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (lvls τ))
          bkErr hbkErr_nn
        intro lvls hLv
        rw [FinDist.prob_map]
        refine (FinDist.prob_mono _ fun bk hnot => ?_).trans hbk
        intro hBk; exact hnot ⟨rfl, hIn, hLv, hBk⟩
      · exact add_le_add hlvls_bnd le_rfl
    · linarith [hprob_in, hcast_eq]
  refine ⟨?_, ?_, ?_, ⟨hCycGood, ?_⟩, ?_⟩
  · intro S_in S_out
    exact ⟨ref_table_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_in S_out,
           xor_table_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_in S_out,
           nand_table_univ_closure spec hδ_mid0 hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_in S_out⟩
  · intro S_in S_mid S_out K_ref K_nand hRef hNand b₀ b₁ ct₀ ct₁ hv₀ hv₁
    exact evalNAND_of_closed cfg hepsNand_nn hRef hNand hv₀ hv₁
  · intro S_star
    exact fresh_in_univ_closure_of_tail hn₀ spec hmid herrFresh_pos hfresh hδ_mid_le hδ_inv_lt s_op hs_k hs_fl κ S_star
  · -- Adaptive multi-hop correctness for `SchemeFHE`:
    intro μ t C_tot strategy
    rw [FinDist.prob_bind]
    let cycExecErr := (μ : ℝ) * eps_in + ((4 * C_tot + t : ℕ) : ℝ) * maxUniv
    have hcycExec_nn : 0 ≤ cycExecErr := by positivity
    have hcond : ∀ q : PubKey n₀ n × CyclicFHEEvk a n₀ cfg × FullSecKey n₀ n,
        (execObservedMultiHop
          (encDist hn₀ q.1) (evalRef cfg q.2.1.K_in)
          (fun C inCts => cyclicEvalHop cfg q.2.1 C inCts)
          (decWithKey q.2.2.2)
          Fin.elim0 Fin.elim0 (strategy q.1 q.2.1)).prob (fun ok => ok = false) ≤
        (if ¬ CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in
            (epsOp .ref) (epsOp .xor) (epsOp .nand) q then (1 : ℝ) else 0) + cycExecErr := by
      intro q
      by_cases hG : CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q
      · rw [if_neg (not_not.mpr hG), zero_add]
        obtain ⟨S₂, S_mid₁, S_mid₂, hIn, hE1, hE2⟩ := hG
        let S₁ := q.2.2.2
        have hadapt := adaptiveMultiHop_of_stepBounds
          (Val := fun b ct => ValidCt δ_inv S₁ b ct)
          (enc := encDist hn₀ q.1) (conv := (evalRef cfg q.2.1.K_in))
          (evalH := fun C inCts => cyclicEvalHop cfg q.2.1 C inCts)
          (dec := decWithKey S₁)
          (fun b ct hv => decWithKey_of_validCt hδ_inv_lt hn_pos S₁ b hv)
          (B_in := eps_in) (A_gate := 4 * maxUniv) (B_hop := maxUniv)
          heps_in_nn (by positivity) hmaxU_nn
          (fun b => (FinDist.prob_mono _ fun ct hnv hv =>
            hnv (validCt_mono hδ_mid_le S₁ b hv)).trans (hIn b))
          (fun {arity L S_step} C hSize inBits inCts hin => by
            unfold cyclicEvalHop
            let S_cyc : ℕ → Matrix (Fin n) (Fin n) F2 :=
              fun k => if k % 2 = 0 then S₁ else S₂
            let S_mid_cyc : ℕ → Matrix (Fin n) (Fin n) F2 :=
              fun k => if k % 2 = 0 then S_mid₁ else S_mid₂
            let altLvls : Fin L → LevelEvk a n₀ cfg :=
              fun τ => if τ.1 % 2 = 0 then q.2.1.evk₁ else q.2.1.evk₂
            have hAltClosed : ∀ τ : Fin L,
                LevelEvkClosed cfg δ_mid δ_inv (epsOp .ref) (epsOp .xor) (epsOp .nand)
                  (S_cyc τ.1) (S_mid_cyc τ.1) (S_cyc (τ.1 + 1)) (altLvls τ) := by
              intro τ
              dsimp [S_cyc, S_mid_cyc, altLvls, S₁]
              by_cases h0 : τ.1 % 2 = 0
              · have h1 : ¬ ((τ.1 + 1) % 2 = 0) := by omega
                simp only [h0, h1, ↓reduceIte]
                exact hE1
              · have h1 : (τ.1 + 1) % 2 = 0 := by omega
                simp only [h0, h1, ↓reduceIte]
                exact hE2
            have hlay := evalLayersHom_of_closed cfg hδ_inv0 hepsRef_le hepsXor_le hepsNand_le
              hepsNand_nn hmaxU_nn
              (fun k : Fin (L + 1) => S_cyc k.1)
              (fun τ : Fin L => S_mid_cyc τ.1)
              altLvls hAltClosed C inBits inCts hin
            rw [FinDist.prob_bind]
            have htail : ∀ finalLayer : Fin (C.width (Fin.last L)) → Ct n n,
                (if L % 2 = 0 then FinDist.pure (finalLayer C.outWire)
                 else evalXOR cfg q.2.1.evk₂.K_xor (finalLayer C.outWire) (zeroCt n n)).prob
                  (fun ct => ¬ ValidCt δ_inv S₁ (C.eval inBits) ct) ≤
                (if ¬ ValidCt δ_inv (S_cyc L) (C.eval inBits) (finalLayer C.outWire)
                 then (1 : ℝ) else 0) + maxUniv := by
              intro finalLayer
              by_cases hvOut : ValidCt δ_inv (S_cyc L) (C.eval inBits) (finalLayer C.outWire)
              · rw [if_neg (not_not.mpr hvOut), zero_add]
                by_cases hL0 : L % 2 = 0
                · rw [if_pos hL0, prob_pure_eq]
                  have hvS1 : ValidCt δ_inv S₁ (C.eval inBits) (finalLayer C.outWire) := by
                    simpa [S_cyc, hL0] using hvOut
                  rw [if_neg (not_not.mpr hvS1)]
                  exact hmaxU_nn
                · rw [if_neg hL0]
                  have hvS2 : ValidCt δ_inv S₂ (C.eval inBits) (finalLayer C.outWire) := by
                    simpa [S_cyc, hL0] using hvOut
                  have hz : ValidCt δ_inv S₂ 0 (zeroCt n n) := validCt_zeroCt hδ_inv0 S₂
                  have hx := hE2.2.1 (C.eval inBits) 0 (finalLayer C.outWire) (zeroCt n n) hvS2 hz
                  rw [add_zero] at hx
                  exact hx.trans hepsXor_le
              · rw [if_pos hvOut]
                have h1 := FinDist.prob_le_one
                  (if L % 2 = 0 then FinDist.pure (finalLayer C.outWire)
                   else evalXOR cfg q.2.1.evk₂.K_xor (finalLayer C.outWire) (zeroCt n n))
                  (fun ct => ¬ ValidCt δ_inv S₁ (C.eval inBits) ct)
                linarith
            have hSz : (C.size : ℝ) ≤ (S_step : ℝ) := by exact_mod_cast hSize
            calc
              (evalLayersHom cfg altLvls C inCts (Fin.last L)).expect _
                ≤ (evalLayersHom cfg altLvls C inCts (Fin.last L)).expect
                    (fun finalLayer =>
                      (if ¬ ValidCt δ_inv (S_cyc L) (C.eval inBits) (finalLayer C.outWire)
                       then (1 : ℝ) else 0) + maxUniv) :=
                    FinDist.expect_mono _ htail
              _ = (evalLayersHom cfg altLvls C inCts (Fin.last L)).prob
                    (fun finalLayer =>
                      ¬ ValidCt δ_inv (S_cyc L) (C.eval inBits) (finalLayer C.outWire)) +
                    maxUniv := by
                    rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
              _ ≤ 3 * (C.size : ℝ) * maxUniv + maxUniv := add_le_add hlay le_rfl
              _ ≤ 4 * maxUniv * (S_step : ℝ) + maxUniv := by nlinarith)
          (strategy q.1 q.2.1) Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j)
        calc
          _ ≤ (μ : ℝ) * eps_in + 4 * maxUniv * (C_tot : ℝ) + (t : ℝ) * maxUniv := hadapt
          _ = cycExecErr := by dsimp [cycExecErr]; push_cast; ring
      · rw [if_pos hG]
        refine (FinDist.prob_le_one _ _).trans ?_
        linarith
    calc
      (cyclicFHEKeyGen hn₀ cfg).expect _
        ≤ (cyclicFHEKeyGen hn₀ cfg).expect
            (fun q => (if ¬ CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in
              (epsOp .ref) (epsOp .xor) (epsOp .nand) q then (1 : ℝ) else 0) + cycExecErr) :=
            FinDist.expect_mono _ hcond
      _ = (cyclicFHEKeyGen hn₀ cfg).prob
            (fun q => ¬ CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in
              (epsOp .ref) (epsOp .xor) (epsOp .nand) q) + cycExecErr := by
            rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
      _ ≤ (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) + cycExecErr := add_le_add (cyclicGood_of_transcript hCycGood) le_rfl
      _ = (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) + (μ : ℝ) * eps_in +
            ((4 * C_tot + t : ℕ) : ℝ) * maxUniv := by
            dsimp [cycExecErr]; ring
  · -- `SchemeBoot` transcript event + adaptive multi-hop correctness:
    intro ha hp_le
    refine ⟨hBootGood ha hp_le, ?_⟩
    intro μ t C_tot strategy
    rw [FinDist.prob_bind]
    let bootExecErr := (μ : ℝ) * eps_in +
      ((3 * (maxDecCircuitSize a ha + 1) * C_tot + μ * bootDepth a : ℕ) : ℝ) * maxUniv
    have hbootExec_nn : 0 ≤ bootExecErr := by positivity
    have hcond : ∀ q : PubKey n₀ n × BootFHEEvk a n₀ cfg × FullSecKey n₀ n,
        (execObservedMultiHop
          (encDist hn₀ q.1) (bootInConvert cfg q.2.1)
          (fun C inCts => bootEvalHop ha cfg q.2.1 C inCts)
          (decWithKey q.2.2.2)
          Fin.elim0 Fin.elim0 (strategy q.1 q.2.1)).prob (fun ok => ok = false) ≤
        (if ¬ BootKeyGood hn₀ cfg δ_mid δ_inv eps_in
            (epsOp .ref) (epsOp .xor) (epsOp .nand) q then (1 : ℝ) else 0) + bootExecErr := by
      intro q
      by_cases hG : BootKeyGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q
      · rw [if_neg (not_not.mpr hG), zero_add]
        let L_tot := bootDepth a + 1
        obtain ⟨S_lvl, S_mid, hsk_eq, hIn, hLv, hBk⟩ := hG
        let S_dec := S_lvl ⟨bootDepth a, Nat.lt_succ_of_le (Nat.le_succ _)⟩
        rw [hsk_eq]
        -- Helper 1: `bootAdvanceFromZero` across `k ≤ bootDepth a` levels:
        have hadv : ∀ (k : ℕ) (hk : k ≤ bootDepth a) (b : F2) (ct : Ct n n),
            ValidCt δ_inv (S_lvl 0) b ct →
            (bootAdvanceFromZero cfg q.2.1.levels k hk ct).prob
              (fun ct' => ¬ ValidCt δ_inv
                (S_lvl ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ _))⟩) b ct') ≤
              (k : ℝ) * maxUniv := by
          intro k
          induction k with
          | zero =>
              intro hk b ct hv
              simp only [bootAdvanceFromZero]
              rw [prob_pure_eq]
              have hv0 : ValidCt δ_inv (S_lvl ⟨0, _⟩) b ct := hv
              rw [if_neg (not_not.mpr hv0)]
              simp
          | succ k ihk =>
              intro hk b ct hv
              simp only [bootAdvanceFromZero]
              rw [FinDist.prob_bind]
              let idx_k : Fin (L_tot + 1) :=
                ⟨k, Nat.lt_succ_of_le ((le_of_lt hk).trans (Nat.le_succ _))⟩
              let τ_k : Fin L_tot := ⟨k, Nat.lt_succ_of_lt hk⟩
              have hstep : ∀ ct_prev : Ct n n,
                  (evalXOR cfg (q.2.1.levels τ_k).K_xor ct_prev (zeroCt n n)).prob
                    (fun ct' => ¬ ValidCt δ_inv (S_lvl τ_k.succ) b ct') ≤
                  (if ¬ ValidCt δ_inv (S_lvl idx_k) b ct_prev then (1 : ℝ) else 0) + maxUniv := by
                intro ct_prev
                by_cases hvp : ValidCt δ_inv (S_lvl idx_k) b ct_prev
                · rw [if_neg (not_not.mpr hvp), zero_add]
                  have hz : ValidCt δ_inv (S_lvl τ_k.castSucc) 0 (zeroCt n n) :=
                    validCt_zeroCt hδ_inv0 _
                  have hx := (hLv τ_k).2.1 b 0 ct_prev (zeroCt n n) hvp hz
                  rw [add_zero] at hx
                  exact hx.trans hepsXor_le
                · rw [if_pos hvp]
                  refine (FinDist.prob_le_one _ _).trans ?_
                  linarith
              calc
                (bootAdvanceFromZero cfg q.2.1.levels k (le_of_lt hk) ct).expect _
                  ≤ (bootAdvanceFromZero cfg q.2.1.levels k (le_of_lt hk) ct).expect
                      (fun ct_prev =>
                        (if ¬ ValidCt δ_inv (S_lvl idx_k) b ct_prev then (1 : ℝ) else 0) +
                          maxUniv) := FinDist.expect_mono _ hstep
                _ = (bootAdvanceFromZero cfg q.2.1.levels k (le_of_lt hk) ct).prob
                      (fun ct_prev => ¬ ValidCt δ_inv (S_lvl idx_k) b ct_prev) + maxUniv := by
                      rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
                _ ≤ (k : ℝ) * maxUniv + maxUniv := add_le_add (ihk (le_of_lt hk) b ct hv) le_rfl
                _ = ((k + 1 : ℕ) : ℝ) * maxUniv := by push_cast; ring
        -- Helper 2: `bootInConvert` bound `eps_in + bootDepth a * maxUniv`:
        have hInConv : ∀ b : F2,
            ((encDist hn₀ q.1 b).bind (bootInConvert cfg q.2.1)).prob
              (fun ct' => ¬ ValidCt δ_inv S_dec b ct') ≤
            eps_in + (bootDepth a : ℝ) * maxUniv := by
          intro b
          unfold bootInConvert
          have hassoc := (finDist_bind_assoc (encDist hn₀ q.1 b) (evalRef cfg q.2.1.K_in)
            (bootAdvanceFromZero cfg q.2.1.levels (bootDepth a) le_rfl)).symm
          rw [hassoc, FinDist.prob_bind]
          have hstep : ∀ ct₁ : Ct n n,
              (bootAdvanceFromZero cfg q.2.1.levels (bootDepth a) le_rfl ct₁).prob
                (fun ct' => ¬ ValidCt δ_inv S_dec b ct') ≤
              (if ¬ ValidCt δ_mid (S_lvl 0) b ct₁ then (1 : ℝ) else 0) +
                (bootDepth a : ℝ) * maxUniv := by
            intro ct₁
            by_cases hv1 : ValidCt δ_mid (S_lvl 0) b ct₁
            · rw [if_neg (not_not.mpr hv1), zero_add]
              exact hadv (bootDepth a) le_rfl b ct₁ (validCt_mono hδ_mid_le (S_lvl 0) b hv1)
            · rw [if_pos hv1]
              have h2 : 0 ≤ (bootDepth a : ℝ) * maxUniv := by positivity
              refine (FinDist.prob_le_one _ _).trans ?_
              linarith
          calc
            ((encDist hn₀ q.1 b).bind (evalRef cfg q.2.1.K_in)).expect _
              ≤ ((encDist hn₀ q.1 b).bind (evalRef cfg q.2.1.K_in)).expect
                  (fun ct₁ => (if ¬ ValidCt δ_mid (S_lvl 0) b ct₁ then (1 : ℝ) else 0) +
                    (bootDepth a : ℝ) * maxUniv) := FinDist.expect_mono _ hstep
            _ = ((encDist hn₀ q.1 b).bind (evalRef cfg q.2.1.K_in)).prob
                  (fun ct₁ => ¬ ValidCt δ_mid (S_lvl 0) b ct₁) + (bootDepth a : ℝ) * maxUniv := by
                  rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
            _ ≤ eps_in + (bootDepth a : ℝ) * maxUniv := add_le_add (hIn b) le_rfl
        -- Helper 3: `bootEvalGateAndRefresh` bound `3 * (|C_Dec| + 1) * maxUniv`:
        let gateCost := 3 * ((maxDecCircuitSize a ha + 1 : ℕ) : ℝ) * maxUniv
        have hgateCost_nn : 0 ≤ gateCost := by positivity
        have hGateRef : ∀ {w_prev : ℕ} (prevVals : Fin w_prev → F2)
            (prevCts : Fin w_prev → Ct n n),
            (∀ i, ValidCt δ_inv S_dec (prevVals i) (prevCts i)) →
            ∀ op : GateOp w_prev,
              (bootEvalGateAndRefresh ha cfg q.2.1 prevCts op).prob
                (fun ct' => ¬ ValidCt δ_inv S_dec (LayeredCircuit.evalGate prevVals op) ct') ≤
              gateCost := by
          intro w_prev prevVals prevCts hprev op
          unfold bootEvalGateAndRefresh
          rw [FinDist.prob_bind]
          let τ_gate : Fin L_tot := ⟨bootDepth a, Nat.lt_succ_self _⟩
          let S_gate := S_lvl (Fin.last L_tot)
          let b_gate := LayeredCircuit.evalGate prevVals op
          have hgate1 :
              (evalGateHom cfg (q.2.1.levels τ_gate) prevCts op).prob
                (fun ct_gate => ¬ ValidCt δ_inv S_gate b_gate ct_gate) ≤
              3 * maxUniv :=
            evalGateHom_of_closed cfg hδ_inv0 hepsRef_le hepsXor_le hepsNand_le
              hepsNand_nn hmaxU_nn (hLv τ_gate) hprev op
          have hboot2 : ∀ ct_gate : Ct n n,
              ((evalLayersHom cfg (fun τ : Fin (bootDepth a) => q.2.1.levels τ.castSucc)
                (decryptionCircuit a ha ct_gate) q.2.1.bk (Fin.last (bootDepth a))).map
                fun finalLayer => finalLayer (decryptionCircuit a ha ct_gate).outWire).prob
                (fun ct' => ¬ ValidCt δ_inv S_dec b_gate ct') ≤
              (if ¬ ValidCt δ_inv S_gate b_gate ct_gate then (1 : ℝ) else 0) +
                3 * (maxDecCircuitSize a ha : ℝ) * maxUniv := by
            intro ct_gate
            rw [FinDist.prob_map]
            by_cases hvg : ValidCt δ_inv S_gate b_gate ct_gate
            · rw [if_neg (not_not.mpr hvg), zero_add]
              have hpb : (decryptionCircuit a ha ct_gate).eval (flattenKey S_gate) =
                  decWithKey S_gate ct_gate := (prop_wallace_boot a ha ct_gate).1 S_gate
              have hsz_nat : (decryptionCircuit a ha ct_gate).size ≤ maxDecCircuitSize a ha :=
                le_maxDecCircuitSize a ha ct_gate
              generalize decryptionCircuit a ha ct_gate = C_dec at hpb hsz_nat ⊢
              have hdec_eq : C_dec.eval (flattenKey S_gate) = b_gate :=
                hpb.trans (decWithKey_of_validCt hδ_inv_lt hn_pos S_gate b_gate hvg)
              rw [← hdec_eq]
              have hbk_inv : ∀ k : Fin (n * n),
                  ValidCt δ_inv (S_lvl 0) (flattenKey S_gate k) (q.2.1.bk k) :=
                fun k => validCt_mono hδ_mid_le (S_lvl 0) _ (hBk k)
              have hlay_dec := evalLayersHom_of_closed cfg hδ_inv0 hepsRef_le hepsXor_le hepsNand_le
                hepsNand_nn hmaxU_nn
                (fun k : Fin (bootDepth a + 1) => S_lvl k.castSucc)
                (fun τ : Fin (bootDepth a) => S_mid τ.castSucc)
                (fun τ : Fin (bootDepth a) => q.2.1.levels τ.castSucc)
                (fun τ => hLv τ.castSucc)
                C_dec (flattenKey S_gate) q.2.1.bk hbk_inv
              have hsz_le : (C_dec.size : ℝ) ≤ (maxDecCircuitSize a ha : ℝ) := by
                exact_mod_cast hsz_nat
              refine hlay_dec.trans ?_
              nlinarith
            · rw [if_pos hvg]
              have h2 : 0 ≤ 3 * (maxDecCircuitSize a ha : ℝ) * maxUniv := by positivity
              refine (FinDist.prob_le_one _ _).trans ?_
              linarith
          calc
            (evalGateHom cfg (q.2.1.levels τ_gate) prevCts op).expect _
              ≤ (evalGateHom cfg (q.2.1.levels τ_gate) prevCts op).expect
                  (fun ct_gate =>
                    (if ¬ ValidCt δ_inv S_gate b_gate ct_gate then (1 : ℝ) else 0) +
                      3 * (maxDecCircuitSize a ha : ℝ) * maxUniv) :=
                  FinDist.expect_mono _ hboot2
            _ = (evalGateHom cfg (q.2.1.levels τ_gate) prevCts op).prob
                  (fun ct_gate => ¬ ValidCt δ_inv S_gate b_gate ct_gate) +
                  3 * (maxDecCircuitSize a ha : ℝ) * maxUniv := by
                  rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
            _ ≤ 3 * maxUniv + 3 * (maxDecCircuitSize a ha : ℝ) * maxUniv :=
                  add_le_add hgate1 le_rfl
            _ = gateCost := by dsimp [gateCost]; push_cast; ring
        -- Helper 4: `bootEvalHop` bound `gateCost * S_step`:
        have hBootHop : ∀ {arity L S_step : ℕ} (C : LayeredCircuit arity L), C.size ≤ S_step →
            ∀ (inBits : Fin arity → F2) (inCts : Fin arity → Ct n n),
              (∀ i, ValidCt δ_inv S_dec (inBits i) (inCts i)) →
              (bootEvalHop ha cfg q.2.1 C inCts).prob
                (fun ct' => ¬ ValidCt δ_inv S_dec (C.eval inBits) ct') ≤
              gateCost * (S_step : ℝ) + 0 := by
          intro arity L S_step C hSize inBits inCts hin
          unfold bootEvalHop
          rw [FinDist.prob_map, add_zero]
          have hind : ∀ (r : ℕ) (hr : r ≤ L),
              (bootEvalLayers ha cfg q.2.1 C inCts ⟨r, Nat.lt_succ_of_le hr⟩).prob
                (fun layerCts =>
                  ¬ ∀ w : Fin (C.width ⟨r, Nat.lt_succ_of_le hr⟩),
                      ValidCt δ_inv S_dec
                        (C.layerVals inBits ⟨r, Nat.lt_succ_of_le hr⟩ w) (layerCts w)) ≤
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < r),
                (C.width τ.succ : ℝ) * gateCost := by
            intro r
            induction r with
            | zero =>
                intro _
                have hemp : Finset.univ.filter (fun τ : Fin L => τ.1 < 0) = ∅ := by ext τ; simp
                rw [hemp, Finset.sum_empty]
                simp only [bootEvalLayers, LayeredCircuit.layerVals]
                rw [prob_pure_eq]
                exact le_of_eq (if_neg (not_not.mpr fun w => hin _))
            | succ r ihr =>
                intro hrL
                let τ_cur : Fin L := ⟨r, hrL⟩
                simp only [bootEvalLayers]
                rw [FinDist.prob_bind]
                let ValidPrev : (Fin (C.width ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩) →
                    Ct n n) → Prop :=
                  fun prev => ∀ w, ValidCt δ_inv S_dec
                    (C.layerVals inBits ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩ w) (prev w)
                have hstep : ∀ prev,
                    (FinDist.piFin fun j =>
                      bootEvalGateAndRefresh ha cfg q.2.1 prev (C.gates τ_cur j)).prob
                      (fun nextCts =>
                        ¬ ∀ w : Fin (C.width ⟨r + 1, Nat.lt_succ_of_le hrL⟩),
                            ValidCt δ_inv S_dec
                              (C.layerVals inBits ⟨r + 1, Nat.lt_succ_of_le hrL⟩ w) (nextCts w)) ≤
                    (if ¬ ValidPrev prev then (1 : ℝ) else 0) +
                      (C.width τ_cur.succ : ℝ) * gateCost := by
                  intro prev
                  by_cases hvp : ValidPrev prev
                  · rw [if_neg (not_not.mpr hvp), zero_add]
                    simp only [LayeredCircuit.layerVals]
                    refine (piFin_prob_not_forall_le _ _).trans ?_
                    calc
                      (∑ j : Fin (C.width τ_cur.succ), _)
                        ≤ ∑ _j : Fin (C.width τ_cur.succ), gateCost :=
                            Finset.sum_le_sum fun j _ =>
                              hGateRef _ prev hvp (C.gates τ_cur j)
                      _ = (C.width τ_cur.succ : ℝ) * gateCost := by simp
                  · rw [if_pos hvp]
                    have h2 : 0 ≤ (C.width τ_cur.succ : ℝ) * gateCost := by positivity
                    refine (FinDist.prob_le_one _ _).trans ?_
                    linarith
                have hfilt_succ :
                    Finset.univ.filter (fun τ : Fin L => τ.1 < r + 1) =
                    insert τ_cur (Finset.univ.filter (fun τ : Fin L => τ.1 < r)) := by
                  ext τ
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                  constructor
                  · intro hlt
                    by_cases hEq : τ.1 = r
                    · exact Or.inl (Fin.ext hEq)
                    · exact Or.inr (by omega)
                  · rintro (rfl | hlt)
                    · exact Nat.lt_succ_self r
                    · exact Nat.lt_succ_of_lt hlt
                have hnot_mem : τ_cur ∉ Finset.univ.filter (fun τ : Fin L => τ.1 < r) := by
                  simp [τ_cur]
                calc
                  (bootEvalLayers ha cfg q.2.1 C inCts
                      ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩).expect _
                    ≤ (bootEvalLayers ha cfg q.2.1 C inCts
                        ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩).expect
                        (fun prev => (if ¬ ValidPrev prev then (1 : ℝ) else 0) +
                          (C.width τ_cur.succ : ℝ) * gateCost) :=
                        FinDist.expect_mono _ hstep
                  _ = (bootEvalLayers ha cfg q.2.1 C inCts
                        ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩).prob
                        (fun prev => ¬ ValidPrev prev) + (C.width τ_cur.succ : ℝ) * gateCost := by
                        rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
                  _ ≤ (∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < r),
                        (C.width τ.succ : ℝ) * gateCost) + (C.width τ_cur.succ : ℝ) * gateCost :=
                        add_le_add (ihr (le_of_lt hrL)) le_rfl
                  _ = ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < r + 1),
                        (C.width τ.succ : ℝ) * gateCost := by
                        rw [hfilt_succ, Finset.sum_insert hnot_mem, add_comm]
          have hL := hind L le_rfl
          have hfilt_univ : Finset.univ.filter (fun τ : Fin L => τ.1 < L) = Finset.univ := by
            ext τ; simp
          rw [hfilt_univ] at hL
          have hsize_eq :
              (∑ τ : Fin L, (C.width τ.succ : ℝ) * gateCost) = gateCost * (C.size : ℝ) := by
            unfold LayeredCircuit.size
            rw [Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hsize_eq] at hL
          have hSz : (C.size : ℝ) ≤ (S_step : ℝ) := by exact_mod_cast hSize
          refine ((FinDist.prob_mono _ fun finalLayer hnv hall => hnv (hall C.outWire)).trans hL).trans ?_
          exact mul_le_mul_of_nonneg_left hSz hgateCost_nn
        have hadapt := adaptiveMultiHop_of_stepBounds
          (Val := fun b ct => ValidCt δ_inv S_dec b ct)
          (enc := encDist hn₀ q.1) (conv := (bootInConvert cfg q.2.1))
          (evalH := fun C inCts => bootEvalHop ha cfg q.2.1 C inCts)
          (dec := decWithKey S_dec)
          (fun b ct hv => decWithKey_of_validCt hδ_inv_lt hn_pos S_dec b hv)
          (B_in := eps_in + (bootDepth a : ℝ) * maxUniv)
          (A_gate := gateCost) (B_hop := 0)
          (by positivity) hgateCost_nn le_rfl
          hInConv hBootHop
          (strategy q.1 q.2.1) Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j)
        calc
          _ ≤ (μ : ℝ) * (eps_in + (bootDepth a : ℝ) * maxUniv) +
                gateCost * (C_tot : ℝ) + (t : ℝ) * 0 := hadapt
          _ = bootExecErr := by dsimp [bootExecErr, gateCost]; push_cast; ring
      · rw [if_pos hG]
        refine (FinDist.prob_le_one _ _).trans ?_
        linarith
    calc
      (bootFHEKeyGen hn₀ cfg).expect _
        ≤ (bootFHEKeyGen hn₀ cfg).expect
            (fun q => (if ¬ BootKeyGood hn₀ cfg δ_mid δ_inv eps_in
              (epsOp .ref) (epsOp .xor) (epsOp .nand) q then (1 : ℝ) else 0) + bootExecErr) :=
            FinDist.expect_mono _ hcond
      _ = (bootFHEKeyGen hn₀ cfg).prob
            (fun q => ¬ BootKeyGood hn₀ cfg δ_mid δ_inv eps_in
              (epsOp .ref) (epsOp .xor) (epsOp .nand) q) + bootExecErr := by
            rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob]
      _ ≤ (((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
            (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ))) + bootExecErr :=
            add_le_add (bootGood_of_transcript (hBootGood ha hp_le)) le_rfl
      _ = ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
            (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) +
            (μ : ℝ) * eps_in +
            ((3 * (maxDecCircuitSize a ha + 1) * C_tot + μ * bootDepth a : ℕ) : ℝ) * maxUniv := by
            dsimp [bootExecErr]; ring

/-- Theorem 7.3, with the explicit fresh bound of Theorem 7.2. The two adaptive
experiments in `UniversalClosure` use upper bounds on hops, inputs
and cumulative size. Apply `UniversalClosure.leveled` for the (3L + 1) setup bound. -/
theorem thm_univ_closure_paper {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (_hκ : 1 ≤ κ) :
    UniversalClosure hn₀ spec s_op κ
      (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
       Real.exp (-2 * γ₀ ^ 2 * ((2 ^ a : ℕ) : ℝ))) :=
  thm_univ_closure_of_fresh hn₀ spec (by have := freshNoiseRate_nonneg n₀; linarith)
    (add_pos (Real.exp_pos _) (Real.exp_pos _)) (freshEncryptValid_prob hn₀ hγ₀ hmargin)
    hδ_mid_le hδ_inv_lt s_op hs_pos hs_k hs_fl _hκ

/-- **Theorem 7.3, projection to returned keys and converted observations.**
See `thm_univ_closure_paper` for full transcripts and raw observations.
Under the hypotheses of Theorem 7.2 (`5/32 + 1/(4 √n₀) ≤ δ_mid - γ₀`, `0 ≤ δ_mid ≤ δ_inv < 1/2`,
`1 ≤ s_op ≤ min(k_op, ⌊δ_op n⌋)`), with `T_ev = 2^{dStar + 1} - 1` and `κ ≥ 1`:
1. **Item 1 (Typed internal table closure & composite `EvalNAND`):** Each sampled internal table
   `K_op : S_in → S_out` (`op ∈ {ref, xor, nand}`) satisfies simultaneous universal closure across
   all valid inputs with bound `ε_univ(op)` except with probability `≤ 2^{-κ}`, and any closed
   `(K_ref, K_nand)` pair satisfies the composite `evalNAND` bound `2 ε_univ(ref) + ε_univ(nand)`.
2. **Item 2 (Honest fresh-input conversion):** `K_in` satisfies `FreshInClosed` with bound
   `ε_in = 2^κ (2 errFresh + 2 gateLookupErr(.ref))` except with probability `≤ 2^{-κ}`.
3. **Simultaneous projected event & adaptive multi-hop correctness for `SchemeFHE` (`N_key = 6`):**
   `CyclicKeyGood` holds with probability `≥ 1 - (6 + 1) · 2^{-κ}`, and across ANY adaptive
   `t`-hop strategy on `μ` honestly encrypted fresh inputs of total circuit size `≤ C_tot`
   (where circuits and plaintext bits may depend adaptively on `(pk, evk)` and prior ciphertexts),
   `SchemeFHE` decrypts every hop correctly except with probability at most
   `(6 + 1) · 2^{-κ} + μ · ε_in + (4 C_tot + t) · max_op ε_univ(op)`.
4. **Simultaneous projected event & adaptive multi-hop correctness for `SchemeBoot`
   (`N_key = 3 (L_boot(n) + 1)`, assuming `p ≤ δ_mid` and `a ≥ 1`):**
   `BootKeyGood` holds except with probability at most
   `(3 (L_boot(n) + 1) + 1) · 2^{-κ} + n² exp(-2 (δ_mid - p)² n)`, and across ANY adaptive
   `t`-hop strategy on `μ` honestly encrypted fresh inputs of total circuit size `≤ C_tot`,
   `SchemeBoot` decrypts every hop correctly except with probability at most
   `(3 (L_boot(n) + 1) + 1) · 2^{-κ} + n² exp(-2 (δ_mid - p)² n) + μ · ε_in`
   `+ (3 (|C_Dec| + 1) C_tot + μ L_boot(n)) · max_op ε_univ(op)`. -/
theorem thm_univ_closure {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (_hκ : 1 ≤ κ) :
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    let maxUniv := maxUnivTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    -- (1) Item 1: Typed internal table closure + composite EvalNAND bound:
    (∀ S_in S_out : Matrix (Fin n) (Fin n) F2,
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_ref S_in)).prob
        (fun K_ref => ¬ RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_out K_ref) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) ∧
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_xor S_in)).prob
        (fun K_xor => ¬ XorTableClosed cfg δ_inv (epsOp .xor) S_in S_out K_xor) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) ∧
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_nand S_in)).prob
        (fun K_nand => ¬ NandTableClosed cfg δ_mid δ_inv (epsOp .nand) S_in S_out K_nand) ≤
        (2 : ℝ) ^ (-(κ : ℝ))) ∧
    (∀ (S_in S_mid S_out : Matrix (Fin n) (Fin n) F2)
       (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (n + n + cfg.r_maj) n)
       (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar) ((n + n) + (n + n) + cfg.r_nand) n),
      RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_mid K_ref →
      NandTableClosed cfg δ_mid δ_inv (epsOp .nand) S_mid S_out K_nand →
      ∀ (b₀ b₁ : F2) (ct₀ ct₁ : Ct n n),
        ValidCt δ_inv S_in b₀ ct₀ → ValidCt δ_inv S_in b₁ ct₁ →
        (evalNAND cfg K_ref K_nand ct₀ ct₁).prob
          (fun ct' => ¬ ValidCt δ_inv S_out (1 + b₀ * b₁) ct') ≤
          2 * epsOp .ref + epsOp .nand) ∧
    -- (2) Item 2: Honest fresh-input conversion bound:
    (∀ S_star : Matrix (Fin n) (Fin n) F2,
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_star (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
        (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S_star q.2) ≤
        (2 : ℝ) ^ (-(κ : ℝ))) ∧
    -- (3) `SchemeFHE` transcript event + adaptive multi-hop correctness:
    ((cyclicFHEKeyGen hn₀ cfg).prob
      (fun q => ¬ CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤
      (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) ∧
     ∀ {μ t C_tot : ℕ}
       (strategy : PubKey n₀ n → CyclicFHEEvk a n₀ cfg →
         AdaptiveMultiHop (Ct n n) 0 μ t C_tot),
       ((cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, sk⟩ =>
         execAdaptiveMultiHop
           (fun b => (encDist hn₀ pk b).bind (evalRef cfg evk.K_in))
           (fun C inCts => cyclicEvalHop cfg evk C inCts)
           (decWithKey sk.2)
           Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
         (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) + (μ : ℝ) * eps_in +
           ((4 * C_tot + t : ℕ) : ℝ) * maxUniv) ∧
    -- (4) `SchemeBoot` transcript event + adaptive multi-hop correctness:
    (∀ (ha : 1 ≤ a) (_hp_le : p ≤ δ_mid),
      (bootFHEKeyGen hn₀ cfg).prob
        (fun q => ¬ BootKeyGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤
        ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
          (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) ∧
      ∀ {μ t C_tot : ℕ}
        (strategy : PubKey n₀ n → BootFHEEvk a n₀ cfg →
          AdaptiveMultiHop (Ct n n) 0 μ t C_tot),
        ((bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, sk⟩ =>
          execAdaptiveMultiHop
            (fun b => (encDist hn₀ pk b).bind (bootInConvert cfg evk))
            (fun C inCts => bootEvalHop ha cfg evk C inCts)
            (decWithKey sk.2)
            Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
          ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
            (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) +
            (μ : ℝ) * eps_in +
            ((3 * (maxDecCircuitSize a ha + 1) * C_tot + μ * bootDepth a : ℕ) : ℝ) * maxUniv) := by
  obtain ⟨hOp, hNand, hFresh, ⟨hCyc, hCycExec⟩, hBoot⟩ :=
    thm_univ_closure_paper hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt s_op hs_pos hs_k hs_fl _hκ
  refine ⟨hOp, hNand, hFresh, ⟨cyclicGood_of_transcript hCyc, ?_⟩, ?_⟩
  · intro μ t S strategy
    simpa only [exec_ignoreRaw] using
      hCycExec (μ := μ) (t := t) (C_tot := S) (fun pk evk => (strategy pk evk).ignoreRaw)
  · intro ha hp
    obtain ⟨hGood, hExec⟩ := hBoot ha hp
    refine ⟨bootGood_of_transcript hGood, ?_⟩
    intro μ t S strategy
    simpa only [exec_ignoreRaw] using
      hExec (μ := μ) (t := t) (C_tot := S) (fun pk evk => (strategy pk evk).ignoreRaw)

/-- Execute a strategy on the specified observations. Fresh ciphertexts and
their conversions are coupled by a single sample of the encryption coins. -/
def execReuseView {Fresh CT : Type} (v : ReuseView Fresh CT)
    (enc : F2 → FinDist Fresh) (conv : Fresh → FinDist CT)
    (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CT) → FinDist CT)
    (dec : CT → F2) {μ t S : ℕ} (prog : AdaptiveMultiHop v.Seen 0 μ t S) : FinDist Bool :=
  execAdaptiveMultiHop
    (fun b => (enc b).bind fun f => (conv f).map (v.fresh f))
    (fun C xs => (evalH C (fun i => v.input (xs i))).map v.hop)
    (fun x => dec (v.input x)) Fin.elim0 Fin.elim0 prog

/-- A view uses only the raw/converted pair or the current hop output. -/
def ReuseView.observe {Raw CT : Type} (v : ReuseView Raw CT) :
    ∀ {m μ t S}, AdaptiveMultiHop v.Seen m μ t S → ObservedMultiHop Raw CT m μ t S
  | _, _, _, _, .done => .done
  | _, _, _, _, .encStep b next => .encStep b (fun f c => v.observe (next (v.fresh f c)))
  | _, _, _, _, .hopStep C hs sel next => .hopStep C hs sel (fun c => v.observe (next (v.hop c)))

private lemma execReuseView_eq {Raw CT : Type} (v : ReuseView Raw CT)
    (enc : F2 → FinDist Raw) (conv : Raw → FinDist CT)
    (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CT) → FinDist CT)
    (dec : CT → F2) {μ t S : ℕ} (prog : AdaptiveMultiHop v.Seen 0 μ t S) :
    execReuseView v enc conv (@evalH) dec prog =
      execObservedMultiHop enc conv (@evalH) dec Fin.elim0 Fin.elim0 (v.observe prog) := by
  have aux {m μ t S : ℕ} (p : AdaptiveMultiHop v.Seen m μ t S)
      (xs : Fin m → v.Seen) (bits : Fin m → F2) :
      execAdaptiveMultiHop
        (fun b => (enc b).bind fun f => (conv f).map (v.fresh f))
        (fun C ys => (evalH C (fun i => v.input (ys i))).map v.hop)
        (fun x => dec (v.input x)) xs bits p =
      execObservedMultiHop enc conv (@evalH) dec (fun i => v.input (xs i)) bits (v.observe p) := by
    have snoc {k : ℕ} (ys : Fin k → v.Seen) (x : v.Seen) :
        (fun i => v.input ((Fin.snoc ys x : Fin (k+1) → v.Seen) i)) = Fin.snoc (fun j => v.input (ys j)) (v.input x) := by
      funext i
      cases i using Fin.lastCases <;> simp
    induction p with
    | done => rfl
    | encStep b next ih =>
      simp only [ReuseView.observe, execObservedMultiHop, execAdaptiveMultiHop,
        observeInput, finDist_bind_assoc, finDist_map_bind, ih, snoc, v.input_fresh]
    | hopStep C hs sel next ih =>
      simp only [ReuseView.observe, execObservedMultiHop, execAdaptiveMultiHop,
        finDist_map_bind, ih, snoc, v.input_hop]
  simpa only [execReuseView, show (fun i : Fin 0 => v.input (Fin.elim0 i)) = Fin.elim0 from
    funext fun i => Fin.elim0 i] using aux prog Fin.elim0 Fin.elim0

/-- Theorem 7.3 for an arbitrary admissible observation of the committed conversion. -/

theorem thm_univ_closure_observed {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (view : ReuseView (Ct n₀ (2^a)) (Ct (2^a) (2^a)))
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (_hκ : 1 ≤ κ) :
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    let maxUniv := maxUnivTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    (cyclicFHEKeyGenTranscript hn₀ cfg).prob
      (fun q => ¬ CyclicTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2.1 q.2.2.2) ≤
      (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) ∧
    (∀ (_ha : 1 ≤ a) (_hp_le : p ≤ δ_mid),
      (bootFHEKeyGenTranscript hn₀ cfg).prob
        (fun q => ¬ BootTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2) ≤
        ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
          (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ))) ∧
    -- (1) Item 1: Typed internal table closure + composite EvalNAND bound:
    (∀ S_in S_out : Matrix (Fin n) (Fin n) F2,
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_ref S_in)).prob
        (fun K_ref => ¬ RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_out K_ref) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) ∧
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_xor S_in)).prob
        (fun K_xor => ¬ XorTableClosed cfg δ_inv (epsOp .xor) S_in S_out K_xor) ≤
        (2 : ℝ) ^ (-(κ : ℝ)) ∧
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S_out (cfg.F_nand S_in)).prob
        (fun K_nand => ¬ NandTableClosed cfg δ_mid δ_inv (epsOp .nand) S_in S_out K_nand) ≤
        (2 : ℝ) ^ (-(κ : ℝ))) ∧
    (∀ (S_in S_mid S_out : Matrix (Fin n) (Fin n) F2)
       (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (n + n + cfg.r_maj) n)
       (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar) ((n + n) + (n + n) + cfg.r_nand) n),
      RefTableClosed cfg δ_inv δ_mid (epsOp .ref) S_in S_mid K_ref →
      NandTableClosed cfg δ_mid δ_inv (epsOp .nand) S_mid S_out K_nand →
      ∀ (b₀ b₁ : F2) (ct₀ ct₁ : Ct n n),
        ValidCt δ_inv S_in b₀ ct₀ → ValidCt δ_inv S_in b₁ ct₁ →
        (evalNAND cfg K_ref K_nand ct₀ ct₁).prob
          (fun ct' => ¬ ValidCt δ_inv S_out (1 + b₀ * b₁) ct') ≤
          2 * epsOp .ref + epsOp .nand) ∧
    -- (2) Item 2: Honest fresh-input conversion bound:
    (∀ S_star : Matrix (Fin n) (Fin n) F2,
      ((pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S_star (cfg.F_in S_init)).map fun K_in => (pk, K_in)).prob
        (fun q => ¬ FreshInClosed cfg hn₀ δ_mid eps_in q.1 S_star q.2) ≤
        (2 : ℝ) ^ (-(κ : ℝ))) ∧
    -- (3) `SchemeFHE` transcript event + adaptive multi-hop correctness:
    ((cyclicFHEKeyGen hn₀ cfg).prob
      (fun q => ¬ CyclicKeyGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤
      (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) ∧
     ∀ {μ t C_tot : ℕ}
       (strategy : PubKey n₀ n → CyclicFHEEvk a n₀ cfg →
         AdaptiveMultiHop view.Seen 0 μ t C_tot),
       ((cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, sk⟩ =>
         execReuseView view
           (encDist hn₀ pk) (evalRef cfg evk.K_in)
           (fun C inCts => cyclicEvalHop cfg evk C inCts)
           (decWithKey sk.2)
           (strategy pk evk)).prob (fun ok => ok = false) ≤
         (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) + (μ : ℝ) * eps_in +
           ((4 * C_tot + t : ℕ) : ℝ) * maxUniv) ∧
    -- (4) `SchemeBoot` transcript event + adaptive multi-hop correctness:
    (∀ (ha : 1 ≤ a) (_hp_le : p ≤ δ_mid),
      (bootFHEKeyGen hn₀ cfg).prob
        (fun q => ¬ BootKeyGood hn₀ cfg δ_mid δ_inv eps_in
          (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤
        ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
          (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) ∧
      ∀ {μ t C_tot : ℕ}
        (strategy : PubKey n₀ n → BootFHEEvk a n₀ cfg →
          AdaptiveMultiHop view.Seen 0 μ t C_tot),
        ((bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, sk⟩ =>
          execReuseView view
            (encDist hn₀ pk) (bootInConvert cfg evk)
            (fun C inCts => bootEvalHop ha cfg evk C inCts)
            (decWithKey sk.2)
            (strategy pk evk)).prob (fun ok => ok = false) ≤
          ((3 * (bootDepth a + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) +
            (((n * n : ℕ) : ℝ)) * Real.exp (-2 * (δ_mid - p) ^ 2 * (n : ℝ)) +
            (μ : ℝ) * eps_in +
            ((3 * (maxDecCircuitSize a ha + 1) * C_tot + μ * bootDepth a : ℕ) : ℝ) * maxUniv) := by
  obtain ⟨hOp, hNand, hFresh, ⟨hCyc, hCycExec⟩, hBoot⟩ :=
    thm_univ_closure_paper hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt s_op hs_pos hs_k hs_fl _hκ
  refine ⟨hCyc, fun ha hp => (hBoot ha hp).1, hOp, hNand, hFresh,
    ⟨cyclicGood_of_transcript hCyc, ?_⟩, ?_⟩
  · intro μ t S strategy
    simp only [execReuseView_eq]
    exact hCycExec (fun pk evk => view.observe (strategy pk evk))
  · intro ha hp
    obtain ⟨hGood, hExec⟩ := hBoot ha hp
    refine ⟨bootGood_of_transcript hGood, ?_⟩
    intro μ t S strategy
    simp only [execReuseView_eq]
    exact hExec (fun pk evk => view.observe (strategy pk evk))

end RMCompactHE
