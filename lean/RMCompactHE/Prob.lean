/-
  RMCompactHE/Prob.lean
  Exact finite probability distributions, expectations, distinguishing advantage,
  surjective linear uniformity, Markov's inequality, Hoeffding's inequality, and
  factorial-moment tail bounds used across Sections 3–7.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Probability.Moments.SubGaussian

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-- Base binary field `𝔽₂`. -/
abbrev F2 := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Hamming weight of a binary vector `v : Fin n → F2`, counting nonzero coordinates. -/
def wt {n : ℕ} (v : Fin n → F2) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

/-- Bit-to-real indicator `0 ↦ 0`, `1 ↦ 1` on `F2`. -/
def bitReal (b : F2) : ℝ :=
  if b = 0 then 0 else 1

lemma wt_eq_sum_bitReal {n : ℕ} (v : Fin n → F2) :
    (wt v : ℝ) = ∑ i : Fin n, bitReal (v i) := by
  have hrew : ∀ i : Fin n, bitReal (v i) = if v i ≠ 0 then (1 : ℝ) else 0 := by
    intro i; unfold bitReal; by_cases h : v i = 0 <;> simp [h]
  simp only [hrew, wt, Finset.sum_boole]

lemma f2_eq_zero_or_one (b : F2) : b = 0 ∨ b = 1 := by
  have h : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  exact h b

lemma f2_mul_self (b : F2) : b * b = b := by
  have h : ∀ x : F2, x * x = x := by decide
  exact h b

lemma f2_add_self (b : F2) : b + b = 0 := by
  have h : ∀ x : F2, x + x = 0 := by decide
  exact h b

lemma f2_neg_eq_self (b : F2) : -b = b := by
  have h : ∀ x : F2, -x = x := by decide
  exact h b

lemma f2_sub_eq_add (a b : F2) : a - b = a + b := by
  have h : ∀ x y : F2, x - y = x + y := by decide
  exact h a b

lemma f2_one_ne_zero : (1 : F2) ≠ 0 := by decide

/-- Character `(-1)^b` on `F2`. -/
def charF2 (b : F2) : ℝ :=
  if b = 0 then 1 else -1

lemma charF2_zero : charF2 0 = 1 := rfl

lemma charF2_one : charF2 1 = -1 := by
  simp [charF2]

lemma charF2_add (a b : F2) : charF2 (a + b) = charF2 a * charF2 b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl
  · simp [charF2_zero]
  · simp [charF2_zero, charF2_one]
  · simp [charF2_zero, charF2_one]
  · have h11 : (1 : F2) + 1 = 0 := by decide
    rw [h11, charF2_zero, charF2_one]
    norm_num

lemma bitReal_zero : bitReal 0 = 0 := rfl

lemma bitReal_one : bitReal 1 = 1 := by
  simp [bitReal]

lemma bitReal_eq_half_sub_char (b : F2) : bitReal b = (1 - charF2 b) / 2 := by
  rcases f2_eq_zero_or_one b with rfl | rfl
  · norm_num [bitReal_zero, charF2_zero]
  · norm_num [bitReal_one, charF2_one]

/-! ## Finite Probability Distributions -/

/-- An exact discrete probability distribution with finite support over `α`. -/
structure FinDist (α : Type*) where
  pmf : α →₀ ℝ
  nonneg : ∀ a, 0 ≤ pmf a
  sum_one : pmf.sum (fun _ p => p) = 1

namespace FinDist

@[ext]
lemma ext {α : Type*} {d₁ d₂ : FinDist α} (h : ∀ a, d₁.pmf a = d₂.pmf a) : d₁ = d₂ := by
  cases d₁; cases d₂; simp only [mk.injEq]; ext a; exact h a

lemma sum_fintype {α : Type*} [Fintype α] (d : FinDist α) :
    (∑ a : α, d.pmf a) = 1 := by
  classical
  rw [← d.sum_one, Finsupp.sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  exact Finsupp.notMem_support_iff.mp hx

lemma pmf_le_one {α : Type*} (d : FinDist α) (a : α) : d.pmf a ≤ 1 := by
  classical
  by_cases ha : a ∈ d.pmf.support
  · rw [← d.sum_one, Finsupp.sum]
    exact Finset.single_le_sum (fun x _ => d.nonneg x) ha
  · rw [Finsupp.notMem_support_iff.mp ha]
    norm_num

/-- Expectation `𝔼_{x ← d}[g(x)]`. -/
def expect {α : Type*} (d : FinDist α) (g : α → ℝ) : ℝ :=
  d.pmf.sum (fun a p => p * g a)

lemma expect_fintype {α : Type*} [Fintype α] (d : FinDist α) (g : α → ℝ) :
    d.expect g = ∑ a : α, d.pmf a * g a := by
  classical
  rw [expect, Finsupp.sum]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx
  rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

lemma expect_congr {α : Type*} (d : FinDist α) {g₁ g₂ : α → ℝ}
    (h : ∀ a, a ∈ d.pmf.support → g₁ a = g₂ a) :
    d.expect g₁ = d.expect g₂ := by
  unfold expect Finsupp.sum
  refine Finset.sum_congr rfl fun a ha => ?_
  dsimp
  rw [h a ha]

lemma expect_const {α : Type*} (d : FinDist α) (c : ℝ) :
    d.expect (fun _ => c) = c := by
  unfold expect Finsupp.sum
  rw [← Finset.sum_mul]
  change d.pmf.sum (fun _ p => p) * c = c
  rw [d.sum_one, one_mul]

lemma expect_add {α : Type*} (d : FinDist α) (g₁ g₂ : α → ℝ) :
    d.expect (fun a => g₁ a + g₂ a) = d.expect g₁ + d.expect g₂ := by
  unfold expect Finsupp.sum
  dsimp
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

lemma expect_smul {α : Type*} (d : FinDist α) (c : ℝ) (g : α → ℝ) :
    d.expect (fun a => c * g a) = c * d.expect g := by
  unfold expect Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by dsimp; ring

lemma expect_sub {α : Type*} (d : FinDist α) (g₁ g₂ : α → ℝ) :
    d.expect (fun a => g₁ a - g₂ a) = d.expect g₁ - d.expect g₂ := by
  have h : (fun a => g₁ a - g₂ a) = (fun a => g₁ a + (-1 : ℝ) * g₂ a) := by
    ext a; ring
  rw [h, expect_add, expect_smul]
  ring

lemma expect_finset_sum {α ι : Type*} (d : FinDist α) (s : Finset ι) (g : ι → α → ℝ) :
    d.expect (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, d.expect (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect_const]
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [expect_add, ih]

lemma expect_nonneg {α : Type*} (d : FinDist α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    0 ≤ d.expect g := by
  unfold expect Finsupp.sum
  exact Finset.sum_nonneg fun a _ => mul_nonneg (d.nonneg a) (hg a)

lemma expect_mono {α : Type*} (d : FinDist α) {g₁ g₂ : α → ℝ} (h : ∀ a, g₁ a ≤ g₂ a) :
    d.expect g₁ ≤ d.expect g₂ := by
  have : 0 ≤ d.expect (fun a => g₂ a - g₁ a) :=
    expect_nonneg d (fun a => sub_nonneg.mpr (h a))
  linarith [expect_sub d g₂ g₁]

lemma abs_expect_le {α : Type*} (d : FinDist α) (g : α → ℝ) :
    |d.expect g| ≤ d.expect (fun a => |g a|) := by
  unfold expect Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  dsimp
  rw [abs_mul, abs_of_nonneg (d.nonneg a)]

/-- Event probability `Pr_{x ← d}[P x]`. -/
def prob {α : Type*} (d : FinDist α) (P : α → Prop) : ℝ := by
  classical
  exact d.expect (fun a => if P a then 1 else 0)

lemma prob_fintype {α : Type*} [Fintype α] (d : FinDist α) (P : α → Prop) [DecidablePred P] :
    d.prob P = ∑ a ∈ Finset.univ.filter P, d.pmf a := by
  rw [prob, expect_fintype]
  calc
    (∑ a : α, d.pmf a * (@ite ℝ (P a) (Classical.propDecidable (P a)) 1 0))
      = ∑ a : α, if P a then d.pmf a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hP : P a <;> simp [hP]
    _ = ∑ a ∈ Finset.univ.filter P, d.pmf a := by
          rw [← Finset.sum_filter]

lemma prob_eq_pmf {α : Type*} (d : FinDist α) (a₀ : α) :
    d.prob (fun a => a = a₀) = d.pmf a₀ := by
  classical
  unfold prob expect Finsupp.sum
  by_cases hmem : a₀ ∈ d.pmf.support
  · rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact (hnot hmem).elim
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro b hb
      have hne : b ≠ a₀ := fun h => hmem (h ▸ hb)
      simp [hne]

lemma prob_nonneg {α : Type*} (d : FinDist α) (P : α → Prop) : 0 ≤ d.prob P := by
  classical
  refine expect_nonneg d fun a => ?_
  by_cases hP : P a <;> simp [hP]

lemma prob_le_one {α : Type*} (d : FinDist α) (P : α → Prop) : d.prob P ≤ 1 := by
  classical
  calc
    d.prob P ≤ d.expect (fun _ => 1) := by
      refine expect_mono d fun a => ?_
      by_cases hP : P a <;> simp [hP]
    _ = 1 := expect_const d 1

lemma prob_mono {α : Type*} (d : FinDist α) {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    d.prob P ≤ d.prob Q := by
  classical
  refine expect_mono d fun a => ?_
  by_cases hP : P a
  · simp [hP, h a hP]
  · by_cases hQ : Q a <;> simp [hP, hQ]

lemma prob_compl {α : Type*} (d : FinDist α) (P : α → Prop) :
    d.prob (fun a => ¬ P a) = 1 - d.prob P := by
  classical
  have hsum : d.prob P + d.prob (fun a => ¬ P a) = d.expect (fun _ => 1) := by
    unfold prob
    rw [← expect_add]
    refine expect_congr d fun a _ => ?_
    by_cases hP : P a <;> simp [hP]
  rw [expect_const] at hsum
  linarith

lemma prob_or_le {α : Type*} (d : FinDist α) (P Q : α → Prop) :
    d.prob (fun a => P a ∨ Q a) ≤ d.prob P + d.prob Q := by
  classical
  unfold prob
  rw [← expect_add]
  refine expect_mono d fun a => ?_
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]

lemma prob_exists_finset_le {α ι : Type*} (d : FinDist α) (s : Finset ι) (P : ι → α → Prop) :
    d.prob (fun a => ∃ i ∈ s, P i a) ≤ ∑ i ∈ s, d.prob (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      unfold prob
      simpa using (expect_const d 0).le
  | @insert i s hi ih =>
      simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi]
      exact (prob_or_le d (P i) (fun a => ∃ j ∈ s, P j a)).trans (add_le_add_right ih _)

/-! ## Monad Operations: `pure`, `bind`, `map`, `prod`, `piFintype`, `unif` -/

/-- Point-mass distribution `pure a`. -/
def pure {α : Type*} (a : α) : FinDist α where
  pmf := Finsupp.single a 1
  nonneg x := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  sum_one := by simp

@[simp]
lemma expect_pure {α : Type*} (a : α) (g : α → ℝ) :
    (pure a).expect g = g a := by
  simp [pure, expect]

private lemma finsupp_smul_sum {β : Type*} (p : ℝ) (v : β →₀ ℝ) (g : β → ℝ) :
    (p • v).sum (fun b q => q * g b) = p * v.sum (fun b q => q * g b) := by
  classical
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine (Finset.sum_subset Finsupp.support_smul ?_).trans ?_
  · intro b _ hnot
    have hv0 : p * v b = 0 := by
      simpa [Finsupp.smul_apply, smul_eq_mul] using Finsupp.notMem_support_iff.mp hnot
    dsimp
    rw [hv0, zero_mul]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- Auxiliary concrete monadic bind (`x ← d; f x`). -/
private def bindAux {α β : Type*} (d : FinDist α) (f : α → FinDist β) : FinDist β where
  pmf := d.pmf.sum (fun a p => p • (f a).pmf)
  nonneg b := by
    rw [Finsupp.sum_apply]
    refine Finset.sum_nonneg fun a _ => ?_
    dsimp
    exact mul_nonneg (d.nonneg a) ((f a).nonneg b)
  sum_one := by
    have h1 : (d.pmf.sum (fun a p => p • (f a).pmf)).sum (fun b q => q * (1 : ℝ)) = 1 := by
      rw [Finsupp.sum_sum_index (fun b => zero_mul (1 : ℝ)) (fun b q₁ q₂ => add_mul q₁ q₂ 1)]
      calc
        d.pmf.sum (fun a p => (p • (f a).pmf).sum (fun b q => q * (1 : ℝ)))
          = d.pmf.sum (fun a p => p * (f a).pmf.sum (fun b q => q * (1 : ℝ))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              exact finsupp_smul_sum (d.pmf a) (f a).pmf (fun _ => 1)
        _ = d.pmf.sum (fun _ p => p) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hfa : ((f a).pmf.sum fun b q => q * (1 : ℝ)) = 1 := by
                simpa using (f a).sum_one
              dsimp
              rw [hfa, mul_one]
        _ = 1 := d.sum_one
    simpa using h1

private lemma exists_bind {α β : Type*} (d : FinDist α) (f : α → FinDist β) :
    ∃ D : FinDist β,
      (∀ b, D.pmf b = d.expect (fun a => (f a).pmf b)) ∧
      (∀ g, D.expect g = d.expect (fun a => (f a).expect g)) := by
  refine ⟨bindAux d f, fun b => ?_, fun g => ?_⟩
  · simp [bindAux, expect, Finsupp.sum_apply, smul_eq_mul]
  · unfold bindAux expect
    rw [Finsupp.sum_sum_index (fun b => zero_mul (g b)) (fun b q₁ q₂ => add_mul q₁ q₂ (g b))]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp
    exact finsupp_smul_sum (d.pmf a) (f a).pmf g

/-- Monadic bind (`x ← d; f x`, kernel-opaque via `Classical.choose`). -/
def bind {α β : Type*} (d : FinDist α) (f : α → FinDist β) : FinDist β :=
  Classical.choose (exists_bind d f)

lemma pmf_bind {α β : Type*} (d : FinDist α) (f : α → FinDist β) (b : β) :
    (d.bind f).pmf b = d.expect (fun a => (f a).pmf b) :=
  (Classical.choose_spec (exists_bind d f)).1 b

lemma expect_bind {α β : Type*} (d : FinDist α) (f : α → FinDist β) (g : β → ℝ) :
    (d.bind f).expect g = d.expect (fun a => (f a).expect g) :=
  (Classical.choose_spec (exists_bind d f)).2 g

lemma prob_bind {α β : Type*} (d : FinDist α) (f : α → FinDist β) (P : β → Prop) :
    (d.bind f).prob P = d.expect (fun a => (f a).prob P) := by
  classical
  exact expect_bind d f (fun b => if P b then 1 else 0)

/-- Pushforward distribution `g <$> d`. -/
def map {α β : Type*} (g : α → β) (d : FinDist α) : FinDist β :=
  d.bind (fun a => pure (g a))

@[simp]
lemma expect_map {α β : Type*} (g : α → β) (d : FinDist α) (h : β → ℝ) :
    (d.map g).expect h = d.expect (fun a => h (g a)) := by
  simp [map, expect_bind]

lemma prob_map {α β : Type*} (g : α → β) (d : FinDist α) (P : β → Prop) :
    (d.map g).prob P = d.prob (fun a => P (g a)) := by
  classical
  simp [prob, expect_map]

lemma pmf_map_fintype {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β)
    (d : FinDist α) (b : β) :
    (d.map g).pmf b = ∑ a ∈ Finset.univ.filter (fun a => g a = b), d.pmf a := by
  rw [← prob_eq_pmf, prob_map, prob_fintype]

/-- Independent product of two distributions. -/
def prod {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) : FinDist (α × β) :=
  d₁.bind (fun a => d₂.map (fun b => (a, b)))

lemma expect_prod {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) (g : α × β → ℝ) :
    (d₁.prod d₂).expect g = d₁.expect (fun a => d₂.expect (fun b => g (a, b))) := by
  simp [prod, expect_bind]

/-- Independent product of `μ` distributions over `Fin μ` without `[Fintype α]`. -/
def piFin : ∀ {μ : ℕ} {α : Type*}, (Fin μ → FinDist α) → FinDist (Fin μ → α)
  | 0, _, _ => pure Fin.elim0
  | _ + 1, _, d =>
      (d 0).bind fun x₀ => (piFin fun i => d i.succ).map fun xs => Fin.cons x₀ xs

/-- Auxiliary concrete independent product over a finite index type `ι`. -/
private def piFintypeAux {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) : FinDist (∀ i, α i) := by
  classical
  exact
    { pmf := Finsupp.equivFunOnFinite.symm (fun f => ∏ i : ι, (d i).pmf (f i))
      nonneg := fun f => by
        change 0 ≤ ∏ i : ι, (d i).pmf (f i)
        exact Finset.prod_nonneg fun i _ => (d i).nonneg (f i)
      sum_one := by
        rw [Finsupp.sum]
        have hsub : (∑ f ∈ (Finsupp.equivFunOnFinite.symm
            (fun f : ∀ i, α i => ∏ i : ι, (d i).pmf (f i))).support,
            (Finsupp.equivFunOnFinite.symm
              (fun f : ∀ i, α i => ∏ i : ι, (d i).pmf (f i))) f)
            = ∑ f : ∀ i, α i, ∏ i : ι, (d i).pmf (f i) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
          exact Finsupp.notMem_support_iff.mp hf
        rw [hsub]
        have hps := (Fintype.prod_sum (fun i (x : α i) => (d i).pmf x)).symm
        rw [hps]
        exact Finset.prod_eq_one fun i _ => (d i).sum_fintype }

private lemma exists_piFintype {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) :
    ∃ D : FinDist (∀ i, α i), ∀ f, D.pmf f = ∏ i : ι, (d i).pmf (f i) :=
  ⟨piFintypeAux d, fun _ => by
    classical
    rfl⟩

/-- Independent product over a finite index type `ι` (kernel-opaque via `Classical.choose`). -/
def piFintype {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) : FinDist (∀ i, α i) :=
  Classical.choose (exists_piFintype d)

@[simp]
lemma pmf_piFintype {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (f : ∀ i, α i) :
    (piFintype d).pmf f = ∏ i : ι, (d i).pmf (f i) :=
  Classical.choose_spec (exists_piFintype d) f

/-- Expectation of a product of coordinate functions under an independent product distribution. -/
lemma expect_piFintype_prod {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (S : Finset ι) (g : ∀ i, α i → ℝ) :
    (piFintype d).expect (fun f => ∏ i ∈ S, g i (f i)) =
      ∏ i ∈ S, (d i).expect (g i) := by
  classical
  rw [expect_fintype]
  have hfactor : ∀ f : ∀ i, α i,
      (∏ i : ι, (d i).pmf (f i)) * (∏ i ∈ S, g i (f i)) =
        ∏ i : ι, ((d i).pmf (f i) * if i ∈ S then g i (f i) else 1) := by
    intro f
    have hsplit : (∏ i : ι, if i ∈ S then g i (f i) else (1 : ℝ)) = ∏ i ∈ S, g i (f i) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i; simp
    rw [← hsplit, ← Finset.prod_mul_distrib]
  simp_rw [pmf_piFintype, hfactor]
  have hps := (Fintype.prod_sum
    (fun i (x : α i) => (d i).pmf x * if i ∈ S then g i x else 1)).symm
  rw [hps]
  calc
    (∏ i : ι, ∑ x : α i, (d i).pmf x * (if i ∈ S then g i x else 1))
      = ∏ i : ι, if i ∈ S then (d i).expect (g i) else 1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S
          · simp [hi, expect_fintype]
          · simp [hi, sum_fintype]
    _ = ∏ i ∈ S, (d i).expect (g i) := by
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ (fun _ _ => rfl)
          ext i; simp

lemma map_eval_piFintype {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (i₀ : ι) :
    (piFintype d).map (fun f => f i₀) = d i₀ := by
  classical
  ext x
  let g : ∀ i, α i → ℝ := fun i y =>
    if h : i = i₀ then (if h ▸ y = x then 1 else 0) else 1
  have h1 : ((piFintype d).map (fun f => f i₀)).pmf x =
      (piFintype d).expect (fun f => ∏ i ∈ ({i₀} : Finset ι), g i (f i)) := by
    rw [← prob_eq_pmf, prob_map, prob]
    refine expect_congr (piFintype d) fun f _ => ?_
    simp [g]
  rw [h1, expect_piFintype_prod]
  simp only [Finset.prod_singleton, g, dite_true]
  have h2 : (d i₀).expect (fun y => if y = x then (1 : ℝ) else 0) =
      (d i₀).prob (fun y => y = x) := rfl
  rw [h2, prob_eq_pmf]

/-- Auxiliary concrete uniform distribution over a nonempty `Finset`. -/
private def unifAux {α : Type*} (s : Finset α) (hs : s.Nonempty) : FinDist α where
  pmf := by
    classical
    exact Finsupp.onFinset s (fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0)
      (fun a ha => by by_contra hnot; exact ha (if_neg hnot))
  nonneg a := by
    classical
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> positivity
  sum_one := by
    classical
    rw [Finsupp.sum]
    have hsup : (Finsupp.onFinset s (fun a => if a ∈ s then (s.card : ℝ)⁻¹ else 0)
        (fun a ha => by by_contra hnot; exact ha (if_neg hnot))).support = s := by
      ext a
      simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply]
      by_cases ha : a ∈ s
      · simp [ha, hs.card_ne_zero]
      · simp [ha]
    rw [hsup]
    calc
      ∑ a ∈ s, (if a ∈ s then (s.card : ℝ)⁻¹ else 0)
        = ∑ _a ∈ s, (s.card : ℝ)⁻¹ := Finset.sum_congr rfl fun a ha => by simp [ha]
      _ = (s.card : ℝ) * (s.card : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.card_ne_zero)

private lemma exists_unif {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    ∃ D : FinDist α, ∀ a, D.pmf a = @ite ℝ (a ∈ s) (Classical.propDecidable _) (s.card : ℝ)⁻¹ 0 := by
  refine ⟨unifAux s hs, fun a => ?_⟩
  classical
  simp [unifAux]

/-- Uniform distribution over a nonempty `Finset` (kernel-opaque via `Classical.choose`). -/
def unif {α : Type*} (s : Finset α) (hs : s.Nonempty) : FinDist α :=
  Classical.choose (exists_unif s hs)

/-- Uniform distribution over any nonempty finite type. -/
def unifType (α : Type*) [Fintype α] [Nonempty α] : FinDist α :=
  unif Finset.univ Finset.univ_nonempty

@[simp]
lemma pmf_unifType {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (unifType α).pmf a = (Fintype.card α : ℝ)⁻¹ := by
  classical
  have h := Classical.choose_spec (exists_unif (Finset.univ : Finset α) Finset.univ_nonempty) a
  change (unif Finset.univ Finset.univ_nonempty).pmf a = _
  unfold unif
  rw [h, @if_pos _ _ (Finset.mem_univ a)]
  rfl

lemma map_bijective_unifType {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α → β) (he : Function.Bijective e) :
    (unifType α).map e = unifType β := by
  classical
  ext b
  rw [pmf_map_fintype, pmf_unifType]
  obtain ⟨a, ha, huniq⟩ := he.existsUnique b
  have hfilt : Finset.univ.filter (fun x => e x = b) = {a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => huniq x hx, fun hx => hx ▸ ha⟩
  rw [hfilt, Finset.sum_singleton, pmf_unifType, Fintype.card_of_bijective he]

/-- A surjective additive group homomorphism between finite abelian groups maps the uniform
distribution to the uniform distribution. -/
lemma map_surjective_addHom_unifType {V W : Type*}
    [AddCommGroup V] [Fintype V] [Nonempty V]
    [AddCommGroup W] [Fintype W] [Nonempty W]
    (L : V →+ W) (hsurj : Function.Surjective L) :
    (unifType V).map L = unifType W := by
  classical
  ext w
  rw [pmf_map_fintype, pmf_unifType]
  obtain ⟨v₀, rfl⟩ := hsurj w
  have hconst : ∀ y : W, (Finset.univ.filter (fun v : V => L v = y)).card =
      (Finset.univ.filter (fun v : V => v ∈ AddMonoidHom.ker L)).card := by
    intro y
    obtain ⟨vy, rfl⟩ := hsurj y
    refine Finset.card_bij (fun v _ => v - vy) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [AddMonoidHom.mem_ker, map_sub, hv, sub_self]
    · intro v₁ _ v₂ _ h; exact sub_left_inj.mp h
    · intro u hu
      refine ⟨u + vy, ?_, add_sub_cancel_right u vy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [map_add, AddMonoidHom.mem_ker.mp hu, zero_add]
  have hpart : Fintype.card V = Fintype.card W *
      (Finset.univ.filter (fun v : V => v ∈ AddMonoidHom.ker L)).card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset W))
        (fun y : W => Finset.univ.filter (fun v : V => L v = y)) := by
      intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
    have hbi : (Finset.univ : Finset W).biUnion
        (fun y : W => Finset.univ.filter (fun v : V => L v = y)) = Finset.univ := by
      ext v; simp
    calc
      Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = ((Finset.univ : Finset W).biUnion
            (fun y : W => Finset.univ.filter (fun v : V => L v = y))).card := by rw [hbi]
      _ = ∑ y : W, (Finset.univ.filter (fun v : V => L v = y)).card :=
            Finset.card_biUnion hdisj
      _ = Fintype.card W *
            (Finset.univ.filter (fun v : V => v ∈ AddMonoidHom.ker L)).card := by
            simp [hconst]
  have hker_pos : 0 < (Finset.univ.filter (fun v : V => v ∈ AddMonoidHom.ker L)).card := by
    refine Finset.card_pos.mpr ⟨0, ?_⟩
    simp
  calc
    (∑ a ∈ Finset.univ.filter (fun a => L a = L v₀), (unifType V).pmf a)
      = ((Finset.univ.filter (fun v : V => v ∈ AddMonoidHom.ker L)).card : ℝ) *
          (Fintype.card V : ℝ)⁻¹ := by
          simp [pmf_unifType, hconst (L v₀)]
    _ = (Fintype.card W : ℝ)⁻¹ := by
          rw [hpart, Nat.cast_mul]
          have hker_ne :
              ((Finset.univ.filter (fun v : V => v ∈ AddMonoidHom.ker L)).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr hker_pos.ne'
          have hW_ne : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp

/-- A surjective linear map between finite vector spaces maps the uniform distribution to uniform. -/
lemma map_surjective_linear_unifType {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W]
    (L : V →ₗ[K] W) (hsurj : Function.Surjective L) :
    (unifType V).map L = unifType W :=
  letI : Nonempty V := ⟨0⟩
  letI : Nonempty W := ⟨0⟩
  map_surjective_addHom_unifType L.toAddMonoidHom hsurj

lemma piFintype_unifType {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    piFintype (fun i => unifType (α i)) = unifType (∀ i, α i) := by
  ext f
  simp [pmf_piFintype, pmf_unifType, Finset.prod_inv_distrib]

/-! ## Bernoulli Distributions over `𝔽₂` -/

/-- Auxiliary concrete Bernoulli distribution `Ber(p)` over `F2`. -/
private def berAux (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist F2 where
  pmf := Finsupp.equivFunOnFinite.symm (fun b : F2 => if b = 0 then 1 - p else p)
  nonneg b := by
    change 0 ≤ (if b = 0 then 1 - p else p)
    split_ifs <;> linarith
  sum_one := by
    classical
    rw [Finsupp.sum]
    have hsub : (∑ b ∈ (Finsupp.equivFunOnFinite.symm
        (fun b : F2 => if b = 0 then 1 - p else p)).support,
        (Finsupp.equivFunOnFinite.symm (fun b : F2 => if b = 0 then 1 - p else p)) b) =
        ∑ b : F2, (if b = 0 then 1 - p else p) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
        Finsupp.notMem_support_iff.mp hb
    rw [hsub]
    have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair f2_one_ne_zero.symm]
    simp

private lemma exists_ber (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ D : FinDist F2, D.pmf 0 = 1 - p ∧ D.pmf 1 = p := by
  refine ⟨berAux p hp0 hp1, rfl, ?_⟩
  change (if (1 : F2) = 0 then 1 - p else p) = p
  simp

/-- Bernoulli distribution `Ber(p)` over `F2` (kernel-opaque via `Classical.choose`). -/
def ber (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist F2 :=
  Classical.choose (exists_ber p hp0 hp1)

@[simp]
lemma pmf_ber_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ber p hp0 hp1).pmf 0 = 1 - p :=
  (Classical.choose_spec (exists_ber p hp0 hp1)).1

@[simp]
lemma pmf_ber_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ber p hp0 hp1).pmf 1 = p :=
  (Classical.choose_spec (exists_ber p hp0 hp1)).2

lemma expect_ber (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : F2 → ℝ) :
    (ber p hp0 hp1).expect g = (1 - p) * g 0 + p * g 1 := by
  rw [expect_fintype]
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair f2_one_ne_zero.symm, pmf_ber_zero, pmf_ber_one]

lemma expect_ber_charF2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ber p hp0 hp1).expect charF2 = 1 - 2 * p := by
  rw [expect_ber, charF2_zero, charF2_one]
  ring

lemma expect_ber_bitReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ber p hp0 hp1).expect bitReal = p := by
  rw [expect_ber, bitReal_zero, bitReal_one]
  ring

/-- Characterization of distributions on `F2` by their Fourier bias `𝔼[(-1)^b]`. -/
lemma eq_ber_of_expect_charF2 (d : FinDist F2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hchar : d.expect charF2 = 1 - 2 * p) :
    d = ber p hp0 hp1 := by
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  have hsum : d.pmf 0 + d.pmf 1 = 1 := by
    have hs := d.sum_fintype
    rw [huniv, Finset.sum_pair f2_one_ne_zero.symm] at hs
    exact hs
  have hdiff : d.pmf 0 - d.pmf 1 = 1 - 2 * p := by
    rw [expect_fintype, huniv, Finset.sum_pair f2_one_ne_zero.symm,
      charF2_zero, charF2_one] at hchar
    linarith
  ext b
  rcases f2_eq_zero_or_one b with rfl | rfl
  · rw [pmf_ber_zero]; linarith
  · rw [pmf_ber_one]; linarith

/-- Product distribution `Ber(p)^n` on `Fin n → F2`. -/
def berVec (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Fin n → F2) :=
  piFintype (fun _ : Fin n => ber p hp0 hp1)

/-- Matrix Bernoulli distribution `Ber(p)^{m × n}`. -/
def berMat (m n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist (Matrix (Fin m) (Fin n) F2) :=
  (piFintype (fun _ : Fin m × Fin n => ber p hp0 hp1)).map (fun f i j => f (i, j))

/-! ## Distinguishing Advantage and Tail Inequalities -/

/-- Advantage `|𝔼_{d₀}[acc] - 𝔼_{d₁}[acc]|` of an acceptance-probability function `acc : α → [0,1]`. -/
def adv {α : Type*} (d₀ d₁ : FinDist α) (acc : α → ℝ) : ℝ :=
  |d₀.expect acc - d₁.expect acc|

lemma adv_symm {α : Type*} (d₀ d₁ : FinDist α) (acc : α → ℝ) :
    adv d₀ d₁ acc = adv d₁ d₀ acc :=
  abs_sub_comm _ _

lemma adv_triangle {α : Type*} (d₀ d₁ d₂ : FinDist α) (acc : α → ℝ) :
    adv d₀ d₂ acc ≤ adv d₀ d₁ acc + adv d₁ d₂ acc :=
  abs_sub_le (d₀.expect acc) (d₁.expect acc) (d₂.expect acc)

lemma adv_chain {α : Type*} : ∀ (k : ℕ) (H : Fin (k + 1) → FinDist α) (acc : α → ℝ),
    adv (H 0) (H (Fin.last k)) acc ≤
      ∑ i : Fin k, adv (H i.castSucc) (H i.succ) acc
  | 0, _, _ => by simp [adv]
  | k + 1, H, acc => by
      have ih := adv_chain k (fun i => H i.castSucc) acc
      have h0 : (Fin.castSucc (0 : Fin (k + 1))) = (0 : Fin (k + 2)) := rfl
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
      have hcomm : ∀ i : Fin k, i.succ.castSucc = i.castSucc.succ := by
        intro i; ext; simp
      rw [h0] at ih
      calc
        adv (H 0) (H (Fin.last (k + 1))) acc
          ≤ adv (H 0) (H (Fin.last k).castSucc) acc +
              adv (H (Fin.last k).castSucc) (H (Fin.last (k + 1))) acc :=
            adv_triangle _ _ _ _
        _ ≤ (∑ i : Fin k, adv (H i.castSucc.castSucc) (H i.succ.castSucc) acc) +
              adv (H (Fin.last k).castSucc) (H (Fin.last k).succ) acc := by
            rw [hlast]
            exact add_le_add ih le_rfl
        _ = ∑ i : Fin (k + 1), adv (H i.castSucc) (H i.succ) acc := by
            rw [Fin.sum_univ_castSucc]
            congr 1

/-- A time-graded quantum or classical Boolean distinguisher on classical inputs `α`,
represented by its runtime bound `time` and acceptance-probability map `acc : α → [0, 1]`. -/
structure Distinguisher (α : Type*) where
  time : ℕ
  acc : α → ℝ
  acc_nonneg : ∀ a, 0 ≤ acc a
  acc_le_one : ∀ a, acc a ≤ 1

/-- Markov's inequality on `FinDist`. -/
lemma markov_ge {α : Type*} (d : FinDist α) {g : α → ℝ} {t : ℝ}
    (hg : ∀ a, 0 ≤ g a) (ht : 0 < t) :
    d.prob (fun a => t ≤ g a) ≤ d.expect g / t := by
  classical
  rw [le_div_iff₀ ht, prob]
  calc
    d.expect (fun a => if t ≤ g a then (1 : ℝ) else 0) * t
      = d.expect (fun a => (if t ≤ g a then (1 : ℝ) else 0) * t) := by
          unfold expect Finsupp.sum
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by dsimp; ring
    _ ≤ d.expect g := by
          refine expect_mono d fun a => ?_
          by_cases h : t ≤ g a
          · simp [h]
          · simp [h, hg a]

/-- Scalar Hoeffding inequality `(1 - p) e^{-t p} + p e^{t(1 - p)} ≤ e^{t^2 / 8}`. -/
lemma hoeffding_scalar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (t * (-p)) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  let μ0 : MeasureTheory.Measure ℝ := ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (0 : ℝ)
  let μ1 : MeasureTheory.Measure ℝ := ENNReal.ofReal p • MeasureTheory.Measure.dirac (1 : ℝ)
  let μ : MeasureTheory.Measure ℝ := μ0 + μ1
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, μ0, μ1, MeasureTheory.Measure.coe_add, MeasureTheory.Measure.coe_smul,
      Pi.add_apply, Pi.smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    simp
  have hmean : ∫ x, x ∂μ = p := by
    have hi0 : MeasureTheory.Integrable (fun x : ℝ => x) μ0 :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi1 : MeasureTheory.Integrable (fun x : ℝ => x) μ1 :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    change ∫ x, x ∂(μ0 + μ1) = p
    rw [MeasureTheory.integral_add_measure hi0 hi1]
    simp [μ0, μ1, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  have hIcc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_iff]
    have hsub : {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} ⊆ ({0, 1} : Set ℝ)ᶜ := by
      intro x hx hmem
      rcases hmem with rfl | rfl <;> apply hx <;> norm_num
    refine MeasureTheory.measure_mono_null hsub ?_
    simp [μ, μ0, μ1]
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
    (X := fun x : ℝ => x) aemeasurable_id hIcc
  have hmgf := hsubG.mgf_le t
  unfold ProbabilityTheory.mgf at hmgf
  rw [hmean] at hmgf
  have hint : ∫ x, Real.exp (t * (x - p)) ∂μ =
      (1 - p) * Real.exp (t * (-p)) + p * Real.exp (t * (1 - p)) := by
    have hi0 : MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * (x - p))) μ0 :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi1 : MeasureTheory.Integrable (fun x : ℝ => Real.exp (t * (x - p))) μ1 :=
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    change ∫ x, Real.exp (t * (x - p)) ∂(μ0 + μ1) = _
    rw [MeasureTheory.integral_add_measure hi0 hi1]
    simp [μ0, μ1, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  rw [hint] at hmgf
  refine hmgf.trans ?_
  apply Real.exp_le_exp.mpr
  have hnorm : ((‖(1 : ℝ) - 0‖₊ / 2 : NNReal) ^ 2 : NNReal) = (1 / 4 : NNReal) := by
    ext; norm_num
  rw [hnorm]
  norm_num
  linarith

/-- Upper Hoeffding tail bound for `Ber(p)^N`:
`Pr[wt(e) ≥ (p + γ) N] ≤ exp(-2 γ² N)` for `γ ≥ 0`. -/
lemma hoeffding_berVec_ge (N : ℕ) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) :
    (berVec N p hp0 hp1).prob (fun e => (p + γ) * (N : ℝ) ≤ (wt e : ℝ)) ≤
      Real.exp (-2 * γ ^ 2 * (N : ℝ)) := by
  by_cases hγ0 : γ = 0
  · subst hγ0; simp [prob_le_one]
  have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
  by_cases hN0 : N = 0
  · subst hN0; simp [prob_le_one]
  set t : ℝ := 4 * γ
  let d := berVec N p hp0 hp1
  let g : (Fin N → F2) → ℝ := fun e => ∏ i : Fin N, Real.exp (t * (bitReal (e i) - p))
  have hg_eq : ∀ e : Fin N → F2, g e = Real.exp (t * ((wt e : ℝ) - p * (N : ℝ))) := by
    intro e
    simp only [g, ← Real.exp_sum, wt_eq_sum_bitReal]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [mul_comm p]
  have hprob : d.prob (fun e => (p + γ) * (N : ℝ) ≤ (wt e : ℝ)) ≤
      d.prob (fun e => Real.exp (t * γ * (N : ℝ)) ≤ g e) := by
    refine prob_mono d fun e he => ?_
    rw [hg_eq e]
    apply Real.exp_le_exp.mpr
    nlinarith
  refine hprob.trans ?_
  have hmark := markov_ge d (g := g) (t := Real.exp (t * γ * (N : ℝ)))
    (fun e => by rw [hg_eq]; positivity) (Real.exp_pos _)
  refine hmark.trans ?_
  have hexp : d.expect g ≤ (Real.exp (t ^ 2 / 8)) ^ N := by
    have hprod := expect_piFintype_prod (fun _ : Fin N => ber p hp0 hp1) Finset.univ
      (fun _ b => Real.exp (t * (bitReal b - p)))
    change (piFintype (fun _ : Fin N => ber p hp0 hp1)).expect
      (fun e => ∏ i ∈ Finset.univ, Real.exp (t * (bitReal (e i) - p))) ≤ _
    rw [hprod]
    calc
      (∏ _i ∈ (Finset.univ : Finset (Fin N)),
          (ber p hp0 hp1).expect (fun b => Real.exp (t * (bitReal b - p))))
        ≤ ∏ _i ∈ (Finset.univ : Finset (Fin N)), Real.exp (t ^ 2 / 8) := by
            refine Finset.prod_le_prod (fun _ _ => expect_nonneg _ fun _ => (Real.exp_pos _).le) ?_
            intro _ _
            rw [expect_ber, bitReal_zero, bitReal_one]
            simpa using hoeffding_scalar hp0 hp1 t
      _ = (Real.exp (t ^ 2 / 8)) ^ N := by simp
  calc
    d.expect g / Real.exp (t * γ * (N : ℝ))
      ≤ (Real.exp (t ^ 2 / 8)) ^ N / Real.exp (t * γ * (N : ℝ)) := by
          gcongr
    _ = Real.exp ((N : ℝ) * (t ^ 2 / 8) - t * γ * (N : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_sub]
    _ = Real.exp (-2 * γ ^ 2 * (N : ℝ)) := by
          congr 1; simp only [t]; ring

/-- Lower Hoeffding tail bound for `Ber(p)^N`:
`Pr[wt(e) ≤ (p - γ) N] ≤ exp(-2 γ² N)` for `γ ≥ 0`. -/
lemma hoeffding_berVec_le (N : ℕ) {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 0 ≤ γ) :
    (berVec N p hp0 hp1).prob (fun e => (wt e : ℝ) ≤ (p - γ) * (N : ℝ)) ≤
      Real.exp (-2 * γ ^ 2 * (N : ℝ)) := by
  by_cases hγ0 : γ = 0
  · subst hγ0; simp [prob_le_one]
  have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
  set t : ℝ := -4 * γ
  let d := berVec N p hp0 hp1
  let g : (Fin N → F2) → ℝ := fun e => ∏ i : Fin N, Real.exp (t * (bitReal (e i) - p))
  have hg_eq : ∀ e : Fin N → F2, g e = Real.exp (t * ((wt e : ℝ) - p * (N : ℝ))) := by
    intro e
    simp only [g, ← Real.exp_sum, wt_eq_sum_bitReal]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [mul_comm p]
  have hprob : d.prob (fun e => (wt e : ℝ) ≤ (p - γ) * (N : ℝ)) ≤
      d.prob (fun e => Real.exp (4 * γ ^ 2 * (N : ℝ)) ≤ g e) := by
    refine prob_mono d fun e he => ?_
    rw [hg_eq e]
    apply Real.exp_le_exp.mpr
    simp only [t]
    nlinarith
  refine hprob.trans ?_
  have hmark := markov_ge d (g := g) (t := Real.exp (4 * γ ^ 2 * (N : ℝ)))
    (fun e => by rw [hg_eq]; positivity) (Real.exp_pos _)
  refine hmark.trans ?_
  have hexp : d.expect g ≤ (Real.exp (t ^ 2 / 8)) ^ N := by
    have hprod := expect_piFintype_prod (fun _ : Fin N => ber p hp0 hp1) Finset.univ
      (fun _ b => Real.exp (t * (bitReal b - p)))
    change (piFintype (fun _ : Fin N => ber p hp0 hp1)).expect
      (fun e => ∏ i ∈ Finset.univ, Real.exp (t * (bitReal (e i) - p))) ≤ _
    rw [hprod]
    calc
      (∏ _i ∈ (Finset.univ : Finset (Fin N)),
          (ber p hp0 hp1).expect (fun b => Real.exp (t * (bitReal b - p))))
        ≤ ∏ _i ∈ (Finset.univ : Finset (Fin N)), Real.exp (t ^ 2 / 8) := by
            refine Finset.prod_le_prod (fun _ _ => expect_nonneg _ fun _ => (Real.exp_pos _).le) ?_
            intro _ _
            rw [expect_ber, bitReal_zero, bitReal_one]
            simpa using hoeffding_scalar hp0 hp1 t
      _ = (Real.exp (t ^ 2 / 8)) ^ N := by simp
  calc
    d.expect g / Real.exp (4 * γ ^ 2 * (N : ℝ))
      ≤ (Real.exp (t ^ 2 / 8)) ^ N / Real.exp (4 * γ ^ 2 * (N : ℝ)) := by gcongr
    _ = Real.exp ((N : ℝ) * (t ^ 2 / 8) - 4 * γ ^ 2 * (N : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_sub]
    _ = Real.exp (-2 * γ ^ 2 * (N : ℝ)) := by
          congr 1; simp only [t]; ring

/-- Combinatorial identity: `binom(wt(v), s) = ∑_{|J| = s} ∏_{j ∈ J} bitReal(v_j)`. -/
lemma choose_wt_eq_sum_powersetCard {n : ℕ} (v : Fin n → F2) (s : ℕ) :
    ((wt v).choose s : ℝ) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∏ j ∈ J, bitReal (v j) := by
  classical
  let S₁ := Finset.univ.filter (fun j : Fin n => v j ≠ 0)
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (∏ j ∈ J, bitReal (v j)) = if J ⊆ S₁ then (1 : ℝ) else 0 := by
    intro J _
    by_cases hsub : J ⊆ S₁
    · rw [if_pos hsub]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj1 : v j ≠ 0 := (Finset.mem_filter.mp (hsub hj)).2
      simp [bitReal, hj1]
    · rw [if_neg hsub]
      rw [Finset.not_subset] at hsub
      obtain ⟨j, hjJ, hjnot⟩ := hsub
      have hj0 : v j = 0 := by
        by_contra hne
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      exact Finset.prod_eq_zero hjJ (by simp [bitReal, hj0])
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun J => J ⊆ S₁) =
      S₁.powersetCard s := by
    ext J
    simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt]
  simp [wt, S₁]

/-- Factorial-moment Markov inequality used in Theorem 7.2:
if `𝔼[∏_{j ∈ J} bitReal(χ_j)] ≤ q` for every `s`-subset `J ⊆ [n]` and `1 ≤ s ≤ t + 1`,
then `Pr[wt(χ) > t] ≤ binom(n, s) * q / binom(t + 1, s)`. -/
lemma factorial_moment_markov {n s t : ℕ} (d : FinDist (Fin n → F2)) {q : ℝ}
    (hs : s ≤ t + 1)
    (hmom : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      d.expect (fun χ => ∏ j ∈ J, bitReal (χ j)) ≤ q) :
    d.prob (fun χ => t < wt χ) ≤
      ((n.choose s : ℝ) * q) / ((t + 1).choose s : ℝ) := by
  have hden_pos : (0 : ℝ) < ((t + 1).choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hsub : d.prob (fun χ => t < wt χ) ≤
      d.prob (fun χ => ((t + 1).choose s : ℝ) ≤ ((wt χ).choose s : ℝ)) := by
    refine prob_mono d fun χ hlt => ?_
    exact Nat.cast_le.mpr (Nat.choose_le_choose s hlt)
  refine hsub.trans ?_
  refine (markov_ge d (fun χ => Nat.cast_nonneg _) hden_pos).trans ?_
  gcongr
  simp_rw [choose_wt_eq_sum_powersetCard]
  rw [expect_finset_sum]
  calc
    (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        d.expect (fun χ => ∏ j ∈ J, bitReal (χ j)))
      ≤ ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard s, q :=
          Finset.sum_le_sum hmom
    _ = (n.choose s : ℝ) * q := by simp

attribute [irreducible] pure bind map prod piFintype unif unifType ber

end FinDist

end RMCompactHE
