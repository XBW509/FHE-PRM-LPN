/-
  RMCompactHE/LinearTests.lean
  Section 5.1 (Evaluation Attacks, Linear Tests, and Annihilators):
  - Theorem 5.1 (`thm_top_linear_bound`, `thm:top-linear-bound`):
    Exponential bias bound `0 ≤ 𝔼_E[(-1)^{ψ(π_{D*}(E))}] ≤ ((h_mask - 1) 2^{-choose(2d*, d*)})^{L_sum}`
    against every nonzero top-degree `𝔽₂`-linear test `ψ`, plus `(c k / 2) 2^{q_lin / 2} β_max`
    non-adaptive (`U`-dependent) and `(c k / 2) 2^{q_lin} β_max` adaptive (`U`-dependent,
    interleaved multi-column) `DPRMLPN` distinguishing bounds.
  - Proposition 5.2 (`prop_zero_slice`, `prop:zero-slice`):
    (1) Point-evaluation LPN marginal `Ber(p)`, `(2^{d*+1} - 1)`-wise independence across all
        `D* ≤ m` (including `D* = m`), and `≤ (n + 1) 2^{wt x}` ANF coefficient reads;
    (2) Subcube (`M(D*, m) > n`) and sunflower (`m ≥ n + D*`) left-kernel linear tests with zero
        uniform bias and real bias lower bounds `2^{-L_sum M(d*, k_min)}` and
        `2^{-L_sum choose(D*, d*)}`;
    (3) Product-codeword annihilators `g* ∈ RM(L_sum d*, m)` (`g*(0) = 1`, `g* E = 0`) with
        probability `(1 - 2^{-h_mask})^{L_sum} ≥ 7/8` (`h_mask ≥ clog 2 L_sum + 3`), secret
        invariance of `dim ker(Φ_syz)`, `2^{-n/2}` statistical-distance bound when `m' ≤ D_ann`
        or `M(D*, m') ≤ n/2` (`2 D_ann ≤ n`), and codomain lower bound
        `M(D_ann + D*, m') ≥ 2^{L_sum d*}` whenever `m' > D_ann`.
-/
import RMCompactHE.HardnessDefs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## General Helper Lemmas -/

/-- Column vector of ANF coefficients of degree `≤ D` in `m` variables. -/
abbrev ColVec (D m : ℕ) := {I : Finset (Fin m) // I.card ≤ D} → F2

lemma FinDist.map_map {α β γ : Type*} (f : α → β) (g : β → γ) (d : FinDist α) :
    (d.map f).map g = d.map (g ∘ f) := by
  ext c
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob_map,
    FinDist.prob_map]
  rfl

private lemma ite_congr_iff_lt {P Q : Prop} {hP : Decidable P} {hQ : Decidable Q}
    {α : Type*} {a b : α} (hiff : P ↔ Q) :
    @ite α P hP a b = @ite α Q hQ a b := by
  by_cases h : P
  · rw [@if_pos P hP h, @if_pos Q hQ (hiff.mp h)]
  · rw [@if_neg P hP h, @if_neg Q hQ (fun hq => h (hiff.mpr hq))]

lemma charF2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F2) :
    charF2 (∑ i ∈ s, f i) = ∏ i ∈ s, charF2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charF2_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, charF2_add, ih]

lemma abs_charF2 (b : F2) : |charF2 b| = 1 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> norm_num [charF2_zero, charF2_one]

lemma charF2_sq (b : F2) : (charF2 b) ^ 2 = 1 := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;> norm_num [charF2_zero, charF2_one]

lemma abs_expect_charF2_le_one {α : Type*} (d : FinDist α) (g : α → F2) :
    |d.expect (fun a => charF2 (g a))| ≤ 1 := by
  calc
    |d.expect (fun a => charF2 (g a))|
      ≤ d.expect (fun a => |charF2 (g a)|) := FinDist.abs_expect_le d _
    _ = d.expect (fun _ => (1 : ℝ)) :=
          FinDist.expect_congr d (fun a _ => abs_charF2 (g a))
    _ = 1 := FinDist.expect_const d 1

/-- Expectation of `(-1)^{φ(x)}` over `x ← Unif(V)` equals `1` if `φ = 0` and `0` otherwise. -/
lemma expect_unifType_charF2_addHom {V : Type*} [AddCommGroup V] [Fintype V]
    (φ : V →+ F2) :
    (FinDist.unifType V).expect (fun v => charF2 (φ v)) =
      if (∀ v : V, φ v = 0) then 1 else 0 := by
  classical
  by_cases hall : ∀ v : V, φ v = 0
  · rw [if_pos hall]
    refine (FinDist.expect_congr _ fun v _ => ?_).trans (FinDist.expect_const _ 1)
    rw [hall v, charF2_zero]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    have hv1 : φ v₀ = 1 := by
      rcases f2_eq_zero_or_one (φ v₀) with h0 | h1
      · exact (hv₀ h0).elim
      · exact h1
    have hsurj : Function.Surjective φ := by
      intro b
      rcases f2_eq_zero_or_one b with rfl | rfl
      · exact ⟨0, map_zero φ⟩
      · exact ⟨v₀, hv1⟩
    have hpush := FinDist.map_surjective_addHom_unifType φ hsurj
    have hexp : (FinDist.unifType V).expect (fun v => charF2 (φ v)) =
        (FinDist.unifType F2).expect charF2 := by
      rw [← hpush, FinDist.expect_map]
    rw [hexp, FinDist.expect_fintype]
    have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
    have hcard : (Fintype.card F2 : ℝ) = 2 := by
      have h : Fintype.card F2 = 2 := by decide
      exact_mod_cast h
    rw [huniv, Finset.sum_pair f2_one_ne_zero.symm, FinDist.pmf_unifType,
      FinDist.pmf_unifType, hcard, charF2_zero, charF2_one]
    ring

/-! ## Exterior Algebra Basis, Associativity, and Iterated Products -/

/-- Basis `D`-form `e_A ∈ Λ^D(𝔽₂^m)`. -/
def extBasis {D m : ℕ} (A : {S : Finset (Fin m) // S.card = D}) : ExtForm D m :=
  fun I => if I = A then 1 else 0

/-- Degree-equality cast `Λ^{D₁}(𝔽₂^m) ≃ₗ[𝔽₂] Λ^{D₂}(𝔽₂^m)` along `D₁ = D₂`. -/
def extCast {D₁ D₂ m : ℕ} (h : D₁ = D₂) : ExtForm D₁ m ≃ₗ[F2] ExtForm D₂ m where
  toFun ω I := ω ⟨I.1, I.2.trans h.symm⟩
  invFun ω I := ω ⟨I.1, I.2.trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma extCast_rfl {D m : ℕ} (ω : ExtForm D m) : extCast rfl ω = ω := rfl

lemma extCast_trans {D₁ D₂ D₃ m : ℕ} (h₁ : D₁ = D₂) (h₂ : D₂ = D₃) (ω : ExtForm D₁ m) :
    extCast h₂ (extCast h₁ ω) = extCast (h₁.trans h₂) ω := rfl

@[simp]
lemma extCast_basis {D₁ D₂ m : ℕ} (h : D₁ = D₂) (A : {S : Finset (Fin m) // S.card = D₁}) :
    extCast h (extBasis A) = extBasis ⟨A.1, A.2.trans h⟩ := by
  ext ⟨I, hI⟩
  dsimp [extCast, extBasis]
  by_cases hIA : I = A.1
  · rw [if_pos (Subtype.ext hIA), if_pos (Subtype.ext hIA)]
  · rw [if_neg (fun hEq => hIA (congrArg Subtype.val hEq)),
        if_neg (fun hEq => hIA (congrArg Subtype.val hEq))]

lemma extWedge_extCast_left {d₁ d₁' d₂ m : ℕ} (h : d₁ = d₁')
    (α : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge (extCast h α) β = extCast (by omega : d₁ + d₂ = d₁' + d₂) (extWedge α β) := by
  subst h; rfl

lemma extWedge_extCast_right {d₁ d₂ d₂' m : ℕ} (h : d₂ = d₂')
    (α : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge α (extCast h β) = extCast (by omega : d₁ + d₂ = d₁ + d₂') (extWedge α β) := by
  subst h; rfl

lemma extForm_eq_sum_basis {D m : ℕ} (ω : ExtForm D m) :
    ω = ∑ A : {S : Finset (Fin m) // S.card = D}, (ω A) • extBasis A := by
  ext I
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extBasis]
  rw [Finset.sum_eq_single I]
  · simp
  · intro A _ hne; simp [hne.symm]
  · intro hnot; exact (hnot (Finset.mem_univ I)).elim

/-- Exterior product of two basis forms `e_A ∧ e_B`: equals `e_{A ∪ B}` if `Disjoint A B`,
and `0` otherwise. -/
lemma extWedge_basis {d₁ d₂ m : ℕ}
    (A : {S : Finset (Fin m) // S.card = d₁})
    (B : {S : Finset (Fin m) // S.card = d₂}) :
    extWedge (extBasis A) (extBasis B) =
      if hdisj : Disjoint A.1 B.1 then
        extBasis ⟨A.1 ∪ B.1, by rw [Finset.card_union_of_disjoint hdisj, A.2, B.2]⟩
      else 0 := by
  ext ⟨I, hI⟩
  unfold extWedge extBasis
  by_cases hdisj : Disjoint A.1 B.1
  · rw [dif_pos hdisj]
    dsimp only
    by_cases hEq : I = A.1 ∪ B.1
    · have hEqSub : (⟨I, hI⟩ : {S : Finset (Fin m) // S.card = d₁ + d₂}) =
          ⟨A.1 ∪ B.1, by rw [Finset.card_union_of_disjoint hdisj, A.2, B.2]⟩ :=
        Subtype.ext hEq
      rw [if_pos hEqSub]
      have hA_mem : A.1 ∈ I.powersetCard d₁ := by
        rw [Finset.mem_powersetCard, hEq]
        exact ⟨Finset.subset_union_left, A.2⟩
      rw [Finset.sum_eq_single ⟨A.1, hA_mem⟩]
      · have hsdiff : I \ A.1 = B.1 := by
          rw [hEq]
          exact Finset.union_sdiff_cancel_left hdisj
        rw [if_pos (Subtype.ext rfl), if_pos (Subtype.ext hsdiff), mul_one]
      · intro S _ hne
        have hneA : (⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩ :
            {S : Finset (Fin m) // S.card = d₁}) ≠ A := by
          intro h
          have hval : S.1 = A.1 := congrArg Subtype.val h
          exact hne (Subtype.ext hval)
        rw [if_neg hneA, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hNeSub : (⟨I, hI⟩ : {S : Finset (Fin m) // S.card = d₁ + d₂}) ≠
          ⟨A.1 ∪ B.1, by rw [Finset.card_union_of_disjoint hdisj, A.2, B.2]⟩ :=
        fun h => hEq (congrArg Subtype.val h)
      rw [if_neg hNeSub]
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hSA : S.1 = A.1
      · have hSB : I \ S.1 ≠ B.1 := by
          intro hB
          apply hEq
          rw [← hB, ← hSA]
          exact (Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp S.2).1).symm
        rw [if_pos (Subtype.ext hSA), one_mul, if_neg (fun h => hSB (congrArg Subtype.val h))]
      · have hneA : (⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩ :
            {S : Finset (Fin m) // S.card = d₁}) ≠ A :=
          fun h => hSA (congrArg Subtype.val h)
        rw [if_neg hneA, zero_mul]
  · rw [dif_neg hdisj]
    change _ = (0 : F2)
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hSA : S.1 = A.1
    · have hSB : I \ S.1 ≠ B.1 := by
        intro hB
        apply hdisj
        rw [← hSA, ← hB]
        exact disjoint_sdiff_self_right
      rw [if_pos (Subtype.ext hSA), one_mul, if_neg (fun h => hSB (congrArg Subtype.val h))]
    · have hneA : (⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩ :
          {S : Finset (Fin m) // S.card = d₁}) ≠ A :=
        fun h => hSA (congrArg Subtype.val h)
      rw [if_neg hneA, zero_mul]

lemma extWedge_smul_left {d₁ d₂ m : ℕ} (c : F2) (α : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge (c • α) β = c • extWedge α β := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> simp

lemma extWedge_smul_right {d₁ d₂ m : ℕ} (c : F2) (α : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge α (c • β) = c • extWedge α β := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> simp

lemma extWedge_sum_left {ι : Type*} (s : Finset ι) {d₁ d₂ m : ℕ}
    (f : ι → ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge (∑ i ∈ s, f i) β = ∑ i ∈ s, extWedge (f i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, extWedge_add_left, ih, Finset.sum_insert ha]

lemma extWedge_sum_right {ι : Type*} (s : Finset ι) {d₁ d₂ m : ℕ}
    (α : ExtForm d₁ m) (g : ι → ExtForm d₂ m) :
    extWedge α (∑ i ∈ s, g i) = ∑ i ∈ s, extWedge α (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, extWedge_add_right, ih, Finset.sum_insert ha]

/-- Associativity of `extWedge`: `(α ∧ β) ∧ γ = α ∧ (β ∧ γ)` up to degree cast. -/
lemma extWedge_assoc {d₁ d₂ d₃ m : ℕ}
    (α : ExtForm d₁ m) (β : ExtForm d₂ m) (γ : ExtForm d₃ m) :
    extCast (Nat.add_assoc d₁ d₂ d₃) (extWedge (extWedge α β) γ) =
      extWedge α (extWedge β γ) := by
  ext ⟨I, hI⟩
  change (extWedge (extWedge α β) γ) ⟨I, by omega⟩ = (extWedge α (extWedge β γ)) ⟨I, hI⟩
  unfold extWedge
  dsimp only
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ =>
      let AB := p.1
      let A := p.2
      have hAB_sub : AB.1 ⊆ I := (Finset.mem_powersetCard.mp AB.2).1
      have hAB_card : AB.1.card = d₁ + d₂ := (Finset.mem_powersetCard.mp AB.2).2
      have hA_sub_AB : A.1 ⊆ AB.1 := (Finset.mem_powersetCard.mp A.2).1
      have hA_card : A.1.card = d₁ := (Finset.mem_powersetCard.mp A.2).2
      have hA_sub_I : A.1 ⊆ I := hA_sub_AB.trans hAB_sub
      have hB_sub : AB.1 \ A.1 ⊆ I \ A.1 := Finset.sdiff_subset_sdiff hAB_sub Subset.rfl
      have hB_card : (AB.1 \ A.1).card = d₂ := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub_AB, hAB_card, hA_card]
        omega
      ⟨⟨A.1, Finset.mem_powersetCard.mpr ⟨hA_sub_I, hA_card⟩⟩,
       ⟨AB.1 \ A.1, Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩⟩⟩)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  · intro p₁ _ p₂ _ hEq
    rcases p₁ with ⟨AB₁, A₁⟩
    rcases p₂ with ⟨AB₂, A₂⟩
    have hA_eq : A₁.1 = A₂.1 := congrArg (fun q => q.1.1) hEq
    have hB_eq : AB₁.1 \ A₁.1 = AB₂.1 \ A₂.1 := congrArg (fun q => q.2.1) hEq
    have hAB_eq : AB₁.1 = AB₂.1 := by
      have h1 : A₁.1 ⊆ AB₁.1 := (Finset.mem_powersetCard.mp A₁.2).1
      have h2 : A₂.1 ⊆ AB₂.1 := (Finset.mem_powersetCard.mp A₂.2).1
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hB_eq, hA_eq]
    have hAB_sub : AB₁ = AB₂ := Subtype.ext hAB_eq
    subst hAB_sub
    exact congrArg (Sigma.mk AB₁) (Subtype.ext hA_eq)
  · intro q _
    rcases q with ⟨A, B⟩
    have hA_sub : A.1 ⊆ I := (Finset.mem_powersetCard.mp A.2).1
    have hA_card : A.1.card = d₁ := (Finset.mem_powersetCard.mp A.2).2
    have hB_sub : B.1 ⊆ I \ A.1 := (Finset.mem_powersetCard.mp B.2).1
    have hB_card : B.1.card = d₂ := (Finset.mem_powersetCard.mp B.2).2
    have hdisj : Disjoint A.1 B.1 :=
      Disjoint.mono_right hB_sub disjoint_sdiff_self_right
    have hAB_sub : A.1 ∪ B.1 ⊆ I :=
      Finset.union_subset hA_sub (hB_sub.trans sdiff_subset)
    have hAB_card : (A.1 ∪ B.1).card = d₁ + d₂ := by
      rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
    refine ⟨⟨⟨A.1 ∪ B.1, Finset.mem_powersetCard.mpr ⟨hAB_sub, hAB_card⟩⟩,
             ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_union_left, hA_card⟩⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    have hsdiff : (A.1 ∪ B.1) \ A.1 = B.1 := Finset.union_sdiff_cancel_left hdisj
    dsimp only
    have hA_sub_eq : (⟨A.1, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩⟩ :
        {x // x ∈ I.powersetCard d₁}) = A := Subtype.ext rfl
    exact Sigma.ext hA_sub_eq (heq_of_eqRec_eq (by cases hA_sub_eq; rfl) (Subtype.ext hsdiff))
  · intro p _
    dsimp only
    congr 2
    apply Subtype.ext
    have hA_sub_AB : p.2.1 ⊆ p.1.1 := (Finset.mem_powersetCard.mp p.2.2).1
    ext x
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨hxI, hxAB⟩ => ⟨⟨hxI, fun hxA => hxAB (hA_sub_AB hxA)⟩,
             fun h => hxAB h.1⟩,
           fun ⟨⟨hxI, hxA⟩, hnot⟩ => ⟨hxI, fun hxAB => hnot ⟨hxAB, hxA⟩⟩⟩

/-- Symmetric commutativity of `extWedge` in characteristic two: `α ∧ β = β ∧ α` up to degree cast. -/
lemma extWedge_comm {d₁ d₂ m : ℕ} (α : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extCast (Nat.add_comm d₁ d₂) (extWedge α β) = extWedge β α := by
  ext ⟨I, hI⟩
  change (extWedge α β) ⟨I, by omega⟩ = (extWedge β α) ⟨I, hI⟩
  unfold extWedge
  dsimp only
  refine Finset.sum_bij
    (fun A _ =>
      have hsub : A.1 ⊆ I := (Finset.mem_powersetCard.mp A.2).1
      have hcard : A.1.card = d₁ := (Finset.mem_powersetCard.mp A.2).2
      ⟨I \ A.1, Finset.mem_powersetCard.mpr ⟨sdiff_subset, by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hI, hcard]; omega⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun A₁ _ A₂ _ hEq => by
      have hval : I \ A₁.1 = I \ A₂.1 := congrArg Subtype.val hEq
      have h1 : A₁.1 ⊆ I := (Finset.mem_powersetCard.mp A₁.2).1
      have h2 : A₂.1 ⊆ I := (Finset.mem_powersetCard.mp A₂.2).1
      apply Subtype.ext
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hval])
    (fun B _ => by
      have hsub : B.1 ⊆ I := (Finset.mem_powersetCard.mp B.2).1
      have hcard : B.1.card = d₂ := (Finset.mem_powersetCard.mp B.2).2
      refine ⟨⟨I \ B.1, Finset.mem_powersetCard.mpr ⟨sdiff_subset, by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hI, hcard]; omega⟩⟩,
        Finset.mem_univ _, Subtype.ext (Finset.sdiff_sdiff_eq_self hsub)⟩)
    (fun A _ => by
      dsimp only
      have hsub : A.1 ⊆ I := (Finset.mem_powersetCard.mp A.2).1
      rw [mul_comm]
      congr 2
      exact Subtype.ext (Finset.sdiff_sdiff_eq_self hsub).symm)

/-- Top-degree projection `RM(d, m) →+ Λ^d(𝔽₂^m)`. -/
def homogPartRMAddHom (d m : ℕ) : RM d m →+ ExtForm d m where
  toFun Q := homogPart d Q.1
  map_zero' := rfl
  map_add' _ _ := rfl

lemma homogPartRMAddHom_surjective (d m : ℕ) :
    Function.Surjective (homogPartRMAddHom d m) := by
  intro ω
  refine ⟨⟨⟨fun I => if h : I.card = d then ω ⟨I, h⟩ else 0⟩, ?_⟩, ?_⟩
  · intro I hI
    have hne : I.card ≠ d := by omega
    exact dif_neg hne
  · ext ⟨I, hI⟩
    change (if h : I.card = d then ω ⟨I, h⟩ else 0) = ω ⟨I, hI⟩
    exact dif_pos hI

/-- Pushing `Unif(RM(d, m))` forward by `π_d` yields `Unif(Λ^d(𝔽₂^m))`. -/
lemma map_homogPart_unif_RM (d m : ℕ) :
    (FinDist.unifType (RM d m)).map (fun Q => homogPart d Q.1) =
      FinDist.unifType (ExtForm d m) :=
  FinDist.map_surjective_addHom_unifType (homogPartRMAddHom d m)
    (homogPartRMAddHom_surjective d m)

/-- Iterated exterior product `α_1 ∧ ⋯ ∧ α_h ∈ Λ^{h · d}(𝔽₂^m)`. -/
def extProd {d m : ℕ} : ∀ (h : ℕ), (Fin h → ExtForm d m) → ExtForm (h * d) m
  | 0, _ => extBasis ⟨∅, by simp⟩
  | h + 1, α =>
      extCast (by ring : h * d + d = (h + 1) * d)
        (extWedge (extProd h (fun i => α i.castSucc)) (α (Fin.last h)))

lemma extProd_snoc {d m : ℕ} (h : ℕ) (α : Fin h → ExtForm d m) (γ : ExtForm d m) :
    extProd (h + 1) (Fin.snoc α γ) =
      extCast (by ring : h * d + d = (h + 1) * d) (extWedge (extProd h α) γ) := by
  conv_lhs => unfold extProd
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma extWedge_empty_left {d m : ℕ} (β : ExtForm d m) :
    extCast (Nat.zero_add d) (extWedge (extBasis ⟨∅, rfl⟩) β) = β := by
  rw [extForm_eq_sum_basis β, extWedge_sum_right, map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hd0 : Disjoint (⟨∅, rfl⟩ : {S : Finset (Fin m) // S.card = 0}).1 B.1 :=
    Finset.disjoint_empty_left B.1
  rw [extWedge_smul_right, map_smul, extWedge_basis, dif_pos hd0, extCast_basis]
  congr 2
  exact Subtype.ext (Finset.empty_union B.1)

/-- Top-degree projection commutes with `h`-fold product in `RM(d, m)`. -/
lemma homogPart_prod_RM {d m : ℕ} :
    ∀ (h : ℕ) (Q : Fin h → RM d m),
      homogPart (h * d) (∏ τ : Fin h, (Q τ).1) =
        extProd h (fun τ => homogPart d (Q τ).1)
  | 0, _ => by
      ext ⟨I, hI⟩
      have hI0 : I = ∅ := Finset.card_eq_zero.mp (by simpa using hI)
      subst hI0
      simp [homogPart, extProd, extBasis]
  | h + 1, Q => by
      have hsplit : (∏ τ : Fin (h + 1), (Q τ).1) =
          (∏ τ : Fin h, (Q τ.castSucc).1) * (Q (Fin.last h)).1 :=
        Fin.prod_univ_castSucc (fun τ => (Q τ).1)
      have hdeg_init : BoolPoly.IsDegLe (h * d) (∏ τ : Fin h, (Q τ.castSucc).1) := by
        have hp := BoolPoly.isDegLe_finset_prod (Finset.univ : Finset (Fin h))
          (fun _ => d) (fun τ => (Q τ.castSucc).1) (fun τ _ => (Q τ.castSucc).2)
        simpa using hp
      rw [hsplit]
      ext ⟨I, hI⟩
      have hmul := homogPart_mul hdeg_init (Q (Fin.last h)).2
      have hval := congrFun hmul ⟨I, by simpa [Nat.add_mul, Nat.one_mul] using hI⟩
      rw [homogPart_prod_RM h (fun τ => Q τ.castSucc)] at hval
      exact hval

/-! ## Section 5.1: Theorem 5.1 (Exponential Bias Bound Against Top-Degree Linear Tests) -/

/-- Upper bound `β_max = ((h_mask - 1) · 2^{-choose(2 d*, d*)})^{L_sum}` from Equation `(eq:top-bias)`. -/
def topBiasMax (dStar h_mask L_sum : ℕ) : ℝ :=
  (((h_mask - 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹)) ^ L_sum

lemma topBiasMax_nonneg (dStar h_mask L_sum : ℕ) :
    0 ≤ topBiasMax dStar h_mask L_sum := by
  unfold topBiasMax
  positivity

/-- Vanishing event `P_{k+2}(ψ, I₀)`: for all `d*`-subsets `B ⊆ I₀`,
`ψ((α_1 ∧ ⋯ ∧ α_{k+1}) ∧ e_B) = 0`. -/
private def topVanishEvent {dStar m : ℕ} (k : ℕ)
    (ψ : ExtForm ((k + 2) * dStar) m →+ F2)
    (I₀ : Finset (Fin m))
    (α : Fin (k + 1) → ExtForm dStar m) : Prop :=
  ∀ B : {S : Finset (Fin m) // S ⊆ I₀ ∧ S.card = dStar},
    ψ (extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
      (extWedge (extProd (k + 1) α) (extBasis ⟨B.1, B.2.2⟩))) = 0

/-- Right-inverse core step: given fixed `η ∈ Λ^{k d*}(𝔽₂^m)` and `C₀ ⊆ I₀` (`|C₀| = k d*`,
`|I₀| = (k+2) d*`) such that `ψ(η ∧ e_{I₀ \ C₀}) = 1`, the map
`γ ↦ (B₁ ↦ ψ((η ∧ γ) ∧ e_{(I₀ \ C₀) \ B₁}))` on `γ ∈ Λ^{d*}(𝔽₂^m)` is surjective onto
`{B₁ ⊆ I₀ \ C₀ // |B₁| = d*} → F2`, hence vanishes on uniform `γ` with probability
`2^{-choose(2 d*, d*)}`. -/
private lemma cond_vanish_prob_eq {dStar m : ℕ} (k : ℕ)
    (ψ : ExtForm ((k + 2) * dStar) m →+ F2)
    (I₀ : Finset (Fin m)) (hI₀ : I₀.card = (k + 2) * dStar)
    (η : ExtForm (k * dStar) m)
    (C₀ : Finset (Fin m)) (hC₀_sub : C₀ ⊆ I₀) (hC₀_card : C₀.card = k * dStar)
    (hC₀_one : ψ (extCast (by ring : k * dStar + 2 * dStar = (k + 2) * dStar)
      (extWedge η (extBasis ⟨I₀ \ C₀, by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub, hI₀, hC₀_card]
        simp only [Nat.add_mul]; omega⟩))) = 1) :
    (FinDist.unifType (ExtForm dStar m)).prob
      (fun γ => ∀ B : {S : Finset (Fin m) // S ⊆ I₀ ∧ S.card = dStar},
        ψ (extCast (by ring : (k * dStar + dStar) + dStar = (k + 2) * dStar)
          (extWedge (extWedge η γ) (extBasis ⟨B.1, B.2.2⟩))) = 0) ≤
      (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by
  let U₀ : Finset (Fin m) := I₀ \ C₀
  have hU₀_sub : U₀ ⊆ I₀ := sdiff_subset
  have hU₀_card : U₀.card = 2 * dStar := by
    dsimp [U₀]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub, hI₀, hC₀_card]
    simp only [Nat.add_mul]; omega
  let Sub := {B₁ : Finset (Fin m) // B₁ ⊆ U₀ ∧ B₁.card = dStar}
  have hSub_card : Fintype.card Sub = (2 * dStar).choose dStar := by
    have heq : Sub ≃ {B₁ // B₁ ∈ U₀.powersetCard dStar} :=
      { toFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr B.2⟩
        invFun := fun B => ⟨B.1, Finset.mem_powersetCard.mp B.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, hU₀_card]
  have hcomp_card : ∀ B₁ : Sub, (U₀ \ B₁.1).card = dStar := fun B₁ => by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr B₁.2.1, hU₀_card, B₁.2.2]; omega
  let Lη : ExtForm dStar m →+ (Sub → F2) :=
    { toFun := fun γ B₁ =>
        ψ (extCast (by ring : (k * dStar + dStar) + dStar = (k + 2) * dStar)
          (extWedge (extWedge η γ) (extBasis ⟨U₀ \ B₁.1, hcomp_card B₁⟩)))
      map_zero' := by ext B₁; simp
      map_add' := fun γ₁ γ₂ => by
        ext B₁
        simp [extWedge_add_right, extWedge_add_left] }
  have hLη_basis : ∀ (A B₁ : Sub),
      Lη (extBasis ⟨A.1, A.2.2⟩) B₁ = if A = B₁ then 1 else 0 := by
    intro A B₁
    dsimp [Lη]
    have hassoc :
        extCast (by ring : (k * dStar + dStar) + dStar = (k + 2) * dStar)
          (extWedge (extWedge η (extBasis ⟨A.1, A.2.2⟩))
            (extBasis ⟨U₀ \ B₁.1, hcomp_card B₁⟩)) =
        extCast (by ring : k * dStar + (dStar + dStar) = (k + 2) * dStar)
          (extWedge η (extWedge (extBasis ⟨A.1, A.2.2⟩)
            (extBasis ⟨U₀ \ B₁.1, hcomp_card B₁⟩))) := by
      have h1 := extWedge_assoc η (extBasis ⟨A.1, A.2.2⟩)
        (extBasis ⟨U₀ \ B₁.1, hcomp_card B₁⟩)
      rw [← h1, extCast_trans]
    rw [hassoc]
    by_cases hEq : A = B₁
    · subst hEq
      rw [if_pos rfl, extWedge_basis, dif_pos disjoint_sdiff_self_right]
      have hunion : A.1 ∪ (U₀ \ A.1) = I₀ \ C₀ := Finset.union_sdiff_of_subset A.2.1
      have hcast_eq :
          extCast (by ring : k * dStar + (dStar + dStar) = (k + 2) * dStar)
            (extWedge η (extBasis ⟨A.1 ∪ (U₀ \ A.1), by
              rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right, A.2.2, hcomp_card A]⟩)) =
          extCast (by ring : k * dStar + 2 * dStar = (k + 2) * dStar)
            (extWedge η (extBasis ⟨I₀ \ C₀, by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub, hI₀, hC₀_card]
              simp only [Nat.add_mul]; omega⟩)) := by
        ext ⟨K, hK⟩
        change (extWedge η _) ⟨K, _⟩ = (extWedge η _) ⟨K, _⟩
        have hB_eq :
            extCast (by ring : dStar + dStar = 2 * dStar)
              (extBasis ⟨A.1 ∪ (U₀ \ A.1), by
                rw [Finset.card_union_of_disjoint disjoint_sdiff_self_right, A.2.2, hcomp_card A]⟩) =
            extBasis ⟨I₀ \ C₀, by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀_sub, hI₀, hC₀_card]
              simp only [Nat.add_mul]; omega⟩ := by
          rw [extCast_basis]
          exact congrArg extBasis (Subtype.ext hunion)
        rw [← hB_eq]
        unfold extWedge
        dsimp only
        rfl
      rw [hcast_eq, hC₀_one]
    · rw [if_neg hEq]
      have hnot_disj : ¬ Disjoint A.1 (U₀ \ B₁.1) := by
        intro hdisj
        apply hEq
        apply Subtype.ext
        have hsubAB : A.1 ⊆ B₁.1 := by
          intro x hxA
          by_contra hxnotB
          have hxU : x ∈ U₀ := A.2.1 hxA
          exact Finset.disjoint_left.mp hdisj hxA (Finset.mem_sdiff.mpr ⟨hxU, hxnotB⟩)
        exact Finset.eq_of_subset_of_card_le hsubAB (by rw [A.2.2, B₁.2.2])
      rw [extWedge_basis, dif_neg hnot_disj, extWedge_zero_right, map_zero, map_zero]
  have hLη_surj : Function.Surjective Lη := by
    intro y
    refine ⟨∑ A : Sub, (y A) • extBasis ⟨A.1, A.2.2⟩, ?_⟩
    ext B₁
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ A : Sub, Lη ((y A) • extBasis ⟨A.1, A.2.2⟩) B₁ =
        if A = B₁ then y A else 0 := by
      intro A
      rcases f2_eq_zero_or_one (y A) with h0 | h1
      · simp [h0]
      · simp [h1, hLη_basis A B₁]
    simp_rw [hterm]
    rw [Finset.sum_eq_single B₁]
    · simp
    · intro A _ hne; exact if_neg hne
    · intro hnot; exact (hnot (Finset.mem_univ B₁)).elim
  have himp :
      (FinDist.unifType (ExtForm dStar m)).prob
        (fun γ => ∀ B : {S : Finset (Fin m) // S ⊆ I₀ ∧ S.card = dStar},
          ψ (extCast (by ring : (k * dStar + dStar) + dStar = (k + 2) * dStar)
            (extWedge (extWedge η γ) (extBasis ⟨B.1, B.2.2⟩))) = 0) ≤
      (FinDist.unifType (ExtForm dStar m)).prob (fun γ => Lη γ = 0) := by
    refine FinDist.prob_mono _ fun γ hγ => ?_
    ext B₁
    exact hγ ⟨U₀ \ B₁.1, sdiff_subset.trans hU₀_sub, hcomp_card B₁⟩
  refine himp.trans ?_
  have hpush := FinDist.map_surjective_addHom_unifType Lη hLη_surj
  have hprob_eq : (FinDist.unifType (ExtForm dStar m)).prob (fun γ => Lη γ = 0) =
      (FinDist.unifType (Sub → F2)).pmf 0 := by
    rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
  rw [hprob_eq, FinDist.pmf_unifType, Fintype.card_fun, ZMod.card, hSub_card, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Inductive bound `P_{k+2}(ψ, I₀) ≤ (k + 1) · 2^{-choose(2 d*, d*)}` for all `k ≥ 0`
(`h = k + 2 ≥ 2`) in the proof of Theorem 5.1. -/
private lemma topVanish_prob_le {dStar m : ℕ} :
    ∀ (k : ℕ) (ψ : ExtForm ((k + 2) * dStar) m →+ F2)
      (I₀ : Finset (Fin m)) (hI₀ : I₀.card = (k + 2) * dStar),
      ψ (extBasis ⟨I₀, hI₀⟩) = 1 →
      (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prob
        (topVanishEvent k ψ I₀) ≤
      ((k + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹)
  | 0, ψ, I₀, hI₀, hψI₀ => by
      let eSplit : (Fin 1 → ExtForm dStar m) ≃ ExtForm dStar m :=
        { toFun := fun f => f 0
          invFun := fun γ _ => γ
          left_inv := fun f => by ext i; rw [Subsingleton.elim i 0]
          right_inv := fun _ => rfl }
      have hprod1 : ∀ γ : ExtForm dStar m,
          extProd 1 (eSplit.symm γ) =
            extCast (by ring : 0 * dStar + dStar = 1 * dStar)
              (extWedge (extProd 0 Fin.elim0) γ) := by
        intro γ
        conv_lhs => unfold extProd
        have h0_fn : (fun i : Fin 0 => eSplit.symm γ i.castSucc) = Fin.elim0 :=
          Subsingleton.elim _ _
        have hlast : eSplit.symm γ (Fin.last 0) = γ := rfl
        rw [h0_fn, hlast]
      have hprob :
          (FinDist.unifType (Fin 1 → ExtForm dStar m)).prob (topVanishEvent 0 ψ I₀) =
          (FinDist.unifType (ExtForm dStar m)).prob
            (fun γ => ∀ B : {S : Finset (Fin m) // S ⊆ I₀ ∧ S.card = dStar},
              ψ (extCast (by ring : (0 * dStar + dStar) + dStar = (0 + 2) * dStar)
                (extWedge (extWedge (extProd 0 Fin.elim0) γ) (extBasis ⟨B.1, B.2.2⟩))) = 0) := by
        rw [← FinDist.map_bijective_unifType eSplit.symm eSplit.symm.bijective, FinDist.prob_map]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun γ _ => ite_congr_iff_lt ?_
        unfold topVanishEvent
        constructor <;> intro h B
        · have hB := h B
          rw [hprod1 γ, extWedge_extCast_left, extCast_trans] at hB
          exact hB
        · have hB := h B
          rw [hprod1 γ, extWedge_extCast_left, extCast_trans]
          exact hB
      rw [hprob]
      have h1_mul : ((0 + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) =
          (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by norm_num
      rw [h1_mul]
      refine cond_vanish_prob_eq 0 ψ I₀ hI₀ (extProd 0 Fin.elim0) ∅
        (Finset.empty_subset I₀) (by simp) ?_
      have hemp :
          extCast (by ring : 0 * dStar + 2 * dStar = (0 + 2) * dStar)
            (extWedge (extProd 0 Fin.elim0) (extBasis ⟨I₀ \ ∅, by simpa using hI₀⟩)) =
          extBasis ⟨I₀, hI₀⟩ := by
        have hp0 : extProd 0 (Fin.elim0 : Fin 0 → ExtForm dStar m) =
            (extBasis ⟨∅, by simp⟩ : ExtForm (0 * dStar) m) := by
          unfold extProd; rfl
        have hd0 : Disjoint (⟨∅, by simp⟩ : {S : Finset (Fin m) // S.card = 0 * dStar}).1
            (⟨I₀ \ ∅, by simpa using hI₀⟩ : {S : Finset (Fin m) // S.card = 2 * dStar}).1 :=
          Finset.disjoint_empty_left _
        rw [hp0, extWedge_basis, dif_pos hd0, extCast_basis]
        exact congrArg extBasis (Subtype.ext (by simp))
      rw [hemp, hψI₀]
  | k + 1, ψ, I₀, hI₀, hψI₀ => by
      -- Split `α : Fin (k + 2) → ExtForm dStar m` into `(α_init : Fin (k + 1) → ..., γ)`.
      let eSnoc : ((Fin (k + 1) → ExtForm dStar m) × ExtForm dStar m) ≃
          (Fin (k + 2) → ExtForm dStar m) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun α => (fun i => α i.castSucc, α (Fin.last (k + 1)))
          left_inv := fun p => by ext <;> simp
          right_inv := fun α => Fin.snoc_init_self α }
      let ηHat (η : ExtForm ((k + 1) * dStar) m) :
          {C : Finset (Fin m) // C ⊆ I₀ ∧ C.card = (k + 1) * dStar} → F2 :=
        fun C =>
          ψ (extCast (by ring : (k + 1) * dStar + 2 * dStar = (k + 3) * dStar)
            (extWedge η (extBasis ⟨I₀ \ C.1, by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr C.2.1, hI₀, C.2.2]
              simp only [Nat.add_mul]; omega⟩)))
      have hsplit_prob :
          (FinDist.unifType (Fin (k + 2) → ExtForm dStar m)).prob (topVanishEvent (k + 1) ψ I₀) ≤
          (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prob
            (fun α_init => ηHat (extProd (k + 1) α_init) = 0) +
          (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by
        rw [← FinDist.map_bijective_unifType eSnoc eSnoc.bijective, FinDist.prob_map]
        have hunif_prod :
            FinDist.unifType ((Fin (k + 1) → ExtForm dStar m) × ExtForm dStar m) =
            (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prod
              (FinDist.unifType (ExtForm dStar m)) := by
          ext ⟨a, b⟩
          rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
            Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
        rw [hunif_prod]
        unfold FinDist.prob
        rw [FinDist.expect_prod]
        have hpt : ∀ α_init : Fin (k + 1) → ExtForm dStar m,
            (FinDist.unifType (ExtForm dStar m)).expect
              (fun γ => @ite ℝ (topVanishEvent (k + 1) ψ I₀ (eSnoc (α_init, γ)))
                (Classical.propDecidable _) 1 0) ≤
            (@ite ℝ (ηHat (extProd (k + 1) α_init) = 0) (Classical.propDecidable _) 1 0) +
            (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by
          intro α_init
          by_cases hη0 : ηHat (extProd (k + 1) α_init) = 0
          · rw [@if_pos _ _ hη0]
            have hle1 : (FinDist.unifType (ExtForm dStar m)).expect
                (fun γ => @ite ℝ (topVanishEvent (k + 1) ψ I₀ (eSnoc (α_init, γ)))
                  (Classical.propDecidable _) 1 0) ≤ 1 := by
              refine (FinDist.expect_mono _ fun _ => ?_).trans (FinDist.expect_const _ 1).le
              split_ifs <;> norm_num
            have hpos : (0 : ℝ) ≤ (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by positivity
            linarith
          · rw [@if_neg _ _ hη0, zero_add]
            obtain ⟨C₀, hC₀_ne⟩ := Function.ne_iff.mp hη0
            have hC₀_one : ηHat (extProd (k + 1) α_init) C₀ = 1 := by
              rcases f2_eq_zero_or_one (ηHat (extProd (k + 1) α_init) C₀) with h0 | h1
              · exact (hC₀_ne h0).elim
              · exact h1
            have hcond := cond_vanish_prob_eq (k + 1) ψ I₀ hI₀
              (extProd (k + 1) α_init) C₀.1 C₀.2.1 C₀.2.2 hC₀_one
            refine (FinDist.expect_mono _ fun γ => ?_).trans hcond
            by_cases hv : topVanishEvent (k + 1) ψ I₀ (eSnoc (α_init, γ))
            · rw [@if_pos _ _ hv, @if_pos _ _ ?_]
              intro B
              have hB := hv B
              have hprod_snoc : extProd (k + 2) (eSnoc (α_init, γ)) =
                  extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
                    (extWedge (extProd (k + 1) α_init) γ) :=
                extProd_snoc (k + 1) α_init γ
              rw [hprod_snoc, extWedge_extCast_left, extCast_trans] at hB
              exact hB
            · rw [@if_neg _ _ hv]
              split_ifs <;> norm_num
        refine (FinDist.expect_mono _ fun α_init => hpt α_init).trans ?_
        rw [FinDist.expect_add, FinDist.expect_const]
      -- Bound `Pr[ηHat = 0]` by `P_{k+2}(ψ', I'₀)` via the induction hypothesis!
      have hd_le : dStar ≤ I₀.card := by
        rw [hI₀]
        exact Nat.le_mul_of_pos_left dStar (by omega)
      obtain ⟨Bh, hBh_sub, hBh_card⟩ := Finset.exists_subset_card_eq hd_le
      let I'₀ : Finset (Fin m) := I₀ \ Bh
      have hI'₀_card : I'₀.card = (k + 2) * dStar := by
        dsimp [I'₀]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBh_sub, hI₀, hBh_card]
        simp only [Nat.add_mul]; omega
      let ψ' : ExtForm ((k + 2) * dStar) m →+ F2 :=
        { toFun := fun ξ =>
            ψ (extCast (by ring : (k + 2) * dStar + dStar = (k + 3) * dStar)
              (extWedge ξ (extBasis ⟨Bh, hBh_card⟩)))
          map_zero' := by simp
          map_add' := fun ξ₁ ξ₂ => by simp [extWedge_add_left] }
      have hψ'I'₀ : ψ' (extBasis ⟨I'₀, hI'₀_card⟩) = 1 := by
        dsimp [ψ']
        have hd_I' : Disjoint
            (⟨I'₀, hI'₀_card⟩ : {S : Finset (Fin m) // S.card = (k + 2) * dStar}).1
            (⟨Bh, hBh_card⟩ : {S : Finset (Fin m) // S.card = dStar}).1 :=
          sdiff_disjoint
        rw [extWedge_basis, dif_pos hd_I', extCast_basis]
        have hunion : (⟨I'₀ ∪ Bh, by
            rw [Finset.card_union_of_disjoint hd_I', hI'₀_card, hBh_card]; ring⟩ :
            {S : Finset (Fin m) // S.card = (k + 3) * dStar}) =
            ⟨I₀, hI₀⟩ := Subtype.ext (Finset.sdiff_union_of_subset hBh_sub)
        rw [hunion, hψI₀]
      have hη_imp :
          (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prob
            (fun α_init => ηHat (extProd (k + 1) α_init) = 0) ≤
          (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prob
            (topVanishEvent k ψ' I'₀) := by
        refine FinDist.prob_mono _ fun α_init hη0 B' => ?_
        let C : Finset (Fin m) := I'₀ \ B'.1
        have hC_sub : C ⊆ I₀ := sdiff_subset.trans sdiff_subset
        have hC_card : C.card = (k + 1) * dStar := by
          dsimp [C]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr B'.2.1, hI'₀_card, B'.2.2]
          simp only [Nat.add_mul]; omega
        have hηC : ηHat (extProd (k + 1) α_init) ⟨C, hC_sub, hC_card⟩ = 0 :=
          congrFun hη0 ⟨C, hC_sub, hC_card⟩
        dsimp [ψ', ηHat] at hηC ⊢
        have hdisj_B : Disjoint B'.1 Bh :=
          Disjoint.mono_left B'.2.1 disjoint_sdiff_self_left
        have hunion_B : B'.1 ∪ Bh = I₀ \ C := by
          dsimp [C, I'₀]
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases hxI : x ∈ I₀
          · by_cases hxBh : x ∈ Bh
            · simp [hxI, hxBh]
            · by_cases hxB' : x ∈ B'.1
              · simp [hxI, hxBh, hxB']
              · simp [hxI, hxBh, hxB']
          · have hxnotB' : x ∉ B'.1 := fun h => hxI (sdiff_subset (B'.2.1 h))
            have hxnotBh : x ∉ Bh := fun h => hxI (hBh_sub h)
            simp [hxI, hxnotB', hxnotBh]
        have heq_form :
            extCast (by ring : (k + 2) * dStar + dStar = (k + 3) * dStar)
              (extWedge
                (extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
                  (extWedge (extProd (k + 1) α_init) (extBasis ⟨B'.1, B'.2.2⟩)))
                (extBasis ⟨Bh, hBh_card⟩)) =
            extCast (by ring : (k + 1) * dStar + 2 * dStar = (k + 3) * dStar)
              (extWedge (extProd (k + 1) α_init)
                (extBasis ⟨I₀ \ C, by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub, hI₀, hC_card]
                  simp only [Nat.add_mul]; omega⟩)) := by
          rw [extWedge_extCast_left, extCast_trans]
          have h2 := extWedge_assoc (extProd (k + 1) α_init)
            (extBasis ⟨B'.1, B'.2.2⟩) (extBasis ⟨Bh, hBh_card⟩)
          have h3 :
              extCast (by ring : ((k + 1) * dStar + dStar) + dStar = (k + 3) * dStar)
                (extWedge (extWedge (extProd (k + 1) α_init) (extBasis ⟨B'.1, B'.2.2⟩))
                  (extBasis ⟨Bh, hBh_card⟩)) =
              extCast (by ring : (k + 1) * dStar + (dStar + dStar) = (k + 3) * dStar)
                (extWedge (extProd (k + 1) α_init)
                  (extWedge (extBasis ⟨B'.1, B'.2.2⟩) (extBasis ⟨Bh, hBh_card⟩))) := by
            rw [← h2, extCast_trans]
          rw [h3, extWedge_basis, dif_pos hdisj_B]
          have hB_eq :
              extCast (by ring : dStar + dStar = 2 * dStar)
                (extBasis ⟨B'.1 ∪ Bh, by
                  rw [Finset.card_union_of_disjoint hdisj_B, B'.2.2, hBh_card]⟩) =
              extBasis ⟨I₀ \ C, by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub, hI₀, hC_card]
                simp only [Nat.add_mul]; omega⟩ := by
            rw [extCast_basis]
            exact congrArg extBasis (Subtype.ext hunion_B)
          rw [← hB_eq, extWedge_extCast_right, extCast_trans]
        rw [heq_form, hηC]
      have ih := topVanish_prob_le k ψ' I'₀ hI'₀_card hψ'I'₀
      calc
        (FinDist.unifType (Fin (k + 2) → ExtForm dStar m)).prob (topVanishEvent (k + 1) ψ I₀)
          ≤ (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prob
              (topVanishEvent k ψ' I'₀) + (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by
              linarith [hsplit_prob, hη_imp]
        _ ≤ ((k + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) +
              (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by linarith [ih]
        _ = ((k + 1 + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by
              push_cast; ring

/-- Core bias bound `(eq:top-bias)` of Theorem 5.1 for every nonzero `ψ : Λ^{D*}(𝔽₂^m) →ₗ[𝔽₂] 𝔽₂`. -/
theorem top_linear_bias_bound
    {dStar m h_mask L_sum : ℕ} (_hd : 1 ≤ dStar) (hh : 2 ≤ h_mask)
    (_hL : 1 ≤ L_sum) (_hm : h_mask * dStar ≤ m)
    (ψ : ExtForm (h_mask * dStar) m →ₗ[F2] F2) (hψ : ψ ≠ 0) :
    0 ≤ (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (ψ (homogPart (h_mask * dStar) E.1))) ∧
    (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (ψ (homogPart (h_mask * dStar) E.1))) ≤
      topBiasMax dStar h_mask L_sum := by
  -- Express `h_mask = k + 2` with `k = h_mask - 2`.
  obtain ⟨k, rfl⟩ : ∃ k, h_mask = k + 2 := ⟨h_mask - 2, by omega⟩
  -- Find a basis `((k+2) d*)`-subset `I₀` with `ψ (extBasis I₀) = 1`.
  have hex_I₀ : ∃ I₀ : {S : Finset (Fin m) // S.card = (k + 2) * dStar},
      ψ (extBasis I₀) = 1 := by
    by_contra hall
    push Not at hall
    apply hψ
    apply LinearMap.ext
    intro ω
    rw [extForm_eq_sum_basis ω, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [map_smul, smul_eq_mul]
    rcases f2_eq_zero_or_one (ψ (extBasis I)) with h0 | h1
    · rw [h0, mul_zero]
    · exact (hall I h1).elim
  obtain ⟨⟨I₀, hI₀⟩, hψI₀⟩ := hex_I₀
  -- Single-summand expectation `β₁`:
  let β₁ : ℝ :=
    (FinDist.unifType (Fin (k + 2) → ExtForm dStar m)).expect
      (fun α => charF2 (ψ (extProd (k + 2) α)))
  have hβ₁_bounds : 0 ≤ β₁ ∧
      β₁ ≤ ((k + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) := by
    let eSnoc : ((Fin (k + 1) → ExtForm dStar m) × ExtForm dStar m) ≃
        (Fin (k + 2) → ExtForm dStar m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun α => (fun i => α i.castSucc, α (Fin.last (k + 1)))
        left_inv := fun p => by ext <;> simp
        right_inv := fun α => Fin.snoc_init_self α }
    have hsplit : β₁ =
        (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).expect (fun α_init =>
          (FinDist.unifType (ExtForm dStar m)).expect (fun γ =>
            charF2 (ψ (extProd (k + 2) (eSnoc (α_init, γ)))))) := by
      dsimp [β₁]
      rw [← FinDist.map_bijective_unifType eSnoc eSnoc.bijective, FinDist.expect_map]
      have hunif_prod :
          FinDist.unifType ((Fin (k + 1) → ExtForm dStar m) × ExtForm dStar m) =
          (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prod
            (FinDist.unifType (ExtForm dStar m)) := by
        ext ⟨a, b⟩
        rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
          Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
      rw [hunif_prod, FinDist.expect_prod]
    rw [hsplit]
    have hinner : ∀ α_init : Fin (k + 1) → ExtForm dStar m,
        (FinDist.unifType (ExtForm dStar m)).expect
          (fun γ => charF2 (ψ (extProd (k + 2) (eSnoc (α_init, γ))))) =
        if (∀ γ : ExtForm dStar m,
              ψ (extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
                (extWedge (extProd (k + 1) α_init) γ)) = 0) then 1 else 0 := by
      intro α_init
      let φ : ExtForm dStar m →+ F2 :=
        { toFun := fun γ =>
            ψ (extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
              (extWedge (extProd (k + 1) α_init) γ))
          map_zero' := by simp
          map_add' := fun γ₁ γ₂ => by simp [extWedge_add_right] }
      have heq_fn : ∀ γ, ψ (extProd (k + 2) (eSnoc (α_init, γ))) = φ γ := by
        intro γ
        dsimp [φ]
        rw [show eSnoc (α_init, γ) = Fin.snoc α_init γ from rfl, extProd_snoc]
      simp_rw [heq_fn]
      exact expect_unifType_charF2_addHom φ
    simp_rw [hinner]
    constructor
    · refine FinDist.expect_nonneg _ fun α_init => ?_
      split_ifs <;> norm_num
    · have himp :
          (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).expect
            (fun α_init =>
              if (∀ γ : ExtForm dStar m,
                ψ (extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
                  (extWedge (extProd (k + 1) α_init) γ)) = 0) then (1 : ℝ) else 0) ≤
          (FinDist.unifType (Fin (k + 1) → ExtForm dStar m)).prob
            (topVanishEvent k ψ.toAddMonoidHom I₀) := by
        unfold FinDist.prob
        refine FinDist.expect_mono _ fun α_init => ?_
        by_cases hall : ∀ γ : ExtForm dStar m,
            ψ (extCast (by ring : (k + 1) * dStar + dStar = (k + 2) * dStar)
              (extWedge (extProd (k + 1) α_init) γ)) = 0
        · rw [if_pos hall]
          have htv : topVanishEvent k ψ.toAddMonoidHom I₀ α_init :=
            fun B => hall (extBasis ⟨B.1, B.2.2⟩)
          rw [@if_pos _ _ htv]
        · rw [if_neg hall]; split_ifs <;> norm_num
      exact himp.trans (topVanish_prob_le k ψ.toAddMonoidHom I₀ hI₀ hψI₀)
  -- Factor `𝔼_E[(-1)^{ψ(π_{D*}(E))}] = β₁ ^ L_sum` across `ν ∈ Fin L_sum`.
  have hERM_factor :
      (ERM dStar m (k + 2) L_sum).expect
        (fun E => charF2 (ψ (homogPart ((k + 2) * dStar) E.1))) = β₁ ^ L_sum := by
    unfold ERM
    rw [FinDist.expect_map]
    let eCurry : (Fin L_sum → Fin (k + 2) → RM dStar m) ≃
        (Fin L_sum × Fin (k + 2) → RM dStar m) :=
      { toFun := fun Q p => Q p.1 p.2
        invFun := fun Q ν τ => Q (ν, τ)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← FinDist.map_bijective_unifType eCurry eCurry.bijective, FinDist.expect_map,
      ← FinDist.piFintype_unifType (α := fun _ : Fin L_sum => Fin (k + 2) → RM dStar m)]
    have hpush_pi :
        (FinDist.piFintype fun _ : Fin L_sum =>
          FinDist.unifType (Fin (k + 2) → ExtForm dStar m)) =
        (FinDist.piFintype fun _ : Fin L_sum =>
          FinDist.unifType (Fin (k + 2) → RM dStar m)).map
          (fun Q ν τ => homogPart dStar (Q ν τ).1) := by
      have hsingle : FinDist.unifType (Fin (k + 2) → ExtForm dStar m) =
          (FinDist.unifType (Fin (k + 2) → RM dStar m)).map
            (fun q τ => homogPart dStar (q τ).1) := by
        rw [← FinDist.piFintype_unifType (α := fun _ : Fin (k + 2) => ExtForm dStar m),
            ← FinDist.piFintype_unifType (α := fun _ : Fin (k + 2) => RM dStar m)]
        simp_rw [← map_homogPart_unif_RM dStar m]
        exact piFintype_map (FinDist.unifType (RM dStar m)) (fun Q => homogPart dStar Q.1)
      rw [hsingle]
      exact piFintype_map (FinDist.unifType (Fin (k + 2) → RM dStar m))
        (fun q τ => homogPart dStar (q τ).1)
    have hterm : ∀ Q : Fin L_sum → Fin (k + 2) → RM dStar m,
        charF2 (ψ (homogPart ((k + 2) * dStar) (ermPolyFromFactors (eCurry Q)).1)) =
        ∏ ν : Fin L_sum, charF2 (ψ (extProd (k + 2) (fun τ => homogPart dStar (Q ν τ).1))) := by
      intro Q
      have hhom : homogPart ((k + 2) * dStar) (ermPolyFromFactors (eCurry Q)).1 =
          ∑ ν : Fin L_sum, extProd (k + 2) (fun τ => homogPart dStar (Q ν τ).1) := by
        ext I
        simp only [ermPolyFromFactors, homogPart, BoolPoly.sum_coeff, Finset.sum_apply]
        refine Finset.sum_congr rfl fun ν _ => ?_
        exact congrFun (homogPart_prod_RM (k + 2) (fun τ => Q ν τ)) I
      rw [hhom, map_sum, charF2_finset_sum]
    rw [FinDist.expect_congr _ (fun Q _ => hterm Q)]
    have hmap_exp :
        (FinDist.piFintype fun _ : Fin L_sum =>
          FinDist.unifType (Fin (k + 2) → RM dStar m)).expect
          (fun Q => ∏ ν : Fin L_sum,
            charF2 (ψ (extProd (k + 2) (fun τ => homogPart dStar (Q ν τ).1)))) =
        (FinDist.piFintype fun _ : Fin L_sum =>
          FinDist.unifType (Fin (k + 2) → ExtForm dStar m)).expect
          (fun α => ∏ ν : Fin L_sum, charF2 (ψ (extProd (k + 2) (α ν)))) := by
      rw [hpush_pi, FinDist.expect_map]
    rw [hmap_exp, FinDist.expect_piFintype_prod
      (fun _ : Fin L_sum => FinDist.unifType (Fin (k + 2) → ExtForm dStar m)) Finset.univ
      (fun _ α => charF2 (ψ (extProd (k + 2) α)))]
    simp [β₁]
  rw [hERM_factor]
  have hsub : k + 2 - 1 = k + 1 := by omega
  unfold topBiasMax
  rw [hsub]
  exact ⟨pow_nonneg hβ₁_bounds.1 L_sum,
         pow_le_pow_left₀ hβ₁_bounds.1 hβ₁_bounds.2 L_sum⟩

/-! ### Fourier Inversion, Parseval, and Multi-Column Linear Query Distinguishing Bounds -/

/-- Extract the homogeneous top-degree `D` part of column `j` of a coefficient matrix. -/
def topSliceCol {D m k : ℕ} (Y : CoeffMat D m k) (j : Fin k) : ExtForm D m :=
  fun I => Y ⟨I.1, I.2.le⟩ j

/-- Fourier inversion on `𝔽₂^{q'}`: for any distribution `P` on `Fin q' → F2` and `z : Fin q' → F2`,
`P.pmf z - 2^{-q'} = 2^{-q'} ∑_{c ≠ 0} (-1)^{⟨c, z⟩} · 𝔼_{w ← P}[(-1)^{⟨c, w⟩}]`. -/
private lemma fourier_inversion_f2 {q' : ℕ} (P : FinDist (Fin q' → F2)) (z : Fin q' → F2) :
    P.pmf z - (((2 : ℝ) ^ q')⁻¹) =
      (((2 : ℝ) ^ q')⁻¹) *
        ∑ c ∈ (Finset.univ : Finset (Fin q' → F2)).erase 0,
          charF2 (dot c z) * P.expect (fun w => charF2 (dot c w)) := by
  have hsum_all :
      (∑ c : Fin q' → F2, charF2 (dot c z) * P.expect (fun w => charF2 (dot c w))) =
      ((2 : ℝ) ^ q') * P.pmf z := by
    simp_rw [FinDist.expect_fintype P, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ w : Fin q' → F2,
        (∑ c : Fin q' → F2, charF2 (dot c z) * (P.pmf w * charF2 (dot c w))) =
        P.pmf w * (if z + w = 0 then (2 : ℝ) ^ q' else 0) := by
      intro w
      calc
        (∑ c : Fin q' → F2, charF2 (dot c z) * (P.pmf w * charF2 (dot c w)))
          = P.pmf w * ∑ c : Fin q' → F2, charF2 (dot c (z + w)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [dot_add_right, charF2_add]
              ring
        _ = P.pmf w * (if z + w = 0 then (2 : ℝ) ^ q' else 0) := by
              rw [sum_charF2_dot]
    simp_rw [hpt]
    rw [Finset.sum_eq_single z]
    · have hzz : z + z = 0 := by ext r; exact f2_add_self (z r)
      rw [if_pos hzz, mul_comm]
    · intro w _ hne
      have hne0 : z + w ≠ 0 := by
        intro h0
        apply hne
        ext r
        have hr := congrFun h0 r
        change z r + w r = 0 at hr
        have := congrArg (fun x => z r + x) hr
        simpa [← add_assoc, f2_add_self] using this
      rw [if_neg hne0, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ z)).elim
  have h0_term :
      charF2 (dot (0 : Fin q' → F2) z) * P.expect (fun w => charF2 (dot 0 w)) = 1 := by
    simp [dot_zero_left, charF2_zero, FinDist.expect_const]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin q' → F2))
    (fun c => charF2 (dot c z) * P.expect (fun w => charF2 (dot c w))) (Finset.mem_univ 0)
  rw [h0_term, hsum_all] at hsplit
  have h2q : (2 : ℝ) ^ q' ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := congrArg (fun x => (((2 : ℝ) ^ q')⁻¹) * (x - 1)) hsplit.symm
  calc
    P.pmf z - (((2 : ℝ) ^ q')⁻¹)
      = (((2 : ℝ) ^ q')⁻¹) * (((2 : ℝ) ^ q') * P.pmf z - 1) := by
          field_simp [h2q]
    _ = (((2 : ℝ) ^ q')⁻¹) *
          ∑ c ∈ (Finset.univ : Finset (Fin q' → F2)).erase 0,
            charF2 (dot c z) * P.expect (fun w => charF2 (dot c w)) := by
          rw [hmul]; ring

/-- Total-variation bound `|P.expect f - Q.expect f| ≤ (1/2) ∑_x |P.pmf x - Q.pmf x|`
for any `f : α → [0, 1]` over a `Fintype α`. -/
private lemma adv_le_half_l1 {α : Type*} [Fintype α] (P Q : FinDist α)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    FinDist.adv P Q f ≤ (1 / 2 : ℝ) * ∑ x : α, |P.pmf x - Q.pmf x| := by
  unfold FinDist.adv
  rw [FinDist.expect_fintype, FinDist.expect_fintype]
  have hzero : (∑ x : α, (P.pmf x - Q.pmf x)) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_fintype, Q.sum_fintype, sub_self]
  have hshift :
      (∑ x : α, P.pmf x * f x) - (∑ x : α, Q.pmf x * f x) =
      ∑ x : α, (P.pmf x - Q.pmf x) * (f x - 1 / 2) := by
    calc
      (∑ x : α, P.pmf x * f x) - (∑ x : α, Q.pmf x * f x)
        = (∑ x : α, (P.pmf x - Q.pmf x) * f x) - (1 / 2 : ℝ) * ∑ x : α, (P.pmf x - Q.pmf x) := by
            rw [hzero, mul_zero, sub_zero, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : α, (P.pmf x - Q.pmf x) * (f x - 1 / 2) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
  rw [hshift]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  have hhalf : |f x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hf0 x], by linarith [hf1 x]⟩
  calc
    |P.pmf x - Q.pmf x| * |f x - 1 / 2|
      ≤ |P.pmf x - Q.pmf x| * (1 / 2) :=
        mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
    _ = (1 / 2 : ℝ) * |P.pmf x - Q.pmf x| := mul_comm _ _

/-- Parseval + Cauchy–Schwarz single-column non-adaptive `L¹` bound: for any `V` (`Fintype`),
any distribution `dE` on `V` whose nonzero linear tests have bias `|𝔼[(-1)^{ψ(v)}]| ≤ β` (`β ≥ 0`),
any shift `u₀ : V`, and any linear query map `Ψ : V →ₗ[𝔽₂] (Fin q_lin → F2)`,
`(1/2) ∑_z |P(z) - Q(z)| ≤ (1/2) · 2^{q_lin / 2} · β`. -/
private lemma single_col_nonadaptive_l1_le
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (dE : FinDist V) {β : ℝ} (hβ0 : 0 ≤ β)
    (hbias : ∀ ψ : V →ₗ[F2] F2, ψ ≠ 0 → |dE.expect (fun v => charF2 (ψ v))| ≤ β)
    (u₀ : V) {q_lin : ℕ} (Ψ : V →ₗ[F2] (Fin q_lin → F2)) :
    (1 / 2 : ℝ) *
      ∑ z : Fin q_lin → F2,
        |((dE.map (fun v => Ψ (u₀ + v))).pmf z) -
         (((FinDist.unifType V).map Ψ).pmf z)| ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) * β := by
  -- Cancel the deterministic shift `Ψ u₀` via `Equiv.addLeft (Ψ u₀)`.
  have hshift_unif :
      (FinDist.unifType V).map Ψ = (FinDist.unifType V).map (fun v => Ψ (u₀ + v)) := by
    have h1 := FinDist.map_bijective_unifType (Equiv.addLeft u₀) (Equiv.addLeft u₀).bijective
    conv_lhs => rw [← h1]
    rw [FinDist.map_map]; rfl
  rw [hshift_unif]
  have hshift_l1 :
      (∑ z : Fin q_lin → F2,
        |((dE.map (fun v => Ψ (u₀ + v))).pmf z) -
         (((FinDist.unifType V).map (fun v => Ψ (u₀ + v))).pmf z)|) =
      ∑ z : Fin q_lin → F2,
        |((dE.map Ψ).pmf z) - (((FinDist.unifType V).map Ψ).pmf z)| := by
    let z₀ := Ψ u₀
    have hmap_add : ∀ d : FinDist V,
        d.map (fun v => Ψ (u₀ + v)) = (d.map Ψ).map (Equiv.addLeft z₀) := by
      intro d; rw [FinDist.map_map]; congr 1; funext v; simp [z₀]
    rw [hmap_add dE, hmap_add (FinDist.unifType V)]
    have hpmf_add : ∀ (d : FinDist (Fin q_lin → F2)) (z : Fin q_lin → F2),
        (d.map (Equiv.addLeft z₀)).pmf z = d.pmf ((Equiv.addLeft z₀).symm z) := by
      intro d z
      rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
      unfold FinDist.prob
      refine FinDist.expect_congr _ fun w _ =>
        ite_congr_iff_lt
          ⟨fun h => (Equiv.eq_symm_apply _).mpr h, fun h => (Equiv.eq_symm_apply _).mp h⟩
    simp_rw [hpmf_add]
    exact Fintype.sum_equiv (Equiv.addLeft z₀).symm _ _ (fun _ => rfl)
  rw [hshift_l1]
  -- Pass to the surjective range projection `Ψ' : V →ₗ[𝔽₂] (Fin q' → F2)` with `q' ≤ q_lin`.
  let W : Submodule F2 (Fin q_lin → F2) := LinearMap.range Ψ
  let q' : ℕ := Module.finrank F2 W
  have hq'_le : q' ≤ q_lin := by
    have h1 : Module.finrank F2 W ≤ Module.finrank F2 (Fin q_lin → F2) :=
      Submodule.finrank_le W
    simpa [q', Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h1
  let eW : W ≃ₗ[F2] (Fin q' → F2) := (Module.finBasis F2 W).equivFun
  let Ψ' : V →ₗ[F2] (Fin q' → F2) := eW.toLinearMap.comp Ψ.rangeRestrict
  have hΨ'_surj : Function.Surjective Ψ' :=
    eW.surjective.comp Ψ.surjective_rangeRestrict
  let incW : (Fin q' → F2) → (Fin q_lin → F2) := fun z' => (eW.symm z').1
  have hincW_inj : Function.Injective incW := fun a b h =>
    eW.symm.injective (Subtype.ext h)
  have hcomp_eq : (fun v => incW (Ψ' v)) = Ψ := by
    funext v; simp [incW, Ψ']
  have hP_eq : dE.map Ψ = (dE.map Ψ').map incW := by
    rw [FinDist.map_map]; exact congrArg dE.map hcomp_eq.symm
  have hQ_eq : (FinDist.unifType V).map Ψ = (FinDist.unifType (Fin q' → F2)).map incW := by
    have hunif' : (FinDist.unifType V).map Ψ' = FinDist.unifType (Fin q' → F2) :=
      FinDist.map_surjective_linear_unifType Ψ' hΨ'_surj
    rw [← hunif', FinDist.map_map]; exact congrArg (FinDist.unifType V).map hcomp_eq.symm
  rw [hP_eq, hQ_eq]
  -- Pushing along injective `incW` preserves exact `L¹` distance.
  let P' := dE.map Ψ'
  let U' := FinDist.unifType (Fin q' → F2)
  have hl1_inj :
      (∑ z : Fin q_lin → F2,
        |((P'.map incW).pmf z) - ((U'.map incW).pmf z)|) =
      ∑ z' : Fin q' → F2, |P'.pmf z' - U'.pmf z'| := by
    classical
    have hsub : (Finset.univ.image incW) ⊆ (Finset.univ : Finset (Fin q_lin → F2)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => hincW_inj h)]
      refine Finset.sum_congr rfl fun z' _ => ?_
      have hpmf : ∀ d : FinDist (Fin q' → F2), (d.map incW).pmf (incW z') = d.pmf z' := by
        intro d
        rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun w _ =>
          ite_congr_iff_lt ⟨fun h => hincW_inj h, fun h => congrArg incW h⟩
      rw [hpmf P', hpmf U']
    · intro z _ hz_not
      have hpmf0 : ∀ d : FinDist (Fin q' → F2), (d.map incW).pmf z = 0 := by
        intro d
        rw [← FinDist.prob_eq_pmf, FinDist.prob_map]
        unfold FinDist.prob
        refine (FinDist.expect_congr _ fun w _ => ?_).trans (FinDist.expect_const _ 0)
        have hne : incW w ≠ z := fun h =>
          hz_not (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, h⟩)
        exact if_neg hne
      rw [hpmf0 P', hpmf0 U', sub_self, abs_zero]
  rw [hl1_inj]
  -- Apply Parseval's identity and Cauchy–Schwarz on `𝔽₂^{q'}`.
  have hU'_pmf : ∀ z' : Fin q' → F2, U'.pmf z' = (((2 : ℝ) ^ q')⁻¹) := by
    intro z'
    simp [U', FinDist.pmf_unifType, Fintype.card_pi, ZMod.card]
  simp_rw [hU'_pmf]
  let S_nz := (Finset.univ : Finset (Fin q' → F2)).erase 0
  let hatP : (Fin q' → F2) → ℝ := fun c => P'.expect (fun w => charF2 (dot c w))
  have hhatP_le : ∀ c ∈ S_nz, (hatP c) ^ 2 ≤ β ^ 2 := by
    intro c hc
    have hc_ne : c ≠ 0 := Finset.ne_of_mem_erase hc
    let ψ_c : V →ₗ[F2] F2 :=
      { toFun := fun v => dot c (Ψ' v)
        map_add' := fun v₁ v₂ => by rw [map_add, dot_add_right]
        map_smul' := fun a v => by
          rcases f2_eq_zero_or_one a with rfl | rfl <;> simp [dot_zero_right] }
    have hψ_ne : ψ_c ≠ 0 := by
      intro h0
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hc_ne
      obtain ⟨v₀, hv₀⟩ := hΨ'_surj (fun r => if r = r₀ then (1 : F2) else 0)
      have hval : ψ_c v₀ = c r₀ := by
        dsimp [ψ_c]
        rw [hv₀]
        unfold dot
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; dsimp only; rw [if_neg hne, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
      have hz := LinearMap.congr_fun h0 v₀
      rw [LinearMap.zero_apply, hval] at hz
      exact hr₀ hz
    have hexp_eq : hatP c = dE.expect (fun v => charF2 (ψ_c v)) := by
      dsimp [hatP, P', ψ_c]; rw [FinDist.expect_map]
    rw [hexp_eq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hβ0]; exact hbias ψ_c hψ_ne)
  -- Parseval on `𝔽₂^{q'}`: `∑_{z'} (P'(z') - 2^{-q'})^2 = 2^{-q'} ∑_{c ∈ S_nz} hatP(c)^2`.
  have hparseval :
      (∑ z' : Fin q' → F2, (P'.pmf z' - (((2 : ℝ) ^ q')⁻¹)) ^ 2) =
      (((2 : ℝ) ^ q')⁻¹) * ∑ c ∈ S_nz, (hatP c) ^ 2 := by
    simp_rw [fourier_inversion_f2 P']
    have hexp_sq : ∀ z' : Fin q' → F2,
        ((((2 : ℝ) ^ q')⁻¹) * ∑ c ∈ S_nz, charF2 (dot c z') * hatP c) ^ 2 =
        (((2 : ℝ) ^ q')⁻¹) ^ 2 *
          ∑ c₁ ∈ S_nz, ∑ c₂ ∈ S_nz,
            (hatP c₁ * hatP c₂) * charF2 (dot (c₁ + c₂) z') := by
      intro z'
      rw [mul_pow, sq (∑ c ∈ S_nz, _), Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      have hch : charF2 (dot (c₁ + c₂) z') = charF2 (dot c₁ z') * charF2 (dot c₂ z') := by
        have hdot : dot (c₁ + c₂) z' = dot c₁ z' + dot c₂ z' := by
          unfold dot; simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib
        rw [hdot, charF2_add]
      rw [hch]; ring
    refine (Finset.sum_congr rfl fun z' _ => hexp_sq z').trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap2 :
        (∑ c₁ ∈ S_nz, ∑ z' : Fin q' → F2, ∑ c₂ ∈ S_nz,
          (hatP c₁ * hatP c₂) * charF2 (dot (c₁ + c₂) z')) =
        ∑ c₁ ∈ S_nz, ∑ c₂ ∈ S_nz,
          (hatP c₁ * hatP c₂) * (∑ z' : Fin q' → F2, charF2 (dot (c₁ + c₂) z')) := by
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    have horth : ∀ c₁ ∈ S_nz,
        (∑ c₂ ∈ S_nz, (hatP c₁ * hatP c₂) *
          (∑ z' : Fin q' → F2, charF2 (dot (c₁ + c₂) z'))) =
        ((2 : ℝ) ^ q') * (hatP c₁) ^ 2 := by
      have hd_comm : ∀ a b : Fin q' → F2, dot a b = dot b a := fun a b => by
        unfold dot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      intro c₁ hc₁
      rw [Finset.sum_eq_single c₁]
      · have hcc : c₁ + c₁ = 0 := by ext r; exact f2_add_self (c₁ r)
        rw [hcc]
        simp_rw [hd_comm 0]
        rw [sum_charF2_dot, if_pos rfl]
        ring
      · intro c₂ _ hne
        have hne0 : c₁ + c₂ ≠ 0 := by
          intro h0; apply hne; ext r
          have hr := congrFun h0 r
          change c₁ r + c₂ r = 0 at hr
          have := congrArg (fun x => c₁ r + x) hr
          simpa [← add_assoc, f2_add_self] using this
        simp_rw [hd_comm (c₁ + c₂)]
        rw [sum_charF2_dot, if_neg hne0, mul_zero]
      · intro hnot; exact (hnot hc₁).elim
    rw [Finset.sum_congr rfl horth, ← Finset.mul_sum]
    have h2q : (2 : ℝ) ^ q' ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2q]
  -- Cauchy–Schwarz on `𝔽₂^{q'}`: `(∑ |Δ|)^2 ≤ 2^{q'} ∑ Δ^2 = ∑_{c ∈ S_nz} hatP(c)^2 ≤ 2^{q_lin} β^2`.
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q' → F2)))
    (f := fun z' => |P'.pmf z' - (((2 : ℝ) ^ q')⁻¹)|)
  have hcard_univ : ((Finset.univ : Finset (Fin q' → F2)).card : ℝ) = (2 : ℝ) ^ q' := by
    simp [Fintype.card_pi, ZMod.card]
  simp_rw [sq_abs] at hcs
  rw [hcard_univ, hparseval] at hcs
  have h2q : (2 : ℝ) ^ q' ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcancel : ((2 : ℝ) ^ q') * ((((2 : ℝ) ^ q')⁻¹) * ∑ c ∈ S_nz, (hatP c) ^ 2) =
      ∑ c ∈ S_nz, (hatP c) ^ 2 := by field_simp [h2q]
  rw [hcancel] at hcs
  have hsum_hat_le : (∑ c ∈ S_nz, (hatP c) ^ 2) ≤ ((2 : ℝ) ^ q_lin) * β ^ 2 := by
    calc
      (∑ c ∈ S_nz, (hatP c) ^ 2)
        ≤ ∑ _c ∈ S_nz, β ^ 2 := Finset.sum_le_sum hhatP_le
      _ = (S_nz.card : ℝ) * β ^ 2 := by simp
      _ ≤ ((2 : ℝ) ^ q') * β ^ 2 := by
            gcongr
            have hle : S_nz.card ≤ Fintype.card (Fin q' → F2) := Finset.card_le_univ S_nz
            have hcf : (Fintype.card (Fin q' → F2) : ℝ) = (2 : ℝ) ^ q' := by
              simp [Fintype.card_pi, ZMod.card]
            rw [← hcf]; exact_mod_cast hle
      _ ≤ ((2 : ℝ) ^ q_lin) * β ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hq'_le) (sq_nonneg β)
  have hrpow_sq : (((2 : ℝ) ^ ((q_lin : ℝ) / 2)) * β) ^ 2 = ((2 : ℝ) ^ q_lin) * β ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul2 : ((q_lin : ℝ) / 2) * ((2 : ℕ) : ℝ) = (q_lin : ℝ) := by push_cast; ring
    rw [hmul2, Real.rpow_natCast]
  have hsq_le :
      (∑ z' : Fin q' → F2, |P'.pmf z' - (((2 : ℝ) ^ q')⁻¹)|) ^ 2 ≤
      (((2 : ℝ) ^ ((q_lin : ℝ) / 2)) * β) ^ 2 := by
    rw [hrpow_sq]
    exact hcs.trans hsum_hat_le
  have hnonneg_rhs : 0 ≤ ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) * β :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hβ0
  have hnonneg_lhs : 0 ≤ ∑ z' : Fin q' → F2, |P'.pmf z' - (((2 : ℝ) ^ q')⁻¹)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl1_le : (∑ z' : Fin q' → F2, |P'.pmf z' - (((2 : ℝ) ^ q')⁻¹)|) ≤
      ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) * β := by
    have habs := sq_le_sq.mp hsq_le
    rwa [abs_of_nonneg hnonneg_lhs, abs_of_nonneg hnonneg_rhs] at habs
  linarith

/-! ### Adaptive Linear Query Trees (Single-Column and Interleaved Multi-Column) -/

/-- Single-column adaptive `𝔽₂`-linear decision tree over `V`. -/
inductive SingleColLinTree (V : Type*) [AddCommMonoid V] [Module F2 V] (Out : Type) : Type _
  | leaf : Out → SingleColLinTree V Out
  | query (ψ : V →ₗ[F2] F2) : (F2 → SingleColLinTree V Out) → SingleColLinTree V Out

/-- Depth bound of a single-column adaptive linear query tree. -/
def SingleColLinTree.DepthLe {V : Type*} [AddCommMonoid V] [Module F2 V] {Out : Type} :
    ℕ → SingleColLinTree V Out → Prop
  | _, .leaf _ => True
  | 0, .query _ _ => False
  | q + 1, .query _ next => ∀ b : F2, DepthLe q (next b)

/-- Execute a single-column adaptive linear query tree on `v : V`. -/
def SingleColLinTree.run {V : Type*} [AddCommMonoid V] [Module F2 V] {Out : Type} :
    SingleColLinTree V Out → V → Out
  | .leaf out, _ => out
  | .query ψ next, v => (next (ψ v)).run v

/-- Shift a single-column adaptive linear query tree by an affine constant `u₀ : V` so that
`(T.shift u₀).run v = T.run (u₀ + v)`. -/
def SingleColLinTree.shift {V : Type*} [AddCommMonoid V] [Module F2 V] {Out : Type}
    (u₀ : V) : SingleColLinTree V Out → SingleColLinTree V Out
  | .leaf out => .leaf out
  | .query ψ next => .query ψ (fun b => (next (ψ u₀ + b)).shift u₀)

private lemma SingleColLinTree.run_shift {V : Type*} [AddCommMonoid V] [Module F2 V] {Out : Type}
    (u₀ : V) : ∀ (T : SingleColLinTree V Out) (v : V),
      (T.shift u₀).run v = T.run (u₀ + v)
  | .leaf _, _ => rfl
  | .query ψ next, v => by
      simp [SingleColLinTree.shift, SingleColLinTree.run, map_add,
        SingleColLinTree.run_shift u₀]

private lemma SingleColLinTree.depthLe_shift {V : Type*} [AddCommMonoid V] [Module F2 V]
    {Out : Type} (u₀ : V) :
    ∀ {q : ℕ} {T : SingleColLinTree V Out}, T.DepthLe q → (T.shift u₀).DepthLe q
  | q, .leaf _, _ => by cases q <;> trivial
  | q + 1, .query _ _, h => fun b => SingleColLinTree.depthLe_shift u₀ (h _)

/-- Affine-constraint leaf probability bound: for any list of linear constraints
`hist : List ((V →ₗ[𝔽₂] F2) × F2)`, `|Pr_{dE}[hist] - Pr_{unif}[hist]| ≤ β`. -/
private lemma affine_constraints_prob_diff_le
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (dE : FinDist V) {β : ℝ} (hβ0 : 0 ≤ β)
    (hbias : ∀ ψ : V →ₗ[F2] F2, ψ ≠ 0 → |dE.expect (fun v => charF2 (ψ v))| ≤ β)
    (hist : List ((V →ₗ[F2] F2) × F2)) :
    |dE.prob (fun v => ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2) -
     (FinDist.unifType V).prob
       (fun v => ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2)| ≤ β := by
  let Φ : V →ₗ[F2] (Fin hist.length → F2) :=
    { toFun := fun v r => (hist.get r).1 v
      map_add' := fun v₁ v₂ => by ext r; simp
      map_smul' := fun a v => by ext r; simp }
  let b_target : Fin hist.length → F2 := fun r => (hist.get r).2
  have hpred : (fun v : V => ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2) =
      (fun v : V => Φ v = b_target) := by
    funext v; exact propext ⟨fun h => funext h, fun h r => congrFun h r⟩
  rw [hpred]
  by_cases hmem : b_target ∈ LinearMap.range Φ
  · let W := LinearMap.range Φ
    let q' := Module.finrank F2 W
    let eW : W ≃ₗ[F2] (Fin q' → F2) := (Module.finBasis F2 W).equivFun
    let Φ' : V →ₗ[F2] (Fin q' → F2) := eW.toLinearMap.comp Φ.rangeRestrict
    have hΦ'_surj : Function.Surjective Φ' :=
      eW.surjective.comp Φ.surjective_rangeRestrict
    let b' : Fin q' → F2 := eW ⟨b_target, hmem⟩
    have heq_iff : ∀ v : V, (Φ v = b_target) ↔ (Φ' v = b') := by
      intro v
      constructor
      · intro hv
        have hsub : Φ.rangeRestrict v = ⟨b_target, hmem⟩ := Subtype.ext hv
        exact congrArg eW hsub
      · intro hv
        have hsub : Φ.rangeRestrict v = ⟨b_target, hmem⟩ := eW.injective hv
        exact congrArg Subtype.val hsub
    have hP_eq : dE.prob (fun v => Φ v = b_target) = (dE.map Φ').pmf b' := by
      rw [← FinDist.prob_eq_pmf, FinDist.prob_map]
      unfold FinDist.prob
      exact FinDist.expect_congr _ fun v _ => ite_congr_iff_lt (heq_iff v)
    have hU_eq : (FinDist.unifType V).prob (fun v => Φ v = b_target) = (((2 : ℝ) ^ q')⁻¹) := by
      have hunif' := FinDist.map_surjective_linear_unifType Φ' hΦ'_surj
      have h1 : (FinDist.unifType V).prob (fun v => Φ v = b_target) =
          ((FinDist.unifType V).map Φ').pmf b' := by
        rw [← FinDist.prob_eq_pmf, FinDist.prob_map]
        unfold FinDist.prob
        exact FinDist.expect_congr _ fun v _ => ite_congr_iff_lt (heq_iff v)
      rw [h1, hunif', FinDist.pmf_unifType]
      simp [Fintype.card_pi, ZMod.card]
    rw [hP_eq, hU_eq, fourier_inversion_f2 (dE.map Φ') b', abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((2 : ℝ) ^ q')⁻¹))]
    let S_nz := (Finset.univ : Finset (Fin q' → F2)).erase 0
    have hterm_le : ∀ c ∈ S_nz,
        |charF2 (dot c b') * (dE.map Φ').expect (fun w => charF2 (dot c w))| ≤ β := by
      intro c hc
      rw [abs_mul, abs_charF2, one_mul, FinDist.expect_map]
      have hc_ne : c ≠ 0 := Finset.ne_of_mem_erase hc
      let ψ_c : V →ₗ[F2] F2 :=
        { toFun := fun v => dot c (Φ' v)
          map_add' := fun v₁ v₂ => by rw [map_add, dot_add_right]
          map_smul' := fun a v => by
            rcases f2_eq_zero_or_one a with rfl | rfl <;> simp [dot_zero_right] }
      have hψ_ne : ψ_c ≠ 0 := by
        intro h0
        obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hc_ne
        obtain ⟨v₀, hv₀⟩ := hΦ'_surj (fun r => if r = r₀ then (1 : F2) else 0)
        have hval : ψ_c v₀ = c r₀ := by
          dsimp [ψ_c]; rw [hv₀]; unfold dot
          rw [Finset.sum_eq_single r₀]
          · simp
          · intro r _ hne; dsimp only; rw [if_neg hne, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
        have hz := LinearMap.congr_fun h0 v₀
        rw [LinearMap.zero_apply, hval] at hz
        exact hr₀ hz
      exact hbias ψ_c hψ_ne
    calc
      (((2 : ℝ) ^ q')⁻¹) *
          |∑ c ∈ S_nz, charF2 (dot c b') * (dE.map Φ').expect (fun w => charF2 (dot c w))|
        ≤ (((2 : ℝ) ^ q')⁻¹) *
            ∑ c ∈ S_nz, |charF2 (dot c b') * (dE.map Φ').expect (fun w => charF2 (dot c w))| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (((2 : ℝ) ^ q')⁻¹) * ∑ _c ∈ S_nz, β := by
            gcongr with c hc; exact hterm_le c hc
      _ = (((2 : ℝ) ^ q')⁻¹) * ((S_nz.card : ℝ) * β) := by simp
      _ ≤ (((2 : ℝ) ^ q')⁻¹) * (((2 : ℝ) ^ q') * β) := by
            gcongr
            have hle : S_nz.card ≤ Fintype.card (Fin q' → F2) := Finset.card_le_univ S_nz
            have hcf : (Fintype.card (Fin q' → F2) : ℝ) = (2 : ℝ) ^ q' := by
              simp [Fintype.card_pi, ZMod.card]
            rw [← hcf]; exact_mod_cast hle
      _ = β := by
            have h2q : (2 : ℝ) ^ q' ≠ 0 := pow_ne_zero _ (by norm_num)
            field_simp [h2q]
  · have hP0 : dE.prob (fun v => Φ v = b_target) = 0 := by
      unfold FinDist.prob
      refine (FinDist.expect_congr _ fun v _ => ?_).trans (FinDist.expect_const _ 0)
      have hne : Φ v ≠ b_target := fun h => hmem ⟨v, h⟩
      exact if_neg hne
    have hU0 : (FinDist.unifType V).prob (fun v => Φ v = b_target) = 0 := by
      unfold FinDist.prob
      refine (FinDist.expect_congr _ fun v _ => ?_).trans (FinDist.expect_const _ 0)
      have hne : Φ v ≠ b_target := fun h => hmem ⟨v, h⟩
      exact if_neg hne
    rw [hP0, hU0, sub_self, abs_zero]
    exact hβ0

/-- Inductive leaf decomposition bound for a subtree reached under constraint history `hist`:
`|(dE - unif).expect (fun v => (if hist(v) then 1 else 0) * g(T.run v))| ≤ (2^q / 2) * β`
for every `g : Out → [-1/2, 1/2]`. -/
private lemma subtree_centered_diff_le
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (dE : FinDist V) {β : ℝ} (hβ0 : 0 ≤ β)
    (hbias : ∀ ψ : V →ₗ[F2] F2, ψ ≠ 0 → |dE.expect (fun v => charF2 (ψ v))| ≤ β)
    {Out : Type} {g : Out → ℝ} (hg : ∀ out, |g out| ≤ 1 / 2) :
    ∀ {q : ℕ} {T : SingleColLinTree V Out}, T.DepthLe q →
      ∀ (hist : List ((V →ₗ[F2] F2) × F2)),
        |dE.expect (fun v =>
            (if ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2 then (1 : ℝ) else 0) *
              g (T.run v)) -
         (FinDist.unifType V).expect (fun v =>
            (if ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2 then (1 : ℝ) else 0) *
              g (T.run v))| ≤
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ q)) * β
  | q, .leaf out, _, hist => by
      simp only [SingleColLinTree.run]
      have hsmul : ∀ d : FinDist V,
          d.expect (fun v =>
            (if ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2 then (1 : ℝ) else 0) *
              g out) =
          g out * d.prob (fun v => ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2) := by
        intro d
        unfold FinDist.prob
        rw [← FinDist.expect_smul]
        refine FinDist.expect_congr d fun v _ => ?_
        rw [mul_comm]
        congr 1
        exact ite_congr_iff_lt Iff.rfl
      rw [hsmul dE, hsmul (FinDist.unifType V), ← mul_sub, abs_mul]
      have hleaf := affine_constraints_prob_diff_le dE hβ0 hbias hist
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      calc
        |g out| * |dE.prob _ - (FinDist.unifType V).prob _|
          ≤ (1 / 2 : ℝ) * β := mul_le_mul (hg out) hleaf (abs_nonneg _) (by norm_num)
        _ = ((1 / 2 : ℝ) * 1) * β := by ring
        _ ≤ ((1 / 2 : ℝ) * ((2 : ℝ) ^ q)) * β := by gcongr
  | 0, .query _ _, h, _ => h.elim
  | q + 1, .query ψ next, hdepth, hist => by
      let f0 : V → ℝ := fun v =>
        (if ∀ r : Fin (hist ++ [(ψ, (0 : F2))]).length,
            ((hist ++ [(ψ, (0 : F2))]).get r).1 v =
            ((hist ++ [(ψ, (0 : F2))]).get r).2 then (1 : ℝ) else 0) *
          g ((next 0).run v)
      let f1 : V → ℝ := fun v =>
        (if ∀ r : Fin (hist ++ [(ψ, (1 : F2))]).length,
            ((hist ++ [(ψ, (1 : F2))]).get r).1 v =
            ((hist ++ [(ψ, (1 : F2))]).get r).2 then (1 : ℝ) else 0) *
          g ((next 1).run v)
      have hpart : ∀ v : V,
          (if ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2 then (1 : ℝ) else 0) *
            g ((SingleColLinTree.query ψ next).run v) =
          f0 v + f1 v := by
        intro v
        dsimp only [f0, f1]
        have hiff_append : ∀ b : F2,
            (∀ r : Fin (hist ++ [(ψ, b)]).length,
              ((hist ++ [(ψ, b)]).get r).1 v = ((hist ++ [(ψ, b)]).get r).2) ↔
            ((∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2) ∧ ψ v = b) := by
          intro b
          constructor
          · intro hall
            refine ⟨fun r => ?_, ?_⟩
            · have hr := hall ⟨r.1, by simp⟩
              simpa [List.get_eq_getElem, List.getElem_append_left r.2] using hr
            · have hlast := hall ⟨hist.length, by simp⟩
              simpa [List.get_eq_getElem] using hlast
          · rintro ⟨h1, h2⟩ ⟨r, hr⟩
            simp only [List.length_append, List.length_singleton] at hr
            by_cases hlt : r < hist.length
            · have := h1 ⟨r, hlt⟩
              simpa [List.get_eq_getElem, List.getElem_append_left hlt] using this
            · have heq : r = hist.length := by omega
              subst heq
              simpa [List.get_eq_getElem] using h2
        by_cases hh : ∀ r : Fin hist.length, (hist.get r).1 v = (hist.get r).2
        · rw [if_pos hh, one_mul]
          rcases f2_eq_zero_or_one (ψ v) with hv0 | hv1
          · have h0 : ∀ r : Fin (hist ++ [(ψ, (0 : F2))]).length,
                ((hist ++ [(ψ, (0 : F2))]).get r).1 v =
                ((hist ++ [(ψ, (0 : F2))]).get r).2 := (hiff_append 0).mpr ⟨hh, hv0⟩
            have h1 : ¬ ∀ r : Fin (hist ++ [(ψ, (1 : F2))]).length,
                ((hist ++ [(ψ, (1 : F2))]).get r).1 v =
                ((hist ++ [(ψ, (1 : F2))]).get r).2 :=
              fun h => f2_one_ne_zero (((hiff_append 1).mp h).2.symm.trans hv0)
            rw [if_pos h0, if_neg h1]
            simp [SingleColLinTree.run, hv0]
          · have h0 : ¬ ∀ r : Fin (hist ++ [(ψ, (0 : F2))]).length,
                ((hist ++ [(ψ, (0 : F2))]).get r).1 v =
                ((hist ++ [(ψ, (0 : F2))]).get r).2 :=
              fun h => f2_one_ne_zero (hv1.symm.trans ((hiff_append 0).mp h).2)
            have h1 : ∀ r : Fin (hist ++ [(ψ, (1 : F2))]).length,
                ((hist ++ [(ψ, (1 : F2))]).get r).1 v =
                ((hist ++ [(ψ, (1 : F2))]).get r).2 := (hiff_append 1).mpr ⟨hh, hv1⟩
            rw [if_neg h0, if_pos h1]
            simp [SingleColLinTree.run, hv1]
        · have h0 : ¬ ∀ r : Fin (hist ++ [(ψ, (0 : F2))]).length,
              ((hist ++ [(ψ, (0 : F2))]).get r).1 v =
              ((hist ++ [(ψ, (0 : F2))]).get r).2 := fun h => hh ((hiff_append 0).mp h).1
          have h1 : ¬ ∀ r : Fin (hist ++ [(ψ, (1 : F2))]).length,
              ((hist ++ [(ψ, (1 : F2))]).get r).1 v =
              ((hist ++ [(ψ, (1 : F2))]).get r).2 := fun h => hh ((hiff_append 1).mp h).1
          rw [if_neg hh, if_neg h0, if_neg h1]
          ring
      simp_rw [hpart, FinDist.expect_add]
      have ih0 : |dE.expect f0 - (FinDist.unifType V).expect f0| ≤
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ q)) * β :=
        subtree_centered_diff_le dE hβ0 hbias hg (hdepth 0) (hist ++ [(ψ, 0)])
      have ih1 : |dE.expect f1 - (FinDist.unifType V).expect f1| ≤
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ q)) * β :=
        subtree_centered_diff_le dE hβ0 hbias hg (hdepth 1) (hist ++ [(ψ, 1)])
      have hrew : (dE.expect f0 + dE.expect f1) -
          ((FinDist.unifType V).expect f0 + (FinDist.unifType V).expect f1) =
          (dE.expect f0 - (FinDist.unifType V).expect f0) +
          (dE.expect f1 - (FinDist.unifType V).expect f1) := by ring
      rw [hrew]
      calc
        |(dE.expect f0 - (FinDist.unifType V).expect f0) +
          (dE.expect f1 - (FinDist.unifType V).expect f1)|
          ≤ |dE.expect f0 - (FinDist.unifType V).expect f0| +
              |dE.expect f1 - (FinDist.unifType V).expect f1| := abs_add_le _ _
        _ ≤ ((1 / 2 : ℝ) * ((2 : ℝ) ^ q)) * β + ((1 / 2 : ℝ) * ((2 : ℝ) ^ q)) * β :=
              add_le_add ih0 ih1
        _ = ((1 / 2 : ℝ) * ((2 : ℝ) ^ (q + 1))) * β := by rw [pow_succ]; ring

/-- Single-column adaptive distinguishing bound `≤ (1/2) · 2^{q_lin} · β`. -/
private lemma single_col_adaptive_adv_le
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (dE : FinDist V) {β : ℝ} (hβ0 : 0 ≤ β)
    (hbias : ∀ ψ : V →ₗ[F2] F2, ψ ≠ 0 → |dE.expect (fun v => charF2 (ψ v))| ≤ β)
    (u₀ : V) {q_lin : ℕ} {Out : Type} (T : SingleColLinTree V Out)
    (hT : T.DepthLe q_lin) {acc : Out → ℝ}
    (hacc0 : ∀ out, 0 ≤ acc out) (hacc1 : ∀ out, acc out ≤ 1) :
    FinDist.adv
      (dE.map (fun v => T.run (u₀ + v)))
      ((FinDist.unifType V).map T.run) acc ≤
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ q_lin)) * β := by
  have hshift_unif :
      (FinDist.unifType V).map T.run =
      (FinDist.unifType V).map (T.shift u₀).run := by
    have h1 := FinDist.map_bijective_unifType (Equiv.addLeft u₀) (Equiv.addLeft u₀).bijective
    conv_lhs => rw [← h1]
    rw [FinDist.map_map]
    congr 1; funext v; exact (SingleColLinTree.run_shift u₀ T v).symm
  have hshift_real :
      dE.map (fun v => T.run (u₀ + v)) = dE.map (T.shift u₀).run := by
    congr 1; funext v; exact (SingleColLinTree.run_shift u₀ T v).symm
  rw [hshift_unif, hshift_real]
  unfold FinDist.adv
  rw [FinDist.expect_map, FinDist.expect_map]
  let g : Out → ℝ := fun out => acc out - 1 / 2
  have hg : ∀ out, |g out| ≤ 1 / 2 := fun out =>
    abs_le.mpr ⟨by dsimp [g]; linarith [hacc0 out], by dsimp [g]; linarith [hacc1 out]⟩
  have hcenter :
      dE.expect (fun v => acc ((T.shift u₀).run v)) -
        (FinDist.unifType V).expect (fun v => acc ((T.shift u₀).run v)) =
      dE.expect (fun v => (if ∀ r : Fin ([] : List ((V →ₗ[F2] F2) × F2)).length,
          ([].get r).1 v = ([].get r).2 then (1 : ℝ) else 0) * g ((T.shift u₀).run v)) -
      (FinDist.unifType V).expect (fun v => (if ∀ r : Fin ([] : List ((V →ₗ[F2] F2) × F2)).length,
          ([].get r).1 v = ([].get r).2 then (1 : ℝ) else 0) * g ((T.shift u₀).run v)) := by
    have hnil : ∀ v : V,
        (if ∀ r : Fin ([] : List ((V →ₗ[F2] F2) × F2)).length,
          ([].get r).1 v = ([].get r).2 then (1 : ℝ) else 0) = 1 :=
      fun _ => if_pos (fun r => Fin.elim0 r)
    simp_rw [hnil, one_mul, g]
    have hrew : ∀ d : FinDist V,
        d.expect (fun v => acc ((T.shift u₀).run v) - 1 / 2) =
        d.expect (fun v => acc ((T.shift u₀).run v)) - 1 / 2 := by
      intro d
      have hfn : (fun v => acc ((T.shift u₀).run v) - 1 / 2) =
          (fun v => acc ((T.shift u₀).run v) + (-1 / 2 : ℝ)) := by funext v; ring
      rw [hfn, FinDist.expect_add, FinDist.expect_const]; ring
    rw [hrew dE, hrew (FinDist.unifType V)]; ring
  rw [hcenter]
  exact subtree_centered_diff_le dE hβ0 hbias hg (T.depthLe_shift u₀ hT) []

/-- Multi-column interleaved adaptive `𝔽₂`-linear query tree across all `(ι, j) ∈ [c] × [k]`
columns of `π_{D*}(Y)`. -/
inductive AdaptiveTopLinTree (c : ℕ) (mVec : Fin c → ℕ) (DStar k : ℕ) (Out : Type) : Type _
  | leaf : Out → AdaptiveTopLinTree c mVec DStar k Out
  | query (ι : Fin c) (j : Fin k) (ψ : ExtForm DStar (mVec ι) →ₗ[F2] F2) :
      (F2 → AdaptiveTopLinTree c mVec DStar k Out) → AdaptiveTopLinTree c mVec DStar k Out

/-- Per-column query budget predicate: every execution path makes at most `rem ι j` queries
to column `(ι, j)`. -/
def AdaptiveTopLinTree.RespectsBudget {c : ℕ} {mVec : Fin c → ℕ} {DStar k : ℕ} {Out : Type} :
    (Fin c → Fin k → ℕ) → AdaptiveTopLinTree c mVec DStar k Out → Prop
  | _, .leaf _ => True
  | rem, .query ι j _ next =>
      1 ≤ rem ι j ∧
      ∀ b : F2, RespectsBudget
        (fun ι' j' => if ι' = ι ∧ j' = j then rem ι j - 1 else rem ι' j') (next b)

/-- Execute an interleaved multi-column adaptive linear query tree on top-degree slices
`ω : ∀ ι : Fin c, Fin k → ExtForm DStar (mVec ι)`. -/
def AdaptiveTopLinTree.run {c : ℕ} {mVec : Fin c → ℕ} {DStar k : ℕ} {Out : Type} :
    AdaptiveTopLinTree c mVec DStar k Out →
      (∀ ι : Fin c, Fin k → ExtForm DStar (mVec ι)) → Out
  | .leaf out, _ => out
  | .query ι j ψ next, ω => (next (ψ (ω ι j))).run ω

/-- Restrict a multi-column adaptive tree to a single-column tree on `(ι₀, j₀)` by plugging in
fixed values `ω_base` for all other columns `(ι, j) ≠ (ι₀, j₀)`. -/
private def AdaptiveTopLinTree.restrictToCol {c : ℕ} {mVec : Fin c → ℕ} {DStar k : ℕ} {Out : Type}
    (ι₀ : Fin c) (j₀ : Fin k) (ω_base : ∀ ι : Fin c, Fin k → ExtForm DStar (mVec ι)) :
    AdaptiveTopLinTree c mVec DStar k Out → SingleColLinTree (ExtForm DStar (mVec ι₀)) Out
  | .leaf out => .leaf out
  | .query ι j ψ next =>
      if h : ι = ι₀ ∧ j = j₀ then
        .query (h.1 ▸ ψ) (fun b => (next b).restrictToCol ι₀ j₀ ω_base)
      else
        (next (ψ (ω_base ι j))).restrictToCol ι₀ j₀ ω_base

private lemma AdaptiveTopLinTree.run_restrictToCol
    {c : ℕ} {mVec : Fin c → ℕ} {DStar k : ℕ} {Out : Type}
    (ι₀ : Fin c) (j₀ : Fin k) (ω_base : ∀ ι : Fin c, Fin k → ExtForm DStar (mVec ι)) :
    ∀ (T : AdaptiveTopLinTree c mVec DStar k Out) (v : ExtForm DStar (mVec ι₀)),
      (T.restrictToCol ι₀ j₀ ω_base).run v =
        T.run (fun ι j => if h : ι = ι₀ ∧ j = j₀ then h.1 ▸ v else ω_base ι j)
  | .leaf _, _ => rfl
  | .query ι j ψ next, v => by
      dsimp [AdaptiveTopLinTree.restrictToCol, AdaptiveTopLinTree.run]
      by_cases h : ι = ι₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        simp [SingleColLinTree.run, AdaptiveTopLinTree.run_restrictToCol]
      · rw [dif_neg h, dif_neg h]
        exact AdaptiveTopLinTree.run_restrictToCol ι₀ j₀ ω_base _ v

private lemma AdaptiveTopLinTree.depthLe_restrictToCol
    {c : ℕ} {mVec : Fin c → ℕ} {DStar k : ℕ} {Out : Type}
    (ι₀ : Fin c) (j₀ : Fin k) (ω_base : ∀ ι : Fin c, Fin k → ExtForm DStar (mVec ι)) :
    ∀ (T : AdaptiveTopLinTree c mVec DStar k Out) (rem : Fin c → Fin k → ℕ),
      T.RespectsBudget rem →
      (T.restrictToCol ι₀ j₀ ω_base).DepthLe (rem ι₀ j₀)
  | .leaf _, rem, _ => by generalize rem ι₀ j₀ = d; cases d <;> trivial
  | .query ι j ψ next, rem, ⟨hpos, hnext⟩ => by
      dsimp [AdaptiveTopLinTree.restrictToCol]
      by_cases h : ι = ι₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        rw [dif_pos ⟨rfl, rfl⟩]
        obtain ⟨q', hq'⟩ : ∃ q', rem ι j = q' + 1 := ⟨rem ι j - 1, by omega⟩
        rw [hq']
        intro b
        have ih := AdaptiveTopLinTree.depthLe_restrictToCol ι j ω_base (next b) _ (hnext b)
        simpa [hq'] using ih
      · rw [dif_neg h]
        have ih := AdaptiveTopLinTree.depthLe_restrictToCol ι₀ j₀ ω_base
          (next (ψ (ω_base ι j))) _ (hnext (ψ (ω_base ι j)))
        have hrem : (if ι₀ = ι ∧ j₀ = j then rem ι j - 1 else rem ι₀ j₀) = rem ι₀ j₀ :=
          if_neg (fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩)
        rwa [hrem] at ih

/-- General product-distribution hybrid bound over a finite index type `Idx`: if each coordinate
`idx : Idx` satisfies `adv (d₁ idx) (d₂ idx) f_cond ≤ δ` for every `[0, 1]`-valued `f_cond`
built by fixing the remaining coordinates, then `adv (piFintype d₁) (piFintype d₂) F ≤ |Idx| · δ`. -/
private lemma adv_piFintype_le_card_mul
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {γ : Idx → Type*} [∀ i, Fintype (γ i)]
    (d₁ d₂ : ∀ i : Idx, FinDist (γ i)) {δ : ℝ} (_hδ0 : 0 ≤ δ)
    {F : (∀ i : Idx, γ i) → ℝ}
    (hpt : ∀ (i₀ : Idx) (base : ∀ i : Idx, γ i),
      FinDist.adv (d₁ i₀) (d₂ i₀)
        (fun x => F (fun i => if h : i = i₀ then h ▸ x else base i)) ≤ δ) :
    FinDist.adv (FinDist.piFintype d₁) (FinDist.piFintype d₂) F ≤
      (Fintype.card Idx : ℝ) * δ := by
  let N := Fintype.card Idx
  let eIdx : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  -- Hybrid `t ∈ [0, N]`: coordinates `eIdx.symm i < t` use `d₂`, others use `d₁`.
  let H : Fin (N + 1) → FinDist (∀ i : Idx, γ i) := fun t =>
    FinDist.piFintype (fun i => if (eIdx.symm i).1 < t.1 then d₂ i else d₁ i)
  have hH0 : H 0 = FinDist.piFintype d₁ := by
    simp [H]
  have hHN : H (Fin.last N) = FinDist.piFintype d₂ := by
    dsimp [H]; congr 1; funext i; exact if_pos (eIdx.symm i).2
  rw [← hH0, ← hHN]
  have hchain := FinDist.adv_chain N H F
  refine hchain.trans ?_
  have hstep : ∀ s : Fin N, FinDist.adv (H s.castSucc) (H s.succ) F ≤ δ := by
    intro s
    let i₀ : Idx := eIdx s
    let Rest := ∀ i : {i : Idx // i ≠ i₀}, γ i.1
    let dRest : FinDist Rest :=
      FinDist.piFintype (fun i : {i : Idx // i ≠ i₀} =>
        if (eIdx.symm i.1).1 < s.1 then d₂ i.1 else d₁ i.1)
    let merge : γ i₀ × Rest → (∀ i : Idx, γ i) :=
      fun ⟨x, rest⟩ i => if h : i = i₀ then h ▸ x else rest ⟨i, h⟩
    have hbij : Function.Bijective merge := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ hEq
        have hx : x₁ = x₂ := by
          have := congrFun hEq i₀; simpa [merge] using this
        refine Prod.ext hx ?_
        ext ⟨i, hi⟩
        have := congrFun hEq i
        simpa [merge, hi] using this
      · intro f
        refine ⟨(f i₀, fun i => f i.1), ?_⟩
        funext i
        dsimp [merge]
        by_cases hi : i = i₀
        · subst hi; exact dif_pos rfl
        · rw [dif_neg hi]
    have hdecomp : ∀ (d₀ : FinDist (γ i₀)) (f_coord : ∀ i : Idx, FinDist (γ i)),
        f_coord i₀ = d₀ →
        (∀ i : {i : Idx // i ≠ i₀}, f_coord i.1 =
          if (eIdx.symm i.1).1 < s.1 then d₂ i.1 else d₁ i.1) →
        FinDist.piFintype f_coord = (d₀.prod dRest).map merge := by
      intro d₀ f_coord h0 hrest
      classical
      ext f
      let eM : (γ i₀ × Rest) ≃ (∀ i : Idx, γ i) := Equiv.ofBijective merge hbij
      rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
      have hfilt : Finset.univ.filter (fun p => merge p = f) = {eM.symm f} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => eM.injective (by simpa [eM] using h),
               fun h => by rw [h]; exact eM.apply_symm_apply f⟩
      rw [hfilt, Finset.sum_singleton, pmf_prod_eq, FinDist.pmf_piFintype]
      have hsymm_fst : (eM.symm f).1 = f i₀ := by
        have h1 := congrFun (eM.apply_symm_apply f) i₀
        change merge (eM.symm f) i₀ = f i₀ at h1
        dsimp [merge] at h1
        rwa [dif_pos rfl] at h1
      have hsymm_snd : ∀ i : {i : Idx // i ≠ i₀}, (eM.symm f).2 i = f i.1 := by
        intro i
        have h2 := congrFun (eM.apply_symm_apply f) i.1
        change merge (eM.symm f) i.1 = f i.1 at h2
        dsimp [merge] at h2
        rwa [dif_neg i.2] at h2
      rw [hsymm_fst, ← h0]
      simp_rw [hsymm_snd, ← hrest]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (f_coord i).pmf (f i)) (Finset.mem_univ i₀)]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, rfl⟩)
        (fun _ _ => rfl)
    have hH_cast : H s.castSucc = ((d₁ i₀).prod dRest).map merge := by
      refine hdecomp (d₁ i₀) _ ?_ ?_
      · simp [i₀]
      · intro i; rfl
    have hH_succ : H s.succ = ((d₂ i₀).prod dRest).map merge := by
      refine hdecomp (d₂ i₀) _ ?_ ?_
      · have : (eIdx.symm i₀).1 < s.succ.1 := by simp [i₀, Fin.val_succ]
        exact if_pos this
      · intro i
        have hne_s : eIdx.symm i.1 ≠ s :=
          fun h => i.2 (by dsimp [i₀]; exact eIdx.symm_apply_eq.mp h)
        have hiff : (eIdx.symm i.1).1 < s.succ.1 ↔ (eIdx.symm i.1).1 < s.1 := by
          rw [Fin.val_succ]
          have : (eIdx.symm i.1).1 ≠ s.1 := fun h => hne_s (Fin.ext h)
          omega
        by_cases hlt : (eIdx.symm i.1).1 < s.1
        · rw [if_pos (hiff.mpr hlt), if_pos hlt]
        · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
    rw [hH_cast, hH_succ]
    unfold FinDist.adv
    rw [FinDist.expect_map, FinDist.expect_map, expect_prod_swap, expect_prod_swap,
      ← FinDist.expect_sub]
    refine (FinDist.abs_expect_le dRest _).trans ?_
    refine (FinDist.expect_mono dRest fun rest => ?_).trans (FinDist.expect_const dRest δ).le
    have hnonempty : Nonempty (γ i₀) := by
      have hpos : 0 < (d₁ i₀).pmf.support.card :=
        Nat.pos_of_ne_zero fun hzero => by
          have hemp : (d₁ i₀).pmf.support = ∅ := Finset.card_eq_zero.mp hzero
          have hs1 := (d₁ i₀).sum_one
          simp [Finsupp.sum, hemp] at hs1
      obtain ⟨x₀, _⟩ := Finset.card_pos.mp hpos
      exact ⟨x₀⟩
    let x_def : γ i₀ := Classical.choice hnonempty
    let base' : ∀ i : Idx, γ i := fun i => if h : i = i₀ then h ▸ x_def else rest ⟨i, h⟩
    have hsame' : ∀ x : γ i₀, F (merge (x, rest)) =
        F (fun i => if h : i = i₀ then h ▸ x else base' i) := by
      intro x; congr 1; funext i; dsimp [merge, base']
      by_cases hi : i = i₀
      · subst hi; rw [dif_pos rfl, dif_pos rfl]
      · rw [dif_neg hi, dif_neg hi, dif_neg hi]
    simp_rw [hsame']
    exact hpt i₀ base'
  calc
    (∑ s : Fin N, FinDist.adv (H s.castSucc) (H s.succ) F)
      ≤ ∑ _s : Fin N, δ := Finset.sum_le_sum fun s _ => hstep s
    _ = (N : ℝ) * δ := by simp

/-- Express `(Coeff(U), (topSliceCol(Y_ι, j))_{ι, j})` under `DPRMLPNReal` and `DPRMLPNUnif`
by conditioning on `(U, S')`. -/
private lemma dprmlpn_topSlice_adv_le
    (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ)
    {G : (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n) →
         (∀ ι : Fin c, Fin k → ExtForm (h_mask * dStar) (mVec ι)) → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hsingle : ∀ (U_mat : ∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n)
                 (ι₀ : Fin c) (j₀ : Fin k) (u₀ : ExtForm (h_mask * dStar) (mVec ι₀))
                 (base : ∀ p : Fin c × Fin k, ExtForm (h_mask * dStar) (mVec p.1)),
      FinDist.adv
        ((ERM dStar (mVec ι₀) h_mask L_sum).map
          (fun E => u₀ + homogPart (h_mask * dStar) E.1))
        (FinDist.unifType (ExtForm (h_mask * dStar) (mVec ι₀)))
        (fun ω₀ => G U_mat (fun ι j =>
          if h : (ι, j) = (ι₀, j₀) then (Prod.mk.inj h).1 ▸ ω₀ else base (ι, j))) ≤ δ) :
    FinDist.adv
      (DPRMLPNReal n k mVec dStar h_mask L_sum)
      (DPRMLPNUnif n k mVec dStar h_mask)
      (fun M => G (fun ι => (M ι).1) (fun ι j => topSliceCol (M ι).2 j)) ≤
      ((c * k : ℝ)) * δ := by
  let DStar := h_mask * dStar
  let F_M : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) k) → ℝ :=
    fun M => G (fun ι => (M ι).1) (fun ι j => topSliceCol (M ι).2 j)
  -- Rewrite Real expectation conditioned on `U` and `S' : Fin k → Fin n → F2`.
  have hReal_exp :
      (DPRMLPNReal n k mVec dStar h_mask L_sum).expect F_M =
      (FinDist.piFintype fun ι : Fin c =>
        FinDist.unifType (Fin n → RM DStar (mVec ι))).expect (fun U =>
        (FinDist.unifType (Fin k → Fin n → F2)).expect (fun S' =>
          (FinDist.piFintype fun p : Fin c × Fin k =>
            (ERM dStar (mVec p.1) h_mask L_sum).map
              (fun E =>
                (fun I : {S : Finset (Fin (mVec p.1)) // S.card = DStar} =>
                  (coeffMatrix (U p.1)).mulVec (S' p.2) ⟨I.1, I.2.le⟩) +
                homogPart DStar E.1)).expect
            (fun ω => G (fun ι => coeffMatrix (U ι)) (fun ι j => ω (ι, j))))) := by
    unfold DPRMLPNReal
    rw [FinDist.expect_bind]
    refine FinDist.expect_congr _ fun U _ => ?_
    rw [FinDist.expect_map]
    -- Re-group `Fin k → ((Fin n → F2) × ∀ ι, ERM)` into `(Fin k → Fin n → F2) × ∀ p : Fin c × Fin k, ERM`.
    let eGroup :
        ((Fin k → Fin n → F2) × (∀ p : Fin c × Fin k, RM DStar (mVec p.1))) ≃
        (Fin k → (Fin n → F2) × (∀ ι : Fin c, RM DStar (mVec ι))) :=
      { toFun := fun ⟨S', E⟩ j => (S' j, fun ι => E (ι, j))
        invFun := fun cols => (fun j => (cols j).1, fun p => (cols p.2).2 p.1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hgroup_dist :
        (FinDist.piFintype fun _ : Fin k =>
          (FinDist.unifType (Fin n → F2)).prod
            (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)) =
        ((FinDist.unifType (Fin k → Fin n → F2)).prod
          (FinDist.piFintype fun p : Fin c × Fin k =>
            ERM dStar (mVec p.1) h_mask L_sum)).map eGroup := by
      classical
      ext cols
      rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
      have hfilt : Finset.univ.filter (fun x => eGroup x = cols) = {eGroup.symm cols} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => (Equiv.eq_symm_apply eGroup).mpr h,
               fun h => (Equiv.eq_symm_apply eGroup).mp h⟩
      rw [hfilt, Finset.sum_singleton, pmf_prod_eq,
        ← FinDist.piFintype_unifType (α := fun _ : Fin k => Fin n → F2),
        FinDist.pmf_piFintype, FinDist.pmf_piFintype]
      simp_rw [pmf_prod_eq', FinDist.pmf_piFintype]
      dsimp [eGroup]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_prod_type, Finset.prod_comm]
    rw [hgroup_dist, FinDist.expect_map, FinDist.expect_prod]
    refine FinDist.expect_congr _ fun S' _ => ?_
    have hpi_push :
        (FinDist.piFintype fun p : Fin c × Fin k =>
          (ERM dStar (mVec p.1) h_mask L_sum).map
            (fun E =>
              (fun I : {S : Finset (Fin (mVec p.1)) // S.card = DStar} =>
                (coeffMatrix (U p.1)).mulVec (S' p.2) ⟨I.1, I.2.le⟩) +
              homogPart DStar E.1)) =
        (FinDist.piFintype fun p : Fin c × Fin k =>
          ERM dStar (mVec p.1) h_mask L_sum).map
          (fun E p =>
            (fun I : {S : Finset (Fin (mVec p.1)) // S.card = DStar} =>
              (coeffMatrix (U p.1)).mulVec (S' p.2) ⟨I.1, I.2.le⟩) +
            homogPart DStar (E p).1) := by
      classical
      ext ω
      rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
      simp_rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype, Finset.sum_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun E _ => ?_
      by_cases hE : (fun p : Fin c × Fin k =>
          (fun I : {S : Finset (Fin (mVec p.1)) // S.card = DStar} =>
            (coeffMatrix (U p.1)).mulVec (S' p.2) ⟨I.1, I.2.le⟩) +
          homogPart DStar (E p).1) = ω
      · rw [if_pos hE]
        exact Finset.prod_congr rfl fun p _ => if_pos (congrFun hE p)
      · rw [if_neg hE]
        obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hE
        exact Finset.prod_eq_zero (Finset.mem_univ p₀) (if_neg hp₀)
    rw [hpi_push, FinDist.expect_map]
    rfl
  -- Rewrite Uniform expectation conditioned on `U` (and dummy `S'` via `expect_const`).
  have hUnif_exp :
      (DPRMLPNUnif n k mVec dStar h_mask).expect F_M =
      (FinDist.piFintype fun ι : Fin c =>
        FinDist.unifType (Fin n → RM DStar (mVec ι))).expect (fun U =>
        (FinDist.unifType (Fin k → Fin n → F2)).expect (fun _S' =>
          (FinDist.piFintype fun p : Fin c × Fin k =>
            FinDist.unifType (ExtForm DStar (mVec p.1))).expect
            (fun ω => G (fun ι => coeffMatrix (U ι)) (fun ι j => ω (ι, j))))) := by
    simp_rw [FinDist.expect_const (FinDist.unifType (Fin k → Fin n → F2))]
    unfold DPRMLPNUnif
    let eAll :
        ((∀ ι : Fin c, Fin n → RM DStar (mVec ι)) ×
         (∀ ι : Fin c, CoeffMat DStar (mVec ι) k)) ≃
        (∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) k) :=
      { toFun := fun ⟨U, Y⟩ ι => (coeffMatrix (U ι), Y ι)
        invFun := fun M =>
          (fun ι => (Equiv.ofBijective _ (coeffMatrix_bijective DStar (mVec ι) n)).symm (M ι).1,
           fun ι => (M ι).2)
        left_inv := fun ⟨U, Y⟩ => by
          refine Prod.ext (funext fun ι => ?_) rfl
          exact (Equiv.ofBijective _ (coeffMatrix_bijective DStar (mVec ι) n)).symm_apply_apply _
        right_inv := fun M => by
          funext ι; refine Prod.ext ?_ rfl
          exact (Equiv.ofBijective _ (coeffMatrix_bijective DStar (mVec ι) n)).apply_symm_apply _ }
    rw [← FinDist.map_bijective_unifType eAll eAll.bijective, FinDist.expect_map]
    have hunif_split :
        FinDist.unifType ((∀ ι : Fin c, Fin n → RM DStar (mVec ι)) ×
          (∀ ι : Fin c, CoeffMat DStar (mVec ι) k)) =
        (FinDist.piFintype fun ι : Fin c => FinDist.unifType (Fin n → RM DStar (mVec ι))).prod
          (FinDist.unifType (∀ ι : Fin c, CoeffMat DStar (mVec ι) k)) := by
      have hprod :
          FinDist.unifType ((∀ ι : Fin c, Fin n → RM DStar (mVec ι)) ×
            (∀ ι : Fin c, CoeffMat DStar (mVec ι) k)) =
          (FinDist.unifType (∀ ι : Fin c, Fin n → RM DStar (mVec ι))).prod
            (FinDist.unifType (∀ ι : Fin c, CoeffMat DStar (mVec ι) k)) := by
        ext ⟨a, b⟩
        rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
          Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
      rw [hprod, ← FinDist.piFintype_unifType (α := fun ι : Fin c => Fin n → RM DStar (mVec ι))]
    rw [hunif_split, FinDist.expect_prod]
    refine FinDist.expect_congr _ fun U _ => ?_
    let projTop : (∀ ι : Fin c, CoeffMat DStar (mVec ι) k) →+
        (∀ p : Fin c × Fin k, ExtForm DStar (mVec p.1)) :=
      { toFun := fun Y p => topSliceCol (Y p.1) p.2
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hproj_surj : Function.Surjective projTop := by
      intro ω
      refine ⟨fun ι I j => if h : I.1.card = DStar then ω (ι, j) ⟨I.1, h⟩ else 0, ?_⟩
      funext p; ext ⟨I, hI⟩
      change (if h : I.card = DStar then ω p ⟨I, h⟩ else 0) = ω p ⟨I, hI⟩
      exact dif_pos hI
    have hpush := FinDist.map_surjective_addHom_unifType projTop hproj_surj
    rw [FinDist.piFintype_unifType, ← hpush, FinDist.expect_map]
    rfl
  unfold FinDist.adv
  rw [hReal_exp, hUnif_exp, ← FinDist.expect_sub]
  refine (FinDist.abs_expect_le _ _).trans ?_
  refine (FinDist.expect_mono _ fun U => ?_).trans
    (FinDist.expect_const _ (((c * k : ℝ)) * δ)).le
  rw [← FinDist.expect_sub]
  refine (FinDist.abs_expect_le _ _).trans ?_
  refine (FinDist.expect_mono _ fun S' => ?_).trans
    (FinDist.expect_const _ (((c * k : ℝ)) * δ)).le
  have hcard_ck : (Fintype.card (Fin c × Fin k) : ℝ) = (c * k : ℝ) := by
    simp [Fintype.card_prod]
  rw [← hcard_ck]
  refine adv_piFintype_le_card_mul _ _ hδ0 ?_
  intro ⟨ι₀, j₀⟩ base
  have hfn_eq :
      (fun x : ExtForm DStar (mVec ι₀) =>
        G (fun ι => coeffMatrix (U ι)) (fun ι j =>
          (fun p : Fin c × Fin k =>
            if h : p = (ι₀, j₀) then h ▸ x else base p) (ι, j))) =
      (fun ω₀ : ExtForm (h_mask * dStar) (mVec ι₀) =>
        G (fun ι => coeffMatrix (U ι)) (fun ι j =>
          if h : (ι, j) = (ι₀, j₀) then (Prod.mk.inj h).1 ▸ ω₀ else base (ι, j))) := by
    funext x
    congr 1; funext ι j
    by_cases h : (ι, j) = (ι₀, j₀)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · dsimp only; rw [dif_neg h, dif_neg h]
  rw [hfn_eq]
  exact hsingle (fun ι => coeffMatrix (U ι)) ι₀ j₀
    (fun I => (coeffMatrix (U ι₀)).mulVec (S' j₀) ⟨I.1, I.2.le⟩) base

/-- **Theorem 5.1 (Exponential Bias Bound Against Top-Degree Linear Tests,
`thm:top-linear-bound`, Section 5.1).**
Bundles:
1. Equation `(eq:top-bias)`: `0 ≤ 𝔼_E[(-1)^{ψ(π_{D*}(E))}] ≤ β_max = ((h_mask - 1) 2^{-choose(2d*, d*)})^{L_sum}`
   for every nonzero linear functional `ψ : Λ^{D*}(𝔽₂^m) →ₗ[𝔽₂] 𝔽₂`;
2. Non-adaptive (`U`-dependent) `q_lin`-query distinguishing bound `≤ (c k / 2) 2^{q_lin / 2} β_max`
   against `k`-column `DPRMLPN`;
3. Adaptive (`U`-dependent, interleaved multi-column) `q_lin`-query-per-column distinguishing bound
   `≤ (c k / 2) 2^{q_lin} β_max` against `k`-column `DPRMLPN`. -/
theorem thm_top_linear_bound
    {dStar h_mask L_sum : ℕ} (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask) (hL : 1 ≤ L_sum) :
    let DStar := h_mask * dStar
    let β_max := topBiasMax dStar h_mask L_sum
    -- (1) Single-distribution top-degree bias bound `(eq:top-bias)`
    (∀ {m : ℕ} (_hm : DStar ≤ m) (ψ : ExtForm DStar m →ₗ[F2] F2), ψ ≠ 0 →
      0 ≤ (ERM dStar m h_mask L_sum).expect (fun E => charF2 (ψ (homogPart DStar E.1))) ∧
      (ERM dStar m h_mask L_sum).expect (fun E => charF2 (ψ (homogPart DStar E.1))) ≤ β_max) ∧
    -- (2) Non-adaptive (`U`-dependent) `q_lin`-query multi-column `DPRMLPN` distinguishing bound
    (∀ (n k q_lin : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (_hm : ∀ ι : Fin c, DStar ≤ mVec ι)
       (queries : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n) →
         ∀ (ι : Fin c), Fin k → Fin q_lin → (ExtForm DStar (mVec ι) →ₗ[F2] F2))
       (post : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n) →
         (∀ _ι : Fin c, Fin k → Fin q_lin → F2) → ℝ)
       (_hpost0 : ∀ U_mat resp, 0 ≤ post U_mat resp)
       (_hpost1 : ∀ U_mat resp, post U_mat resp ≤ 1),
       FinDist.adv
         (DPRMLPNReal n k mVec dStar h_mask L_sum)
         (DPRMLPNUnif n k mVec dStar h_mask)
         (fun M => post (fun ι => (M ι).1)
           (fun ι j r => queries (fun ι' => (M ι').1) ι j r (topSliceCol (M ι).2 j))) ≤
       ((c * k : ℝ) / 2) * ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) * β_max) ∧
    -- (3) Adaptive (`U`-dependent, interleaved) `q_lin`-query-per-column `DPRMLPN` bound
    (∀ (n k q_lin : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (_hm : ∀ ι : Fin c, DStar ≤ mVec ι)
       {Out : Type}
       (treeOfU : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n) →
         AdaptiveTopLinTree c mVec DStar k Out)
       (_hbudget : ∀ U_mat, (treeOfU U_mat).RespectsBudget (fun _ _ => q_lin))
       (post : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n) → Out → ℝ)
       (_hpost0 : ∀ U_mat out, 0 ≤ post U_mat out)
       (_hpost1 : ∀ U_mat out, post U_mat out ≤ 1),
       FinDist.adv
         (DPRMLPNReal n k mVec dStar h_mask L_sum)
         (DPRMLPNUnif n k mVec dStar h_mask)
         (fun M => post (fun ι => (M ι).1)
           ((treeOfU (fun ι' => (M ι').1)).run (fun ι j => topSliceCol (M ι).2 j))) ≤
       ((c * k : ℝ) / 2) * ((2 : ℝ) ^ q_lin) * β_max) := by
  dsimp only
  have hβ0 : 0 ≤ topBiasMax dStar h_mask L_sum := topBiasMax_nonneg dStar h_mask L_sum
  have hbias_abs : ∀ {m : ℕ} (hm : h_mask * dStar ≤ m)
      (ψ : ExtForm (h_mask * dStar) m →ₗ[F2] F2), ψ ≠ 0 →
      |((ERM dStar m h_mask L_sum).map (fun E => homogPart (h_mask * dStar) E.1)).expect
        (fun ω => charF2 (ψ ω))| ≤ topBiasMax dStar h_mask L_sum := by
    intro m hm ψ hψ
    rw [FinDist.expect_map]
    obtain ⟨h0, hle⟩ := top_linear_bias_bound hd hh hL hm ψ hψ
    rwa [abs_of_nonneg h0]
  refine ⟨fun hm ψ hψ => top_linear_bias_bound hd hh hL hm ψ hψ, ?_, ?_⟩
  · -- Part (2): Non-adaptive `U`-dependent queries
    intro n k q_lin c mVec hm queries post hpost0 hpost1
    have hrew_rhs : ((c * k : ℝ) / 2) * ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) *
        topBiasMax dStar h_mask L_sum =
        (c * k : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((q_lin : ℝ) / 2)) *
          topBiasMax dStar h_mask L_sum) := by ring
    rw [hrew_rhs]
    refine dprmlpn_topSlice_adv_le n k mVec dStar h_mask L_sum
      (G := fun U_mat ω => post U_mat (fun ι j r => queries U_mat ι j r (ω ι j)))
      (by positivity) ?_
    intro U_mat ι₀ j₀ u₀ base
    let Ψ₀ : ExtForm (h_mask * dStar) (mVec ι₀) →ₗ[F2] (Fin q_lin → F2) :=
      { toFun := fun v r => queries U_mat ι₀ j₀ r v
        map_add' := fun v₁ v₂ => by ext r; simp
        map_smul' := fun a v => by ext r; simp }
    let fPost : (Fin q_lin → F2) → ℝ := fun z =>
      post U_mat (fun ι j r =>
        if h : (ι, j) = (ι₀, j₀) then z r else queries U_mat ι j r (base (ι, j)))
    have hfactor : ∀ ω₀ : ExtForm (h_mask * dStar) (mVec ι₀),
        post U_mat (fun ι j r =>
          queries U_mat ι j r
            (if h : (ι, j) = (ι₀, j₀) then (Prod.mk.inj h).1 ▸ ω₀ else base (ι, j))) =
        fPost (Ψ₀ ω₀) := by
      intro ω₀
      dsimp [fPost, Ψ₀]
      congr 1; funext ι j r
      by_cases h : (ι, j) = (ι₀, j₀)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · rw [dif_neg h, if_neg h]
    let dE₀ := (ERM dStar (mVec ι₀) h_mask L_sum).map
      (fun E => homogPart (h_mask * dStar) E.1)
    have hmap_real :
        ((ERM dStar (mVec ι₀) h_mask L_sum).map
          (fun E => u₀ + homogPart (h_mask * dStar) E.1)).map Ψ₀ =
        dE₀.map (fun v => Ψ₀ (u₀ + v)) := by
      dsimp [dE₀]; rw [FinDist.map_map, FinDist.map_map]; rfl
    have hadv_eq :
        FinDist.adv
          ((ERM dStar (mVec ι₀) h_mask L_sum).map
            (fun E => u₀ + homogPart (h_mask * dStar) E.1))
          (FinDist.unifType (ExtForm (h_mask * dStar) (mVec ι₀)))
          (fun ω₀ => fPost (Ψ₀ ω₀)) =
        FinDist.adv (dE₀.map (fun v => Ψ₀ (u₀ + v)))
          ((FinDist.unifType (ExtForm (h_mask * dStar) (mVec ι₀))).map Ψ₀) fPost := by
      unfold FinDist.adv
      rw [← hmap_real]
      congr 1
      · congr 1
        · exact (FinDist.expect_map _ _ _).symm
        · exact (FinDist.expect_map _ _ _).symm
    simp_rw [hfactor]
    rw [hadv_eq]
    exact (adv_le_half_l1 _ _ (fun _ => hpost0 _ _) (fun _ => hpost1 _ _)).trans
      (single_col_nonadaptive_l1_le dE₀ hβ0 (hbias_abs (hm ι₀)) u₀ Ψ₀)
  · -- Part (3): Adaptive `U`-dependent interleaved multi-column queries
    intro n k q_lin c mVec hm Out treeOfU hbudget post hpost0 hpost1
    have hrew_rhs : ((c * k : ℝ) / 2) * ((2 : ℝ) ^ q_lin) *
        topBiasMax dStar h_mask L_sum =
        (c * k : ℝ) * (((1 / 2 : ℝ) * ((2 : ℝ) ^ q_lin)) *
          topBiasMax dStar h_mask L_sum) := by ring
    rw [hrew_rhs]
    refine dprmlpn_topSlice_adv_le n k mVec dStar h_mask L_sum
      (G := fun U_mat ω => post U_mat ((treeOfU U_mat).run ω))
      (by positivity) ?_
    intro U_mat ι₀ j₀ u₀ base
    let T₀ := (treeOfU U_mat).restrictToCol ι₀ j₀ (fun ι j => base (ι, j))
    have hT₀_depth : T₀.DepthLe q_lin :=
      AdaptiveTopLinTree.depthLe_restrictToCol ι₀ j₀ (fun ι j => base (ι, j))
        (treeOfU U_mat) (fun _ _ => q_lin) (hbudget U_mat)
    have hrun_eq : ∀ ω₀ : ExtForm (h_mask * dStar) (mVec ι₀),
        (treeOfU U_mat).run (fun ι j =>
          if h : (ι, j) = (ι₀, j₀) then (Prod.mk.inj h).1 ▸ ω₀ else base (ι, j)) =
        T₀.run ω₀ := by
      intro ω₀
      rw [AdaptiveTopLinTree.run_restrictToCol]
      congr 1; funext ι j
      by_cases h : ι = ι₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (ι, j) ≠ (ι₀, j₀) := fun hp => h (Prod.mk.inj hp)
        rw [dif_neg hne, dif_neg h]
    simp_rw [hrun_eq]
    let dE₀ := (ERM dStar (mVec ι₀) h_mask L_sum).map
      (fun E => homogPart (h_mask * dStar) E.1)
    have hmap_real :
        ((ERM dStar (mVec ι₀) h_mask L_sum).map
          (fun E => u₀ + homogPart (h_mask * dStar) E.1)).map T₀.run =
        dE₀.map (fun v => T₀.run (u₀ + v)) := by
      dsimp [dE₀]; rw [FinDist.map_map, FinDist.map_map]; rfl
    have hadv_eq :
        FinDist.adv
          ((ERM dStar (mVec ι₀) h_mask L_sum).map
            (fun E => u₀ + homogPart (h_mask * dStar) E.1))
          (FinDist.unifType (ExtForm (h_mask * dStar) (mVec ι₀)))
          (fun ω₀ => post U_mat (T₀.run ω₀)) =
        FinDist.adv (dE₀.map (fun v => T₀.run (u₀ + v)))
          ((FinDist.unifType (ExtForm (h_mask * dStar) (mVec ι₀))).map T₀.run)
          (post U_mat) := by
      unfold FinDist.adv
      rw [← hmap_real]
      congr 1
      · congr 1
        · exact (FinDist.expect_map _ _ _).symm
        · exact (FinDist.expect_map _ _ _).symm
    rw [hadv_eq]
    exact single_col_adaptive_adv_le dE₀ hβ0 (hbias_abs (hm ι₀)) u₀ T₀ hT₀_depth
      (hpost0 U_mat) (hpost1 U_mat)

/-! ## Section 5.1: Proposition 5.2 (Evaluation, Linear, and Annihilator Attacks) -/

/-- Active ANF monomials `I ⊆ supp(x)` of size `|I| ≤ DStar` read when evaluating a degree-`≤ DStar`
polynomial at `x ∈ 𝔽₂^m`. -/
def activeMonoms (DStar : ℕ) {m : ℕ} (x : Fin m → F2) : Finset (Finset (Fin m)) :=
  ((Finset.univ.filter fun i : Fin m => x i ≠ 0).powerset).filter (fun I => I.card ≤ DStar)

lemma eval_eq_sum_activeMonoms {DStar m : ℕ} (P : RM DStar m) (x : Fin m → F2) :
    P.1.eval x = ∑ I ∈ activeMonoms DStar x, P.1.coeff I := by
  unfold BoolPoly.eval activeMonoms
  have hsub :
      (((Finset.univ.filter fun i : Fin m => x i ≠ 0).powerset).filter
        (fun I => I.card ≤ DStar)) ⊆
      (Finset.univ : Finset (Finset (Fin m))) := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hsupp : I ⊆ Finset.univ.filter (fun i : Fin m => x i ≠ 0) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
    have hprod1 : (∏ i ∈ I, x i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : x i ≠ 0 := (Finset.mem_filter.mp (hsupp hi)).2
      rcases f2_eq_zero_or_one (x i) with h0 | h1
      · exact (hne h0).elim
      · exact h1
    rw [hprod1, mul_one]
  · intro I _ hnot
    by_cases hdeg : DStar < I.card
    · rw [P.2 I hdeg, zero_mul]
    · push Not at hdeg
      have hnot_sub : ¬ I ⊆ Finset.univ.filter (fun i : Fin m => x i ≠ 0) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hdeg⟩)
      obtain ⟨i₀, hi₀I, hi₀not⟩ := Finset.not_subset.mp hnot_sub
      have hx0 : x i₀ = 0 := by
        by_contra hne
        exact hi₀not (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hne⟩)
      rw [Finset.prod_eq_zero hi₀I hx0, mul_zero]

lemma card_activeMonoms_le (DStar : ℕ) {m : ℕ} (x : Fin m → F2) :
    (activeMonoms DStar x).card ≤ 2 ^ (wt x) := by
  unfold activeMonoms wt
  calc
    (((Finset.univ.filter fun i : Fin m => x i ≠ 0).powerset).filter
        (fun I => I.card ≤ DStar)).card
      ≤ ((Finset.univ.filter fun i : Fin m => x i ≠ 0).powerset).card :=
        Finset.card_filter_le _ _
    _ = 2 ^ (Finset.univ.filter fun i : Fin m => x i ≠ 0).card :=
        Finset.card_powerset _

/-- Inner product `ℓᵀ v` on ANF coefficient column vectors `ColVec D m`. -/
def dotCol {D m : ℕ} (ℓ v : ColVec D m) : F2 :=
  ∑ I : {S : Finset (Fin m) // S.card ≤ D}, ℓ I * v I

lemma dotCol_mulVec_eq_zero {D m n : ℕ} {U : Fin n → RM D m} {ℓ : ColVec D m}
    (hker : (coeffMatrix U).vecMul ℓ = 0) (s : Fin n → F2) :
    dotCol ℓ ((coeffMatrix U).mulVec s) = 0 := by
  unfold dotCol Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (∑ I, ℓ I * coeffMatrix U I i) = 0 := congrFun hker i
  have hfactor : (∑ I, ℓ I * coeffMatrix U I i * s i) =
      (∑ I, ℓ I * coeffMatrix U I i) * s i := (Finset.sum_mul _ _ _).symm
  rw [hfactor, hi, zero_mul]

lemma dotCol_add_right {D m : ℕ} (ℓ u v : ColVec D m) :
    dotCol ℓ (fun I => u I + v I) = dotCol ℓ u + dotCol ℓ v := by
  unfold dotCol
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

/-- Minimal subcube variable count `k_min = min {k : M(D*, k) > n}` when `M(D*, m) > n`. -/
def minSubcubeVars (DStar m n : ℕ) (hM : n < rmDim DStar m) : ℕ :=
  by
    classical
    exact Nat.find (⟨m, hM⟩ : ∃ k, n < rmDim DStar k)

lemma minSubcubeVars_spec {DStar m n : ℕ} (hM : n < rmDim DStar m) :
    let k_min := minSubcubeVars DStar m n hM
    k_min ≤ m ∧ n < rmDim DStar k_min ∧ ∀ k < k_min, rmDim DStar k ≤ n := by
  classical
  dsimp [minSubcubeVars]
  let hex : ∃ k, n < rmDim DStar k := ⟨m, hM⟩
  refine ⟨Nat.find_min' hex hM, Nat.find_spec hex, fun k hk => ?_⟩
  exact Nat.le_of_not_lt (Nat.find_min hex hk)

/-- Existence of a nonzero vector in the kernel of any linear map `V →ₗ[𝔽₂] W` with
`finrank W < finrank V`. -/
lemma exists_ker_ne_zero_of_finrank_lt
    {V W : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    (L : V →ₗ[F2] W) (hlt : Module.finrank F2 W < Module.finrank F2 V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange_le : Module.finrank F2 (LinearMap.range L) ≤ Module.finrank F2 W :=
    Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank F2 (LinearMap.ker L) := by omega
  have hnt : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker L)
  exact ⟨v, fun h0 => hv_ne (Subtype.ext h0), LinearMap.mem_ker.mp hv_ker⟩

/-- Restriction `RM(D, m) →+ RM(D, k)` to the first `k ≤ m` variables is surjective. -/
private def restrictFirstRMAddHom (D : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    RM D m →+ RM D k where
  toFun P :=
    ⟨restrictPoly ⟨fun i : Fin k => ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩,
        fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩ P.1,
     isDegLe_restrictPoly _ P.2⟩
  map_zero' := by ext I; rfl
  map_add' _ _ := by ext I; rfl

private lemma restrictFirstRMAddHom_surjective (D : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    Function.Surjective (restrictFirstRMAddHom D hkm) := by
  intro Q
  let emb : Fin k ↪ Fin m :=
    ⟨fun i : Fin k => ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩,
     fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  refine ⟨⟨⟨fun I => if h : ∀ x ∈ I, x.1 < k then
      Q.1.coeff (I.attach.image fun x => ⟨x.1.1, h x.1 x.2⟩) else 0⟩, ?_⟩, ?_⟩
  · intro I hI
    dsimp only
    by_cases h : ∀ x ∈ I, x.1 < k
    · rw [dif_pos h]
      apply Q.2
      rw [Finset.card_image_of_injective]
      · simpa using hI
      · intro a b hab
        exact Subtype.ext (Fin.ext (Fin.mk.inj hab))
    · exact dif_neg h
  · apply Subtype.ext; ext J
    change (if h : ∀ x ∈ J.map emb, x.1 < k then
      Q.1.coeff ((J.map emb).attach.image fun x => ⟨x.1.1, h x.1 x.2⟩) else 0) = Q.1.coeff J
    have hall : ∀ x ∈ J.map emb, x.1 < k := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact i.2
    rw [dif_pos hall]
    congr 1
    ext i
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hEq⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      have hji : j = i := Fin.ext (Fin.mk.inj hEq)
      rwa [← hji]
    · intro hi
      exact ⟨emb i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- Subcube linear test existence and bias lower bound (Proposition 5.2, Item 2(i)). -/
lemma subcube_linear_test
    {dStar m h_mask L_sum n : ℕ} (_hd : 1 ≤ dStar) (hh : 2 ≤ h_mask)
    (hM : n < rmDim (h_mask * dStar) m) :
    let DStar := h_mask * dStar
    let k_min := minSubcubeVars DStar m n hM
    k_min ≤ m ∧ n < rmDim DStar k_min ∧ (∀ k < k_min, rmDim DStar k ≤ n) ∧
    (∀ U : Fin n → RM DStar m,
      ∃ ℓ : ColVec DStar m,
        ℓ ≠ 0 ∧
        (∀ I, ℓ I ≠ 0 → ∀ i ∈ I.1, i.1 < k_min) ∧
        (coeffMatrix U).vecMul ℓ = 0) ∧
    (∀ ℓ : ColVec DStar m, ℓ ≠ 0 →
      (∀ I, ℓ I ≠ 0 → ∀ i ∈ I.1, i.1 < k_min) →
      (FinDist.unifType (ColVec DStar m)).expect (fun Y => charF2 (dotCol ℓ Y)) = 0 ∧
      ((1 / 2 : ℝ) ^ (L_sum * rmDim dStar k_min)) ≤
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol ℓ (fun I => E.1.coeff I.1)))) := by
  dsimp only
  let DStar := h_mask * dStar
  obtain ⟨hk_le, hk_gt, hk_min⟩ := minSubcubeVars_spec hM
  set k_min := minSubcubeVars DStar m n hM
  let emb : Fin k_min ↪ Fin m :=
    ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk_le⟩,
     fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  let SubIdx := {J : Finset (Fin k_min) // J.card ≤ DStar}
  let mapIdx : SubIdx ↪ {I : Finset (Fin m) // I.card ≤ DStar} :=
    ⟨fun J => ⟨J.1.map emb, by simpa [Finset.card_map] using J.2⟩,
     fun J₁ J₂ h => Subtype.ext (Finset.map_injective emb (Subtype.mk.inj h))⟩
  refine ⟨hk_le, hk_gt, hk_min, ?_, ?_⟩
  · -- Existence of nonzero left-kernel vector supported on the first `k_min` variables
    intro U
    let L_sub : (SubIdx → F2) →ₗ[F2] (Fin n → F2) :=
      { toFun := fun ℓ_sub i => ∑ J : SubIdx, ℓ_sub J * coeffMatrix U (mapIdx J) i
        map_add' := fun a b => by
          ext i; simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib
        map_smul' := fun c a => by
          ext i
          rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
    have hlt : Module.finrank F2 (Fin n → F2) < Module.finrank F2 (SubIdx → F2) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
      have hcard_sub : Fintype.card SubIdx = rmDim DStar k_min := by
        simpa [SubIdx] using card_monomLe DStar k_min
      rw [hcard_sub]; exact hk_gt
    obtain ⟨ℓ_sub, hℓ_ne, hℓ_ker⟩ := exists_ker_ne_zero_of_finrank_lt L_sub hlt
    let ℓ : ColVec DStar m := fun I =>
      if h : ∀ x ∈ I.1, x.1 < k_min then
        ℓ_sub ⟨I.1.attach.image (fun x => ⟨x.1.1, h x.1 x.2⟩), by
          rw [Finset.card_image_of_injective]
          · simpa using I.2
          · intro a b hab; exact Subtype.ext (Fin.ext (Fin.mk.inj hab))⟩
      else 0
    have hℓ_map : ∀ J : SubIdx, ℓ (mapIdx J) = ℓ_sub J := by
      intro J
      have hall : ∀ x ∈ J.1.map emb, x.1 < k_min := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; exact j.2
      change (if h : ∀ x ∈ J.1.map emb, x.1 < k_min then
        ℓ_sub ⟨(J.1.map emb).attach.image (fun x => ⟨x.1.1, h x.1 x.2⟩), _⟩ else 0) = ℓ_sub J
      rw [dif_pos hall]
      congr 1; apply Subtype.ext; ext j
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hx, hEq⟩
        obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hx
        have hjj : j' = j := Fin.ext (Fin.mk.inj hEq)
        rwa [← hjj]
      · intro hj; exact ⟨emb j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨ℓ, ?_, ?_, ?_⟩
    · intro h0
      apply hℓ_ne; ext J; rw [← hℓ_map J, h0]; rfl
    · intro I hne
      by_contra hnot
      exact hne (dif_neg hnot)
    · ext i
      change (∑ I, ℓ I * coeffMatrix U I i) = 0
      have hsub_img : (Finset.univ.image mapIdx) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub_img]
      · rw [Finset.sum_image (fun _ _ _ _ h => mapIdx.injective h)]
        simp_rw [hℓ_map]
        exact congrFun hℓ_ker i
      · intro I _ hnot
        have hnot_all : ¬ ∀ x ∈ I.1, x.1 < k_min := by
          intro hall
          apply hnot
          let J : SubIdx := ⟨I.1.attach.image (fun x => ⟨x.1.1, hall x.1 x.2⟩), by
            rw [Finset.card_image_of_injective]
            · simpa using I.2
            · intro a b hab; exact Subtype.ext (Fin.ext (Fin.mk.inj hab))⟩
          refine Finset.mem_image.mpr ⟨J, Finset.mem_univ J, Subtype.ext ?_⟩
          ext x
          change x ∈ J.1.map emb ↔ x ∈ I.1
          simp only [J, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists]
          constructor
          · rintro ⟨j, ⟨y, hy, rfl⟩, rfl⟩
            have hy_eq : emb ⟨y.1, hall y hy⟩ = y := Fin.ext rfl
            rwa [hy_eq]
          · intro hx
            exact ⟨⟨x.1, hall x hx⟩, ⟨x, hx, rfl⟩, Fin.ext rfl⟩
        have hℓ0 : ℓ I = 0 := dif_neg hnot_all
        rw [hℓ0, zero_mul]
  · -- Zero uniform bias & subcube real bias lower bound
    intro ℓ hℓ_ne hℓ_supp
    constructor
    · let φ_unif : ColVec DStar m →+ F2 :=
        { toFun := fun Y => dotCol ℓ Y
          map_zero' := by simp [dotCol]
          map_add' := fun a b => dotCol_add_right ℓ a b }
      change (FinDist.unifType (ColVec DStar m)).expect (fun Y => charF2 (φ_unif Y)) = 0
      rw [expect_unifType_charF2_addHom φ_unif, if_neg]
      intro hall
      obtain ⟨I₀, hI₀⟩ := Function.ne_iff.mp hℓ_ne
      have hval := hall (fun I => if I = I₀ then 1 else 0)
      change (∑ I, ℓ I * (if I = I₀ then (1 : F2) else 0)) = 0 at hval
      rw [Finset.sum_eq_single I₀] at hval
      · simp at hval; exact hI₀ hval
      · intro I _ hne; rw [if_neg hne, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ I₀)).elim
    · -- Real bias lower bound `≥ (1/2)^{L_sum * M(d*, k_min)}`
      obtain ⟨k_h, rfl⟩ : ∃ k_h, h_mask = k_h + 2 := ⟨h_mask - 2, by omega⟩
      -- Factor across `ν ∈ Fin L_sum`:
      let β_sub : ℝ :=
        (FinDist.unifType (Fin (k_h + 2) → RM dStar m)).expect
          (fun q => charF2 (dotCol ℓ (fun I => (∏ τ : Fin (k_h + 2), (q τ).1).coeff I.1)))
      have hfactor :
          (ERM dStar m (k_h + 2) L_sum).expect
            (fun E => charF2 (dotCol ℓ (fun I => E.1.coeff I.1))) = β_sub ^ L_sum := by
        unfold ERM
        rw [FinDist.expect_map]
        let eCurry : (Fin L_sum → Fin (k_h + 2) → RM dStar m) ≃
            (Fin L_sum × Fin (k_h + 2) → RM dStar m) :=
          { toFun := fun Q p => Q p.1 p.2
            invFun := fun Q ν τ => Q (ν, τ)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← FinDist.map_bijective_unifType eCurry eCurry.bijective, FinDist.expect_map,
          ← FinDist.piFintype_unifType (α := fun _ : Fin L_sum => Fin (k_h + 2) → RM dStar m)]
        have hpt : ∀ Q : Fin L_sum → Fin (k_h + 2) → RM dStar m,
            charF2 (dotCol ℓ (fun I => (ermPolyFromFactors (eCurry Q)).1.coeff I.1)) =
            ∏ ν : Fin L_sum,
              charF2 (dotCol ℓ (fun I => (∏ τ : Fin (k_h + 2), (Q ν τ).1).coeff I.1)) := by
          intro Q
          have hsum_dot :
              dotCol ℓ (fun I => (ermPolyFromFactors (eCurry Q)).1.coeff I.1) =
              ∑ ν : Fin L_sum,
                dotCol ℓ (fun I => (∏ τ : Fin (k_h + 2), (Q ν τ).1).coeff I.1) := by
            unfold dotCol ermPolyFromFactors
            dsimp only
            simp_rw [BoolPoly.sum_coeff, Finset.mul_sum]
            exact Finset.sum_comm
          rw [hsum_dot, charF2_finset_sum]
        rw [FinDist.expect_congr _ (fun Q _ => hpt Q),
          FinDist.expect_piFintype_prod
            (fun _ : Fin L_sum => FinDist.unifType (Fin (k_h + 2) → RM dStar m)) Finset.univ
            (fun _ q => charF2 (dotCol ℓ (fun I => (∏ τ : Fin (k_h + 2), (q τ).1).coeff I.1)))]
        simp [β_sub]
      rw [hfactor, Nat.mul_comm L_sum, pow_mul]
      -- Bound single-summand bias `β_sub ≥ (1/2)^{rmDim dStar k_min}`:
      have hβ_ge : ((1 / 2 : ℝ) ^ (rmDim dStar k_min)) ≤ β_sub := by
        dsimp [β_sub]
        let eSnoc : ((Fin (k_h + 1) → RM dStar m) × RM dStar m) ≃
            (Fin (k_h + 2) → RM dStar m) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun q => (Fin.init q, q (Fin.last (k_h + 1)))
            left_inv := fun ⟨a, b⟩ => Prod.ext (funext fun i => by simp [Fin.init]) (by simp)
            right_inv := fun q => Fin.snoc_init_self q }
        rw [← FinDist.map_bijective_unifType eSnoc eSnoc.bijective, FinDist.expect_map]
        have hunif_prod :
            FinDist.unifType ((Fin (k_h + 1) → RM dStar m) × RM dStar m) =
            (FinDist.unifType (Fin (k_h + 1) → RM dStar m)).prod
              (FinDist.unifType (RM dStar m)) := by
          ext ⟨a, b⟩
          rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
            Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
        rw [hunif_prod, FinDist.expect_prod]
        -- Conditioned on `q_init`, expectation over last factor is `∈ {0, 1}` (`≥ 0`),
        -- and equals `1` whenever `restrictFirstRMAddHom dStar hk_le (q_init 0) = 0`!
        let zeroFirst : (Fin (k_h + 1) → RM dStar m) → Prop :=
          fun q_init => restrictFirstRMAddHom dStar hk_le (q_init 0) = 0
        have hpt : ∀ q_init : Fin (k_h + 1) → RM dStar m,
            (@ite ℝ (zeroFirst q_init) (Classical.propDecidable _) 1 0) ≤
            (FinDist.unifType (RM dStar m)).expect (fun qlast =>
              charF2 (dotCol ℓ
                (fun I => (∏ τ : Fin (k_h + 2), (eSnoc (q_init, qlast) τ).1).coeff I.1))) := by
          intro q_init
          let P_init : BoolPoly m := ∏ τ : Fin (k_h + 1), (q_init τ).1
          let φ : RM dStar m →+ F2 :=
            { toFun := fun qlast => dotCol ℓ (fun I => (P_init * qlast.1).coeff I.1)
              map_zero' := by simp [dotCol]
              map_add' := fun a b => by
                change dotCol ℓ (fun I => (P_init * (a.1 + b.1)).coeff I.1) = _
                simp_rw [mul_add, BoolPoly.add_coeff]
                exact dotCol_add_right ℓ _ _ }
          have hprod_eq : ∀ qlast : RM dStar m,
              (∏ τ : Fin (k_h + 2), (eSnoc (q_init, qlast) τ).1) = P_init * qlast.1 := by
            intro qlast
            have he_cast : ∀ i : Fin (k_h + 1), eSnoc (q_init, qlast) i.castSucc = q_init i :=
              fun i => by dsimp [eSnoc]; simp
            have he_last : eSnoc (q_init, qlast) (Fin.last (k_h + 1)) = qlast := by
              dsimp [eSnoc]; simp
            rw [Fin.prod_univ_castSucc, he_last]
            congr 1
            exact Finset.prod_congr rfl fun i _ => congrArg Subtype.val (he_cast i)
          simp_rw [hprod_eq]
          have hφ_eq : ∀ qlast : RM dStar m,
              dotCol ℓ (fun I => (P_init * qlast.1).coeff I.1) = φ qlast := fun _ => rfl
          simp_rw [hφ_eq]
          rw [expect_unifType_charF2_addHom φ]
          by_cases hz : zeroFirst q_init
          · rw [@if_pos _ _ hz, if_pos]
            intro qlast
            change (∑ I, ℓ I * (P_init * qlast.1).coeff I.1) = 0
            refine Finset.sum_eq_zero fun I _ => ?_
            by_cases hℓI : ℓ I = 0
            · rw [hℓI, zero_mul]
            · have hI_sub : ∀ x ∈ I.1, x.1 < k_min := hℓ_supp I hℓI
              -- Every `A ∪ B = I.1` satisfies `A ⊆ I.1`, hence `∀ x ∈ A, x.1 < k_min`.
              have hP0 : ∀ A : Finset (Fin m), A ⊆ I.1 → P_init.coeff A = 0 := by
                intro A hA_sub
                -- Induction / factor `q_init 0`: since `(q_init 0).1.coeff S = 0` for all `S ⊆ I.1`!
                have hq0 : ∀ S : Finset (Fin m), S ⊆ I.1 → (q_init 0).1.coeff S = 0 := by
                  intro S hS_sub
                  have hallS : ∀ x ∈ S, x.1 < k_min := fun x hx => hI_sub x (hS_sub hx)
                  let J_S : Finset (Fin k_min) :=
                    S.attach.image (fun x => ⟨x.1.1, hallS x.1 x.2⟩)
                  have hmapJ : J_S.map emb = S := by
                    ext x
                    simp only [J_S, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
                      true_and, Subtype.exists]
                    refine ⟨?_, fun hx => ⟨⟨x.1, hallS x hx⟩, ⟨x, hx, rfl⟩, Fin.ext rfl⟩⟩
                    rintro ⟨j, ⟨y, hy, hEq_j⟩, rfl⟩
                    have hjy : emb j = y := Fin.ext (congrArg Fin.val hEq_j).symm
                    rwa [hjy]
                  have hcoeff_eq : (q_init 0).1.coeff S =
                      (restrictFirstRMAddHom dStar hk_le (q_init 0)).1.coeff J_S := by
                    rw [← hmapJ]; rfl
                  rw [hcoeff_eq, hz]; rfl
                have hsplit0 : P_init =
                    (q_init 0).1 * ∏ τ : Fin k_h, (q_init τ.succ).1 :=
                  Fin.prod_univ_succ (fun τ => (q_init τ).1)
                rw [hsplit0, BoolPoly.mul_coeff]
                refine Finset.sum_eq_zero fun p hp => ?_
                have hp1 : p.1 ⊆ I.1 :=
                  Finset.subset_union_left.trans ((Finset.mem_filter.mp hp).2.le.trans hA_sub)
                rw [hq0 p.1 hp1, zero_mul]
              rw [BoolPoly.mul_coeff]
              have hzero_coeff :
                  (∑ p ∈ Finset.univ.filter (fun p : Finset (Fin m) × Finset (Fin m) =>
                      p.1 ∪ p.2 = I.1), P_init.coeff p.1 * qlast.1.coeff p.2) = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                have hp1 : p.1 ⊆ I.1 := by
                  rw [← (Finset.mem_filter.mp hp).2]; exact Finset.subset_union_left
                rw [hP0 p.1 hp1, zero_mul]
              rw [hzero_coeff, mul_zero]
          · rw [@if_neg _ _ hz]; split_ifs <;> norm_num
        refine le_trans ?_ (FinDist.expect_mono _ fun q_init => hpt q_init)
        change ((1 / 2 : ℝ) ^ (rmDim dStar k_min)) ≤
          (FinDist.unifType (Fin (k_h + 1) → RM dStar m)).prob zeroFirst
        rw [← FinDist.piFintype_unifType (α := fun _ : Fin (k_h + 1) => RM dStar m)]
        have hev0 := FinDist.map_eval_piFintype
          (fun _ : Fin (k_h + 1) => FinDist.unifType (RM dStar m)) (0 : Fin (k_h + 1))
        have hprob0 :
            (FinDist.piFintype fun _ : Fin (k_h + 1) =>
              FinDist.unifType (RM dStar m)).prob zeroFirst =
            (FinDist.unifType (RM dStar m)).prob
              (fun Q => restrictFirstRMAddHom dStar hk_le Q = 0) := by
          conv_rhs => rw [← hev0, FinDist.prob_map]
        rw [hprob0]
        have hpush := FinDist.map_surjective_addHom_unifType
          (restrictFirstRMAddHom dStar hk_le) (restrictFirstRMAddHom_surjective dStar hk_le)
        have hpmf0 : (FinDist.unifType (RM dStar m)).prob
            (fun Q => restrictFirstRMAddHom dStar hk_le Q = 0) =
            (FinDist.unifType (RM dStar k_min)).pmf 0 := by
          rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
        rw [hpmf0, FinDist.pmf_unifType, card_RM, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      exact pow_le_pow_left₀ (by positivity) hβ_ge L_sum

/-- Canonical sunflower family `(A₀, petals)` when `n + DStar ≤ m` (`1 ≤ DStar`):
`A₀` is the first `DStar - 1` variables and `petals` are the next `n + 1` variables. -/
lemma exists_sunflower_family {DStar n m : ℕ} (hD : 1 ≤ DStar) (hm : n + DStar ≤ m) :
    ∃ (A₀ : Finset (Fin m)) (petals : Fin (n + 1) ↪ Fin m),
      A₀.card = DStar - 1 ∧ ∀ r : Fin (n + 1), petals r ∉ A₀ := by
  let embA : Fin (DStar - 1) ↪ Fin m :=
    ⟨fun i => ⟨i.1, by omega⟩, fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  let A₀ : Finset (Fin m) := Finset.univ.map embA
  let petals : Fin (n + 1) ↪ Fin m :=
    ⟨fun r => ⟨(DStar - 1) + r.1, by omega⟩,
     fun r₁ r₂ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  refine ⟨A₀, petals, ?_, ?_⟩
  · simp [A₀]
  · intro r hr
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hr
    have := Fin.mk.inj hi
    omega

/-- Sunflower linear test existence and bias bounds (Proposition 5.2, Item 2(ii)). -/
lemma sunflower_linear_test
    {dStar m h_mask L_sum n : ℕ} (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask) (hL : 1 ≤ L_sum)
    (hm : n + h_mask * dStar ≤ m)
    (A₀ : Finset (Fin m)) (petals : Fin (n + 1) ↪ Fin m)
    (hA₀ : A₀.card = h_mask * dStar - 1) (hpet : ∀ r : Fin (n + 1), petals r ∉ A₀) :
    let DStar := h_mask * dStar
    let petalSet : Fin (n + 1) → {I : Finset (Fin m) // I.card = DStar} := fun r =>
      ⟨insert (petals r) A₀, by
        rw [Finset.card_insert_of_notMem (hpet r), hA₀]
        have : 1 ≤ DStar := Nat.mul_pos (by omega) hd
        omega⟩
    let mkSunVec : (Fin (n + 1) → F2) → ColVec DStar m := fun ℓ_pet I =>
      ∑ r : Fin (n + 1), if I.1 = (petalSet r).1 then ℓ_pet r else 0
    (∀ U : Fin n → RM DStar m,
      ∃ ℓ_pet : Fin (n + 1) → F2,
        ℓ_pet ≠ 0 ∧ (coeffMatrix U).vecMul (mkSunVec ℓ_pet) = 0) ∧
    (∀ ℓ_pet : Fin (n + 1) → F2, ℓ_pet ≠ 0 →
      let ℓ := mkSunVec ℓ_pet
      (FinDist.unifType (ColVec DStar m)).expect (fun Y => charF2 (dotCol ℓ Y)) = 0 ∧
      ((1 / 2 : ℝ) ^ (L_sum * DStar.choose dStar)) ≤
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol ℓ (fun I => E.1.coeff I.1))) ∧
      (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol ℓ (fun I => E.1.coeff I.1))) ≤
        topBiasMax dStar h_mask L_sum) := by
  dsimp only
  let DStar := h_mask * dStar
  have hD_pos : 1 ≤ DStar := Nat.mul_pos (by omega) hd
  let petalSet : Fin (n + 1) → {I : Finset (Fin m) // I.card = DStar} := fun r =>
    ⟨insert (petals r) A₀, by rw [Finset.card_insert_of_notMem (hpet r), hA₀]; omega⟩
  have hpetal_inj : Function.Injective petalSet := by
    intro r₁ r₂ hEq
    have hval : insert (petals r₁) A₀ = insert (petals r₂) A₀ := congrArg Subtype.val hEq
    have hmem : petals r₁ ∈ insert (petals r₂) A₀ := by
      rw [← hval]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact petals.injective h1
    · exact ((hpet r₁) h2).elim
  let mkSunVec : (Fin (n + 1) → F2) → ColVec DStar m := fun ℓ_pet I =>
    ∑ r : Fin (n + 1), if I.1 = (petalSet r).1 then ℓ_pet r else 0
  have hmk_apply_petal : ∀ (ℓ_pet : Fin (n + 1) → F2) (r : Fin (n + 1)),
      mkSunVec ℓ_pet ⟨(petalSet r).1, (petalSet r).2.le⟩ = ℓ_pet r := by
    intro ℓ_pet r
    dsimp [mkSunVec]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hne
      have hne_set : (petalSet r).1 ≠ (petalSet r').1 := fun h => hne (hpetal_inj (Subtype.ext h)).symm
      exact if_neg hne_set
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  have hdot_sun : ∀ (ℓ_pet : Fin (n + 1) → F2) (Y : ColVec DStar m),
      dotCol (mkSunVec ℓ_pet) Y =
        ∑ r : Fin (n + 1), ℓ_pet r * Y ⟨(petalSet r).1, (petalSet r).2.le⟩ := by
    intro ℓ_pet Y
    unfold dotCol
    dsimp [mkSunVec]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single ⟨(petalSet r).1, (petalSet r).2.le⟩]
    · simp
    · intro I _ hne
      have hne_val : I.1 ≠ (petalSet r).1 := fun h => hne (Subtype.ext h)
      simp [hne_val]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  refine ⟨?_, ?_⟩
  · -- Existence of nonzero sunflower left-kernel vector
    intro U
    let L_sun : (Fin (n + 1) → F2) →ₗ[F2] (Fin n → F2) :=
      { toFun := fun ℓ_pet i =>
          ∑ r : Fin (n + 1), ℓ_pet r * coeffMatrix U ⟨(petalSet r).1, (petalSet r).2.le⟩ i
        map_add' := fun a b => by
          ext i; simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib
        map_smul' := fun c a => by
          ext i; rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
    have hlt : Module.finrank F2 (Fin n → F2) < Module.finrank F2 (Fin (n + 1) → F2) := by
      simp [Module.finrank_fintype_fun_eq_card]
    obtain ⟨ℓ_pet, hne, hker⟩ := exists_ker_ne_zero_of_finrank_lt L_sun hlt
    refine ⟨ℓ_pet, hne, ?_⟩
    ext i
    change dotCol (mkSunVec ℓ_pet) (fun I => coeffMatrix U I i) = 0
    rw [hdot_sun]
    exact congrFun hker i
  · -- Zero uniform bias, lower bound `2^{-L_sum choose(D*, d*)}`, and upper bound `β_max`
    intro ℓ_pet hℓ_ne
    let ψ_sun : ExtForm DStar m →ₗ[F2] F2 :=
      { toFun := fun ω => ∑ r : Fin (n + 1), ℓ_pet r * ω (petalSet r)
        map_add' := fun a b => by
          simp_rw [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib
        map_smul' := fun c a => by
          rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
    have hψ_ne : ψ_sun ≠ 0 := by
      intro h0
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hℓ_ne
      have hval := LinearMap.congr_fun h0 (extBasis (petalSet r₀))
      dsimp [ψ_sun, extBasis] at hval
      rw [Finset.sum_eq_single r₀] at hval
      · simp at hval; exact hr₀ hval
      · intro r _ hne; rw [if_neg (fun h => hne (hpetal_inj h)), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
    have hdot_eq_ψ : ∀ E : RM DStar m,
        dotCol (mkSunVec ℓ_pet) (fun I => E.1.coeff I.1) = ψ_sun (homogPart DStar E.1) := by
      intro E; rw [hdot_sun]; rfl
    have hexp_ψ :
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol (mkSunVec ℓ_pet) (fun I => E.1.coeff I.1))) =
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (ψ_sun (homogPart DStar E.1))) :=
      FinDist.expect_congr _ fun E _ => congrArg charF2 (hdot_eq_ψ E)
    refine ⟨?_, ?_, ?_⟩
    · -- Uniform bias = 0
      let φ_u : ColVec DStar m →+ F2 :=
        { toFun := fun Y => dotCol (mkSunVec ℓ_pet) Y
          map_zero' := by simp [dotCol]
          map_add' := fun a b => dotCol_add_right _ a b }
      change (FinDist.unifType (ColVec DStar m)).expect (fun Y => charF2 (φ_u Y)) = 0
      rw [expect_unifType_charF2_addHom φ_u, if_neg]
      intro hall
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hℓ_ne
      have hval := hall (fun I => if I = ⟨(petalSet r₀).1, (petalSet r₀).2.le⟩ then 1 else 0)
      dsimp [φ_u] at hval
      rw [hdot_sun, Finset.sum_eq_single r₀] at hval
      · simp at hval; exact hr₀ hval
      · intro r _ hne
        have hne_sub : (⟨(petalSet r).1, (petalSet r).2.le⟩ :
            {I : Finset (Fin m) // I.card ≤ DStar}) ≠
            ⟨(petalSet r₀).1, (petalSet r₀).2.le⟩ :=
          fun h => hne (hpetal_inj (Subtype.ext (Subtype.mk.inj h)))
        simp [hne_sub]
      · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
    · -- Lower bound `≥ (1/2)^{L_sum * choose(D*, d*)}` via disjoint coordinate blocks on `α_1`
      change ((1 / 2 : ℝ) ^ (L_sum * DStar.choose dStar)) ≤
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol (mkSunVec ℓ_pet) (fun I => E.1.coeff I.1)))
      rw [hexp_ψ]
      obtain ⟨k_h, rfl⟩ : ∃ k_h, h_mask = k_h + 2 := ⟨h_mask - 2, by omega⟩
      -- Factor across `ν ∈ Fin L_sum`:
      let β_star : ℝ :=
        (FinDist.unifType (Fin (k_h + 2) → ExtForm dStar m)).expect
          (fun α => charF2 (ψ_sun (extProd (k_h + 2) α)))
      have hERM_factor :
          (ERM dStar m (k_h + 2) L_sum).expect
            (fun E => charF2 (ψ_sun (homogPart DStar E.1))) = β_star ^ L_sum := by
        unfold ERM
        rw [FinDist.expect_map]
        let eCurry : (Fin L_sum → Fin (k_h + 2) → RM dStar m) ≃
            (Fin L_sum × Fin (k_h + 2) → RM dStar m) :=
          { toFun := fun Q p => Q p.1 p.2
            invFun := fun Q ν τ => Q (ν, τ)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← FinDist.map_bijective_unifType eCurry eCurry.bijective, FinDist.expect_map,
          ← FinDist.piFintype_unifType (α := fun _ : Fin L_sum => Fin (k_h + 2) → RM dStar m)]
        have hpush_pi :
            (FinDist.piFintype fun _ : Fin L_sum =>
              FinDist.unifType (Fin (k_h + 2) → ExtForm dStar m)) =
            (FinDist.piFintype fun _ : Fin L_sum =>
              FinDist.unifType (Fin (k_h + 2) → RM dStar m)).map
              (fun Q ν τ => homogPart dStar (Q ν τ).1) := by
          have hsingle : FinDist.unifType (Fin (k_h + 2) → ExtForm dStar m) =
              (FinDist.unifType (Fin (k_h + 2) → RM dStar m)).map
                (fun q τ => homogPart dStar (q τ).1) := by
            rw [← FinDist.piFintype_unifType (α := fun _ : Fin (k_h + 2) => ExtForm dStar m),
                ← FinDist.piFintype_unifType (α := fun _ : Fin (k_h + 2) => RM dStar m)]
            simp_rw [← map_homogPart_unif_RM dStar m]
            exact piFintype_map (FinDist.unifType (RM dStar m)) (fun Q => homogPart dStar Q.1)
          rw [hsingle]
          exact piFintype_map (FinDist.unifType (Fin (k_h + 2) → RM dStar m))
            (fun q τ => homogPart dStar (q τ).1)
        have hterm : ∀ Q : Fin L_sum → Fin (k_h + 2) → RM dStar m,
            charF2 (ψ_sun (homogPart DStar (ermPolyFromFactors (eCurry Q)).1)) =
            ∏ ν : Fin L_sum,
              charF2 (ψ_sun (extProd (k_h + 2) (fun τ => homogPart dStar (Q ν τ).1))) := by
          intro Q
          have hhom : homogPart DStar (ermPolyFromFactors (eCurry Q)).1 =
              ∑ ν : Fin L_sum, extProd (k_h + 2) (fun τ => homogPart dStar (Q ν τ).1) := by
            ext I
            simp only [ermPolyFromFactors, homogPart, BoolPoly.sum_coeff, Finset.sum_apply]
            refine Finset.sum_congr rfl fun ν _ => ?_
            exact congrFun (homogPart_prod_RM (k_h + 2) (fun τ => Q ν τ)) I
          rw [hhom, map_sum, charF2_finset_sum]
        rw [FinDist.expect_congr _ (fun Q _ => hterm Q)]
        have hmap_exp :
            (FinDist.piFintype fun _ : Fin L_sum =>
              FinDist.unifType (Fin (k_h + 2) → RM dStar m)).expect
              (fun Q => ∏ ν : Fin L_sum,
                charF2 (ψ_sun (extProd (k_h + 2) (fun τ => homogPart dStar (Q ν τ).1)))) =
            (FinDist.piFintype fun _ : Fin L_sum =>
              FinDist.unifType (Fin (k_h + 2) → ExtForm dStar m)).expect
              (fun α => ∏ ν : Fin L_sum, charF2 (ψ_sun (extProd (k_h + 2) (α ν)))) := by
          rw [hpush_pi, FinDist.expect_map]
        rw [hmap_exp, FinDist.expect_piFintype_prod
          (fun _ : Fin L_sum => FinDist.unifType (Fin (k_h + 2) → ExtForm dStar m)) Finset.univ
          (fun _ α => charF2 (ψ_sun (extProd (k_h + 2) α)))]
        simp [β_star]
      rw [hERM_factor, Nat.mul_comm L_sum, pow_mul]
      -- Show `β_star ≥ (1/2)^{DStar.choose dStar}` via one surjective map on `α (Fin.last (k_h + 1))`!
      have hβ_ge : ((1 / 2 : ℝ) ^ (DStar.choose dStar)) ≤ β_star := by
        dsimp [β_star]
        let eSnoc : ((Fin (k_h + 1) → ExtForm dStar m) × ExtForm dStar m) ≃
            (Fin (k_h + 2) → ExtForm dStar m) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun α => (fun i => α i.castSucc, α (Fin.last (k_h + 1)))
            left_inv := fun p => by ext <;> simp
            right_inv := fun α => Fin.snoc_init_self α }
        rw [← FinDist.map_bijective_unifType eSnoc eSnoc.bijective, FinDist.expect_map]
        have hunif_prod :
            FinDist.unifType ((Fin (k_h + 1) → ExtForm dStar m) × ExtForm dStar m) =
            (FinDist.unifType (Fin (k_h + 1) → ExtForm dStar m)).prod
              (FinDist.unifType (ExtForm dStar m)) := by
          ext ⟨a, b⟩
          rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
            Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
        rw [hunif_prod, expect_prod_swap]
        -- Surjective linear constraint map on `γ : ExtForm dStar m` of dimension
        -- `choose(D*-1, d*) + choose(D*-1, d*-1) = choose(D*, d*)`:
        let EqIdx := {B // B ∈ A₀.powersetCard dStar} ⊕ {B' // B' ∈ A₀.powersetCard (dStar - 1)}
        have hEqIdx_card : Fintype.card EqIdx = DStar.choose dStar := by
          have hA₀' : A₀.card = DStar - 1 := hA₀
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
            Finset.card_powersetCard, Finset.card_powersetCard, hA₀']
          obtain ⟨d', hd'⟩ : ∃ d', dStar = d' + 1 := ⟨dStar - 1, by omega⟩
          obtain ⟨D', hD'⟩ : ∃ D', DStar = D' + 1 := ⟨DStar - 1, by omega⟩
          rw [hd', hD']
          simpa [Nat.add_comm] using (Nat.choose_succ_succ D' d').symm
        let L_γ : ExtForm dStar m →+ (EqIdx → F2) :=
          { toFun := fun γ idx =>
              match idx with
              | Sum.inl B => γ ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩
              | Sum.inr B' =>
                  ∑ r : Fin (n + 1),
                    ℓ_pet r * γ ⟨insert (petals r) B'.1, by
                      have hsub : B'.1 ⊆ A₀ := (Finset.mem_powersetCard.mp B'.2).1
                      have hnot : petals r ∉ B'.1 := fun h => hpet r (hsub h)
                      rw [Finset.card_insert_of_notMem hnot,
                        (Finset.mem_powersetCard.mp B'.2).2]
                      omega⟩
            map_zero' := by ext idx; cases idx <;> simp
            map_add' := fun γ₁ γ₂ => by
              ext idx; cases idx with
              | inl B => rfl
              | inr B' =>
                  change (∑ r : Fin (n + 1), ℓ_pet r * (γ₁ _ + γ₂ _)) =
                    (∑ r : Fin (n + 1), ℓ_pet r * γ₁ _) +
                    (∑ r : Fin (n + 1), ℓ_pet r * γ₂ _)
                  simp_rw [mul_add]; exact Finset.sum_add_distrib }
        -- Explicit right inverse on `EqIdx → F2`: pick `r₀` with `ℓ_pet r₀ = 1`.
        obtain ⟨r₀, hr₀_ne⟩ := Function.ne_iff.mp hℓ_ne
        have hr₀_one : ℓ_pet r₀ = 1 := by
          rcases f2_eq_zero_or_one (ℓ_pet r₀) with h0 | h1
          · exact (hr₀_ne h0).elim
          · exact h1
        have hL_γ_surj : Function.Surjective L_γ := by
          intro y
          let γ : ExtForm dStar m := fun I =>
            if h0 : I.1 ⊆ A₀ then
              y (Sum.inl ⟨I.1, Finset.mem_powersetCard.mpr ⟨h0, I.2⟩⟩)
            else if h1 : I.1 = insert (petals r₀) (I.1 ∩ A₀) ∧ (I.1 ∩ A₀).card = dStar - 1 then
              y (Sum.inr ⟨I.1 ∩ A₀, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, h1.2⟩⟩)
            else 0
          refine ⟨γ, ?_⟩
          ext idx
          cases idx with
          | inl B =>
              dsimp [L_γ, γ]
              have hsub : B.1 ⊆ A₀ := (Finset.mem_powersetCard.mp B.2).1
              rw [if_pos hsub]
          | inr B' =>
              dsimp [L_γ, γ]
              have hsubB' : B'.1 ⊆ A₀ := (Finset.mem_powersetCard.mp B'.2).1
              have hcardB' : B'.1.card = dStar - 1 := (Finset.mem_powersetCard.mp B'.2).2
              rw [Finset.sum_eq_single r₀]
              · have hnot0 : ¬ insert (petals r₀) B'.1 ⊆ A₀ :=
                  fun h => hpet r₀ (h (Finset.mem_insert_self _ _))
                have hinter : (insert (petals r₀) B'.1) ∩ A₀ = B'.1 := by
                  ext x
                  simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨hx, hxA⟩ => hx.resolve_left (fun h => hpet r₀ (h ▸ hxA)),
                         fun hx => ⟨Or.inr hx, hsubB' hx⟩⟩
                rw [dif_neg hnot0, dif_pos ⟨by rw [hinter], by rw [hinter, hcardB']⟩,
                  hr₀_one, one_mul]
                congr 2; exact Subtype.ext hinter
              · intro r _ hne
                have hnot0 : ¬ insert (petals r) B'.1 ⊆ A₀ :=
                  fun h => hpet r (h (Finset.mem_insert_self _ _))
                have hinter : (insert (petals r) B'.1) ∩ A₀ = B'.1 := by
                  ext x
                  simp only [Finset.mem_inter, Finset.mem_insert]
                  exact ⟨fun ⟨hx, hxA⟩ => hx.resolve_left (fun h => hpet r (h ▸ hxA)),
                         fun hx => ⟨Or.inr hx, hsubB' hx⟩⟩
                have hnot1 : ¬ (insert (petals r) B'.1 =
                    insert (petals r₀) ((insert (petals r) B'.1) ∩ A₀) ∧
                    ((insert (petals r) B'.1) ∩ A₀).card = dStar - 1) := by
                  rintro ⟨hEq_ins, _⟩
                  rw [hinter] at hEq_ins
                  have hmem : petals r ∈ insert (petals r₀) B'.1 := by
                    rw [← hEq_ins]; exact Finset.mem_insert_self _ _
                  rcases Finset.mem_insert.mp hmem with hEq_p | hmemB'
                  · exact hne (petals.injective hEq_p)
                  · exact hpet r (hsubB' hmemB')
                rw [dif_neg hnot0, dif_neg hnot1, mul_zero]
              · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
        -- Whenever `L_γ γ = 0`, `ψ_sun ((ω ∧ γ)) = 0` for EVERY `ω : ExtForm ((k_h+1)*dStar) m`!
        have hvanish_of_ker : ∀ (γ : ExtForm dStar m), L_γ γ = 0 →
            ∀ (α_init : Fin (k_h + 1) → ExtForm dStar m),
              ψ_sun (extProd (k_h + 2) (eSnoc (α_init, γ))) = 0 := by
          intro γ hγ0 α_init
          let ω : ExtForm ((k_h + 1) * dStar) m := extProd (k_h + 1) α_init
          have hprod_snoc : extProd (k_h + 2) (eSnoc (α_init, γ)) =
              extCast (by ring : (k_h + 1) * dStar + dStar = (k_h + 2) * dStar)
                (extWedge ω γ) :=
            extProd_snoc (k_h + 1) α_init γ
          rw [hprod_snoc]
          have hcomm :
              extCast (by ring : (k_h + 1) * dStar + dStar = (k_h + 2) * dStar)
                (extWedge ω γ) =
              extCast (by ring : dStar + (k_h + 1) * dStar = (k_h + 2) * dStar)
                (extWedge γ ω) := by
            rw [← extWedge_comm ω γ, extCast_trans]
          rw [hcomm]
          dsimp [ψ_sun, extCast, extWedge]
          -- Split `S ∈ ((insert (petals r) A₀).powersetCard dStar)` into `petals r ∉ S` vs `petals r ∈ S`:
          have hB0 : ∀ (B : Finset (Fin m)) (hB_sub : B ⊆ A₀) (hB_card : B.card = dStar),
              γ ⟨B, hB_card⟩ = 0 := fun B hB_sub hB_card =>
            congrFun hγ0 (Sum.inl ⟨B, Finset.mem_powersetCard.mpr ⟨hB_sub, hB_card⟩⟩)
          have hB'0 : ∀ (B' : Finset (Fin m)) (hB'_sub : B' ⊆ A₀)
              (hB'_card : B'.card = dStar - 1),
              (∑ r : Fin (n + 1), ℓ_pet r * γ ⟨insert (petals r) B', by
                rw [Finset.card_insert_of_notMem (fun h => hpet r (hB'_sub h)), hB'_card]
                omega⟩) = 0 := fun B' hB'_sub hB'_card =>
            congrFun hγ0 (Sum.inr ⟨B', Finset.mem_powersetCard.mpr ⟨hB'_sub, hB'_card⟩⟩)
          have hr_sum : ∀ r : Fin (n + 1),
              (∑ S ∈ ((insert (petals r) A₀).powersetCard dStar).attach,
                γ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩ *
                ω ⟨(insert (petals r) A₀) \ S.1, by
                  have hsub := (Finset.mem_powersetCard.mp S.2).1
                  have hcard := (Finset.mem_powersetCard.mp S.2).2
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
                    Finset.card_insert_of_notMem (hpet r), hA₀, hcard]
                  simp only [Nat.add_mul] at hA₀ ⊢
                  omega⟩) =
              ∑ B' ∈ (A₀.powersetCard (dStar - 1)).attach,
                γ ⟨insert (petals r) B'.1, by
                  have hsub := (Finset.mem_powersetCard.mp B'.2).1
                  rw [Finset.card_insert_of_notMem (fun h => hpet r (hsub h)),
                    (Finset.mem_powersetCard.mp B'.2).2]
                  omega⟩ *
                ω ⟨A₀ \ B'.1, by
                  have hsub := (Finset.mem_powersetCard.mp B'.2).1
                  have hcard := (Finset.mem_powersetCard.mp B'.2).2
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hA₀, hcard]
                  simp only [Nat.add_mul] at hA₀ ⊢
                  omega⟩ := by
            intro r
            let embB' : {B' // B' ∈ A₀.powersetCard (dStar - 1)} ↪
                {S // S ∈ (insert (petals r) A₀).powersetCard dStar} :=
              ⟨fun B' =>
                have hsub := (Finset.mem_powersetCard.mp B'.2).1
                have hcard := (Finset.mem_powersetCard.mp B'.2).2
                ⟨insert (petals r) B'.1, Finset.mem_powersetCard.mpr
                  ⟨Finset.insert_subset_insert _ hsub, by
                    rw [Finset.card_insert_of_notMem (fun h => hpet r (hsub h)), hcard]; omega⟩⟩,
               fun B₁ B₂ h => by
                have hval : insert (petals r) B₁.1 = insert (petals r) B₂.1 :=
                  congrArg Subtype.val h
                have h1 := (Finset.mem_powersetCard.mp B₁.2).1
                have h2 := (Finset.mem_powersetCard.mp B₂.2).1
                apply Subtype.ext
                have he1 : (insert (petals r) B₁.1).erase (petals r) = B₁.1 :=
                  Finset.erase_insert (fun hm => hpet r (h1 hm))
                have he2 : (insert (petals r) B₂.1).erase (petals r) = B₂.1 :=
                  Finset.erase_insert (fun hm => hpet r (h2 hm))
                rw [← he1, ← he2, hval]⟩
            have hsub_img : (Finset.univ.image embB') ⊆ Finset.univ := Finset.subset_univ _
            rw [Finset.attach_eq_univ, Finset.attach_eq_univ, ← Finset.sum_subset hsub_img]
            · rw [Finset.sum_image (fun _ _ _ _ h => embB'.injective h)]
              refine Finset.sum_congr rfl fun B' _ => ?_
              have hsubB' := (Finset.mem_powersetCard.mp B'.2).1
              have hsdiff_eq : (insert (petals r) A₀) \ (embB' B').1 = A₀ \ B'.1 := by
                ext x
                change x ∈ insert (petals r) A₀ \ insert (petals r) B'.1 ↔ x ∈ A₀ \ B'.1
                simp only [Finset.mem_sdiff, Finset.mem_insert]
                exact ⟨fun ⟨hx, hnot⟩ =>
                         ⟨hx.resolve_left (fun h => hnot (Or.inl h)),
                          fun h => hnot (Or.inr h)⟩,
                       fun ⟨hxA, hnotB'⟩ =>
                         ⟨Or.inr hxA, fun h => h.elim
                           (fun hp => hpet r (hp ▸ hxA)) hnotB'⟩⟩
              congr 1
              congr 1
              exact Subtype.ext hsdiff_eq
            · intro S _ hnot_img
              by_cases hmem_p : petals r ∈ S.1
              · exfalso; apply hnot_img
                let B' : Finset (Fin m) := S.1.erase (petals r)
                have hS_sub : S.1 ⊆ insert (petals r) A₀ :=
                  (Finset.mem_powersetCard.mp S.2).1
                have hS_card : S.1.card = dStar :=
                  (Finset.mem_powersetCard.mp S.2).2
                have hB'_sub : B' ⊆ A₀ := by
                  intro x hx
                  have hx_ne : x ≠ petals r := (Finset.mem_erase.mp hx).1
                  have hx_ins : x ∈ insert (petals r) A₀ :=
                    hS_sub (Finset.mem_of_mem_erase hx)
                  exact (Finset.mem_insert.mp hx_ins).resolve_left hx_ne
                have hB'_card : B'.card = dStar - 1 := by
                  rw [Finset.card_erase_of_mem hmem_p, hS_card]
                refine Finset.mem_image.mpr
                  ⟨⟨B', Finset.mem_powersetCard.mpr ⟨hB'_sub, hB'_card⟩⟩,
                   Finset.mem_univ _, Subtype.ext (Finset.insert_erase hmem_p)⟩
              · have hS_sub : S.1 ⊆ A₀ := by
                  intro x hx
                  have hx_ins := (Finset.mem_powersetCard.mp S.2).1 hx
                  exact (Finset.mem_insert.mp hx_ins).resolve_left (fun h => hmem_p (h ▸ hx))
                rw [hB0 S.1 hS_sub (Finset.mem_powersetCard.mp S.2).2, zero_mul]
          refine (Finset.sum_congr rfl fun r _ => by rw [hr_sum r, Finset.mul_sum]).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun B' _ => ?_
          have hsubB' := (Finset.mem_powersetCard.mp B'.2).1
          have hcardB' := (Finset.mem_powersetCard.mp B'.2).2
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, hB'0 B'.1 hsubB' hcardB', zero_mul]
        -- For every fixed `γ`, expectation over `α_init` is `≥ 0`!
        have hnonneg_γ : ∀ γ : ExtForm dStar m,
            (@ite ℝ (L_γ γ = 0) (Classical.propDecidable _) 1 0) ≤
            (FinDist.unifType (Fin (k_h + 1) → ExtForm dStar m)).expect
              (fun α_init => charF2 (ψ_sun (extProd (k_h + 2) (eSnoc (α_init, γ))))) := by
          intro γ
          by_cases h0 : L_γ γ = 0
          · rw [@if_pos _ _ h0]
            have h1_exp :
                (FinDist.unifType (Fin (k_h + 1) → ExtForm dStar m)).expect
                  (fun α_init => charF2 (ψ_sun (extProd (k_h + 2) (eSnoc (α_init, γ))))) = 1 :=
              (FinDist.expect_congr _ fun α_init _ => by
                rw [hvanish_of_ker γ h0 α_init, charF2_zero]).trans
              (FinDist.expect_const _ 1)
            rw [h1_exp]
          · rw [@if_neg _ _ h0]
            -- Condition on the first `k_h` coordinates of `α_init`; the `(k_h)`-th coordinate is linear!
            let eInit : ((Fin k_h → ExtForm dStar m) × ExtForm dStar m) ≃
                (Fin (k_h + 1) → ExtForm dStar m) :=
              { toFun := fun p => Fin.snoc p.1 p.2
                invFun := fun α => (fun i => α i.castSucc, α (Fin.last k_h))
                left_inv := fun p => by ext <;> simp
                right_inv := fun α => Fin.snoc_init_self α }
            rw [← FinDist.map_bijective_unifType eInit eInit.bijective, FinDist.expect_map]
            have hunif2 :
                FinDist.unifType ((Fin k_h → ExtForm dStar m) × ExtForm dStar m) =
                (FinDist.unifType (Fin k_h → ExtForm dStar m)).prod
                  (FinDist.unifType (ExtForm dStar m)) := by
              ext ⟨a, b⟩
              rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
                Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
            rw [hunif2, FinDist.expect_prod]
            refine FinDist.expect_nonneg _ fun α_pre => ?_
            let φ_mid : ExtForm dStar m →+ F2 :=
              { toFun := fun β_mid =>
                  ψ_sun (extCast (by ring : (k_h * dStar + dStar) + dStar = (k_h + 2) * dStar)
                    (extWedge (extWedge (extProd k_h α_pre) β_mid) γ))
                map_zero' := by simp
                map_add' := fun a b => by simp [extWedge_add_right, extWedge_add_left] }
            have heq_mid : ∀ β_mid : ExtForm dStar m,
                ψ_sun (extProd (k_h + 2) (eSnoc (eInit (α_pre, β_mid), γ))) = φ_mid β_mid := by
              intro β_mid
              dsimp [φ_mid]
              congr 1
              have h1 : extProd (k_h + 2) (eSnoc (eInit (α_pre, β_mid), γ)) =
                  extCast (by ring : (k_h + 1) * dStar + dStar = (k_h + 2) * dStar)
                    (extWedge (extProd (k_h + 1) (eInit (α_pre, β_mid))) γ) :=
                extProd_snoc (k_h + 1) (eInit (α_pre, β_mid)) γ
              have h2 : extProd (k_h + 1) (eInit (α_pre, β_mid)) =
                  extCast (by ring : k_h * dStar + dStar = (k_h + 1) * dStar)
                    (extWedge (extProd k_h α_pre) β_mid) :=
                extProd_snoc k_h α_pre β_mid
              rw [h1, h2, extWedge_extCast_left, extCast_trans]
            simp_rw [heq_mid]
            rw [expect_unifType_charF2_addHom φ_mid]
            split_ifs <;> norm_num
        refine le_trans ?_ (FinDist.expect_mono _ fun γ => hnonneg_γ γ)
        change ((1 / 2 : ℝ) ^ (DStar.choose dStar)) ≤
          (FinDist.unifType (ExtForm dStar m)).prob (fun γ => L_γ γ = 0)
        have hpush := FinDist.map_surjective_addHom_unifType L_γ hL_γ_surj
        have hpmf0 : (FinDist.unifType (ExtForm dStar m)).prob (fun γ => L_γ γ = 0) =
            (FinDist.unifType (EqIdx → F2)).pmf 0 := by
          rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
        rw [hpmf0, FinDist.pmf_unifType, Fintype.card_fun, ZMod.card, hEqIdx_card,
          Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      exact pow_le_pow_left₀ (by positivity) hβ_ge L_sum
    · -- Upper bound `≤ topBiasMax` directly from Theorem 5.1!
      change (ERM dStar m h_mask L_sum).expect
        (fun E => charF2 (dotCol (mkSunVec ℓ_pet) (fun I => E.1.coeff I.1))) ≤
        topBiasMax dStar h_mask L_sum
      rw [hexp_ψ]
      exact (top_linear_bias_bound hd hh hL (by omega : DStar ≤ m) ψ_sun hψ_ne).2

/-! ### Item 3 of Proposition 5.2: Product-Codeword Annihilators and Syzygy Lower Bound -/

/-- Variable-restriction linear map `RM(D, m) →ₗ[𝔽₂] RM(D, m')` along `emb : Fin m' ↪ Fin m`. -/
def restrictRMLin (D : ℕ) {m' m : ℕ} (emb : Fin m' ↪ Fin m) :
    RM D m →ₗ[F2] RM D m' where
  toFun P := ⟨restrictPoly emb P.1, isDegLe_restrictPoly emb P.2⟩
  map_add' _ _ := by apply Subtype.ext; ext I; rfl
  map_smul' c _ := by
    rcases f2_eq_zero_or_one c with rfl | rfl <;> (apply Subtype.ext; ext I; simp [restrictPoly])

lemma restrictRMLin_surjective (D : ℕ) {m' m : ℕ} (emb : Fin m' ↪ Fin m) :
    Function.Surjective (restrictRMLin D emb) := by
  classical
  intro Q
  let img := (Finset.univ : Finset (Fin m')).image emb
  let invEmb : ∀ x : Fin m, x ∈ img → Fin m' :=
    fun x hx => Classical.choose (Finset.mem_image.mp hx)
  have hinv_spec : ∀ (x : Fin m) (hx : x ∈ img), emb (invEmb x hx) = x :=
    fun x hx => (Classical.choose_spec (Finset.mem_image.mp hx)).2
  refine ⟨⟨⟨fun I => if h : I ⊆ img then
      Q.1.coeff (I.attach.image fun x => invEmb x.1 (h x.2)) else 0⟩, ?_⟩, ?_⟩
  · intro I hI
    dsimp only
    by_cases h : I ⊆ img
    · rw [dif_pos h]
      apply Q.2
      rw [Finset.card_image_of_injective]
      · simpa using hI
      · intro a b hab
        dsimp only at hab
        apply Subtype.ext
        rw [← hinv_spec a.1 (h a.2), ← hinv_spec b.1 (h b.2), hab]
    · exact dif_neg h
  · apply Subtype.ext; ext J
    change (if h : J.map emb ⊆ img then
      Q.1.coeff ((J.map emb).attach.image fun x => invEmb x.1 (h x.2)) else 0) = Q.1.coeff J
    have hsub : J.map emb ⊆ img := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    rw [dif_pos hsub]
    congr 1; ext j
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hx
      have hjj : invEmb (emb j') (hsub hx) = j' :=
        emb.injective (hinv_spec (emb j') (hsub hx))
      rwa [hjj]
    · intro hj
      refine ⟨emb j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
      exact emb.injective (hinv_spec (emb j) (hsub (Finset.mem_map.mpr ⟨j, hj, rfl⟩)))

/-- Syzygy linear map `Φ_syz : RM(D_ann, m') × RM(D_ann, m')^n →ₗ[𝔽₂] RM(D_ann + D*, m')`,
`(g₀, g) ↦ g₀ · Y|_A + ∑_{i=1}^n g_i · U_i|_A`. -/
def syzygyMap {n DStar m m' : ℕ} (D_ann : ℕ) (emb : Fin m' ↪ Fin m)
    (U : Fin n → RM DStar m) (Y : RM DStar m) :
    (RM D_ann m' × (Fin n → RM D_ann m')) →ₗ[F2] RM (D_ann + DStar) m' where
  toFun p :=
    ⟨p.1.1 * (restrictRMLin DStar emb Y).1 +
      ∑ i : Fin n, (p.2 i).1 * (restrictRMLin DStar emb (U i)).1,
     BoolPoly.isDegLe_add
       (BoolPoly.isDegLe_mul p.1.2 (restrictRMLin DStar emb Y).2)
       (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
         BoolPoly.isDegLe_mul (p.2 i).2 (restrictRMLin DStar emb (U i)).2)⟩
  map_add' p q := by
    apply Subtype.ext
    change (p.1.1 + q.1.1) * _ + ∑ i, ((p.2 i).1 + (q.2 i).1) * _ =
      (p.1.1 * _ + ∑ i, (p.2 i).1 * _) + (q.1.1 * _ + ∑ i, (q.2 i).1 * _)
    simp_rw [add_mul, Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    rcases f2_eq_zero_or_one c with rfl | rfl
    · apply Subtype.ext; ext I; simp
    · apply Subtype.ext; simp

/-- Kernel dimension `dim ker(Φ_syz)` computed from raw ANF coefficient matrices
`(M_U, M_Y) : CoeffMat DStar m n × CoeffMat DStar m 1` (single-column `DPRMLPN` challenge). -/
def dimKerSyzygyFromMat {n DStar m m' : ℕ} (D_ann : ℕ) (emb : Fin m' ↪ Fin m)
    (chall : CoeffMat DStar m n × CoeffMat DStar m 1) : ℕ :=
  let U : Fin n → RM DStar m := fun i =>
    (rmCoeffEquiv DStar m).symm (fun I => chall.1 I i)
  let Y : RM DStar m :=
    (rmCoeffEquiv DStar m).symm (fun I => chall.2 I 0)
  Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y))

/-- Dual-space union bound: `n` independent uniform vectors in a finite `𝔽₂`-vector space `V`
(`dim V = d`) fail to span `V` with probability at most `2^d · 2^{-n}`. -/
lemma prob_unif_not_span_top_le
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V] (n : ℕ) :
    (FinDist.unifType (Fin n → V)).prob
      (fun u => Submodule.span F2 (Set.range u) ≠ ⊤) ≤
      ((2 : ℝ) ^ (Module.finrank F2 V)) * (((2 : ℝ) ^ n)⁻¹) := by
  classical
  let d := Module.finrank F2 V
  let eV : V ≃ₗ[F2] (Fin d → F2) := (Module.finBasis F2 V).equivFun
  -- `span(range u) ≠ ⊤` implies some nonzero coordinate functional `c ∈ (Fin d → F2) \ {0}`
  -- vanishes on `eV (u i)` for all `i : Fin n`.
  have himp : ∀ u : Fin n → V, Submodule.span F2 (Set.range u) ≠ ⊤ →
      ∃ c ∈ (Finset.univ : Finset (Fin d → F2)).erase 0,
        ∀ i : Fin n, dot c (eV (u i)) = 0 := by
    intro u hne
    let S := Submodule.span F2 (Set.range u)
    have hex_outside : ∃ v : V, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun v _ => hall v)
    obtain ⟨v_out, hv_out⟩ := hex_outside
    have hntQ : Nontrivial (V ⧸ S) :=
      ⟨S.mkQ v_out, 0, fun h0 => hv_out ((Submodule.Quotient.mk_eq_zero S).mp h0)⟩
    have hq_pos : 0 < Module.finrank F2 (V ⧸ S) := Module.finrank_pos
    let bQ := Module.finBasis F2 (V ⧸ S)
    let i0 : Fin (Module.finrank F2 (V ⧸ S)) := ⟨0, hq_pos⟩
    let φQ : (V ⧸ S) →ₗ[F2] F2 :=
      { toFun := fun q => bQ.equivFun q i0
        map_add' := fun a b => by simp
        map_smul' := fun c a => by simp }
    let α : V →ₗ[F2] F2 := φQ.comp S.mkQ
    let c : Fin d → F2 := fun j => α (eV.symm (fun j' => if j' = j then 1 else 0))
    have hα_eq_dot : ∀ v : V, α v = dot c (eV v) := by
      intro v
      have hv_sum : eV v = ∑ j : Fin d, (eV v j) • (fun j' => if j' = j then (1 : F2) else 0) := by
        ext j'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hne_j; rw [if_neg hne_j.symm, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ j')).elim
      conv_lhs => rw [← eV.symm_apply_apply v, hv_sum, map_sum, map_sum]
      unfold dot
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨v₀, hv₀⟩ := S.mkQ_surjective (bQ i0)
      have hz : α v₀ = 0 := by rw [hα_eq_dot v₀, hc0, dot_zero_left]
      have h1 : α v₀ = bQ.equivFun (S.mkQ v₀) i0 := rfl
      rw [h1, hv₀, Module.Basis.equivFun_self] at hz
      simp at hz
    refine ⟨c, Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩, fun i => ?_⟩
    rw [← hα_eq_dot (u i)]
    have hmem : u i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    change φQ (S.mkQ (u i)) = 0
    have hmk0 : S.mkQ (u i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hmem
    rw [hmk0, map_zero]
  unfold FinDist.prob
  have hpt : ∀ u : Fin n → V,
      (@ite ℝ (Submodule.span F2 (Set.range u) ≠ ⊤) (Classical.propDecidable _) 1 0) ≤
      ∑ c ∈ (Finset.univ : Finset (Fin d → F2)).erase 0,
        @ite ℝ (∀ i : Fin n, dot c (eV (u i)) = 0) (Classical.propDecidable _) 1 0 := by
    intro u
    by_cases hne : Submodule.span F2 (Set.range u) ≠ ⊤
    · rw [@if_pos _ _ hne]
      obtain ⟨c₀, hc₀_mem, hc₀_ker⟩ := himp u hne
      have h1 : (1 : ℝ) =
          @ite ℝ (∀ i : Fin n, dot c₀ (eV (u i)) = 0) (Classical.propDecidable _) 1 0 :=
        (@if_pos _ _ hc₀_ker).symm
      refine le_trans (le_of_eq h1)
        (Finset.single_le_sum
          (f := fun c => @ite ℝ (∀ i : Fin n, dot c (eV (u i)) = 0) (Classical.propDecidable _) 1 0)
          (fun _ _ => by split_ifs <;> norm_num) hc₀_mem)
    · rw [@if_neg _ _ hne]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  refine (FinDist.expect_mono _ fun u => hpt u).trans ?_
  have hexp_sum :
      ∀ (S : Finset (Fin d → F2)),
        (FinDist.unifType (Fin n → V)).expect
          (fun u => ∑ c ∈ S,
            @ite ℝ (∀ i : Fin n, dot c (eV (u i)) = 0) (Classical.propDecidable _) 1 0) =
        ∑ c ∈ S, (FinDist.unifType (Fin n → V)).prob (fun u => ∀ i : Fin n, dot c (eV (u i)) = 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [FinDist.expect_const]
    | @insert c₀ S hnot ih =>
        simp_rw [Finset.sum_insert hnot]
        rw [FinDist.expect_add, ih]
        rfl
  rw [hexp_sum]
  have hsingle : ∀ c ∈ (Finset.univ : Finset (Fin d → F2)).erase 0,
      (FinDist.unifType (Fin n → V)).prob (fun u => ∀ i : Fin n, dot c (eV (u i)) = 0) =
      (((2 : ℝ) ^ n)⁻¹) := by
    intro c hc
    have hc_ne : c ≠ 0 := Finset.ne_of_mem_erase hc
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    have hj₀1 : c j₀ = 1 := by
      rcases f2_eq_zero_or_one (c j₀) with h0 | h1
      · exact (hj₀ h0).elim
      · exact h1
    let v₀ : V := eV.symm (fun j => if j = j₀ then 1 else 0)
    have hv₀ : dot c (eV v₀) = 1 := by
      rw [eV.apply_symm_apply]; unfold dot
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀1]
      · intro j _ hne_j; dsimp only; rw [if_neg hne_j, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
    let L_c : (Fin n → V) →+ (Fin n → F2) :=
      { toFun := fun u i => dot c (eV (u i))
        map_zero' := by ext i; simp [dot_zero_right]
        map_add' := fun a b => by ext i; simp [map_add, dot_add_right] }
    have hsurj : Function.Surjective L_c := by
      intro y
      refine ⟨fun i => (y i) • v₀, ?_⟩
      ext i; dsimp [L_c]
      rcases f2_eq_zero_or_one (y i) with h0 | h1
      · simp [h0, dot_zero_right]
      · simp [h1, hv₀]
    have hpush := FinDist.map_surjective_addHom_unifType L_c hsurj
    have hpmf0 : (FinDist.unifType (Fin n → V)).prob
        (fun u => ∀ i : Fin n, dot c (eV (u i)) = 0) =
        (FinDist.unifType (Fin n → F2)).pmf 0 := by
      rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
      unfold FinDist.prob
      exact FinDist.expect_congr _ fun u _ =>
        ite_congr_iff_lt ⟨fun h => funext h, fun h i => congrFun h i⟩
    rw [hpmf0, FinDist.pmf_unifType]
    simp [Fintype.card_pi, ZMod.card]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
  gcongr
  have hle := Finset.card_le_univ ((Finset.univ : Finset (Fin d → F2)).erase 0)
  have hcard_d : (Fintype.card (Fin d → F2) : ℝ) = (2 : ℝ) ^ d := by
    simp [Fintype.card_pi, ZMod.card]
  rw [← hcard_d]
  exact_mod_cast hle

lemma finrank_RM (D m : ℕ) : Module.finrank F2 (RM D m) = rmDim D m := by
  let eCoeff : RM D m ≃ₗ[F2] ({I : Finset (Fin m) // I.card ≤ D} → F2) :=
    { toEquiv := rmCoeffEquiv D m
      map_add' := fun _ _ => rfl
      map_smul' := fun c _ => by
        rcases f2_eq_zero_or_one c with rfl | rfl <;> (ext I; simp [rmCoeffEquiv]) }
  rw [LinearEquiv.finrank_eq eCoeff, Module.finrank_fintype_fun_eq_card, card_monomLe]

/-- Annihilator existence and syzygy lower bound (Proposition 5.2, Item 3). -/
lemma annihilator_syzygy_item3
    {dStar m h_mask L_sum n : ℕ} (_hd : 1 ≤ dStar) (_hh : 2 ≤ h_mask) (_hL : 1 ≤ L_sum)
    (_hm : h_mask * dStar ≤ m) :
    let DStar := h_mask * dStar
    let D_ann := L_sum * dStar
    -- (3a) Product-codeword annihilator `g* ∈ RM(D_ann, m)` with probability `(1 - 2^{-h_mask})^{L_sum} ≥ 7/8`
    (Nat.clog 2 L_sum + 3 ≤ h_mask →
      (7 / 8 : ℝ) ≤ (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum ∧
      (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).prob
        (fun Q =>
          (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) ∧
          ∃ gStar : RM D_ann m,
            gStar.1.eval 0 = 1 ∧
            gStar.1 * (ermPolyFromFactors Q).1 = 0) =
        (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum) ∧
    -- (3b) Secret invariance of `dim ker(Φ_syz)` and nontriviality on annihilated noise
    (∀ {m' : ℕ} (emb : Fin m' ↪ Fin m) (U : Fin n → RM DStar m)
       (s : Fin n → F2) (E : RM DStar m),
       let Y : RM DStar m :=
         ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
          BoolPoly.isDegLe_add
            (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
       Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y)) =
         Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U E)) ∧
       ((∃ gStar : RM D_ann m, gStar.1.eval 0 = 1 ∧ gStar.1 * E.1 = 0) →
         1 ≤ Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y)))) ∧
    -- (3c) Statistical distance `≤ 2^{-n/2}` when `2 D_ann ≤ n` unless `m' > D_ann ∧ M(D*, m') > n/2`,
    --      in which case `M(D_ann + D*, m') ≥ 2^{L_sum d*}`.
    (2 * D_ann ≤ n →
      ∀ {m' : ℕ} (emb : Fin m' ↪ Fin m),
        (¬ (D_ann < m' ∧ n < 2 * rmDim DStar m') →
          ∀ {f : ℕ → ℝ} (_hf0 : ∀ d, 0 ≤ f d) (_hf1 : ∀ d, f d ≤ 1),
            FinDist.adv
              (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum)
              (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask)
              (fun M => f (dimKerSyzygyFromMat D_ann emb (M 0))) ≤
            (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
        (D_ann < m' → 2 ^ D_ann ≤ rmDim (D_ann + DStar) m')) := by
  dsimp only
  let DStar := h_mask * dStar
  let D_ann := L_sum * dStar
  refine ⟨?_, ?_, ?_⟩
  · -- (3a) Annihilator probability `(1 - (1/2)^{h_mask})^{L_sum} ≥ 7/8`
    intro hh_clog
    have hbern : 1 - (L_sum : ℝ) * ((1 / 2 : ℝ) ^ h_mask) ≤
        (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum := by
      have h0 : (-2 : ℝ) ≤ -((1 / 2 : ℝ) ^ h_mask) := by
        have : ((1 / 2 : ℝ) ^ h_mask) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow h0 L_sum
    have hclog_pow : 8 * L_sum ≤ 2 ^ h_mask := by
      calc
        8 * L_sum ≤ 8 * 2 ^ (Nat.clog 2 L_sum) :=
          Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by decide : 1 < 2) L_sum)
        _ = 2 ^ (Nat.clog 2 L_sum + 3) := by rw [pow_add]; ring
        _ ≤ 2 ^ h_mask := Nat.pow_le_pow_right (by decide) hh_clog
    have h78 : (7 / 8 : ℝ) ≤ (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum := by
      have hcast : (8 : ℝ) * (L_sum : ℝ) ≤ (2 : ℝ) ^ h_mask := by exact_mod_cast hclog_pow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ h_mask := by positivity
      have h18 : (L_sum : ℝ) * ((1 / 2 : ℝ) ^ h_mask) ≤ 1 / 8 := by
        rw [one_div, inv_pow]
        have := (div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 8)).mpr
          (by linarith : (L_sum : ℝ) * 8 ≤ 1 * (2 : ℝ) ^ h_mask)
        simpa [div_eq_mul_inv] using this
      linarith
    refine ⟨h78, ?_⟩
    -- Whenever every `ν` has `τ_ν` with `(Q(ν, τ_ν)).1.eval 0 = 0`, `gStar` exists deterministically!
    have hdet : ∀ Q : Fin L_sum × Fin h_mask → RM dStar m,
        (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) →
        ∃ gStar : RM D_ann m,
          gStar.1.eval 0 = 1 ∧ gStar.1 * (ermPolyFromFactors Q).1 = 0 := by
      intro Q hQ
      let τSel : Fin L_sum → Fin h_mask := fun ν => Classical.choose (hQ ν)
      have hτ_spec : ∀ ν : Fin L_sum, (Q (ν, τSel ν)).1.eval 0 = 0 :=
        fun ν => Classical.choose_spec (hQ ν)
      let gPoly : BoolPoly m := ∏ ν : Fin L_sum, (1 + (Q (ν, τSel ν)).1)
      have hg_deg : BoolPoly.IsDegLe D_ann gPoly := by
        have hp := BoolPoly.isDegLe_finset_prod (Finset.univ : Finset (Fin L_sum))
          (fun _ => dStar) (fun ν => 1 + (Q (ν, τSel ν)).1)
          (fun ν _ => BoolPoly.isDegLe_add
            (BoolPoly.isDegLe_mono (Nat.zero_le dStar) (BoolPoly.isDegLe_one 0))
            (Q (ν, τSel ν)).2)
        simpa [D_ann] using hp
      refine ⟨⟨gPoly, hg_deg⟩, ?_, ?_⟩
      · dsimp [gPoly]
        rw [BoolPoly.eval_finset_prod]
        refine Finset.prod_eq_one fun ν _ => ?_
        rw [BoolPoly.eval_add, BoolPoly.eval_one, hτ_spec ν, add_zero]
      · dsimp [gPoly, ermPolyFromFactors]
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun ν₀ _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ
              (fun ν => 1 + (Q (ν, τSel ν)).1) (Finset.mem_univ ν₀),
            ← Finset.mul_prod_erase Finset.univ
              (fun τ => (Q (ν₀, τ)).1) (Finset.mem_univ (τSel ν₀))]
        have hkill : (1 + (Q (ν₀, τSel ν₀)).1) * (Q (ν₀, τSel ν₀)).1 = 0 :=
          BoolPoly.one_add_mul_self _
        calc
          ((1 + (Q (ν₀, τSel ν₀)).1) * ∏ x ∈ Finset.univ.erase ν₀, (1 + (Q (x, τSel x)).1)) *
              ((Q (ν₀, τSel ν₀)).1 * ∏ x ∈ Finset.univ.erase (τSel ν₀), (Q (ν₀, x)).1)
            = ((1 + (Q (ν₀, τSel ν₀)).1) * (Q (ν₀, τSel ν₀)).1) *
                ((∏ x ∈ Finset.univ.erase ν₀, (1 + (Q (x, τSel x)).1)) *
                 (∏ x ∈ Finset.univ.erase (τSel ν₀), (Q (ν₀, x)).1)) := by ring
          _ = 0 := by rw [hkill, zero_mul]
    have hiff_event : ∀ Q : Fin L_sum × Fin h_mask → RM dStar m,
        ((∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) ∧
          ∃ gStar : RM D_ann m,
            gStar.1.eval 0 = 1 ∧ gStar.1 * (ermPolyFromFactors Q).1 = 0) ↔
        (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) :=
      fun Q => ⟨fun h => h.1, fun h => ⟨h, hdet Q h⟩⟩
    have hprob_simp :
        (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).prob
          (fun Q =>
            (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) ∧
            ∃ gStar : RM D_ann m,
              gStar.1.eval 0 = 1 ∧ gStar.1 * (ermPolyFromFactors Q).1 = 0) =
        (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).prob
          (fun Q => ∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) := by
      unfold FinDist.prob
      exact FinDist.expect_congr _ fun Q _ => ite_congr_iff_lt (hiff_event Q)
    rw [hprob_simp]
    -- Push `(Q (ν, τ)).1.eval 0` to `Fin L_sum → Fin h_mask → F2` via `rm_dual_indep` at `{0}`!
    let evalZeroHom : RM dStar m →+ F2 :=
      { toFun := fun P => P.1.eval 0
        map_zero' := BoolPoly.eval_zero 0
        map_add' := fun a b => BoolPoly.eval_add a.1 b.1 0 }
    have hev0_surj : Function.Surjective evalZeroHom := by
      intro b
      rcases f2_eq_zero_or_one b with rfl | rfl
      · exact ⟨0, map_zero evalZeroHom⟩
      · refine ⟨⟨1, BoolPoly.isDegLe_mono (Nat.zero_le dStar) (BoolPoly.isDegLe_one 0)⟩, ?_⟩
        change (1 : BoolPoly m).eval 0 = 1
        exact BoolPoly.eval_one 0
    have hev0_unif : (FinDist.unifType (RM dStar m)).map evalZeroHom = FinDist.unifType F2 :=
      FinDist.map_surjective_addHom_unifType evalZeroHom hev0_surj
    let eCurry : (Fin L_sum → Fin h_mask → RM dStar m) ≃
        (Fin L_sum × Fin h_mask → RM dStar m) :=
      { toFun := fun Q p => Q p.1 p.2
        invFun := fun Q ν τ => Q (ν, τ)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← FinDist.map_bijective_unifType eCurry eCurry.bijective, FinDist.prob_map,
      ← FinDist.piFintype_unifType (α := fun _ : Fin L_sum => Fin h_mask → RM dStar m)]
    unfold FinDist.prob
    have hprod_ind : ∀ Q : Fin L_sum → Fin h_mask → RM dStar m,
        (@ite ℝ (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (eCurry Q (ν, τ)).1.eval 0 = 0)
          (Classical.propDecidable _) 1 0) =
        ∏ ν : Fin L_sum,
          (@ite ℝ (∃ τ : Fin h_mask, (Q ν τ).1.eval 0 = 0)
            (Classical.propDecidable _) 1 0) := by
      intro Q
      change (@ite ℝ (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q ν τ).1.eval 0 = 0)
          (Classical.propDecidable _) 1 0) = _
      by_cases hall : ∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q ν τ).1.eval 0 = 0
      · rw [@if_pos _ _ hall]
        symm
        exact Finset.prod_eq_one fun ν _ => @if_pos _ _ (hall ν) ℝ 1 0
      · rw [@if_neg _ _ hall]
        push Not at hall
        obtain ⟨ν₀, hν₀⟩ := hall
        symm
        have hnot₀ : ¬ ∃ τ : Fin h_mask, (Q ν₀ τ).1.eval 0 = 0 := fun ⟨τ, hτ⟩ => hν₀ τ hτ
        exact Finset.prod_eq_zero (Finset.mem_univ ν₀) (@if_neg _ _ hnot₀ ℝ 1 0)
    rw [FinDist.expect_congr _ (fun Q _ => hprod_ind Q),
      FinDist.expect_piFintype_prod
        (fun _ : Fin L_sum => FinDist.unifType (Fin h_mask → RM dStar m)) Finset.univ
        (fun _ q => @ite ℝ (∃ τ : Fin h_mask, (q τ).1.eval 0 = 0)
          (Classical.propDecidable _) 1 0)]
    have hrow_prob :
        (FinDist.unifType (Fin h_mask → RM dStar m)).expect
          (fun q => @ite ℝ (∃ τ : Fin h_mask, (q τ).1.eval 0 = 0)
            (Classical.propDecidable _) 1 0) =
        1 - ((1 / 2 : ℝ) ^ h_mask) := by
      change (FinDist.unifType (Fin h_mask → RM dStar m)).prob
        (fun q => ∃ τ : Fin h_mask, evalZeroHom (q τ) = 0) = _
      have hpush_row :
          (FinDist.unifType (Fin h_mask → RM dStar m)).map (fun q τ => evalZeroHom (q τ)) =
          FinDist.unifType (Fin h_mask → F2) := by
        rw [← FinDist.piFintype_unifType, ← FinDist.piFintype_unifType, ← hev0_unif]
        exact (piFintype_map (FinDist.unifType (RM dStar m)) evalZeroHom).symm
      have hprob_push :
          (FinDist.unifType (Fin h_mask → RM dStar m)).prob
            (fun q => ∃ τ : Fin h_mask, evalZeroHom (q τ) = 0) =
          (FinDist.unifType (Fin h_mask → F2)).prob
            (fun b => ∃ τ : Fin h_mask, b τ = 0) := by
        rw [← hpush_row, FinDist.prob_map]
      rw [hprob_push]
      have hcompl :
          (FinDist.unifType (Fin h_mask → F2)).prob (fun b => ∃ τ : Fin h_mask, b τ = 0) =
          1 - (FinDist.unifType (Fin h_mask → F2)).prob
            (fun b => ¬ ∃ τ : Fin h_mask, b τ = 0) := by
        have := FinDist.prob_compl (FinDist.unifType (Fin h_mask → F2))
          (fun b => ∃ τ : Fin h_mask, b τ = 0)
        linarith
      rw [hcompl]
      have hones :
          (FinDist.unifType (Fin h_mask → F2)).prob (fun b => ¬ ∃ τ : Fin h_mask, b τ = 0) =
          (FinDist.unifType (Fin h_mask → F2)).pmf (onesVec h_mask) := by
        rw [← FinDist.prob_eq_pmf]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun b _ => ite_congr_iff_lt ?_
        constructor
        · intro hnot; ext τ
          rcases f2_eq_zero_or_one (b τ) with h0 | h1
          · exact (hnot ⟨τ, h0⟩).elim
          · exact h1
        · rintro rfl ⟨τ, h0⟩
          exact f2_one_ne_zero h0
      rw [hones, FinDist.pmf_unifType]
      simp [Fintype.card_pi, ZMod.card, one_div, inv_pow]
    simp [hrow_prob]
  · -- (3b) Secret invariance & positive kernel dimension
    intro m' emb U s E
    let Y : RM DStar m :=
      ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
       BoolPoly.isDegLe_add
         (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
    let shear : (RM D_ann m' × (Fin n → RM D_ann m')) ≃ₗ[F2]
        (RM D_ann m' × (Fin n → RM D_ann m')) :=
      { toFun := fun ⟨g₀, g⟩ => (g₀, fun i => g i + (s i) • g₀)
        invFun := fun ⟨g₀, g⟩ => (g₀, fun i => g i + (s i) • g₀)
        map_add' := fun ⟨a₀, a⟩ ⟨b₀, b⟩ => by
          refine Prod.ext rfl (funext fun i => ?_)
          dsimp; rw [smul_add]; abel
        map_smul' := fun c ⟨a₀, a⟩ => by
          rcases f2_eq_zero_or_one c with rfl | rfl
          · refine Prod.ext (by simp) (funext fun _ => by simp)
          · simp
        left_inv := fun ⟨g₀, g⟩ => by
          refine Prod.ext rfl (funext fun i => ?_)
          apply Subtype.ext; ext I
          change ((g i).1 + (s i) • g₀.1 + (s i) • g₀.1).coeff I = (g i).1.coeff I
          rcases f2_eq_zero_or_one (s i) with h0 | h1
          · simp [h0]
          · simp [h1, add_assoc, f2_add_self]
        right_inv := fun ⟨g₀, g⟩ => by
          refine Prod.ext rfl (funext fun i => ?_)
          apply Subtype.ext; ext I
          change ((g i).1 + (s i) • g₀.1 + (s i) • g₀.1).coeff I = (g i).1.coeff I
          rcases f2_eq_zero_or_one (s i) with h0 | h1
          · simp [h0]
          · simp [h1, add_assoc, f2_add_self] }
    have hintertwine : (syzygyMap D_ann emb U E).comp shear.toLinearMap =
        syzygyMap D_ann emb U Y := by
      apply LinearMap.ext; rintro ⟨g₀, g⟩
      apply Subtype.ext
      change (g₀.1 * (restrictRMLin DStar emb E).1 +
        ∑ i : Fin n, ((g i).1 + ((s i) • g₀).1) * (restrictRMLin DStar emb (U i)).1) =
        g₀.1 * (restrictRMLin DStar emb Y).1 +
        ∑ i : Fin n, (g i).1 * (restrictRMLin DStar emb (U i)).1
      have hY_rest : (restrictRMLin DStar emb Y).1 =
          (∑ i : Fin n, (s i) • (restrictRMLin DStar emb (U i)).1) +
          (restrictRMLin DStar emb E).1 := by
        let S_u : RM DStar m :=
          ⟨∑ i : Fin n, (s i) • (U i).1,
           BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2⟩
        have hY_eq : Y = S_u + E := Subtype.ext rfl
        rw [hY_eq, map_add (restrictRMLin DStar emb) S_u E]
        change (restrictRMLin DStar emb S_u).1 + (restrictRMLin DStar emb E).1 = _
        congr 1
        have hsum_map := map_sum (restrictRMLin DStar emb)
          (fun i : Fin n => (s i) • (U i)) Finset.univ
        simp_rw [LinearMap.map_smul] at hsum_map
        have h1 : S_u = ∑ i : Fin n, (s i) • (U i) := by
          apply Subtype.ext; ext I; simp [S_u, BoolPoly.sum_coeff]
        rw [h1, hsum_map]
        ext I
        simp only [BoolPoly.sum_coeff]
        have hcoe : (∑ x : Fin n, (s x) • restrictRMLin DStar emb (U x)).1.coeff I =
            ∑ x : Fin n, ((s x) • (restrictRMLin DStar emb (U x)).1).coeff I := by
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => rfl
          | @insert a S ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact congrArg (fun z => _ + z) ih
        rw [hcoe]
      rw [hY_rest, mul_add, Finset.mul_sum]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hsmul_mul : ∀ i : Fin n,
          (((s i) • g₀).1) * (restrictRMLin DStar emb (U i)).1 =
          g₀.1 * ((s i) • (restrictRMLin DStar emb (U i)).1) := by
        intro i
        rcases f2_eq_zero_or_one (s i) with h0 | h1
        · simp [h0]
        · simp [h1]
      simp_rw [hsmul_mul]
      abel
    have hker_equiv : LinearMap.ker (syzygyMap D_ann emb U Y) ≃ₗ[F2]
        LinearMap.ker (syzygyMap D_ann emb U E) :=
      { toFun := fun ⟨v, hv⟩ => ⟨shear v, by
          rw [LinearMap.mem_ker] at hv ⊢
          rw [← hintertwine] at hv
          exact hv⟩
        invFun := fun ⟨w, hw⟩ => ⟨shear.symm w, by
          rw [LinearMap.mem_ker] at hw ⊢
          rw [← hintertwine, LinearMap.comp_apply]
          change (syzygyMap D_ann emb U E) (shear (shear.symm w)) = 0
          rw [shear.apply_symm_apply]
          exact hw⟩
        map_add' := fun a b => Subtype.ext (map_add shear a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul shear c a.1)
        left_inv := fun a => Subtype.ext (shear.symm_apply_apply a.1)
        right_inv := fun b => Subtype.ext (shear.apply_symm_apply b.1) }
    refine ⟨LinearEquiv.finrank_eq hker_equiv, ?_⟩
    rintro ⟨gStar, hg0, hgE⟩
    rw [LinearEquiv.finrank_eq hker_equiv]
    let gRest : RM D_ann m' := restrictRMLin D_ann emb gStar
    have hgRest_ne : gRest ≠ 0 := by
      intro h0
      have hev0 : gRest.1.eval 0 = gStar.1.eval 0 := by
        dsimp [gRest, restrictRMLin, restrictPoly]
        unfold BoolPoly.eval
        rw [Finset.sum_eq_single ∅, Finset.sum_eq_single ∅]
        · simp only [Finset.prod_empty, mul_one]
          change gStar.1.coeff (Finset.map emb ∅) = gStar.1.coeff ∅
          rw [Finset.map_empty]
        · intro I _ hne
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          rw [Finset.prod_eq_zero hi rfl, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ ∅)).elim
        · intro J _ hne
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          rw [Finset.prod_eq_zero hj rfl, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ ∅)).elim
      rw [h0] at hev0
      have hz0 : (0 : RM D_ann m').1.eval 0 = 0 := BoolPoly.eval_zero 0
      rw [hz0, hg0] at hev0
      exact f2_one_ne_zero hev0.symm
    have hmul_rest : ∀ (A B : BoolPoly m),
        restrictPoly emb (A * B) = restrictPoly emb A * restrictPoly emb B := by
      intro A B
      ext J
      simp only [restrictPoly, BoolPoly.mul_coeff]
      let liftPair : (Finset (Fin m') × Finset (Fin m')) ↪
          (Finset (Fin m) × Finset (Fin m)) :=
        ⟨fun p => (p.1.map emb, p.2.map emb),
         fun p₁ p₂ h => Prod.ext
           (Finset.map_injective emb (Prod.mk.inj h).1)
           (Finset.map_injective emb (Prod.mk.inj h).2)⟩
      have himg_eq :
          ((Finset.univ.filter fun p : Finset (Fin m') × Finset (Fin m') =>
            p.1 ∪ p.2 = J).map liftPair) =
          (Finset.univ.filter fun q : Finset (Fin m) × Finset (Fin m) =>
            q.1 ∪ q.2 = J.map emb) := by
        ext q
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, liftPair]
        constructor
        · rintro ⟨p, rfl, rfl⟩
          ext x
          change x ∈ p.1.map emb ∪ p.2.map emb ↔ x ∈ (p.1 ∪ p.2).map emb
          simp [Finset.mem_map, Finset.mem_union, or_and_right, exists_or]
        · intro hunion
          have hq1 : q.1 ⊆ J.map emb := by rw [← hunion]; exact Finset.subset_union_left
          have hq2 : q.2 ⊆ J.map emb := by rw [← hunion]; exact Finset.subset_union_right
          let invSet : Finset (Fin m) → Finset (Fin m') :=
            fun S => Finset.univ.filter (fun j => emb j ∈ S)
          have hmap_inv : ∀ S, S ⊆ J.map emb → (invSet S).map emb = S := by
            intro S hS; ext x
            simp only [invSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨j, hj, hEq⟩ => hEq ▸ hj, fun hx => ?_⟩
            obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp (hS hx)
            exact ⟨j, hEq.symm ▸ hx, hEq⟩
          refine ⟨(invSet q.1, invSet q.2), ?_,
            Prod.ext (hmap_inv q.1 hq1) (hmap_inv q.2 hq2)⟩
          apply Finset.map_injective emb
          rw [Finset.map_union, hmap_inv q.1 hq1, hmap_inv q.2 hq2, hunion]
      rw [← himg_eq, Finset.sum_map]; rfl
    have hmem_ker : (gRest, (0 : Fin n → RM D_ann m')) ∈
        LinearMap.ker (syzygyMap D_ann emb U E) := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change gRest.1 * (restrictRMLin DStar emb E).1 +
        ∑ i : Fin n, (0 : BoolPoly m') * _ = 0
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      dsimp [gRest, restrictRMLin]
      rw [← hmul_rest, hgE]
      rfl
    have hnt : Nontrivial (LinearMap.ker (syzygyMap D_ann emb U E)) :=
      ⟨⟨(gRest, 0), hmem_ker⟩, 0, fun h => hgRest_ne (Prod.mk.inj (Subtype.mk.inj h)).1⟩
    exact Nat.succ_le_of_lt (Module.finrank_pos)
  · -- (3c) Statistical distance `≤ 2^{-n/2}` & codomain lower bound `2^{D_ann} ≤ M(D_ann + D*, m')`
    intro h2Dann m' emb
    refine ⟨?_, ?_⟩
    · intro hnot_both f hf0 hf1
      -- Coupling on `U : Fin n → RM DStar m`: define `Φ_U : (Fin n → RM D_ann m') →ₗ[𝔽₂] RM(D_ann + D*, m')`.
      let Φ_U : (Fin n → RM DStar m') → ((Fin n → RM D_ann m') →ₗ[F2] RM (D_ann + DStar) m') :=
        fun U' =>
          { toFun := fun g =>
              ⟨∑ i : Fin n, (g i).1 * (U' i).1,
               BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                 BoolPoly.isDegLe_mul (g i).2 (U' i).2⟩
            map_add' := fun a b => by
              apply Subtype.ext
              change (∑ i, ((a i).1 + (b i).1) * _) = (∑ i, (a i).1 * _) + (∑ i, (b i).1 * _)
              simp_rw [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c a => by
              rcases f2_eq_zero_or_one c with rfl | rfl
              · apply Subtype.ext; ext I; simp
              · apply Subtype.ext; ext I; simp }
      -- Whenever `Φ_U (U|_A)` is surjective, `finrank (ker (syzygyMap U Y))` is independent of `Y`!
      have hconst_ker : ∀ (U : Fin n → RM DStar m),
          Function.Surjective (Φ_U (fun i => restrictRMLin DStar emb (U i))) →
          ∀ Y₁ Y₂ : RM DStar m,
            Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y₁)) =
            Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y₂)) := by
        intro U hsurj Y₁ Y₂
        have hsyz_surj : ∀ Y : RM DStar m, Function.Surjective (syzygyMap D_ann emb U Y) := by
          intro Y H
          obtain ⟨g, hg⟩ := hsurj H
          refine ⟨(0, g), ?_⟩
          apply Subtype.ext
          change 0 * _ + ∑ i, (g i).1 * (restrictRMLin DStar emb (U i)).1 = H.1
          rw [zero_mul, zero_add]
          exact congrArg Subtype.val hg
        have hr1 := LinearMap.finrank_range_add_finrank_ker (syzygyMap D_ann emb U Y₁)
        have hr2 := LinearMap.finrank_range_add_finrank_ker (syzygyMap D_ann emb U Y₂)
        have htop1 : LinearMap.range (syzygyMap D_ann emb U Y₁) = ⊤ :=
          LinearMap.range_eq_top.mpr (hsyz_surj Y₁)
        have htop2 : LinearMap.range (syzygyMap D_ann emb U Y₂) = ⊤ :=
          LinearMap.range_eq_top.mpr (hsyz_surj Y₂)
        rw [htop1, finrank_top] at hr1
        rw [htop2, finrank_top] at hr2
        omega
      -- Express Real and Uniform single-table expectations over shared `U ← Unif(RM(D*, m)^n)`:
      let G_UY : (Fin n → RM DStar m) → RM DStar m → ℝ :=
        fun U Y => f (Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y)))
      have hG_mat : ∀ (U : Fin n → RM DStar m) (Y : RM DStar m),
          f (dimKerSyzygyFromMat D_ann emb
              (coeffMatrix U, fun I (_ : Fin 1) => Y.1.coeff I.1)) =
          G_UY U Y := by
        intro U Y
        dsimp [dimKerSyzygyFromMat, G_UY]
        have hU_eq : (fun i => (rmCoeffEquiv DStar m).symm (fun I => coeffMatrix U I i)) = U := by
          funext i; exact (rmCoeffEquiv DStar m).symm_apply_apply (U i)
        have hY_eq : (rmCoeffEquiv DStar m).symm (fun I => Y.1.coeff I.1) = Y :=
          (rmCoeffEquiv DStar m).symm_apply_apply Y
        rw [hU_eq, hY_eq]
      have hReal_U :
          (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum).expect
            (fun M => f (dimKerSyzygyFromMat D_ann emb (M 0))) =
          (FinDist.unifType (Fin n → RM DStar m)).expect (fun U =>
            ((FinDist.unifType (Fin n → F2)).prod (ERM dStar m h_mask L_sum)).expect
              (fun se => G_UY U
                ⟨(∑ i : Fin n, (se.1 i) • (U i).1) + se.2.1,
                 BoolPoly.isDegLe_add
                   (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2)
                   se.2.2⟩)) := by
        unfold DPRMLPNReal
        rw [FinDist.expect_bind]
        let e1 : (Fin 1 → Fin n → RM DStar m) ≃ (Fin n → RM DStar m) :=
          Equiv.funUnique (Fin 1) _
        rw [FinDist.piFintype_unifType,
          ← FinDist.map_bijective_unifType e1.symm e1.symm.bijective, FinDist.expect_map]
        refine FinDist.expect_congr _ fun U _ => ?_
        rw [FinDist.expect_map]
        let eCol : (Fin 1 → (Fin n → F2) × (Fin 1 → RM DStar m)) ≃
            ((Fin n → F2) × RM DStar m) :=
          (Equiv.funUnique (Fin 1) _).trans
            (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) _))
        have hcol_dist :
            (FinDist.piFintype fun _ : Fin 1 =>
              (FinDist.unifType (Fin n → F2)).prod
                (FinDist.piFintype fun _ : Fin 1 => ERM dStar m h_mask L_sum)) =
            ((FinDist.unifType (Fin n → F2)).prod (ERM dStar m h_mask L_sum)).map eCol.symm := by
          classical
          ext cols
          rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
          have hfilt : Finset.univ.filter (fun p => eCol.symm p = cols) = {eCol cols} := by
            ext p; simp [Equiv.symm_apply_eq]
          rw [hfilt, Finset.sum_singleton]
          have hu1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
          rw [hu1, Finset.prod_singleton, pmf_prod_eq', pmf_prod_eq,
            FinDist.pmf_piFintype, hu1, Finset.prod_singleton]
          rfl
        rw [hcol_dist, FinDist.expect_map]
        refine FinDist.expect_congr _ fun ⟨s, E⟩ _ => ?_
        let Y_se : RM DStar m :=
          ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
           BoolPoly.isDegLe_add
             (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
        dsimp [dimKerSyzygyFromMat, G_UY]
        have hU_rec : (fun i => (rmCoeffEquiv DStar m).symm
            (fun I => coeffMatrix (e1.symm U 0) I i)) = U :=
          funext fun i => (rmCoeffEquiv DStar m).symm_apply_apply (U i)
        have hY_rec : (rmCoeffEquiv DStar m).symm
            (fun I => (coeffMatrix (e1.symm U 0)).mulVec ((eCol.symm (s, E) 0).1) I +
              ((eCol.symm (s, E) 0).2 0).1.coeff I.1) = Y_se := by
          apply (rmCoeffEquiv DStar m).injective
          rw [(rmCoeffEquiv DStar m).apply_symm_apply]
          ext I; dsimp [Y_se, rmCoeffEquiv, coeffMatrix, Matrix.mulVec, dotProduct, e1, eCol]
          simp [BoolPoly.sum_coeff, mul_comm]
        rw [hU_rec, hY_rec]
      have hUnif_U :
          (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask).expect
            (fun M => f (dimKerSyzygyFromMat D_ann emb (M 0))) =
          (FinDist.unifType (Fin n → RM DStar m)).expect (fun U =>
            (FinDist.unifType (RM DStar m)).expect (fun R => G_UY U R)) := by
        unfold DPRMLPNUnif
        let eAll : ((Fin n → RM DStar m) × RM DStar m) ≃
            (Fin 1 → CoeffMat DStar m n × CoeffMat DStar m 1) :=
          { toFun := fun ⟨U, R⟩ _ => (coeffMatrix U, fun I _ => R.1.coeff I.1)
            invFun := fun M =>
              (fun i => (rmCoeffEquiv DStar m).symm (fun I => (M 0).1 I i),
               (rmCoeffEquiv DStar m).symm (fun I => (M 0).2 I 0))
            left_inv := fun ⟨U, R⟩ => Prod.ext
              (funext fun i => (rmCoeffEquiv DStar m).symm_apply_apply (U i))
              ((rmCoeffEquiv DStar m).symm_apply_apply R)
            right_inv := fun M => by
              funext ι; have hι : ι = 0 := Subsingleton.elim ι 0; subst hι
              refine Prod.ext ?_ ?_
              · ext I i
                exact congrFun ((rmCoeffEquiv DStar m).apply_symm_apply (fun K => (M 0).1 K i)) I
              · ext I j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
                exact congrFun ((rmCoeffEquiv DStar m).apply_symm_apply (fun K => (M 0).2 K 0)) I }
        rw [← FinDist.map_bijective_unifType eAll eAll.bijective, FinDist.expect_map]
        have hunif2 :
            FinDist.unifType ((Fin n → RM DStar m) × RM DStar m) =
            (FinDist.unifType (Fin n → RM DStar m)).prod (FinDist.unifType (RM DStar m)) := by
          ext ⟨a, b⟩
          rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
            Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
        rw [hunif2, FinDist.expect_prod]
        refine FinDist.expect_congr _ fun U _ => FinDist.expect_congr _ fun R _ => ?_
        exact hG_mat U R
      -- Couple on `U`: difference vanishes whenever `Φ_U(U|_A)` is surjective, and is `≤ 1` otherwise!
      unfold FinDist.adv
      rw [hReal_U, hUnif_U, ← FinDist.expect_sub]
      refine (FinDist.abs_expect_le _ _).trans ?_
      have hcouple_pt : ∀ U : Fin n → RM DStar m,
          |((FinDist.unifType (Fin n → F2)).prod (ERM dStar m h_mask L_sum)).expect
              (fun se => G_UY U ⟨(∑ i : Fin n, (se.1 i) • (U i).1) + se.2.1,
                BoolPoly.isDegLe_add
                  (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2)
                  se.2.2⟩) -
           (FinDist.unifType (RM DStar m)).expect (fun R => G_UY U R)| ≤
          @ite ℝ (¬ Function.Surjective (Φ_U (fun i => restrictRMLin DStar emb (U i))))
            (Classical.propDecidable _) 1 0 := by
        intro U
        by_cases hsurj : Function.Surjective (Φ_U (fun i => restrictRMLin DStar emb (U i)))
        · rw [@if_neg _ _ (not_not.mpr hsurj)]
          have hc1 : ∀ se : (Fin n → F2) × RM DStar m,
              G_UY U ⟨(∑ i : Fin n, (se.1 i) • (U i).1) + se.2.1,
                BoolPoly.isDegLe_add
                  (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2)
                  se.2.2⟩ = G_UY U 0 :=
            fun se => congrArg f (hconst_ker U hsurj _ 0)
          have hc2 : ∀ R : RM DStar m, G_UY U R = G_UY U 0 :=
            fun R => congrArg f (hconst_ker U hsurj R 0)
          rw [FinDist.expect_congr _ (fun se _ => hc1 se), FinDist.expect_const,
              FinDist.expect_congr _ (fun R _ => hc2 R), FinDist.expect_const,
              sub_self, abs_zero]
        · rw [@if_pos _ _ hsurj]
          have h0_1 : 0 ≤ ((FinDist.unifType (Fin n → F2)).prod
              (ERM dStar m h_mask L_sum)).expect
              (fun se => G_UY U ⟨(∑ i : Fin n, (se.1 i) • (U i).1) + se.2.1,
                BoolPoly.isDegLe_add
                  (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2)
                  se.2.2⟩) := FinDist.expect_nonneg _ fun _ => hf0 _
          have h1_1 : ((FinDist.unifType (Fin n → F2)).prod
              (ERM dStar m h_mask L_sum)).expect
              (fun se => G_UY U ⟨(∑ i : Fin n, (se.1 i) • (U i).1) + se.2.1,
                BoolPoly.isDegLe_add
                  (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2)
                  se.2.2⟩) ≤ 1 :=
            (FinDist.expect_mono _ fun _ => hf1 _).trans (FinDist.expect_const _ 1).le
          have h0_2 : 0 ≤ (FinDist.unifType (RM DStar m)).expect (fun R => G_UY U R) :=
            FinDist.expect_nonneg _ fun _ => hf0 _
          have h1_2 : (FinDist.unifType (RM DStar m)).expect (fun R => G_UY U R) ≤ 1 :=
            (FinDist.expect_mono _ fun _ => hf1 _).trans (FinDist.expect_const _ 1).le
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine (FinDist.expect_mono _ fun U => hcouple_pt U).trans ?_
      change (FinDist.unifType (Fin n → RM DStar m)).prob
        (fun U => ¬ Function.Surjective (Φ_U (fun i => restrictRMLin DStar emb (U i)))) ≤ _
      -- Push `U ↦ U|_A` to `Unif(RM(D*, m')^n)`:
      have hpush_rest :
          (FinDist.unifType (Fin n → RM DStar m)).map
            (fun U i => restrictRMLin DStar emb (U i)) =
          FinDist.unifType (Fin n → RM DStar m') := by
        rw [← FinDist.piFintype_unifType, ← FinDist.piFintype_unifType,
          ← FinDist.map_surjective_linear_unifType (restrictRMLin DStar emb)
              (restrictRMLin_surjective DStar emb)]
        exact (piFintype_map (FinDist.unifType (RM DStar m)) (restrictRMLin DStar emb)).symm
      have hprob_rest :
          (FinDist.unifType (Fin n → RM DStar m)).prob
            (fun U => ¬ Function.Surjective (Φ_U (fun i => restrictRMLin DStar emb (U i)))) =
          (FinDist.unifType (Fin n → RM DStar m')).prob
            (fun U' => ¬ Function.Surjective (Φ_U U')) := by
        rw [← hpush_rest, FinDist.prob_map]
      rw [hprob_rest]
      -- Helper: for `2 * k ≤ n`, `(2 : ℝ) ^ k * ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (-(n : ℝ) / 2)`.
      have hpow_half : ∀ {k : ℕ}, 2 * k ≤ n →
          ((2 : ℝ) ^ k) * (((2 : ℝ) ^ n)⁻¹) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
        intro k h2k
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hk : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
        linarith
      -- Split `¬ (D_ann < m' ∧ n < 2 * rmDim DStar m')` into `m' ≤ D_ann` or `2 * rmDim DStar m' ≤ n`:
      by_cases hm'_le : m' ≤ D_ann
      · -- Subcase 1 (`m' ≤ D_ann`): point-indicator polynomials lie in `RM(D_ann, m')`!
        have himp_zero_pt : ∀ U' : Fin n → RM DStar m',
            ¬ Function.Surjective (Φ_U U') →
            ∃ x : Fin m' → F2, ∀ i : Fin n, (U' i).1.eval x = 0 := by
          intro U' hnot_surj
          by_contra hall_x
          push Not at hall_x
          apply hnot_surj
          intro H
          let iOf : (Fin m' → F2) → Fin n := fun x => Classical.choose (hall_x x)
          have hiOf_spec : ∀ x : Fin m' → F2, (U' (iOf x)).1.eval x ≠ 0 :=
            fun x => Classical.choose_spec (hall_x x)
          -- Point-indicator polynomial `indPoly x` evaluates to `1` at `x` and `0` elsewhere:
          let indPoly : (Fin m' → F2) → RM D_ann m' := fun x =>
            ⟨BoolPoly.ofEval (fun y => if y = x then 1 else 0),
             fun I hI => absurd (Finset.card_le_univ I) (by simp; omega)⟩
          let g : Fin n → RM D_ann m' := fun i =>
            ∑ x ∈ Finset.univ.filter (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
              indPoly x
          refine ⟨g, ?_⟩
          apply Subtype.ext; apply BoolPoly.eval_injective; ext y
          change (∑ i : Fin n, (g i).1 * (U' i).1).eval y = H.1.eval y
          rw [BoolPoly.eval_finset_sum]
          have hind_ev : ∀ x : Fin m' → F2,
              (indPoly x).1.eval y = if y = x then 1 else 0 := by
            intro x
            dsimp [indPoly]
            exact congrFun (BoolPoly.eval_ofEval (fun z => if z = x then 1 else 0)) y
          by_cases hHy : H.1.eval y = 1
          · rw [hHy, Finset.sum_eq_single (iOf y)]
            · rw [BoolPoly.eval_mul]
              have hU1 : (U' (iOf y)).1.eval y = 1 := by
                rcases f2_eq_zero_or_one ((U' (iOf y)).1.eval y) with h0 | h1
                · exact (hiOf_spec y h0).elim
                · exact h1
              rw [hU1, mul_one]
              dsimp [g]
              have hcoe_sum :
                  (∑ x ∈ Finset.univ.filter
                      (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = iOf y),
                    indPoly x).1.eval y =
                  ∑ x ∈ Finset.univ.filter
                      (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = iOf y),
                    (indPoly x).1.eval y := by
                induction (Finset.univ.filter
                    (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = iOf y))
                    using Finset.induction_on with
                | empty => simp [BoolPoly.eval_zero]
                | @insert a S ha ih =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha]
                    change ((indPoly a).1 + (∑ x ∈ S, indPoly x).1).eval y = _
                    rw [BoolPoly.eval_add, ih]
              rw [hcoe_sum, Finset.sum_eq_single y]
              · rw [hind_ev, if_pos rfl]
              · intro x _ hne; rw [hind_ev, if_neg hne.symm]
              · intro hnot
                exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hHy, rfl⟩)).elim
            · intro i _ hne
              rw [BoolPoly.eval_mul]
              dsimp [g]
              have hcoe_sum :
                  (∑ x ∈ Finset.univ.filter
                      (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
                    indPoly x).1.eval y =
                  ∑ x ∈ Finset.univ.filter
                      (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
                    (indPoly x).1.eval y := by
                induction (Finset.univ.filter
                    (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i))
                    using Finset.induction_on with
                | empty => simp [BoolPoly.eval_zero]
                | @insert a S ha ih =>
                    rw [Finset.sum_insert ha, Finset.sum_insert ha]
                    change ((indPoly a).1 + (∑ x ∈ S, indPoly x).1).eval y = _
                    rw [BoolPoly.eval_add, ih]
              rw [hcoe_sum]
              have h0_sum :
                  (∑ x ∈ Finset.univ.filter
                      (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
                    (indPoly x).1.eval y) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                have hyx : y ≠ x := fun h => hne (h ▸ (Finset.mem_filter.mp hx).2.2).symm
                rw [hind_ev, if_neg hyx]
              rw [h0_sum, zero_mul]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · have hHy0 : H.1.eval y = 0 := by
              rcases f2_eq_zero_or_one (H.1.eval y) with h0 | h1
              · exact h0
              · exact (hHy h1).elim
            rw [hHy0]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [BoolPoly.eval_mul]
            dsimp [g]
            have hcoe_sum :
                (∑ x ∈ Finset.univ.filter
                    (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
                  indPoly x).1.eval y =
                ∑ x ∈ Finset.univ.filter
                    (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
                  (indPoly x).1.eval y := by
              induction (Finset.univ.filter
                  (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i))
                  using Finset.induction_on with
              | empty => simp [BoolPoly.eval_zero]
              | @insert a S ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha]
                  change ((indPoly a).1 + (∑ x ∈ S, indPoly x).1).eval y = _
                  rw [BoolPoly.eval_add, ih]
            rw [hcoe_sum]
            have h0_sum :
                (∑ x ∈ Finset.univ.filter
                    (fun x : Fin m' → F2 => H.1.eval x = 1 ∧ iOf x = i),
                  (indPoly x).1.eval y) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hyx : y ≠ x := fun h => hHy (h ▸ (Finset.mem_filter.mp hx).2.1)
              rw [hind_ev, if_neg hyx]
            rw [h0_sum, zero_mul]
        -- Union bound over `2^{m'}` points `x ∈ 𝔽₂^{m'}`:
        unfold FinDist.prob
        have hpt_u : ∀ U' : Fin n → RM DStar m',
            (@ite ℝ (¬ Function.Surjective (Φ_U U')) (Classical.propDecidable _) 1 0) ≤
            ∑ x : Fin m' → F2,
              @ite ℝ (∀ i : Fin n, (U' i).1.eval x = 0) (Classical.propDecidable _) 1 0 := by
          intro U'
          by_cases hns : ¬ Function.Surjective (Φ_U U')
          · rw [@if_pos _ _ hns]
            obtain ⟨x₀, hx₀⟩ := himp_zero_pt U' hns
            have h1 : (1 : ℝ) =
                @ite ℝ (∀ i : Fin n, (U' i).1.eval x₀ = 0) (Classical.propDecidable _) 1 0 :=
              (@if_pos _ _ hx₀).symm
            refine le_trans (le_of_eq h1)
              (Finset.single_le_sum
                (f := fun x => @ite ℝ (∀ i : Fin n, (U' i).1.eval x = 0) (Classical.propDecidable _) 1 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ x₀))
          · rw [@if_neg _ _ hns]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        refine (FinDist.expect_mono _ fun U' => hpt_u U').trans ?_
        have hexp_sum :
            ∀ (S : Finset (Fin m' → F2)),
              (FinDist.unifType (Fin n → RM DStar m')).expect
                (fun U' => ∑ x ∈ S,
                  @ite ℝ (∀ i : Fin n, (U' i).1.eval x = 0) (Classical.propDecidable _) 1 0) =
              ∑ x ∈ S, (FinDist.unifType (Fin n → RM DStar m')).prob
                (fun U' => ∀ i : Fin n, (U' i).1.eval x = 0) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp [FinDist.expect_const]
          | @insert x₀ S hnot ih =>
              simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]; rfl
        rw [hexp_sum]
        have hpt_prob : ∀ x : Fin m' → F2,
            (FinDist.unifType (Fin n → RM DStar m')).prob
              (fun U' => ∀ i : Fin n, (U' i).1.eval x = 0) = (((2 : ℝ) ^ n)⁻¹) := by
          intro x
          let ev_x : (Fin n → RM DStar m') →+ (Fin n → F2) :=
            { toFun := fun U' i => (U' i).1.eval x
              map_zero' := by ext i; exact BoolPoly.eval_zero x
              map_add' := fun a b => by ext i; exact BoolPoly.eval_add (a i).1 (b i).1 x }
          have hev_surj : Function.Surjective ev_x := by
            intro y
            refine ⟨fun i => ⟨if y i = 1 then 1 else 0, by
              split_ifs
              · exact BoolPoly.isDegLe_mono (Nat.zero_le DStar) (BoolPoly.isDegLe_one 0)
              · exact fun _ _ => rfl⟩, ?_⟩
            ext i; dsimp [ev_x]
            rcases f2_eq_zero_or_one (y i) with h0 | h1
            · simp [h0]
            · simp [h1]
          have hpush := FinDist.map_surjective_addHom_unifType ev_x hev_surj
          have hpmf0 : (FinDist.unifType (Fin n → RM DStar m')).prob
              (fun U' => ∀ i : Fin n, (U' i).1.eval x = 0) =
              (FinDist.unifType (Fin n → F2)).pmf 0 := by
            rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
            unfold FinDist.prob
            exact FinDist.expect_congr _ fun U' _ =>
              ite_congr_iff_lt ⟨fun h => funext h, fun h i => congrFun h i⟩
          rw [hpmf0, FinDist.pmf_unifType]
          simp [Fintype.card_pi, ZMod.card]
        simp_rw [hpt_prob]
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard_x : ((Finset.univ : Finset (Fin m' → F2)).card : ℝ) = (2 : ℝ) ^ m' := by
          simp [Fintype.card_pi, ZMod.card]
        rw [hcard_x]
        exact hpow_half (by omega : 2 * m' ≤ n)
      · -- Subcase 2 (`D_ann < m'`, hence `2 * rmDim DStar m' ≤ n`):
        have hM'_le : 2 * rmDim DStar m' ≤ n := by
          have : ¬ n < 2 * rmDim DStar m' := fun hlt => hnot_both ⟨by omega, hlt⟩
          omega
        -- Whenever `span(range U') = ⊤` in `RM DStar m'`, `Φ_U U'` surjects onto `RM (D_ann + DStar) m'`!
        have himp_span : ∀ U' : Fin n → RM DStar m',
            ¬ Function.Surjective (Φ_U U') →
            Submodule.span F2 (Set.range U') ≠ ⊤ := by
          intro U' hnot_surj hspan_top
          apply hnot_surj
          -- Every monomial `x^K` (`|K| ≤ D_ann + DStar`) splits into `K = K₁ ∪ K₂` (`|K₁| ≤ D_ann`, `|K₂| ≤ DStar`)!
          have hmonom_in_range : ∀ (K : Finset (Fin m')) (hK : K.card ≤ D_ann + DStar),
              (⟨⟨fun I => if I = K then 1 else 0⟩, fun I hI => by
                have hne : I ≠ K := fun h => by subst h; omega
                exact if_neg hne⟩ : RM (D_ann + DStar) m') ∈ LinearMap.range (Φ_U U') := by
            intro K hK
            obtain ⟨K₁, hK₁_sub, hK₁_card⟩ :=
              Finset.exists_subset_card_eq (Nat.min_le_left K.card D_ann)
            let K₂ := K \ K₁
            have hK₁_le : K₁.card ≤ D_ann := by rw [hK₁_card]; exact Nat.min_le_right _ _
            have hK₂_le : K₂.card ≤ DStar := by
              dsimp [K₂]
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hK₁_sub, hK₁_card]
              omega
            let mon₁ : RM D_ann m' :=
              ⟨⟨fun I => if I = K₁ then 1 else 0⟩, fun I hI =>
                if_neg (fun h => by subst h; omega)⟩
            let mon₂ : RM DStar m' :=
              ⟨⟨fun I => if I = K₂ then 1 else 0⟩, fun I hI =>
                if_neg (fun h => by subst h; omega)⟩
            have hmon_prod : mon₁.1 * mon₂.1 = ⟨fun I => if I = K then 1 else 0⟩ := by
              ext I
              rw [BoolPoly.mul_coeff]
              dsimp [mon₁, mon₂]
              by_cases hIK : I = K
              · subst hIK
                rw [if_pos rfl, Finset.sum_eq_single (K₁, K₂)]
                · simp
                · intro p _ hne
                  by_cases hp1 : p.1 = K₁
                  · have hp2 : p.2 ≠ K₂ := fun h => hne (Prod.ext hp1 h)
                    simp [hp1, hp2]
                  · simp [hp1]
                · intro hnot
                  exfalso; apply hnot
                  simp [K₂, Finset.union_sdiff_of_subset hK₁_sub]
              · rw [if_neg hIK]
                refine Finset.sum_eq_zero fun p hp => ?_
                by_cases hp1 : p.1 = K₁
                · have hp2 : p.2 ≠ K₂ := by
                    intro h2
                    apply hIK
                    rw [← (Finset.mem_filter.mp hp).2, hp1, h2]
                    exact Finset.union_sdiff_of_subset hK₁_sub
                  simp [hp1, hp2]
                · simp [hp1]
            have hmem₂ : mon₂ ∈ Submodule.span F2 (Set.range U') := by
              rw [hspan_top]; trivial
            -- Since `mon₂ ∈ span(range U')`, `mon₁ * mon₂ ∈ range (Φ_U U')` by `Submodule.span_induction`!
            have hmul_mem : ∀ w ∈ Submodule.span F2 (Set.range U'),
                (⟨mon₁.1 * w.1, BoolPoly.isDegLe_mul mon₁.2 w.2⟩ : RM (D_ann + DStar) m') ∈
                LinearMap.range (Φ_U U') := by
              intro w hw
              refine Submodule.span_induction
                (p := fun w _ =>
                  (⟨mon₁.1 * w.1, BoolPoly.isDegLe_mul mon₁.2 w.2⟩ : RM (D_ann + DStar) m') ∈
                  LinearMap.range (Φ_U U'))
                ?_ ?_ ?_ ?_ hw
              · rintro _ ⟨i₀, rfl⟩
                refine ⟨fun i => if i = i₀ then mon₁ else 0, ?_⟩
                apply Subtype.ext
                change (∑ i : Fin n, (if i = i₀ then mon₁ else 0).1 * (U' i).1) = mon₁.1 * (U' i₀).1
                rw [Finset.sum_eq_single i₀]
                · simp
                · intro i _ hne; simp [hne]
                · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
              · refine ⟨0, ?_⟩; apply Subtype.ext; change (∑ i : Fin n, 0 * _) = mon₁.1 * 0; simp
              · intro a b _ _ ha hb
                have hadd_eq :
                    (⟨mon₁.1 * (a + b).1, BoolPoly.isDegLe_mul mon₁.2 (a + b).2⟩ :
                      RM (D_ann + DStar) m') =
                    ⟨mon₁.1 * a.1, BoolPoly.isDegLe_mul mon₁.2 a.2⟩ +
                    ⟨mon₁.1 * b.1, BoolPoly.isDegLe_mul mon₁.2 b.2⟩ := by
                  apply Subtype.ext; change mon₁.1 * (a.1 + b.1) = mon₁.1 * a.1 + mon₁.1 * b.1
                  exact mul_add _ _ _
                rw [hadd_eq]
                exact Submodule.add_mem _ ha hb
              · intro c a _ ha
                rcases f2_eq_zero_or_one c with rfl | rfl
                · have h0_eq :
                      (⟨mon₁.1 * ((0 : F2) • a).1,
                        BoolPoly.isDegLe_mul mon₁.2 ((0 : F2) • a).2⟩ :
                        RM (D_ann + DStar) m') = 0 := by
                    apply Subtype.ext; ext I; simp
                  rw [h0_eq]; exact Submodule.zero_mem _
                · simpa using ha
            have hres := hmul_mem mon₂ hmem₂
            convert hres using 1
            exact Subtype.ext hmon_prod.symm
          -- Decompose any `H ∈ RM(D_ann + DStar, m')` into ANF monomials `K` (`|K| ≤ D_ann + DStar`):
          intro H
          rw [← LinearMap.mem_range]
          let monK : {S : Finset (Fin m') // S.card ≤ D_ann + DStar} → RM (D_ann + DStar) m' :=
            fun K => ⟨⟨fun I => if I = K.1 then 1 else 0⟩,
              fun I hI => if_neg (fun h => by subst h; omega)⟩
          have hH_sum : H =
              ∑ K : {S : Finset (Fin m') // S.card ≤ D_ann + DStar},
                (H.1.coeff K.1) • monK K := by
            apply Subtype.ext; ext J
            by_cases hJ : J.card ≤ D_ann + DStar
            · have hcoe :
                  (∑ K : {S : Finset (Fin m') // S.card ≤ D_ann + DStar},
                    (H.1.coeff K.1) • monK K).1.coeff J =
                  ∑ K : {S : Finset (Fin m') // S.card ≤ D_ann + DStar},
                    H.1.coeff K.1 * (if J = K.1 then 1 else 0) := by
                induction (Finset.univ :
                    Finset {S : Finset (Fin m') // S.card ≤ D_ann + DStar})
                    using Finset.induction_on with
                | empty => rfl
                | @insert K S hnot ih =>
                    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, ← ih]
                    rcases f2_eq_zero_or_one (H.1.coeff K.1) with h0 | h1
                    · simp [h0]
                    · simp [h1, monK]
              rw [hcoe, Finset.sum_eq_single ⟨J, hJ⟩]
              · simp
              · intro K _ hne
                have hne_val : J ≠ K.1 := fun h => hne (Subtype.ext h.symm)
                simp [hne_val]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            · push Not at hJ
              rw [H.2 J hJ]
              symm
              exact (∑ K : {S : Finset (Fin m') // S.card ≤ D_ann + DStar},
                (H.1.coeff K.1) • monK K).2 J hJ
          rw [hH_sum]
          exact Submodule.sum_mem _ fun K _ =>
            Submodule.smul_mem _ _ (hmonom_in_range K.1 K.2)
        refine (FinDist.prob_mono _ himp_span).trans ?_
        refine (prob_unif_not_span_top_le (V := RM DStar m') n).trans ?_
        rw [finrank_RM]
        exact hpow_half hM'_le
    · -- `D_ann < m' → 2 ^ D_ann ≤ rmDim (D_ann + DStar) m'`
      intro hlt_m'
      obtain ⟨S₀, _, hS₀_card⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin m'))) (by simp; omega : D_ann ≤ (Finset.univ : Finset (Fin m')).card)
      have hsub : S₀.powerset ⊆
          (Finset.univ : Finset (Finset (Fin m'))).filter (fun I => I.card ≤ D_ann + DStar) := by
        intro I hI
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ I, ?_⟩
        have hle := Finset.card_le_card (Finset.mem_powerset.mp hI)
        omega
      have hcard_mon : ((Finset.univ : Finset (Finset (Fin m'))).filter
          (fun I => I.card ≤ D_ann + DStar)).card = rmDim (D_ann + DStar) m' := by
        rw [← card_monomLe (D_ann + DStar) m']
        exact (Fintype.card_subtype _).symm
      calc
        2 ^ D_ann = S₀.powerset.card := by rw [Finset.card_powerset, hS₀_card]
        _ ≤ ((Finset.univ : Finset (Finset (Fin m'))).filter
              (fun I => I.card ≤ D_ann + DStar)).card := Finset.card_le_card hsub
        _ = rmDim (D_ann + DStar) m' := hcard_mon

/-- **Proposition 5.2 (Evaluation, Linear, and Annihilator Attacks on PRM-LPN,
`prop:zero-slice`, Section 5.1).**
Bundles:
1. Point-evaluation LPN marginal `Ber(p)`, `(2^{d*+1} - 1)`-wise independence across all `D* ≤ m`
   (including `D* = m`), and `≤ (n + 1) 2^{wt x}` ANF coefficient reads;
2. Subcube (`M(D*, m) > n`) and sunflower (`m ≥ n + D*`) left-kernel linear tests with zero uniform
   bias and real bias lower bounds `2^{-L_sum M(d*, k_min)}` and `2^{-L_sum choose(D*, d*)}`;
3. Product-codeword annihilator `g* ∈ RM(L_sum d*, m)` (`g*(0) = 1`, `g* E = 0`) with probability
   `(1 - 2^{-h_mask})^{L_sum} ≥ 7/8` (`h_mask ≥ clog 2 L_sum + 3`), secret invariance of
   `dim ker(Φ_syz)`, `2^{-n/2}` statistical-distance bound unless `m' > D_ann ∧ M(D*, m') > n/2`,
   and codomain lower bound `M(D_ann + D*, m') ≥ 2^{L_sum d*}`. -/
theorem prop_zero_slice
    (n : ℕ) {dStar m h_mask L_sum : ℕ} (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask) (hL : 1 ≤ L_sum)
    (hm : h_mask * dStar ≤ m) :
    let DStar := h_mask * dStar
    let D_ann := L_sum * dStar
    let p := ermRate h_mask L_sum
    -- (1) Point-evaluation LPN & sparse evaluation ANF-read bound
    ((∀ {t : ℕ} (pts : Fin t → (Fin m → F2)),
        Function.Injective pts → t ≤ 2 ^ (dStar + 1) - 1 →
        (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum).map
          (fun M =>
            let U : Fin n → RM DStar m := fun i =>
              (rmCoeffEquiv DStar m).symm (fun I => (M 0).1 I i)
            let Y : RM DStar m :=
              (rmCoeffEquiv DStar m).symm (fun I => (M 0).2 I 0)
            (Matrix.of (fun r i => (U i).1.eval (pts r)),
             fun r => Y.1.eval (pts r))) =
          DLPNReal n t p (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum) ∧
        (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask).map
          (fun M =>
            let U : Fin n → RM DStar m := fun i =>
              (rmCoeffEquiv DStar m).symm (fun I => (M 0).1 I i)
            let Y : RM DStar m :=
              (rmCoeffEquiv DStar m).symm (fun I => (M 0).2 I 0)
            (Matrix.of (fun r i => (U i).1.eval (pts r)),
             fun r => Y.1.eval (pts r))) =
          DLPNUnif n t) ∧
      (∀ (x : Fin m → F2),
        (∀ P : RM DStar m, P.1.eval x = ∑ I ∈ activeMonoms DStar x, P.1.coeff I) ∧
        (n + 1) * (activeMonoms DStar x).card ≤ (n + 1) * 2 ^ (wt x))) ∧
    -- (2a) Subcube linear tests (`M(D*, m) > n`)
    (∀ (hM : n < rmDim DStar m),
      let k_min := minSubcubeVars DStar m n hM
      k_min ≤ m ∧ n < rmDim DStar k_min ∧ (∀ k < k_min, rmDim DStar k ≤ n) ∧
      (∀ U : Fin n → RM DStar m,
        ∃ ℓ : ColVec DStar m,
          ℓ ≠ 0 ∧ (∀ I, ℓ I ≠ 0 → ∀ i ∈ I.1, i.1 < k_min) ∧
          (coeffMatrix U).vecMul ℓ = 0) ∧
      (∀ ℓ : ColVec DStar m, ℓ ≠ 0 → (∀ I, ℓ I ≠ 0 → ∀ i ∈ I.1, i.1 < k_min) →
        (FinDist.unifType (ColVec DStar m)).expect (fun Y => charF2 (dotCol ℓ Y)) = 0 ∧
        ∀ (U : Fin n → RM DStar m) (s : Fin n → F2), (coeffMatrix U).vecMul ℓ = 0 →
          ((1 / 2 : ℝ) ^ (L_sum * rmDim dStar k_min)) ≤
            (ERM dStar m h_mask L_sum).expect
              (fun E => charF2 (dotCol ℓ
                (fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1))))) ∧
    -- (2b) Sunflower linear tests (`m ≥ n + D*`)
    (n + DStar ≤ m →
      (∃ (A₀ : Finset (Fin m)) (petals : Fin (n + 1) ↪ Fin m),
        A₀.card = DStar - 1 ∧ ∀ r : Fin (n + 1), petals r ∉ A₀) ∧
      ∀ (A₀ : Finset (Fin m)) (petals : Fin (n + 1) ↪ Fin m)
        (_hA₀ : A₀.card = DStar - 1) (_hpet : ∀ r : Fin (n + 1), petals r ∉ A₀),
        let mkSunVec : (Fin (n + 1) → F2) → ColVec DStar m := fun ℓ_pet I =>
          ∑ r : Fin (n + 1), if I.1 = insert (petals r) A₀ then ℓ_pet r else 0
        (∀ U : Fin n → RM DStar m,
          ∃ ℓ_pet : Fin (n + 1) → F2,
            ℓ_pet ≠ 0 ∧ (coeffMatrix U).vecMul (mkSunVec ℓ_pet) = 0) ∧
        (∀ ℓ_pet : Fin (n + 1) → F2, ℓ_pet ≠ 0 →
          let ℓ := mkSunVec ℓ_pet
          (FinDist.unifType (ColVec DStar m)).expect (fun Y => charF2 (dotCol ℓ Y)) = 0 ∧
          ∀ (U : Fin n → RM DStar m) (s : Fin n → F2), (coeffMatrix U).vecMul ℓ = 0 →
            ((1 / 2 : ℝ) ^ (L_sum * DStar.choose dStar)) ≤
              (ERM dStar m h_mask L_sum).expect
                (fun E => charF2 (dotCol ℓ
                  (fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1))) ∧
            (ERM dStar m h_mask L_sum).expect
                (fun E => charF2 (dotCol ℓ
                  (fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1))) ≤
              topBiasMax dStar h_mask L_sum)) ∧
    -- (3) Product-codeword annihilators and syzygy kernel dimension lower bound
    ((Nat.clog 2 L_sum + 3 ≤ h_mask →
        (7 / 8 : ℝ) ≤ (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum ∧
        (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).prob
          (fun Q =>
            (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) ∧
            ∃ gStar : RM D_ann m,
              gStar.1.eval 0 = 1 ∧ gStar.1 * (ermPolyFromFactors Q).1 = 0) =
          (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum) ∧
      (∀ {m' : ℕ} (emb : Fin m' ↪ Fin m) (U : Fin n → RM DStar m)
         (s : Fin n → F2) (E : RM DStar m),
         let Y : RM DStar m :=
           ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
            BoolPoly.isDegLe_add
              (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
         Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y)) =
           Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U E)) ∧
         ((∃ gStar : RM D_ann m, gStar.1.eval 0 = 1 ∧ gStar.1 * E.1 = 0) →
           1 ≤ Module.finrank F2 (LinearMap.ker (syzygyMap D_ann emb U Y)))) ∧
      (2 * D_ann ≤ n →
        ∀ {m' : ℕ} (emb : Fin m' ↪ Fin m),
          (¬ (D_ann < m' ∧ n < 2 * rmDim DStar m') →
            ∀ {f : ℕ → ℝ} (_hf0 : ∀ d, 0 ≤ f d) (_hf1 : ∀ d, f d ≤ 1),
              FinDist.adv
                (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum)
                (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask)
                (fun M => f (dimKerSyzygyFromMat D_ann emb (M 0))) ≤
              (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
          (D_ann < m' → 2 ^ D_ann ≤ rmDim (D_ann + DStar) m'))) := by
  dsimp only
  let DStar := h_mask * dStar
  refine ⟨?_, ?_, ?_, annihilator_syzygy_item3 hd hh hL hm⟩
  · -- Item 1: `(2^{d*+1} - 1)`-wise independent point-evaluation LPN & sparse ANF reads
    refine ⟨?_, fun x => ⟨fun P => eval_eq_sum_activeMonoms P x,
      Nat.mul_le_mul_left (n + 1) (card_activeMonoms_le DStar x)⟩⟩
    intro t pts hinj ht
    have htd : t ≤ 2 ^ (DStar + 1) - 1 := by
      have hd_le : dStar ≤ DStar := Nat.le_mul_of_pos_left dStar (by omega)
      have hpow : 2 ^ (dStar + 1) ≤ 2 ^ (DStar + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hd_le 1)
      omega
    -- Multi-point evaluation pushes `Unif(RM(D*, m))` to `Unif(Fin t → F2)` (`rm_dual_indep`)
    -- and pushes `ERM(d*, m, h_mask, L_sum)` to `berVec t p`!
    have hERM_pts :
        (ERM dStar m h_mask L_sum).map (fun E r => E.1.eval (pts r)) =
        FinDist.berVec t (ermRate h_mask L_sum)
          (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum) := by
      unfold ERM
      rw [FinDist.map_map]
      let eCurry : (Fin L_sum → Fin h_mask → RM dStar m) ≃
          (Fin L_sum × Fin h_mask → RM dStar m) :=
        { toFun := fun Q p => Q p.1 p.2
          invFun := fun Q ν τ => Q (ν, τ)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← FinDist.map_bijective_unifType eCurry eCurry.bijective, FinDist.map_map]
      have hpush_factors :
          ((FinDist.unifType (Fin L_sum → Fin h_mask → RM dStar m)).map
            (fun Q ν τ r => (Q ν τ).1.eval (pts r))) =
          FinDist.unifType (Fin L_sum → Fin h_mask → Fin t → F2) := by
        have h1 := rm_dual_indep (D := dStar) pts hinj ht
        have h2 : (FinDist.unifType (Fin h_mask → RM dStar m)).map
            (fun q τ r => (q τ).1.eval (pts r)) =
            FinDist.unifType (Fin h_mask → Fin t → F2) := by
          rw [← FinDist.piFintype_unifType, ← FinDist.piFintype_unifType, ← h1]
          exact (piFintype_map (FinDist.unifType (RM dStar m))
            (fun Q r => Q.1.eval (pts r))).symm
        rw [← FinDist.piFintype_unifType
              (α := fun _ : Fin L_sum => Fin h_mask → RM dStar m),
            ← FinDist.piFintype_unifType
              (α := fun _ : Fin L_sum => Fin h_mask → Fin t → F2),
            ← h2]
        exact (piFintype_map (FinDist.unifType (Fin h_mask → RM dStar m))
          (fun q τ r => (q τ).1.eval (pts r))).symm
      have hfn_eq :
          (fun Q : Fin L_sum → Fin h_mask → RM dStar m =>
            fun r => (ermPolyFromFactors (eCurry Q)).1.eval (pts r)) =
          (fun B : Fin L_sum → Fin h_mask → Fin t → F2 =>
            fun r => ∑ ν : Fin L_sum, ∏ τ : Fin h_mask, B ν τ r) ∘
          (fun Q ν τ r => (Q ν τ).1.eval (pts r)) := by
        funext Q r
        dsimp [Function.comp, ermPolyFromFactors]
        rw [BoolPoly.eval_finset_sum]
        refine Finset.sum_congr rfl fun ν _ => BoolPoly.eval_finset_prod _ _ _
      change (FinDist.unifType (Fin L_sum → Fin h_mask → RM dStar m)).map
        (fun Q r => (ermPolyFromFactors (eCurry Q)).1.eval (pts r)) = _
      rw [hfn_eq, ← FinDist.map_map, hpush_factors]
      -- Swap `Fin L_sum → Fin h_mask → Fin t → F2` to `Fin t → Fin L_sum → Fin h_mask → F2`:
      let eSwapT : (Fin t → Fin L_sum → Fin h_mask → F2) ≃
          (Fin L_sum → Fin h_mask → Fin t → F2) :=
        { toFun := fun G ν τ r => G r ν τ
          invFun := fun B r ν τ => B ν τ r
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← FinDist.map_bijective_unifType eSwapT eSwapT.bijective, FinDist.map_map,
        ← FinDist.piFintype_unifType
          (α := fun _ : Fin t => Fin L_sum → Fin h_mask → F2)]
      unfold FinDist.berVec
      have hcomp_t :
          ((fun B : Fin L_sum → Fin h_mask → Fin t → F2 =>
              fun r : Fin t => ∑ ν : Fin L_sum, ∏ τ : Fin h_mask, B ν τ r) ∘ eSwapT) =
          (fun (G : Fin t → Fin L_sum → Fin h_mask → F2) (r : Fin t) =>
            ∑ ν : Fin L_sum, ∏ τ : Fin h_mask, G r ν τ) := rfl
      rw [hcomp_t, ← piFintype_map
        (FinDist.unifType (Fin L_sum → Fin h_mask → F2))
        (fun M => ∑ ν : Fin L_sum, ∏ τ : Fin h_mask, M ν τ)]
      congr 1; funext r
      -- Single coordinate `B : Fin L_sum → Fin h_mask → F2 ↦ ∑ ν, ∏ τ, B ν τ` is `ber p`!
      apply FinDist.eq_ber_of_expect_charF2
      rw [FinDist.expect_map,
        ← FinDist.piFintype_unifType (α := fun _ : Fin L_sum => Fin h_mask → F2)]
      have hch_prod : ∀ B : Fin L_sum → Fin h_mask → F2,
          charF2 (∑ ν : Fin L_sum, ∏ τ : Fin h_mask, B ν τ) =
          ∏ ν : Fin L_sum, charF2 (∏ τ : Fin h_mask, B ν τ) :=
        fun B => charF2_finset_sum _ _
      rw [FinDist.expect_congr _ (fun B _ => hch_prod B),
        FinDist.expect_piFintype_prod
          (fun _ : Fin L_sum => FinDist.unifType (Fin h_mask → F2)) Finset.univ
          (fun _ v => charF2 (∏ τ : Fin h_mask, v τ))]
      simp only [expect_charF2_prod_unifBits, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      unfold ermRate; ring
    have hU_pts :
        (FinDist.unifType (Fin n → RM DStar m)).map
          (fun U => Matrix.of (fun r i => (U i).1.eval (pts r))) =
        FinDist.unifType (Matrix (Fin t) (Fin n) F2) := by
      have h1 := rm_dual_indep (D := DStar) pts hinj htd
      have h2 : (FinDist.unifType (Fin n → RM DStar m)).map
          (fun U i r => (U i).1.eval (pts r)) =
          FinDist.unifType (Fin n → Fin t → F2) := by
        rw [← FinDist.piFintype_unifType, ← FinDist.piFintype_unifType, ← h1]
        exact (piFintype_map (FinDist.unifType (RM DStar m))
          (fun Q r => Q.1.eval (pts r))).symm
      let eTr : (Fin n → Fin t → F2) ≃ Matrix (Fin t) (Fin n) F2 :=
        { toFun := fun f => Matrix.of (fun r i => f i r)
          invFun := fun A i r => A r i
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← FinDist.map_bijective_unifType eTr eTr.bijective, ← h2, FinDist.map_map]; rfl
    constructor
    · -- Real distribution equality to `DLPNReal n t p`
      ext ⟨A₀, b₀⟩
      rw [← expect_ite_eq_pmf _ (A₀, b₀) (fun _ => Classical.propDecidable _),
          ← expect_ite_eq_pmf _ (A₀, b₀) (fun _ => Classical.propDecidable _),
          FinDist.expect_map]
      have hrhs_dlpn :
          (DLPNReal n t (ermRate h_mask L_sum)
            (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)).expect
            (fun x => @ite ℝ (x = (A₀, b₀)) (Classical.propDecidable _) 1 0) =
          (FinDist.unifType (Fin n → RM DStar m)).expect (fun U =>
            (FinDist.unifType (Fin n → F2)).expect (fun s =>
              (FinDist.map
                (fun e => (Matrix.of (fun r i => (U i).1.eval (pts r)),
                  (Matrix.of (fun r i => (U i).1.eval (pts r))).mulVec s + e))
                (FinDist.berVec t (ermRate h_mask L_sum)
                  (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum))).expect
                (fun x => @ite ℝ (x = (A₀, b₀)) (Classical.propDecidable _) 1 0))) := by
        unfold DLPNReal SLPN
        rw [FinDist.expect_bind]
        simp_rw [FinDist.expect_bind]
        let g_pair : ((Fin n → F2) × Matrix (Fin t) (Fin n) F2) → ℝ :=
          fun p =>
            (FinDist.map (fun e => (p.2, p.2.mulVec p.1 + e))
              (FinDist.berVec t (ermRate h_mask L_sum)
                (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum))).expect
              (fun x => @ite ℝ (x = (A₀, b₀)) (Classical.propDecidable _) 1 0)
        have hswap_exp :=
          (FinDist.expect_prod
            (FinDist.unifType (Fin n → F2))
            (FinDist.unifType (Matrix (Fin t) (Fin n) F2)) g_pair).symm.trans
          (expect_prod_swap
            (FinDist.unifType (Fin n → F2))
            (FinDist.unifType (Matrix (Fin t) (Fin n) F2)) g_pair)
        rw [hswap_exp, ← hU_pts, FinDist.expect_map]
      rw [hrhs_dlpn]
      unfold DPRMLPNReal
      rw [FinDist.expect_bind]
      let e1 : (Fin 1 → Fin n → RM DStar m) ≃ (Fin n → RM DStar m) :=
        Equiv.funUnique (Fin 1) _
      rw [FinDist.piFintype_unifType,
        ← FinDist.map_bijective_unifType e1.symm e1.symm.bijective, FinDist.expect_map]
      refine FinDist.expect_congr _ fun U _ => ?_
      rw [FinDist.expect_map]
      let eCol : (Fin 1 → (Fin n → F2) × (Fin 1 → RM DStar m)) ≃
          ((Fin n → F2) × RM DStar m) :=
        (Equiv.funUnique (Fin 1) _).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) _))
      have hcol_dist :
          (FinDist.piFintype fun _ : Fin 1 =>
            (FinDist.unifType (Fin n → F2)).prod
              (FinDist.piFintype fun _ : Fin 1 => ERM dStar m h_mask L_sum)) =
          ((FinDist.unifType (Fin n → F2)).prod (ERM dStar m h_mask L_sum)).map eCol.symm := by
        classical
        ext cols
        rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
        have hfilt : Finset.univ.filter (fun p => eCol.symm p = cols) = {eCol cols} := by
          ext p; simp [Equiv.symm_apply_eq]
        rw [hfilt, Finset.sum_singleton]
        have hu1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
        rw [hu1, Finset.prod_singleton, pmf_prod_eq', pmf_prod_eq,
          FinDist.pmf_piFintype, hu1, Finset.prod_singleton]
        rfl
      rw [hcol_dist, FinDist.expect_map, FinDist.expect_prod]
      refine FinDist.expect_congr _ fun s _ => ?_
      rw [← hERM_pts, FinDist.expect_map, FinDist.expect_map]
      refine FinDist.expect_congr _ fun E _ => ?_
      refine ite_congr_iff_lt ?_
      have hU_rec : ∀ i,
          (rmCoeffEquiv DStar m).symm (fun I => coeffMatrix (e1.symm U 0) I i) = U i :=
        fun i => (rmCoeffEquiv DStar m).symm_apply_apply (U i)
      let Y_se : RM DStar m :=
        ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
         BoolPoly.isDegLe_add
           (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
      have hY_rec :
          (rmCoeffEquiv DStar m).symm
            (fun I => (coeffMatrix (e1.symm U 0)).mulVec ((eCol.symm (s, E) 0).1) I +
              ((eCol.symm (s, E) 0).2 0).1.coeff I.1) = Y_se := by
        apply (rmCoeffEquiv DStar m).injective
        rw [(rmCoeffEquiv DStar m).apply_symm_apply]
        ext I; dsimp [Y_se, rmCoeffEquiv, coeffMatrix, Matrix.mulVec, dotProduct, e1, eCol]
        simp [BoolPoly.sum_coeff, mul_comm]
      have hpair_eq :
          (Matrix.of (fun r i =>
            ((rmCoeffEquiv DStar m).symm (fun I => coeffMatrix (e1.symm U 0) I i)).1.eval (pts r)),
           fun r =>
            ((rmCoeffEquiv DStar m).symm
              (fun I => (coeffMatrix (e1.symm U 0)).mulVec ((eCol.symm (s, E) 0).1) I +
                ((eCol.symm (s, E) 0).2 0).1.coeff I.1)).1.eval (pts r)) =
          (Matrix.of (fun r i => (U i).1.eval (pts r)),
           (Matrix.of (fun r i => (U i).1.eval (pts r))).mulVec s + fun r => E.1.eval (pts r)) := by
        simp_rw [hU_rec, hY_rec]
        refine Prod.ext rfl (funext fun r => ?_)
        dsimp [Y_se, Matrix.mulVec, dotProduct]
        rw [BoolPoly.eval_add, BoolPoly.eval_finset_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases f2_eq_zero_or_one (s i) with h0 | h1
        · simp [h0]
        · simp [h1]
      exact ⟨fun h => hpair_eq.symm.trans h, fun h => hpair_eq.trans h⟩
    · -- Uniform distribution equality to `DLPNUnif n t`
      have hY_pts := rm_dual_indep (D := DStar) pts hinj htd
      unfold DPRMLPNUnif DLPNUnif
      let eAll : ((Fin n → RM DStar m) × RM DStar m) ≃
          (Fin 1 → CoeffMat DStar m n × CoeffMat DStar m 1) :=
        { toFun := fun ⟨U, R⟩ _ => (coeffMatrix U, fun I _ => R.1.coeff I.1)
          invFun := fun M =>
            (fun i => (rmCoeffEquiv DStar m).symm (fun I => (M 0).1 I i),
             (rmCoeffEquiv DStar m).symm (fun I => (M 0).2 I 0))
          left_inv := fun ⟨U, R⟩ => Prod.ext
            (funext fun i => (rmCoeffEquiv DStar m).symm_apply_apply (U i))
            ((rmCoeffEquiv DStar m).symm_apply_apply R)
          right_inv := fun M => by
            funext ι; have hι : ι = 0 := Subsingleton.elim ι 0; subst hι
            refine Prod.ext ?_ ?_
            · ext I i
              exact congrFun ((rmCoeffEquiv DStar m).apply_symm_apply (fun K => (M 0).1 K i)) I
            · ext I j; have hj : j = 0 := Subsingleton.elim j 0; subst hj
              exact congrFun ((rmCoeffEquiv DStar m).apply_symm_apply (fun K => (M 0).2 K 0)) I }
      rw [← FinDist.map_bijective_unifType eAll eAll.bijective, FinDist.map_map]
      have hcomp_simpl :
          ((fun M : Fin 1 → CoeffMat DStar m n × CoeffMat DStar m 1 =>
              let U : Fin n → RM DStar m := fun i =>
                (rmCoeffEquiv DStar m).symm (fun I => (M 0).1 I i)
              let Y : RM DStar m :=
                (rmCoeffEquiv DStar m).symm (fun I => (M 0).2 I 0)
              (Matrix.of (fun r i => (U i).1.eval (pts r)),
               fun r => Y.1.eval (pts r))) ∘ eAll) =
          (fun p : (Fin n → RM DStar m) × RM DStar m =>
            (Matrix.of (fun r i => (p.1 i).1.eval (pts r)),
             fun r => p.2.1.eval (pts r))) := by
        funext ⟨U, R⟩
        have hU' : ∀ i,
            (rmCoeffEquiv DStar m).symm (fun I => (eAll (U, R) 0).1 I i) = U i :=
          fun i => (rmCoeffEquiv DStar m).symm_apply_apply (U i)
        have hY' : (rmCoeffEquiv DStar m).symm (fun I => (eAll (U, R) 0).2 I 0) = R :=
          (rmCoeffEquiv DStar m).symm_apply_apply R
        dsimp only [Function.comp]
        simp_rw [hU', hY']
      rw [hcomp_simpl]
      ext ⟨A₀, b₀⟩
      have hunif_l :
          FinDist.unifType ((Fin n → RM DStar m) × RM DStar m) =
          (FinDist.unifType (Fin n → RM DStar m)).prod (FinDist.unifType (RM DStar m)) := by
        ext ⟨a, b⟩
        rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
          Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
      have hunif_r :
          FinDist.unifType (Matrix (Fin t) (Fin n) F2 × (Fin t → F2)) =
          (FinDist.unifType (Matrix (Fin t) (Fin n) F2)).prod
            (FinDist.unifType (Fin t → F2)) := by
        ext ⟨a, b⟩
        rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
          Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
      rw [hunif_l, hunif_r, pmf_prod_eq, ← hU_pts, ← hY_pts,
        ← expect_ite_eq_pmf _ (A₀, b₀) (fun _ => Classical.propDecidable _),
        ← expect_ite_eq_pmf _ A₀ (fun _ => Classical.propDecidable _),
        ← expect_ite_eq_pmf _ b₀ (fun _ => Classical.propDecidable _),
        FinDist.expect_map, FinDist.expect_map, FinDist.expect_map, FinDist.expect_prod]
      have hfactor : ∀ U : Fin n → RM DStar m,
          (FinDist.unifType (RM DStar m)).expect
            (fun R => @ite ℝ
              ((Matrix.of (fun r i => (U i).1.eval (pts r)), fun r => R.1.eval (pts r)) =
               (A₀, b₀)) (Classical.propDecidable _) 1 0) =
          (@ite ℝ (Matrix.of (fun r i => (U i).1.eval (pts r)) = A₀)
            (Classical.propDecidable _) 1 0) *
          (FinDist.unifType (RM DStar m)).expect
            (fun R => @ite ℝ ((fun r => R.1.eval (pts r)) = b₀)
              (Classical.propDecidable _) 1 0) := by
        intro U
        rw [← FinDist.expect_smul]
        refine FinDist.expect_congr _ fun R _ => ?_
        by_cases h1 : Matrix.of (fun r i => (U i).1.eval (pts r)) = A₀ <;>
          by_cases h2 : (fun r => R.1.eval (pts r)) = b₀
        · rw [@if_pos _ _ (Prod.ext h1 h2), @if_pos _ _ h1, @if_pos _ _ h2, one_mul]
        · rw [@if_neg _ _ (fun h => h2 (Prod.mk.inj h).2), @if_pos _ _ h1, @if_neg _ _ h2, one_mul]
        · rw [@if_neg _ _ (fun h => h1 (Prod.mk.inj h).1), @if_neg _ _ h1, zero_mul]
        · rw [@if_neg _ _ (fun h => h1 (Prod.mk.inj h).1), @if_neg _ _ h1, zero_mul]
      rw [FinDist.expect_congr _ (fun U _ => hfactor U)]
      unfold FinDist.expect Finsupp.sum
      dsimp only
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
  · -- Item 2a: Subcube linear tests
    intro hM
    obtain ⟨hk1, hk2, hk3, hex, hbias⟩ := subcube_linear_test hd hh hM
    refine ⟨hk1, hk2, hk3, hex, fun ℓ hℓ_ne hℓ_supp => ?_⟩
    obtain ⟨hunif0, hreal_ge⟩ := hbias ℓ hℓ_ne hℓ_supp
    refine ⟨hunif0, fun U s hker => ?_⟩
    have hshift : ∀ E : RM DStar m,
        dotCol ℓ (fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1) =
        dotCol ℓ (fun I => E.1.coeff I.1) := by
      intro E
      rw [dotCol_add_right, dotCol_mulVec_eq_zero hker s, zero_add]
    simp_rw [hshift]
    exact hreal_ge
  · -- Item 2b: Sunflower linear tests
    intro hm_sun
    have hD_pos : 1 ≤ DStar := Nat.mul_pos (by omega) hd
    refine ⟨exists_sunflower_family hD_pos hm_sun, ?_⟩
    intro A₀ petals hA₀ hpet
    obtain ⟨hex, hbias⟩ := sunflower_linear_test hd hh hL hm_sun A₀ petals hA₀ hpet
    refine ⟨hex, fun ℓ_pet hℓ_ne => ?_⟩
    obtain ⟨hunif0, hge, hle⟩ := hbias ℓ_pet hℓ_ne
    refine ⟨hunif0, fun U s hker => ?_⟩
    let ℓ_sun : ColVec DStar m := fun I =>
      ∑ r : Fin (n + 1), if I.1 = insert (petals r) A₀ then ℓ_pet r else 0
    have hexp_shift :
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol ℓ_sun (fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1))) =
        (ERM dStar m h_mask L_sum).expect
          (fun E => charF2 (dotCol ℓ_sun (fun I => E.1.coeff I.1))) := by
      refine FinDist.expect_congr _ fun E _ => congrArg charF2 ?_
      rw [dotCol_add_right, dotCol_mulVec_eq_zero hker s, zero_add]
    exact ⟨hge.trans (le_of_eq hexp_shift.symm), (le_of_eq hexp_shift).trans hle⟩


/-! ### Elementary Combinatorial & Exponential Helpers -/

lemma log_two_pos' : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

lemma linear_le_two_rpow (K : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, K * x ≤ (2 : ℝ) ^ x := by
  have hl2 : 0 < Real.log 2 := log_two_pos'
  let x₀ : ℝ := max 1 (4 * max K 1 / (Real.log 2) ^ 2)
  refine ⟨x₀, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans hx
  have hxK : 4 * max K 1 / (Real.log 2) ^ 2 ≤ x := (le_max_right 1 _).trans hx
  have hx_pos : 0 < x := by linarith
  let y : ℝ := x * Real.log 2
  have hexp_half : 1 + y / 2 ≤ Real.exp (y / 2) := by
    linarith [Real.add_one_le_exp (y / 2)]
  have hsq : y ^ 2 / 4 ≤ Real.exp y := by
    calc
      y ^ 2 / 4 ≤ (1 + y / 2) ^ 2 := by nlinarith
      _ ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp_half 2
      _ = Real.exp y := by rw [sq, ← Real.exp_add]; ring_nf
  have hrpow : (2 : ℝ) ^ x = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [y]; ring_nf
  rw [hrpow]
  refine le_trans ?_ hsq
  have h1 : 4 * max K 1 ≤ x * (Real.log 2) ^ 2 := by
    rwa [div_le_iff₀ (by positivity : 0 < (Real.log 2) ^ 2)] at hxK
  have h2 : K ≤ max K 1 := le_max_left K 1
  dsimp [y]
  have h3 : 4 * K * x ≤ x ^ 2 * (Real.log 2) ^ 2 := by
    calc
      4 * K * x ≤ 4 * max K 1 * x := by nlinarith
      _ ≤ (x * (Real.log 2) ^ 2) * x := mul_le_mul_of_nonneg_right h1 hx_pos.le
      _ = x ^ 2 * (Real.log 2) ^ 2 := by ring
  linarith

lemma quad_le_two_rpow (K : ℝ) :
    ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x ≥ x₀, K * x ^ 2 ≤ (2 : ℝ) ^ x := by
  obtain ⟨u₀, _hu₀1, hu₀⟩ := linear_le_two_rpow (2 * Real.sqrt (max K 1))
  refine ⟨max 2 (2 * u₀), le_max_left _ _, fun x hx => ?_⟩
  have hxu : u₀ ≤ x / 2 := by
    have : 2 * u₀ ≤ x := (le_max_right _ _).trans hx
    linarith
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have h1 := hu₀ (x / 2) hxu
  have hnn : 0 ≤ 2 * Real.sqrt (max K 1) * (x / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  have hsq := mul_le_mul h1 h1 hnn (by positivity)
  rw [← Real.rpow_add (by norm_num), show x / 2 + x / 2 = x by ring] at hsq
  refine le_trans ?_ hsq
  have hsqrt : Real.sqrt (max K 1) * Real.sqrt (max K 1) = max K 1 :=
    Real.mul_self_sqrt (by linarith [le_max_right K 1])
  have hK : K ≤ max K 1 := le_max_left K 1
  have hrew : (2 * Real.sqrt (max K 1) * (x / 2)) * (2 * Real.sqrt (max K 1) * (x / 2)) =
      (Real.sqrt (max K 1) * Real.sqrt (max K 1)) * x ^ 2 := by ring
  rw [hrew, hsqrt]
  nlinarith

lemma choose_succ_succ_mul (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  by_cases hk : k ≤ n
  · rw [Nat.choose_succ_succ n k, add_mul, Nat.choose_succ_right_eq n k, ← mul_add]
    have : k + 1 + (n - k) = n + 1 := by omega
    rw [this, mul_comm]
  · have h1 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma two_pow_le_central_binom : ∀ d : ℕ, 2 ^ d ≤ (2 * d).choose d
  | 0 => by decide
  | d + 1 => by
      have ih := two_pow_le_central_binom d
      have hrew : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
      rw [hrew, Nat.choose_succ_succ, pow_succ']
      have hsymm : (2 * d + 1).choose (d + 1) = (2 * d + 1).choose d := by
        have := Nat.choose_symm (by omega : d ≤ 2 * d + 1)
        have hsub : 2 * d + 1 - d = d + 1 := by omega
        rwa [hsub] at this
      have hmono : (2 * d).choose d ≤ (2 * d + 1).choose d :=
        Nat.choose_le_succ (2 * d) d
      rw [Nat.succ_eq_add_one, hsymm]
      omega

lemma pow_le_pow_mul_choose : ∀ (D m : ℕ), D ≤ m → m ^ D ≤ D ^ D * m.choose D
  | 0, m, _ => by simp
  | D + 1, 0, h => by omega
  | D + 1, m' + 1, h => by
      have hDm' : D ≤ m' := Nat.le_of_succ_le_succ h
      have ih := pow_le_pow_mul_choose D m' hDm'
      have hstep : (m' + 1) ^ D ≤ (D + 1) ^ D * m'.choose D := by
        cases D with
        | zero => simp
        | succ D' =>
            have hcross : (m' + 1) * (D' + 1) ≤ (D' + 2) * m' := by nlinarith
            have hpow_cross : ((m' + 1) * (D' + 1)) ^ (D' + 1) ≤ ((D' + 2) * m') ^ (D' + 1) :=
              Nat.pow_le_pow_left hcross (D' + 1)
            rw [mul_pow, mul_pow] at hpow_cross
            have hmul : (m' + 1) ^ (D' + 1) * (D' + 1) ^ (D' + 1) ≤
                ((D' + 2) ^ (D' + 1) * m'.choose (D' + 1)) * (D' + 1) ^ (D' + 1) := by
              calc
                (m' + 1) ^ (D' + 1) * (D' + 1) ^ (D' + 1)
                  ≤ (D' + 2) ^ (D' + 1) * m' ^ (D' + 1) := hpow_cross
                _ ≤ (D' + 2) ^ (D' + 1) * ((D' + 1) ^ (D' + 1) * m'.choose (D' + 1)) :=
                    Nat.mul_le_mul_left _ ih
                _ = ((D' + 2) ^ (D' + 1) * m'.choose (D' + 1)) * (D' + 1) ^ (D' + 1) := by ring
            exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
      calc
        (m' + 1) ^ (D + 1) = (m' + 1) * (m' + 1) ^ D := pow_succ' _ _
        _ ≤ (m' + 1) * ((D + 1) ^ D * m'.choose D) := Nat.mul_le_mul_left _ hstep
        _ = (D + 1) ^ D * ((m' + 1) * m'.choose D) := by ring
        _ = (D + 1) ^ D * ((m' + 1).choose (D + 1) * (D + 1)) := by
            rw [← choose_succ_succ_mul m' D]
        _ = (D + 1) ^ (D + 1) * (m' + 1).choose (D + 1) := by rw [pow_succ]; ring

lemma div_pow_le_choose {D m : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m) :
    ((m : ℝ) / (D : ℝ)) ^ D ≤ (m.choose D : ℝ) := by
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) ^ D)]
  have hnat := pow_le_pow_mul_choose D m hDm
  rw [mul_comm]
  exact_mod_cast hnat

lemma choose_mul_fact_le_pow : ∀ (k s : ℕ), s.choose k * k.factorial ≤ s ^ k
  | 0, s => by simp
  | k + 1, 0 => by simp
  | k + 1, s' + 1 => by
      rw [Nat.factorial_succ, ← mul_assoc, choose_succ_succ_mul s' k, mul_assoc]
      calc
        (s' + 1) * (s'.choose k * k.factorial)
          ≤ (s' + 1) * s' ^ k := Nat.mul_le_mul_left _ (choose_mul_fact_le_pow k s')
        _ ≤ (s' + 1) * (s' + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ s') k)
        _ = (s' + 1) ^ (k + 1) := (pow_succ' _ _).symm

lemma choose_le_pow (k s : ℕ) : s.choose k ≤ s ^ k := by
  calc
    s.choose k ≤ s.choose k * k.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    _ ≤ s ^ k := choose_mul_fact_le_pow k s

lemma sub_pow_le_choose_mul_fact : ∀ (k s : ℕ), k ≤ s →
    (s - k) ^ k ≤ s.choose k * k.factorial
  | 0, s, _ => by simp
  | k + 1, 0, h => by omega
  | k + 1, s' + 1, h => by
      have hks : k ≤ s' := Nat.le_of_succ_le_succ h
      rw [Nat.succ_sub_succ_eq_sub, pow_succ',
          Nat.factorial_succ, ← mul_assoc, choose_succ_succ_mul s' k, mul_assoc]
      exact Nat.mul_le_mul (by omega : s' - k ≤ s' + 1) (sub_pow_le_choose_mul_fact k s' hks)

lemma fact_add_le_fact_mul_pow (a M : ℕ) : ∀ k : ℕ, a + k ≤ M →
    (a + k).factorial ≤ a.factorial * M ^ k
  | 0, _ => by simp
  | k + 1, hM => by
      have ih := fact_add_le_fact_mul_pow a M k (by omega)
      calc
        (a + (k + 1)).factorial = (a + k + 1) * (a + k).factorial := by
          rw [← Nat.add_assoc]; exact Nat.factorial_succ (a + k)
        _ ≤ M * (a.factorial * M ^ k) := Nat.mul_le_mul hM ih
        _ = a.factorial * M ^ (k + 1) := by rw [pow_succ']; ring

lemma fact_mul_le_pow_mul_fact_pow : ∀ (r h : ℕ),
    (r * h).factorial ≤ h ^ (r * h) * (r.factorial) ^ h
  | 0, h => by simp
  | r + 1, h => by
      have h1 := fact_add_le_fact_mul_pow (r * h) ((r + 1) * h) h (by ring_nf; exact le_rfl)
      have hrew : r * h + h = (r + 1) * h := by ring
      rw [hrew] at h1
      calc
        ((r + 1) * h).factorial ≤ (r * h).factorial * ((r + 1) * h) ^ h := h1
        _ ≤ (h ^ (r * h) * (r.factorial) ^ h) * ((r + 1) ^ h * h ^ h) :=
            Nat.mul_le_mul (fact_mul_le_pow_mul_fact_pow r h) (by rw [mul_pow])
        _ = (h ^ (r * h) * h ^ h) * (((r + 1) * r.factorial) ^ h) := by rw [mul_pow]; ring
        _ = h ^ ((r + 1) * h) * ((r + 1).factorial) ^ h := by
            rw [← pow_add, hrew, Nat.factorial_succ]

lemma choose_step_pow (s a : ℕ) : ∀ δ : ℕ, a + δ ≤ s →
    (s - (a + δ)) ^ δ * s.choose a ≤ (a + δ) ^ δ * s.choose (a + δ)
  | 0, _ => by simp
  | δ + 1, hle => by
      have ih := choose_step_pow s a δ (by omega)
      have hsucc := Nat.choose_succ_right_eq s (a + δ)
      calc
        (s - (a + (δ + 1))) ^ (δ + 1) * s.choose a
          = (s - (a + δ + 1)) * ((s - (a + δ + 1)) ^ δ * s.choose a) := by
              rw [← Nat.add_assoc, pow_succ']; ring
        _ ≤ (s - (a + δ)) * ((s - (a + δ)) ^ δ * s.choose a) := by
              have hsub : s - (a + δ + 1) ≤ s - (a + δ) := by omega
              exact Nat.mul_le_mul hsub (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsub δ))
        _ ≤ (s - (a + δ)) * ((a + δ) ^ δ * s.choose (a + δ)) :=
              Nat.mul_le_mul_left _ ih
        _ ≤ (s - (a + δ)) * ((a + δ + 1) ^ δ * s.choose (a + δ)) :=
              Nat.mul_le_mul_left _
                (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) δ))
        _ = (a + δ + 1) ^ δ * (s.choose (a + δ) * (s - (a + δ))) := by ring
        _ = (a + δ + 1) ^ δ * (s.choose (a + δ + 1) * (a + δ + 1)) := by rw [hsucc]
        _ = (a + (δ + 1)) ^ (δ + 1) * s.choose (a + (δ + 1)) := by
              rw [← Nat.add_assoc, pow_succ]; ring

lemma sub_two_pow_mul_choose_le {s t : ℕ} (h2t : 2 * t ≤ s) :
    (s - 2 * t) ^ t * s.choose t ≤ s ^ t * (s - t).choose t := by
  have h1 := choose_mul_fact_le_pow t s
  have h2 := sub_pow_le_choose_mul_fact t (s - t) (by omega)
  have hsub : s - t - t = s - 2 * t := by omega
  rw [hsub] at h2
  have hmul : ((s - 2 * t) ^ t * s.choose t) * t.factorial ≤
      (s ^ t * (s - t).choose t) * t.factorial := by
    calc
      ((s - 2 * t) ^ t * s.choose t) * t.factorial
        = (s - 2 * t) ^ t * (s.choose t * t.factorial) := by ring
      _ ≤ ((s - t).choose t * t.factorial) * s ^ t := Nat.mul_le_mul h2 h1
      _ = (s ^ t * (s - t).choose t) * t.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos t)

lemma choose_mono_to_half (N : ℕ) : ∀ {k j : ℕ}, k ≤ j → 2 * j ≤ N →
    N.choose k ≤ N.choose j := by
  intro k j hkj hjN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  induction d with
  | zero => simp
  | succ d ih =>
      have ih' := ih (by omega) (by omega)
      refine ih'.trans ?_
      have hsucc := Nat.choose_succ_right_eq N (k + d)
      have hmul : N.choose (k + d) * (k + d + 1) ≤ N.choose (k + d + 1) * (k + d + 1) := by
        rw [hsucc]
        exact Nat.mul_le_mul_left _ (by omega : k + d + 1 ≤ N - (k + d))
      exact Nat.le_of_mul_le_mul_right hmul (by omega)

lemma choose_unimodal_interval {N k j : ℕ} (hkj : k ≤ j) (hj : j ≤ N - k) :
    N.choose k ≤ N.choose j := by
  by_cases h2j : 2 * j ≤ N
  · exact choose_mono_to_half N hkj h2j
  · have hsym : N.choose j = N.choose (N - j) := (Nat.choose_symm (by omega : j ≤ N)).symm
    rw [hsym]
    exact choose_mono_to_half N (by omega : k ≤ N - j) (by omega : 2 * (N - j) ≤ N)

lemma choose_le_rmDim {s m k D : ℕ} (hs : s ≤ m) (hk : k ≤ D) :
    s.choose k ≤ rmDim D m := by
  have h1 : s.choose k ≤ m.choose k := Nat.choose_le_choose k hs
  by_cases hDm : D ≤ m
  · rw [rmDim_eq_sum_of_le hDm]
    exact h1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  · unfold rmDim
    rw [if_neg hDm]
    exact h1.trans (Nat.choose_le_two_pow m k)

lemma one_sub_mul_le_pow_one_sub' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := one_sub_mul_le_pow_one_sub' hx0 hx1 n
      rw [pow_succ]
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

lemma choose_ge_self {s t : ℕ} (ht1 : 1 ≤ t) (hts : t + 1 ≤ s) :
    s ≤ s.choose t := by
  calc
    s = s.choose 1 := (Nat.choose_one_right s).symm
    _ ≤ s.choose t := choose_unimodal_interval ht1 (by omega)

/-! ### 1. Section 5.1: Top-Degree Linear Tests Asymptotic Regime (`cryptanalysis.tex:33`, `intro.tex:45`) -/

/-- Effective top-degree linear-test security exponent
`E(d*, h_mask, L_sum) = L_sum · (choose(2 d*, d*) - log₂ h_mask)` from `intro.tex:45` and
`cryptanalysis.tex:33`. -/
def topLinExponent (dStar h_mask L_sum : ℕ) : ℝ :=
  (L_sum : ℝ) * (((2 * dStar).choose dStar : ℝ) - Real.logb 2 (h_mask : ℝ))

lemma topBiasMax_le_two_rpow_neg_topLinExponent
    {dStar h_mask L_sum : ℕ} (hh : 2 ≤ h_mask) :
    topBiasMax dStar h_mask L_sum ≤ (2 : ℝ) ^ (- topLinExponent dStar h_mask L_sum) := by
  unfold topBiasMax topLinExponent
  have hh_pos : (0 : ℝ) < (h_mask : ℝ) := by positivity
  have hh1 : ((h_mask - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (h_mask : ℝ) := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) hh_pos]
    exact_mod_cast (Nat.sub_le h_mask 1)
  have hinv : (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹) =
      (2 : ℝ) ^ (-(((2 * dStar).choose dStar : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  calc
    (((h_mask - 1 : ℕ) : ℝ) * (((2 : ℝ) ^ ((2 * dStar).choose dStar))⁻¹)) ^ L_sum
      ≤ (((2 : ℝ) ^ Real.logb 2 (h_mask : ℝ) *
          (2 : ℝ) ^ (-(((2 * dStar).choose dStar : ℕ) : ℝ)))) ^ L_sum := by
        refine pow_le_pow_left₀ (by positivity) ?_ L_sum
        rw [hinv]
        exact mul_le_mul_of_nonneg_right hh1 (by positivity)
    _ = ((2 : ℝ) ^ (Real.logb 2 (h_mask : ℝ) - (((2 * dStar).choose dStar : ℕ) : ℝ))) ^ L_sum := by
        rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    _ = (2 : ℝ) ^ (-((L_sum : ℝ) * ((((2 * dStar).choose dStar : ℕ) : ℝ) - Real.logb 2 (h_mask : ℝ)))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring

theorem thm_top_linear_asymptotic :
    -- (1) General asymptotic regime from Informal Theorem 2(i)
    (∀ (dStar h_mask L_sum c k q_lin : ℕ → ℕ) (mVec : ∀ n, Fin (c n) → ℕ)
       {θ : ℝ} (_hθ0 : 0 < θ) (_hθ1 : θ < 1),
       (∀ n, 1 ≤ dStar n ∧ 2 ≤ h_mask n ∧
         h_mask n ≤ 2 ^ ((2 * dStar n).choose (dStar n) - 1) ∧
         1 ≤ L_sum n ∧ 1 ≤ c n * k n ∧
         (∀ ι : Fin (c n), h_mask n * dStar n ≤ mVec n ι)) →
       (∀ B : ℝ, ∃ n₀, ∀ n ≥ n₀, B ≤ topLinExponent (dStar n) (h_mask n) (L_sum n)) →
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀,
         Real.logb 2 ((c n * k n : ℕ) : ℝ) ≤
           ε * topLinExponent (dStar n) (h_mask n) (L_sum n)) →
       (∀ n, (q_lin n : ℝ) ≤ θ * topLinExponent (dStar n) (h_mask n) (L_sum n)) →
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         1 ≤ topLinExponent (dStar n) (h_mask n) (L_sum n) ∧
         ∀ {Out : Type}
           (treeOfU : (∀ ι : Fin (c n), CoeffMat (h_mask n * dStar n) (mVec n ι) n) →
             AdaptiveTopLinTree (c n) (mVec n) (h_mask n * dStar n) (k n) Out),
           (∀ U_mat, (treeOfU U_mat).RespectsBudget (fun _ _ => q_lin n)) →
           ∀ (post : (∀ ι : Fin (c n), CoeffMat (h_mask n * dStar n) (mVec n ι) n) → Out → ℝ),
             (∀ U_mat out, 0 ≤ post U_mat out) →
             (∀ U_mat out, post U_mat out ≤ 1) →
             FinDist.adv
               (DPRMLPNReal n (k n) (mVec n) (dStar n) (h_mask n) (L_sum n))
               (DPRMLPNUnif n (k n) (mVec n) (dStar n) (h_mask n))
               (fun M => post (fun ι => (M ι).1)
                 ((treeOfU (fun ι' => (M ι').1)).run (fun ι j => topSliceCol (M ι).2 j))) ≤
             (2 : ℝ) ^ (- ((1 - θ) / 2) * topLinExponent (dStar n) (h_mask n) (L_sum n))) ∧
    -- (2) Calibrated `d* = Θ(log n / loglog n)` instantiation (`n = 2^a`)
    (∀ (dStar : ℕ → ℕ) {c_d θ : ℝ} (_hc_d : 0 < c_d) (_hθ0 : 0 < θ) (_hθ1 : θ < 1),
       (∃ a₀ : ℕ, ∀ a ≥ a₀, c_d * (a : ℝ) / Real.logb 2 (a : ℝ) ≤ (dStar a : ℝ)) →
       ∃ a₁ : ℕ, ∀ a ≥ a₁,
         prmHMask a ≤ 2 ^ ((2 * dStar a).choose (dStar a) - 1) ∧
         ((2 ^ a : ℕ) : ℝ) ^ ((c_d / 2) / Real.logb 2 (a : ℝ)) ≤
           θ * topLinExponent (dStar a) (prmHMask a) (prmLSum a)) := by
  refine ⟨?_, ?_⟩
  · intro dStar h_mask L_sum c k q_lin mVec θ _hθ0 hθ1 hparams hE_inf hck_o hq_le
    obtain ⟨n₁, hn₁⟩ := hE_inf 2
    obtain ⟨n₂, hn₂⟩ := hck_o ((1 - θ) / 2) (by linarith)
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    have hE2 : 2 ≤ topLinExponent (dStar n) (h_mask n) (L_sum n) :=
      hn₁ n ((le_max_left _ _).trans hn)
    have hlog_ck := hn₂ n ((le_max_right _ _).trans hn)
    obtain ⟨hd, hh, _hh_ub, hL, hck1, hmV⟩ := hparams n
    refine ⟨by linarith, fun treeOfU hbud post hp0 hp1 => ?_⟩
    have h51 := (thm_top_linear_bound (dStar := dStar n) (h_mask := h_mask n) (L_sum := L_sum n)
      hd hh hL).2.2 n (k n) (q_lin n) (mVec n) hmV treeOfU hbud post hp0 hp1
    refine h51.trans ?_
    let E := topLinExponent (dStar n) (h_mask n) (L_sum n)
    have hck_pos : (0 : ℝ) < ((c n * k n : ℕ) : ℝ) := by exact_mod_cast hck1
    have hck_rpow : ((c n * k n : ℕ) : ℝ) = (2 : ℝ) ^ Real.logb 2 ((c n * k n : ℕ) : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hck_pos).symm
    have hhalf : ((c n * k n : ℝ) / 2) ≤ (2 : ℝ) ^ (((1 - θ) / 2) * E - 1) := by
      have hcast : (c n : ℝ) * (k n : ℝ) = ((c n * k n : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, hck_rpow, div_eq_mul_inv, show ((2 : ℝ))⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hq_rpow : ((2 : ℝ) ^ (q_lin n)) ≤ (2 : ℝ) ^ (θ * E) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hq_le n)
    have hβ := topBiasMax_le_two_rpow_neg_topLinExponent
      (dStar := dStar n) (h_mask := h_mask n) (L_sum := L_sum n) hh
    calc
      ((c n * k n : ℝ) / 2) * ((2 : ℝ) ^ (q_lin n)) * topBiasMax (dStar n) (h_mask n) (L_sum n)
        ≤ (2 : ℝ) ^ (((1 - θ) / 2) * E - 1) * (2 : ℝ) ^ (θ * E) * (2 : ℝ) ^ (-E) := by
            have h12 := mul_le_mul hhalf hq_rpow (by positivity) (by positivity)
            exact mul_le_mul h12 hβ (topBiasMax_nonneg _ _ _) (by positivity)
      _ = (2 : ℝ) ^ ((((1 - θ) / 2) * E - 1) + θ * E + (-E)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (- ((1 - θ) / 2) * E) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · intro dStar c_d θ hc_d hθ0 _hθ1 ⟨a₀, hd_lb⟩
    obtain ⟨x₂, hx₂1, hx₂⟩ := linear_le_two_rpow 2
    obtain ⟨xθ, hxθ1, hxθ⟩ := linear_le_two_rpow (2 / θ)
    let B₀ : ℝ := max (max 16 x₂) (2 * xθ)
    obtain ⟨w₀, hw₀2, hw₀⟩ := quad_le_two_rpow ((B₀ + 12) / c_d)
    let a₁ : ℕ := max (max 16 a₀) (Nat.ceil ((2 : ℝ) ^ w₀))
    refine ⟨a₁, fun a ha => ?_⟩
    have ha16 : 16 ≤ a := (le_max_left 16 a₀).trans ((le_max_left _ _).trans ha)
    have ha₀ : a₀ ≤ a := (le_max_right 16 a₀).trans ((le_max_left _ _).trans ha)
    have ha_w₀ : (2 : ℝ) ^ w₀ ≤ (a : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ha))
    let w := Real.logb 2 (a : ℝ)
    have hw_ge_w₀ : w₀ ≤ w := by
      calc
        w₀ = Real.logb 2 ((2 : ℝ) ^ w₀) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ ≤ Real.logb 2 (a : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) ha_w₀
    have hw_ge2 : 2 ≤ w := hw₀2.trans hw_ge_w₀
    have hw_pos : 0 < w := by linarith
    have hw_eq : (2 : ℝ) ^ w = (a : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    let X : ℝ := c_d * (a : ℝ) / w
    have hB₀_ge16 : 16 ≤ B₀ := (le_max_left 16 x₂).trans (le_max_left _ _)
    have hX_ge : B₀ + 12 * w ≤ X := by
      rw [le_div_iff₀ hw_pos]
      have hq := hw₀ w hw_ge_w₀
      rw [hw_eq] at hq
      have hmul := mul_le_mul_of_nonneg_left hq hc_d.le
      have hsimpl : c_d * ((B₀ + 12) / c_d * w ^ 2) = (B₀ + 12) * w ^ 2 := by
        field_simp [hc_d.ne']
      rw [hsimpl] at hmul
      have hBw : B₀ * w ≤ B₀ * w ^ 2 := by
        have hw_sq : w ≤ w ^ 2 := by nlinarith [hw_ge2]
        exact mul_le_mul_of_nonneg_left hw_sq (by linarith [hB₀_ge16])
      linarith [hBw, hmul, show (B₀ + 12 * w) * w = B₀ * w + 12 * w ^ 2 by ring,
        show (B₀ + 12) * w ^ 2 = B₀ * w ^ 2 + 12 * w ^ 2 by ring]
    have hX_ge_B₀ : B₀ ≤ X := by linarith
    have hX_ge16 : 16 ≤ X := hB₀_ge16.trans hX_ge_B₀
    have hd_ge_X : X ≤ (dStar a : ℝ) := hd_lb a ha₀
    have hmask_le : (prmHMask a : ℝ) ≤ 12 * w := by
      have hL_le : prmLSum a ≤ 2 ^ (3 * Nat.clog 2 a) := by
        unfold prmLSum
        have ha_clog : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by decide) a
        have ha3 : a ^ 3 + 3 ≤ 4 * a ^ 3 := by
          have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
          omega
        have hdiv : (a ^ 3 + 3) / 4 ≤ a ^ 3 := Nat.div_le_of_le_mul (by linarith)
        calc
          (a ^ 3 + 3) / 4 ≤ a ^ 3 := hdiv
          _ ≤ (2 ^ Nat.clog 2 a) ^ 3 := Nat.pow_le_pow_left ha_clog 3
          _ = 2 ^ (3 * Nat.clog 2 a) := by rw [← pow_mul, mul_comm]
      have hclog_L : Nat.clog 2 (prmLSum a) ≤ 3 * Nat.clog 2 a :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr hL_le
      have hclog_a : (Nat.clog 2 a : ℝ) ≤ w + 1 := by
        by_cases hc0 : Nat.clog 2 a = 0
        · rw [hc0]; simp; linarith
        · have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < a)
          have h1 : (((Nat.clog 2 a - 1 : ℕ) : ℝ)) ≤ w := by
            calc
              (((Nat.clog 2 a - 1 : ℕ) : ℝ)) = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 a - 1)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
              _ ≤ Real.logb 2 (a : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpred.le)
          have hc_pos : 1 ≤ Nat.clog 2 a := by omega
          have hcast : (Nat.clog 2 a : ℝ) - 1 = ((Nat.clog 2 a - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hc_pos]; norm_num
          linarith
      have hmask_nat : prmHMask a ≤ 3 * Nat.clog 2 a + 3 := by
        unfold prmHMask; omega
      have hmask_r : (prmHMask a : ℝ) ≤ 3 * (Nat.clog 2 a : ℝ) + 3 := by exact_mod_cast hmask_nat
      linarith
    have hbinom_ge : (2 : ℝ) ^ X ≤ ((2 * dStar a).choose (dStar a) : ℝ) := by
      calc
        (2 : ℝ) ^ X ≤ (2 : ℝ) ^ (dStar a : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_ge_X
        _ = ((2 ^ dStar a : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (((2 * dStar a).choose (dStar a) : ℕ) : ℝ) :=
          by exact_mod_cast two_pow_le_central_binom (dStar a)
    refine ⟨?_, ?_⟩
    · have hmask_le_d : prmHMask a ≤ dStar a := by
        have hr : (prmHMask a : ℝ) ≤ (dStar a : ℝ) := by
          linarith [hmask_le, hX_ge, hd_ge_X, hB₀_ge16]
        exact_mod_cast hr
      have hd_pos : 1 ≤ dStar a := by
        have : (16 : ℝ) ≤ (dStar a : ℝ) := hX_ge16.trans hd_ge_X
        exact_mod_cast (show (1 : ℝ) ≤ (dStar a : ℝ) by linarith)
      have hpow_d : dStar a < 2 ^ dStar a := Nat.lt_two_pow_self
      have hcb := two_pow_le_central_binom (dStar a)
      have h1 : dStar a ≤ (2 * dStar a).choose (dStar a) - 1 := by omega
      have h2 : (2 * dStar a).choose (dStar a) - 1 ≤ 2 ^ ((2 * dStar a).choose (dStar a) - 1) :=
        Nat.le_of_lt Nat.lt_two_pow_self
      exact hmask_le_d.trans (h1.trans h2)
    · -- Show `((2 ^ a : ℕ) : ℝ) ^ ((c_d / 2) / w) ≤ θ * topLinExponent (dStar a) (prmHMask a) (prmLSum a)`
      have hlog_mask : Real.logb 2 (prmHMask a : ℝ) ≤ X := by
        have hm_pos : 1 ≤ prmHMask a := by unfold prmHMask; omega
        have hlt2 : prmHMask a ≤ 2 ^ prmHMask a := Nat.le_of_lt Nat.lt_two_pow_self
        have hlog_le_self : Real.logb 2 (prmHMask a : ℝ) ≤ (prmHMask a : ℝ) := by
          calc
            Real.logb 2 (prmHMask a : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (prmHMask a)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hlt2)
            _ = (prmHMask a : ℝ) := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
        linarith [hlog_le_self, hmask_le, hX_ge, hB₀_ge16]
      have h2X_le : 2 * X ≤ (2 : ℝ) ^ X :=
        hx₂ X ((le_max_right 16 x₂).trans ((le_max_left _ _).trans hX_ge_B₀))
      have hdiff_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ X ≤
          (((2 * dStar a).choose (dStar a) : ℝ) - Real.logb 2 (prmHMask a : ℝ)) := by
        linarith
      have hL1 : (1 : ℝ) ≤ (prmLSum a : ℝ) := by
        have : 1 ≤ prmLSum a := by
          unfold prmLSum
          have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
          omega
        exact_mod_cast this
      have hE_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ X ≤
          topLinExponent (dStar a) (prmHMask a) (prmLSum a) := by
        unfold topLinExponent
        calc
          (1 / 2 : ℝ) * (2 : ℝ) ^ X = 1 * ((1 / 2 : ℝ) * (2 : ℝ) ^ X) := (one_mul _).symm
          _ ≤ (prmLSum a : ℝ) *
              (((2 * dStar a).choose (dStar a) : ℝ) - Real.logb 2 (prmHMask a : ℝ)) :=
              mul_le_mul hL1 hdiff_ge (by positivity) (by positivity)
      have hxθ_le : xθ ≤ X / 2 := by
        have : 2 * xθ ≤ X := (le_max_right _ _).trans hX_ge_B₀
        linarith
      have h2_over_θ : 2 / θ ≤ (2 : ℝ) ^ (X / 2) := by
        have h1 := hxθ (X / 2) hxθ_le
        have hge1 : (1 : ℝ) ≤ X / 2 := by linarith
        nlinarith [show 0 < 2 / θ by positivity]
      have hsplitX : (2 : ℝ) ^ X = (2 : ℝ) ^ (X / 2) * (2 : ℝ) ^ (X / 2) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hlhs_eq : ((2 ^ a : ℕ) : ℝ) ^ ((c_d / 2) / w) = (2 : ℝ) ^ (X / 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; dsimp [X]; ring
      rw [hlhs_eq]
      have hθ_mul : (2 : ℝ) ^ (X / 2) ≤ θ * ((1 / 2 : ℝ) * (2 : ℝ) ^ X) := by
        rw [hsplitX]
        have hmul := mul_le_mul_of_nonneg_left h2_over_θ (by positivity : (0 : ℝ) ≤ (θ / 2) * (2 : ℝ) ^ (X / 2))
        have hsimpl : (θ / 2) * (2 : ℝ) ^ (X / 2) * (2 / θ) = (2 : ℝ) ^ (X / 2) := by
          field_simp [hθ0.ne']
        linarith
      exact hθ_mul.trans (mul_le_mul_of_nonneg_left hE_ge hθ0.le)


end RMCompactHE
