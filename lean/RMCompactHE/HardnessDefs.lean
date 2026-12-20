/-
  RMCompactHE/HardnessDefs.lean
  Section 4 (Hardness of Product Reed–Muller LPN — Definitions, Assumption, Injectivity,
  Multi-Column Hybrid, and Restricted-Model LPN Equivalences):
  - Definition 4.1 (`ERM`, `ermRate`, `erm_marginal_ber`, `SPRMLPN`, `DPRMLPNReal`, `DPRMLPNUnif`)
  - Assumption 4.2 (`QuasiPolyPRMLPNAssumption`)
  - Lemma 4.3 (`lem_triangular_lattice`)
  - Lemma 4.5 (`lem_column`)
  - Theorem 4.6 (`thm_eval_query`)
  - Corollary 4.7 (`cor_low_deg_lpn`)
-/
import RMCompactHE.Prelim
import Mathlib.Data.Nat.Log

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## Helper Distribution Lemmas -/

lemma expect_ite_eq_pmf {α : Type*} (d : FinDist α) (a₀ : α)
    (inst : ∀ a : α, Decidable (a = a₀)) :
    d.expect (fun a => @ite ℝ (a = a₀) (inst a) 1 0) = d.pmf a₀ := by
  rw [← FinDist.prob_eq_pmf d a₀, FinDist.prob]
  refine FinDist.expect_congr d fun a _ => ?_
  by_cases h : a = a₀
  · rw [@if_pos _ (inst a) h, @if_pos _ _ h]
  · rw [@if_neg _ (inst a) h, @if_neg _ _ h]

lemma expect_prod_swap {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) (g : α × β → ℝ) :
    (d₁.prod d₂).expect g = d₂.expect (fun b => d₁.expect (fun a => g (a, b))) := by
  rw [FinDist.expect_prod]
  unfold FinDist.expect Finsupp.sum
  dsimp only
  simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (d₁.pmf _) (d₂.pmf _), mul_assoc]
  rw [Finset.sum_comm]

lemma pmf_prod_eq {α β : Type*}
    (d₁ : FinDist α) (d₂ : FinDist β) (a : α) (b : β) :
    (d₁.prod d₂).pmf (a, b) = d₁.pmf a * d₂.pmf b := by
  classical
  rw [← FinDist.prob_eq_pmf, FinDist.prob, FinDist.expect_prod]
  have h1 : ∀ a', d₂.expect (fun b' =>
      @ite ℝ ((a', b') = (a, b)) (Classical.propDecidable _) 1 0) =
      d₂.pmf b * (if a' = a then (1 : ℝ) else 0) := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      rw [if_pos rfl, mul_one]
      refine (FinDist.expect_congr d₂ fun b' _ => ?_).trans
        (expect_ite_eq_pmf d₂ b (fun _ => Classical.propDecidable _))
      by_cases hb : b' = b
      · subst hb; simp
      · have hne : (a', b') ≠ (a', b) := fun h => hb (Prod.mk.inj h).2
        rw [if_neg hne, if_neg hb]
    · rw [if_neg ha, mul_zero]
      refine (FinDist.expect_congr d₂ fun b' _ => ?_).trans (FinDist.expect_const d₂ 0)
      have hne : (a', b') ≠ (a, b) := fun h => ha (Prod.mk.inj h).1
      exact if_neg hne
  rw [FinDist.expect_congr d₁ (fun a' _ => h1 a'), FinDist.expect_smul,
    expect_ite_eq_pmf d₁ a _, mul_comm]

lemma pmf_prod_eq' {α β : Type*}
    (d₁ : FinDist α) (d₂ : FinDist β) (p : α × β) :
    (d₁.prod d₂).pmf p = d₁.pmf p.1 * d₂.pmf p.2 :=
  pmf_prod_eq d₁ d₂ p.1 p.2

lemma piFintype_map {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [DecidableEq β]
    (d : FinDist α) (f : α → β) :
    FinDist.piFintype (fun _ : ι => d.map f) =
      (FinDist.piFintype fun _ : ι => d).map (fun cols i => f (cols i)) := by
  ext w
  rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
  simp_rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype, Finset.sum_filter]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun cols _ => ?_
  by_cases hw : (fun i => f (cols i)) = w
  · rw [if_pos hw]
    exact Finset.prod_congr rfl fun i _ => if_pos (congrFun hw i)
  · rw [if_neg hw]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

/-! ## Section 4.1: Product Reed–Muller LPN and Quasi-Polynomial Assumption (Def 4.1, Asm 4.2) -/

/-- Marginal Bernoulli error rate `p(h_mask, L_sum) = (1 - (1 - 2^{1 - h_mask})^{L_sum}) / 2`
from Equation `(eq:marginal-p)`. -/
def ermRate (h_mask L_sum : ℕ) : ℝ :=
  (1 - (1 - 2 * ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum) / 2

lemma ermRate_eq_zpow {h_mask : ℕ} (L_sum : ℕ) :
    ermRate h_mask L_sum = (1 - (1 - (2 : ℝ) ^ (1 - (h_mask : ℤ))) ^ L_sum) / 2 := by
  unfold ermRate
  congr 3
  rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]

lemma ermRate_nonneg {h_mask : ℕ} (hh : 1 ≤ h_mask) (L_sum : ℕ) :
    0 ≤ ermRate h_mask L_sum := by
  unfold ermRate
  have hpow_le : (1 / 2 : ℝ) ^ h_mask ≤ 1 / 2 := by
    calc
      (1 / 2 : ℝ) ^ h_mask ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
      _ = 1 / 2 := pow_one _
  have hbase0 : 0 ≤ 1 - 2 * ((1 / 2 : ℝ) ^ h_mask) := by linarith
  have hbase1 : 1 - 2 * ((1 / 2 : ℝ) ^ h_mask) ≤ 1 := by
    have : (0 : ℝ) ≤ 2 * ((1 / 2 : ℝ) ^ h_mask) := by positivity
    linarith
  have hL : (1 - 2 * ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum ≤ 1 :=
    pow_le_one₀ hbase0 hbase1
  linarith

lemma ermRate_lt_half {h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ) :
    ermRate h_mask L_sum < 1 / 2 := by
  unfold ermRate
  have hpow_lt : (1 / 2 : ℝ) ^ h_mask ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
  have hbase_pos : 0 < 1 - 2 * ((1 / 2 : ℝ) ^ h_mask) := by norm_num at hpow_lt; linarith
  have hL_pos : 0 < (1 - 2 * ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum := pow_pos hbase_pos L_sum
  linarith

lemma ermRate_le_one {h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ) :
    ermRate h_mask L_sum ≤ 1 :=
  (ermRate_lt_half hh L_sum).le.trans (by norm_num)

/-- Build `E = ∑_{ν=1}^{L_sum} ∏_{τ=1}^{h_mask} Q_{ν, τ} ∈ RM(h_mask * dStar, m)`
from factors `Q : Fin L_sum × Fin h_mask → RM dStar m`. -/
def ermPolyFromFactors {dStar m h_mask L_sum : ℕ}
    (Q : Fin L_sum × Fin h_mask → RM dStar m) : RM (h_mask * dStar) m :=
  ⟨∑ ν : Fin L_sum, ∏ τ : Fin h_mask, (Q (ν, τ)).1, by
    refine BoolPoly.isDegLe_finset_sum _ _ fun ν _ => ?_
    have hprod := BoolPoly.isDegLe_finset_prod (Finset.univ : Finset (Fin h_mask))
      (fun _ => dStar) (fun τ => (Q (ν, τ)).1) (fun τ _ => (Q (ν, τ)).2)
    simpa using hprod⟩

/-- **Definition 4.1(1) (Product Reed–Muller Noise Distribution `ℰ_RM`, `def:prm`).** -/
def ERM (dStar m h_mask L_sum : ℕ) : FinDist (RM (h_mask * dStar) m) :=
  (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).map ermPolyFromFactors

/-- Product of `h_mask` independent uniform bits over `𝔽₂` has character expectation
`1 - 2 · (1/2)^{h_mask}`. -/
lemma expect_charF2_prod_unifBits (h_mask : ℕ) :
    (FinDist.unifType (Fin h_mask → F2)).expect (fun v => charF2 (∏ τ : Fin h_mask, v τ)) =
      1 - 2 * ((1 / 2 : ℝ) ^ h_mask) := by
  rw [FinDist.expect_fintype]
  simp only [FinDist.pmf_unifType, Fintype.card_pi, ZMod.card, Finset.prod_const,
    Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hsplit : ∀ v : Fin h_mask → F2,
      charF2 (∏ τ : Fin h_mask, v τ) = if v = onesVec h_mask then (-1 : ℝ) else 1 := by
    intro v
    by_cases hv : v = onesVec h_mask
    · rw [if_pos hv, hv]
      have hp1 : (∏ _τ : Fin h_mask, (1 : F2)) = 1 := Finset.prod_const_one
      change charF2 (∏ _τ : Fin h_mask, (1 : F2)) = -1
      rw [hp1, charF2_one]
    · rw [if_neg hv]
      have hex : ∃ τ : Fin h_mask, v τ = 0 := by
        by_contra hall
        apply hv; ext τ
        rcases f2_eq_zero_or_one (v τ) with h0 | h1
        · exact (hall ⟨τ, h0⟩).elim
        · exact h1
      obtain ⟨τ, hτ⟩ := hex
      have hp0 : (∏ τ' : Fin h_mask, v τ') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ τ) hτ
      rw [hp0, charF2_zero]
  simp_rw [hsplit]
  have hsum : (∑ v : Fin h_mask → F2, ((2 : ℝ) ^ h_mask)⁻¹ *
      (if v = onesVec h_mask then (-1 : ℝ) else 1)) =
      ((2 : ℝ) ^ h_mask)⁻¹ * ((2 : ℝ) ^ h_mask - 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have h1 : (∑ v : Fin h_mask → F2, (if v = onesVec h_mask then (-1 : ℝ) else 1)) =
        (∑ v : Fin h_mask → F2, ((1 : ℝ) + if v = onesVec h_mask then (-2 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = onesVec h_mask <;> norm_num [hv]
    rw [h1, Finset.sum_add_distrib]
    simp [Fintype.card_pi]
    ring
  rw [hsum]
  have h2ne : (2 : ℝ) ^ h_mask ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [one_div, inv_pow]
  field_simp [h2ne]

/-- **Definition 4.1(1) Marginal Theorem (`eq:marginal-p`).**
At every point `x ∈ 𝔽₂^m`, the evaluation `E(x)` of `E ← ℰ_RM(d*, m, h_mask, L_sum)` (`h_mask ≥ 2`)
is distributed identically to `Ber(p(h_mask, L_sum))`. -/
theorem erm_marginal_ber (dStar m : ℕ) {h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ)
    (x : Fin m → F2) :
    (ERM dStar m h_mask L_sum).map (fun E => E.1.eval x) =
      FinDist.ber (ermRate h_mask L_sum)
        (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum) := by
  apply FinDist.eq_ber_of_expect_charF2
  unfold ERM
  rw [FinDist.expect_map, FinDist.expect_map]
  let eCurry : (Fin L_sum × Fin h_mask → RM dStar m) ≃
      (Fin L_sum → Fin h_mask → RM dStar m) :=
    Equiv.curry (Fin L_sum) (Fin h_mask) (RM dStar m)
  have hbij := FinDist.map_bijective_unifType eCurry.symm eCurry.symm.bijective
  rw [← hbij, FinDist.expect_map, ← FinDist.piFintype_unifType]
  have hchar : ∀ F : Fin L_sum → Fin h_mask → RM dStar m,
      charF2 ((ermPolyFromFactors (eCurry.symm F)).1.eval x) =
        ∏ ν ∈ (Finset.univ : Finset (Fin L_sum)),
          charF2 (∏ τ : Fin h_mask, (F ν τ).1.eval x) := by
    intro F
    unfold ermPolyFromFactors
    dsimp [eCurry]
    rw [BoolPoly.eval_finset_sum]
    induction (Finset.univ : Finset (Fin L_sum)) using Finset.induction_on with
    | empty => simp [charF2_zero]
    | @insert ν s hν ih =>
        rw [Finset.sum_insert hν, Finset.prod_insert hν, charF2_add, ih,
          BoolPoly.eval_finset_prod]
        rfl
  have hexp_eq :
      (FinDist.piFintype fun _ : Fin L_sum => FinDist.unifType (Fin h_mask → RM dStar m)).expect
        (fun F => charF2 ((ermPolyFromFactors (eCurry.symm F)).1.eval x)) =
      (FinDist.piFintype fun _ : Fin L_sum => FinDist.unifType (Fin h_mask → RM dStar m)).expect
        (fun F => ∏ ν ∈ (Finset.univ : Finset (Fin L_sum)),
          charF2 (∏ τ : Fin h_mask, (F ν τ).1.eval x)) :=
    FinDist.expect_congr _ (fun F _ => hchar F)
  rw [hexp_eq, FinDist.expect_piFintype_prod
    (fun _ : Fin L_sum => FinDist.unifType (Fin h_mask → RM dStar m)) Finset.univ
    (fun _ row => charF2 (∏ τ : Fin h_mask, (row τ).1.eval x))]
  have hrow :
      (FinDist.unifType (Fin h_mask → RM dStar m)).expect
        (fun row => charF2 (∏ τ : Fin h_mask, (row τ).1.eval x)) =
      1 - 2 * ((1 / 2 : ℝ) ^ h_mask) := by
    have hmap_row :
        (FinDist.unifType (Fin h_mask → RM dStar m)).map (fun row τ => (row τ).1.eval x) =
          FinDist.unifType (Fin h_mask → F2) := by
      let rowHom : (Fin h_mask → RM dStar m) →+ (Fin h_mask → F2) :=
        { toFun := fun row τ => (row τ).1.eval x
          map_zero' := by ext τ; simp
          map_add' := fun _ _ => by ext τ; simp }
      have hsurj : Function.Surjective rowHom := by
        intro v
        refine ⟨fun τ => ⟨v τ • (1 : BoolPoly m),
          BoolPoly.isDegLe_smul (v τ) (BoolPoly.isDegLe_one dStar)⟩, ?_⟩
        ext τ; simp [rowHom]
      exact FinDist.map_surjective_addHom_unifType rowHom hsurj
    rw [← expect_charF2_prod_unifBits h_mask, ← hmap_row, FinDist.expect_map]
  simp_rw [hrow]
  simp [ermRate]; ring

/-- General multi-point independence lemma for `ℰ_RM`: if evaluation `RM(dStar, m) →+ (Idx → 𝔽₂)`
is surjective, then `(E(pt_j))_{j : Idx}` is distributed as `Ber(p)^{Idx}`. -/
lemma erm_surjective_eval_ber {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {dStar m h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ)
    (pt : Idx → (Fin m → F2))
    (hsurj : Function.Surjective (fun (Q : RM dStar m) (j : Idx) => Q.1.eval (pt j))) :
    (ERM dStar m h_mask L_sum).map (fun E (j : Idx) => E.1.eval (pt j)) =
      FinDist.piFintype (fun _ : Idx =>
        FinDist.ber (ermRate h_mask L_sum)
          (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)) := by
  let p := ermRate h_mask L_sum
  have hp0 : 0 ≤ p := ermRate_nonneg (by omega) L_sum
  have hp1 : p ≤ 1 := ermRate_le_one hh L_sum
  let evAllHom : (Fin L_sum × Fin h_mask → RM dStar m) →+
      (Idx → (Fin L_sum × Fin h_mask → F2)) :=
    { toFun := fun Q j p_idx => (Q p_idx).1.eval (pt j)
      map_zero' := by ext j p_idx; simp
      map_add' := fun _ _ => by ext j p_idx; simp }
  have hsurj_all : Function.Surjective evAllHom := by
    intro target
    refine ⟨fun p_idx => Classical.choose (hsurj (fun j => target j p_idx)), ?_⟩
    ext j p_idx
    exact congrFun (Classical.choose_spec (hsurj (fun j' => target j' p_idx))) j
  let combineBit : (Fin L_sum × Fin h_mask → F2) → F2 :=
    fun q => ∑ ν : Fin L_sum, ∏ τ : Fin h_mask, q (ν, τ)
  have hcomp_eq :
      (ERM dStar m h_mask L_sum).map (fun E (j : Idx) => E.1.eval (pt j)) =
      ((FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).map evAllHom).map
        (fun T (j : Idx) => combineBit (T j)) := by
    unfold ERM
    ext w
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob_map,
      FinDist.prob_map, FinDist.prob_map]
    unfold FinDist.prob
    refine FinDist.expect_congr _ fun Q _ => ?_
    have hval : (fun j : Idx => (ermPolyFromFactors Q).1.eval (pt j)) =
        (fun j : Idx => combineBit (evAllHom Q j)) := by
      ext j; simp [ermPolyFromFactors, combineBit, evAllHom]
    by_cases hw : (fun j : Idx => combineBit (evAllHom Q j)) = w
    · have hw' : (fun j : Idx => (ermPolyFromFactors Q).1.eval (pt j)) = w := hval.trans hw
      rw [if_pos hw', if_pos hw]
    · have hw' : (fun j : Idx => (ermPolyFromFactors Q).1.eval (pt j)) ≠ w :=
        fun h => hw (hval.symm.trans h)
      rw [if_neg hw', if_neg hw]
  rw [hcomp_eq, FinDist.map_surjective_addHom_unifType evAllHom hsurj_all,
    ← FinDist.piFintype_unifType]
  have hsingle_ber :
      (FinDist.unifType (Fin L_sum × Fin h_mask → F2)).map combineBit =
        FinDist.ber p hp0 hp1 := by
    have h0 := erm_marginal_ber 0 0 hh L_sum Fin.elim0
    rw [← h0]
    unfold ERM
    let e0 : RM 0 0 ≃ F2 :=
      { toFun := fun Q => Q.1.eval Fin.elim0
        invFun := fun b => ⟨b • (1 : BoolPoly 0), BoolPoly.isDegLe_smul b (BoolPoly.isDegLe_one 0)⟩
        left_inv := fun Q => by
          apply Subtype.ext; ext I
          rw [Finset.eq_empty_of_isEmpty I]
          dsimp only [BoolPoly.eval]
          rw [Finset.sum_eq_single (∅ : Finset (Fin 0))]
          · simp
          · intro J _ hne; exact (hne (Finset.eq_empty_of_isEmpty J)).elim
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        right_inv := fun b => by simp }
    let eAll : (Fin L_sum × Fin h_mask → RM 0 0) ≃ (Fin L_sum × Fin h_mask → F2) :=
      Equiv.arrowCongr (Equiv.refl _) e0
    rw [← FinDist.map_bijective_unifType eAll eAll.bijective]
    ext b
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob_map,
      FinDist.prob_map, FinDist.prob_map]
    unfold FinDist.prob
    refine FinDist.expect_congr _ fun Q _ => ?_
    have hev : combineBit (eAll Q) = (ermPolyFromFactors Q).1.eval Fin.elim0 := by
      simp [combineBit, eAll, e0, ermPolyFromFactors]
    by_cases hb : (ermPolyFromFactors Q).1.eval Fin.elim0 = b
    · rw [if_pos (hev.trans hb), if_pos hb]
    · rw [if_neg (fun h => hb (hev.symm.trans h)), if_neg hb]
  rw [← hsingle_ber, piFintype_map]

/-- Dual-RM `(2^{d*+1} - 1)`-wise Bernoulli independence of `ℰ_RM` evaluations. -/
lemma erm_dual_indep_ber {dStar m h_mask L_sum t : ℕ} (hh : 2 ≤ h_mask)
    (pts : Fin t → (Fin m → F2)) (hinj : Function.Injective pts) (ht : t ≤ 2 ^ (dStar + 1) - 1) :
    (ERM dStar m h_mask L_sum).map (fun E r => E.1.eval (pts r)) =
      FinDist.berVec t (ermRate h_mask L_sum)
        (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum) :=
  erm_surjective_eval_ber hh L_sum pts (rm_dual_eval_surjective pts hinj ht)

/-- Coefficient-matrix type `𝔽₂^{M(D, m) × r}` represented over the degree-`≤ D` monomial index set. -/
abbrev CoeffMat (D m r : ℕ) :=
  Matrix {I : Finset (Fin m) // I.card ≤ D} (Fin r) F2

/-- Pack a tuple `P : Fin r → RM D m` into its ANF coefficient matrix `Coeff(P)`. -/
def coeffMatrix {D m r : ℕ} (P : Fin r → RM D m) : CoeffMat D m r :=
  fun I j => (P j).1.coeff I.1

lemma coeffMatrix_bijective (D m r : ℕ) :
    Function.Bijective (@coeffMatrix D m r) := by
  refine ⟨?_, ?_⟩
  · intro P₁ P₂ h
    ext j k
    by_cases hk : k.card ≤ D
    · exact congrFun (congrFun h ⟨k, hk⟩) j
    · rw [(P₁ j).2 k (Nat.lt_of_not_le hk), (P₂ j).2 k (Nat.lt_of_not_le hk)]
  · intro M
    refine ⟨fun j => (rmCoeffEquiv D m).symm (fun I => M I j), ?_⟩
    ext I j
    change (rmCoeffEquiv D m ((rmCoeffEquiv D m).symm (fun K => M K j))) I = M I j
    simp

/-- Canonical bit-vector encoding of `CoeffMat D m r` (`|{I ⊆ [m] : |I| ≤ D}| * r` bits). -/
noncomputable instance instBitEncodingCoeffMat (D m r : ℕ) : BitEncoding (CoeffMat D m r) :=
  let M_card := Fintype.card {I : Finset (Fin m) // I.card ≤ D}
  let eRow : {I : Finset (Fin m) // I.card ≤ D} ≃ Fin M_card := Fintype.equivFin _
  let eMat : CoeffMat D m r ≃ Matrix (Fin M_card) (Fin r) F2 :=
    Equiv.arrowCongr eRow (Equiv.refl (Fin r → F2))
  { bitLen := M_card * r
    equiv := eMat.trans (instBitEncodingMatrix M_card r).equiv }

lemma instBitEncodingCoeffMat_equiv_add (D m r : ℕ) (X Y : CoeffMat D m r)
    (k : Fin (instBitEncodingCoeffMat D m r).bitLen) :
    (instBitEncodingCoeffMat D m r).equiv (X + Y) k =
      (instBitEncodingCoeffMat D m r).equiv X k + (instBitEncodingCoeffMat D m r).equiv Y k :=
  rfl

lemma IsSingleWireMap.addConstCoeffMat (D m r : ℕ) (C₀ : CoeffMat D m r) :
    IsSingleWireMap (instBitEncodingCoeffMat D m r) (instBitEncodingCoeffMat D m r)
      (fun X => X + C₀) := by
  let be := instBitEncodingCoeffMat D m r
  intro k
  refine Or.inr ⟨be.equiv C₀ k, k, fun v => ?_⟩
  change be.equiv (be.equiv.symm v + C₀) k = be.equiv C₀ k + v k
  rw [instBitEncodingCoeffMat_equiv_add, Equiv.apply_symm_apply, add_comm]

/-- Typeclass witnessing that `be : BitEncoding α` is `𝔽₂`-linear (`equiv 0 = 0` and
`equiv (x + y) = equiv x + equiv y`). -/
class LinearBitEncoding (α : Type) [AddZeroClass α] [be : BitEncoding α] : Prop where
  equiv_zero : be.equiv 0 = 0
  equiv_add : ∀ x y : α, be.equiv (x + y) = be.equiv x + be.equiv y

lemma LinearBitEncoding.equiv_symm_zero {α : Type} [AddZeroClass α] [be : BitEncoding α]
    [hlin : LinearBitEncoding α] : be.equiv.symm 0 = (0 : α) := by
  apply be.equiv.injective
  rw [Equiv.apply_symm_apply, hlin.equiv_zero]

lemma LinearBitEncoding.equiv_symm_add {α : Type} [AddZeroClass α] [be : BitEncoding α]
    [hlin : LinearBitEncoding α] (u v : Fin be.bitLen → F2) :
    be.equiv.symm (u + v) = be.equiv.symm u + be.equiv.symm v := by
  apply be.equiv.injective
  rw [Equiv.apply_symm_apply, hlin.equiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

instance instLinearBitEncodingFinVec (m : ℕ) : LinearBitEncoding (Fin m → F2) where
  equiv_zero := rfl
  equiv_add _ _ := rfl

instance instLinearBitEncodingMatrix (r c : ℕ) : LinearBitEncoding (Matrix (Fin r) (Fin c) F2) where
  equiv_zero := rfl
  equiv_add _ _ := rfl

instance instLinearBitEncodingCoeffMat (D m r : ℕ) : LinearBitEncoding (CoeffMat D m r) where
  equiv_zero := rfl
  equiv_add _ _ := rfl

instance instLinearBitEncodingProd {α β : Type} [AddZeroClass α] [AddZeroClass β]
    [ba : BitEncoding α] [bb : BitEncoding β]
    [la : LinearBitEncoding α] [lb : LinearBitEncoding β] :
    LinearBitEncoding (α × β) where
  equiv_zero := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · change Fin.append (ba.equiv 0) (bb.equiv 0) (Fin.castAdd bb.bitLen i) = 0
      rw [Fin.append_left, la.equiv_zero]; rfl
    · change Fin.append (ba.equiv 0) (bb.equiv 0) (Fin.natAdd ba.bitLen j) = 0
      rw [Fin.append_right, lb.equiv_zero]; rfl
  equiv_add x y := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · change Fin.append (ba.equiv (x.1 + y.1)) (bb.equiv (x.2 + y.2)) (Fin.castAdd bb.bitLen i) =
        Fin.append (ba.equiv x.1) (bb.equiv x.2) (Fin.castAdd bb.bitLen i) +
        Fin.append (ba.equiv y.1) (bb.equiv y.2) (Fin.castAdd bb.bitLen i)
      rw [Fin.append_left, Fin.append_left, Fin.append_left, la.equiv_add]; rfl
    · change Fin.append (ba.equiv (x.1 + y.1)) (bb.equiv (x.2 + y.2)) (Fin.natAdd ba.bitLen j) =
        Fin.append (ba.equiv x.1) (bb.equiv x.2) (Fin.natAdd ba.bitLen j) +
        Fin.append (ba.equiv y.1) (bb.equiv y.2) (Fin.natAdd ba.bitLen j)
      rw [Fin.append_right, Fin.append_right, Fin.append_right, lb.equiv_add]; rfl

private lemma piFinVecEquiv_zero : ∀ {c : ℕ} (w : Fin c → ℕ),
    piFinVecEquiv w 0 = 0
  | 0, _ => by ext k; exact Fin.elim0 (Fin.cast (by simp) k)
  | c + 1, w => by
      ext k
      obtain ⟨ι₀, r₀, hr₀⟩ := piFinVecEquiv_apply_exists w k
      rw [hr₀]; rfl

private lemma piFinVecEquiv_add : ∀ {c : ℕ} (w : Fin c → ℕ)
    (f₁ f₂ : ∀ ι : Fin c, Fin (w ι) → F2),
    piFinVecEquiv w (f₁ + f₂) = piFinVecEquiv w f₁ + piFinVecEquiv w f₂
  | 0, _, _, _ => by ext k; exact Fin.elim0 (Fin.cast (by simp) k)
  | c + 1, w, f₁, f₂ => by
      ext k
      obtain ⟨ι₀, r₀, hr₀⟩ := piFinVecEquiv_apply_exists w k
      change piFinVecEquiv w (f₁ + f₂) k = piFinVecEquiv w f₁ k + piFinVecEquiv w f₂ k
      rw [hr₀, hr₀, hr₀]; rfl

instance instLinearBitEncodingPiProd {c : ℕ} {α γ : Fin c → Type}
    [∀ ι, AddZeroClass (α ι)] [∀ ι, AddZeroClass (γ ι)]
    [ba : ∀ ι, BitEncoding (α ι)] [bg : ∀ ι, BitEncoding (γ ι)]
    [la : ∀ ι, LinearBitEncoding (α ι)] [lg : ∀ ι, LinearBitEncoding (γ ι)] :
    LinearBitEncoding (∀ ι : Fin c, α ι × γ ι) where
  equiv_zero := by
    let w := fun ι : Fin c => (ba ι).bitLen + (bg ι).bitLen
    change piFinVecEquiv w (fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv 0) = 0
    have h0 : (fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv (0 : α ι × γ ι)) = 0 := by
      funext ι; exact (@instLinearBitEncodingProd (α ι) (γ ι) _ _ (ba ι) (bg ι) (la ι) (lg ι)).equiv_zero
    rw [h0]; exact piFinVecEquiv_zero w
  equiv_add x y := by
    let w := fun ι : Fin c => (ba ι).bitLen + (bg ι).bitLen
    change piFinVecEquiv w (fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv (x ι + y ι)) = _
    have hadd : (fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv (x ι + y ι)) =
        (fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv (x ι)) +
        (fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv (y ι)) := by
      funext ι; exact (@instLinearBitEncodingProd (α ι) (γ ι) _ _ (ba ι) (bg ι) (la ι) (lg ι)).equiv_add (x ι) (y ι)
    rw [hadd]; exact piFinVecEquiv_add w _ _

/-- Any randomized simulator `sim ω x = linMap ω x + constMap ω` between `[LinearBitEncoding]`
spaces with `linMap ω 0 = 0`, `linMap ω (x + y) = linMap ω x + linMap ω y`, `1 ≤ T_ovhd`, and
`beα.bitLen ≤ T_ovhd` induces an `IsAffineBitKernel`. -/
lemma isAffineBitKernel_of_affineMap {α β Ω : Type}
    [AddZeroClass α] [AddZeroClass β]
    [beα : BitEncoding α] [beβ : BitEncoding β]
    [la : LinearBitEncoding α] [lb : LinearBitEncoding β]
    (dCoins : FinDist Ω) (linMap : Ω → α → β) (constMap : Ω → β)
    {T_ovhd : ℕ} (hT : 1 ≤ T_ovhd) (hw : beα.bitLen ≤ T_ovhd)
    (hzero : ∀ ω : Ω, linMap ω 0 = 0)
    (hadd : ∀ (ω : Ω) (x y : α), linMap ω (x + y) = linMap ω x + linMap ω y) :
    IsAffineBitKernel beα beβ (fun x => dCoins.map (fun ω => linMap ω x + constMap ω)) T_ovhd := by
  refine isAffineBitKernel_of_bitLen_le beα beβ dCoins (fun ω x => linMap ω x + constMap ω) hT hw ?_
  intro ω j u v
  have hshift : ∀ z : α,
      beβ.equiv (linMap ω z + constMap ω) j + beβ.equiv (linMap ω 0 + constMap ω) j =
        beβ.equiv (linMap ω z) j := by
    intro z
    have h1 := congrFun (lb.equiv_add (linMap ω z) (constMap ω)) j
    have h2 := congrFun (lb.equiv_add (linMap ω 0) (constMap ω)) j
    have h0 := congrFun lb.equiv_zero j
    dsimp at h1 h2 h0
    rw [h1, h2, hzero ω, h0, zero_add, add_assoc, f2_add_self, add_zero]
  rw [la.equiv_symm_zero, hshift (beα.equiv.symm (u + v)), hshift (beα.equiv.symm u),
    hshift (beα.equiv.symm v), la.equiv_symm_add, hadd]
  exact congrFun (lb.equiv_add _ _) j

/-- **Definition 4.1(2) (Search Product Reed–Muller LPN `PRM-LPN`, `def:prm`).** -/
def SPRMLPN (n : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ)
    (s : Fin n → F2) :
    FinDist (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n ×
      ({I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)) :=
  FinDist.piFintype fun ι : Fin c =>
    (FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).bind fun U =>
      (ERM dStar (mVec ι) h_mask L_sum).map fun E =>
        (coeffMatrix U, fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1)

/-- **Definition 4.1(3) (Real `k`-Column Decisional `DPRM-LPN`, `def:prm`).**
Samples `U_ι ← Unif(RM(D*, m_ι)^n)` across `ι ∈ [c]`, and independently for each column `j ∈ [k]`
samples secret column `s'_j ← Unif(𝔽₂^n)` (forming `S' ← Unif(𝔽₂^{n × k})`) and noise
`E_{ι, j} ← ℰ_RM(d*, m_ι, h_mask, L_sum)`, outputting `(Coeff(U_ι), Coeff(U_ι) S' + Coeff(E_ι))`. -/
def DPRMLPNReal (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ) :
    FinDist (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) :=
  (FinDist.piFintype fun ι : Fin c =>
    FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).bind fun U =>
    (FinDist.piFintype fun _ : Fin k =>
      (FinDist.unifType (Fin n → F2)).prod
      (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map fun cols =>
      fun ι =>
        (coeffMatrix (U ι),
         fun I j => (coeffMatrix (U ι)).mulVec (cols j).1 I + ((cols j).2 ι).1.coeff I.1)

/-- **Definition 4.1(3) (Uniform `k`-Column Challenge for `DPRM-LPN`, `def:prm`).** -/
def DPRMLPNUnif (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask : ℕ) :
    FinDist (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) :=
  FinDist.unifType _

/-- Standard summand count `L_sum(a) = ⌈a^3 / 4⌉`. -/
def prmLSum (a : ℕ) : ℕ :=
  (a ^ 3 + 3) / 4

/-- Standard product arity `h_mask(a) = ⌈log₂ L_sum(a)⌉ + 3`. -/
def prmHMask (a : ℕ) : ℕ :=
  Nat.clog 2 (prmLSum a) + 3

/-- Integer quasi-polynomial hardness exponent `⌊Λ(2^a, d*)⌋ = min(L_sum · d*, ⌊2^a / a⌋)`. -/
def prmLambda (a dStar : ℕ) : ℕ :=
  min (prmLSum a * dStar) ((2 ^ a) / a)

/-- Exact real-valued quasi-polynomial hardness exponent `Λ(2^a, d*) = min(L_sum · d*, 2^a / a)`
matching Assumption 4.2 (`hardness.tex`). -/
def prmLambdaReal (a dStar : ℕ) : ℝ :=
  min ((prmLSum a * dStar : ℕ) : ℝ) (((2 ^ a : ℕ) : ℝ) / (a : ℝ))

lemma prmLambda_le_prmLambdaReal (a dStar : ℕ) :
    (prmLambda a dStar : ℝ) ≤ prmLambdaReal a dStar := by
  unfold prmLambda prmLambdaReal
  rw [Nat.cast_min]
  exact min_le_min_left _ (Nat.cast_div_le (m := 2 ^ a) (n := a))

/-- **Assumption 4.2 (Quasi-Polynomial Decisional PRM-LPN, `asm:prm`).** -/
def QuasiPolyPRMLPNAssumption (𝓜 : CompModel) : Prop :=
  ∀ C_m : ℕ, 1 ≤ C_m →
    ∃ (η : ℝ) (n_min : ℕ), 0 < η ∧ 1 ≤ n_min ∧
      ∀ (a dStar c : ℕ),
        n_min ≤ 2 ^ a →
        Even dStar → 4 ≤ dStar → dStar ≤ a →
        (c = 1 ∨ c = 2) →
        ∀ (mVec : Fin c → ℕ),
          (∀ ι : Fin c, 2 ^ a + prmHMask a * dStar ≤ mVec ι ∧ mVec ι ≤ (2 ^ a) ^ C_m) →
          ∀ D : FinDist.Distinguisher
              (∀ ι : Fin c,
                CoeffMat (prmHMask a * dStar) (mVec ι) (2 ^ a) ×
                CoeffMat (prmHMask a * dStar) (mVec ι) (2 ^ a)),
            𝓜.Admissible D →
            FinDist.adv
              (DPRMLPNReal (2 ^ a) (2 ^ a) mVec dStar (prmHMask a) (prmLSum a))
              (DPRMLPNUnif (2 ^ a) (2 ^ a) mVec dStar (prmHMask a)) D.acc ≤
              ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a dStar)

/-! ## Section 4.2: Hamming-Ball Information Sets and Statistical Injectivity (Lemma 4.3) -/

/-- Embed `𝔽₂^{m_sub}` into `𝔽₂^m` as `{𝟎_{m - m_sub}} × 𝔽₂^{m_sub}` (`m_sub ≤ m`). -/
def embedLastVec {m_sub m : ℕ} (_hsub : m_sub ≤ m) (ρ : Fin m_sub → F2) : Fin m → F2 :=
  fun i => if h : m - m_sub ≤ i.1 then
    ρ ⟨i.1 - (m - m_sub), by omega⟩
  else 0

/-- Embed `Fin m_sub ↪ Fin m` onto the last `m_sub` coordinates. -/
def embedLastIdx {m_sub m : ℕ} (hsub : m_sub ≤ m) : Fin m_sub ↪ Fin m where
  toFun i := ⟨(m - m_sub) + i.1, by omega⟩
  inj' i₁ i₂ h := by ext; have := Fin.mk.inj h; omega

@[simp]
lemma embedLastIdx_val {m_sub m : ℕ} (hsub : m_sub ≤ m) (j : Fin m_sub) :
    (embedLastIdx hsub j).1 = (m - m_sub) + j.1 := rfl

lemma embedLastVec_apply_embedLastIdx {m_sub m : ℕ} (hsub : m_sub ≤ m)
    (ρ : Fin m_sub → F2) (j : Fin m_sub) :
    embedLastVec hsub ρ (embedLastIdx hsub j) = ρ j := by
  unfold embedLastVec
  have hge : m - m_sub ≤ (embedLastIdx hsub j).1 := by simp
  rw [dif_pos hge]
  congr 1
  ext; simp

lemma eval_embedLastVec {m_sub m : ℕ} (hsub : m_sub ≤ m)
    (f : BoolPoly m) (ρ : Fin m_sub → F2) :
    f.eval (embedLastVec hsub ρ) = (restrictPoly (embedLastIdx hsub) f).eval ρ := by
  unfold BoolPoly.eval restrictPoly
  dsimp
  let img := (Finset.univ : Finset (Finset (Fin m_sub))).image
    (fun I => I.map (embedLastIdx hsub))
  rw [← Finset.sum_subset (s₁ := img) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun I _ => ?_
      congr 1
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact embedLastVec_apply_embedLastIdx hsub ρ j
    · intro I₁ _ I₂ _ hEq
      ext j
      have := Finset.ext_iff.mp hEq (embedLastIdx hsub j)
      simpa using this
  · intro S _ hnot
    have hex : ∃ i ∈ S, i.1 < m - m_sub := by
      by_contra hall
      apply hnot
      rw [Finset.mem_image]
      let I : Finset (Fin m_sub) := Finset.univ.filter
        (fun j : Fin m_sub => embedLastIdx hsub j ∈ S)
      refine ⟨I, Finset.mem_univ I, ?_⟩
      ext i
      simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hjS, rfl⟩; exact hjS
      · intro hiS
        have hge : m - m_sub ≤ i.1 := by
          by_contra hlt; exact hall ⟨i, hiS, Nat.lt_of_not_le hlt⟩
        refine ⟨⟨i.1 - (m - m_sub), by omega⟩, ?_, ?_⟩
        · convert hiS; ext; simp; omega
        · ext; simp; omega
    obtain ⟨i, hiS, hilt⟩ := hex
    have h0 : embedLastVec hsub ρ i = 0 := by
      unfold embedLastVec; rw [dif_neg (Nat.not_le_of_gt hilt)]
    rw [Finset.prod_eq_zero hiS h0, mul_zero]

/-- Hamming-ball evaluation matrix `G_{𝒳_{≤ d*}}` with entries `(G)_{I, J} = (𝟏_J)^I`. -/
def hammingBallMat (dStar m_sub : ℕ) :
    Matrix {I : Finset (Fin m_sub) // I.card ≤ dStar}
           {J : Finset (Fin m_sub) // J.card ≤ dStar} F2 :=
  fun I J => ∏ i ∈ I.1, indVec J.1 i

lemma hammingBallMat_diag (dStar m_sub : ℕ)
    (I : {I : Finset (Fin m_sub) // I.card ≤ dStar}) :
    hammingBallMat dStar m_sub I I = 1 := by
  unfold hammingBallMat
  rw [BoolPoly.prod_indVec_eq, if_pos (Finset.Subset.refl _)]

lemma hammingBallMat_zero_of_not_subset (dStar m_sub : ℕ)
    {I J : {I : Finset (Fin m_sub) // I.card ≤ dStar}} (h : ¬ (I.1 ⊆ J.1)) :
    hammingBallMat dStar m_sub I J = 0 := by
  unfold hammingBallMat
  rw [BoolPoly.prod_indVec_eq, if_neg h]

/-- Over `𝔽₂`, `hammingBallMat` is self-inverse (`G * G = I`) by Möbius orthogonality. -/
theorem hammingBallMat_mul_self (dStar m_sub : ℕ) :
    hammingBallMat dStar m_sub * hammingBallMat dStar m_sub = 1 := by
  ext I K
  simp only [Matrix.mul_apply, hammingBallMat, BoolPoly.prod_indVec_eq, Matrix.one_apply]
  by_cases hIK : I.1 ⊆ K.1
  · have hrew :
        (∑ J : {J : Finset (Fin m_sub) // J.card ≤ dStar},
          (if I.1 ⊆ J.1 then (1 : F2) else 0) * (if J.1 ⊆ K.1 then 1 else 0)) =
        ∑ _J ∈ K.1.powerset.filter (fun J => I.1 ⊆ J), (1 : F2) := by
      let emb : {J // J ∈ K.1.powerset.filter (fun J => I.1 ⊆ J)} ↪
          {J : Finset (Fin m_sub) // J.card ≤ dStar} :=
        ⟨fun J => ⟨J.1, (Finset.card_le_card (Finset.mem_powerset.mp
            (Finset.mem_filter.mp J.2).1)).trans K.2⟩,
         fun J₁ J₂ h => Subtype.ext (Subtype.mk.inj h)⟩
      rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
      · rw [Finset.sum_map, ← Finset.sum_attach (K.1.powerset.filter (fun J => I.1 ⊆ J))]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hJK : J.1 ⊆ K.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp J.2).1
        have hIJ : I.1 ⊆ J.1 := (Finset.mem_filter.mp J.2).2
        have hJK' : emb J ≤ K := hJK
        have hIJ' : I ≤ emb J := hIJ
        simp [hIJ', hJK']
      · intro J _ hnot
        by_cases hboth : I.1 ⊆ J.1 ∧ J.1 ⊆ K.1
        · exfalso; apply hnot
          rw [Finset.mem_map]
          exact ⟨⟨J.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hboth.2, hboth.1⟩⟩,
            Finset.mem_univ _, rfl⟩
        · by_cases h1 : I.1 ⊆ J.1
          · have h2 : ¬ J.1 ⊆ K.1 := fun h2 => hboth ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
    rw [hrew]
    have hmoeb : (BoolPoly.ofEval (BoolPoly.eval (BoolPoly.monom I.1))).coeff K.1 =
        (BoolPoly.monom I.1).coeff K.1 := by
      rw [BoolPoly.ofEval_eval]
    unfold BoolPoly.ofEval at hmoeb
    have hev_mon : ∀ J : Finset (Fin m_sub),
        (BoolPoly.monom I.1).eval (indVec J) = if I.1 ⊆ J then (1 : F2) else 0 := by
      intro J
      rw [BoolPoly.eval_monom, BoolPoly.prod_indVec_eq]
    simp_rw [hev_mon] at hmoeb
    dsimp [BoolPoly.monom] at hmoeb
    rw [← Finset.sum_filter] at hmoeb
    by_cases hEq : I = K
    · subst hEq; simpa using hmoeb
    · have hne' : K.1 ≠ I.1 := fun h => hEq (Subtype.ext h.symm)
      simpa [hEq, hne'] using hmoeb
  · have hneIK : I ≠ K := fun h => hIK (by rw [h])
    rw [if_neg hneIK]
    refine Finset.sum_eq_zero fun J _ => ?_
    by_cases hIJ : I.1 ⊆ J.1
    · have hnotJK : ¬ J.1 ⊆ K.1 := fun hJK => hIK (hIJ.trans hJK)
      simp [hIJ, hnotJK]
    · simp [hIJ]

/-- Restriction of `RM(D, m)` onto `RM(dStar, m_sub)` (`dStar ≤ D`, `m_sub ≤ m`) is surjective. -/
lemma restrict_lowDeg_surjective {dStar D m_sub m : ℕ} (hd : dStar ≤ D) (hm : m_sub ≤ m) :
    Function.Surjective (fun Q : RM D m =>
      (⟨⟨fun I => if I.card ≤ dStar then (restrictPoly (embedLastIdx hm) Q.1).coeff I else 0⟩, by
        intro I hI; simp [Nat.not_le_of_gt hI]⟩ : RM dStar m_sub)) := by
  intro target
  let liftPoly : BoolPoly m :=
    ⟨fun S =>
      if _hS : ∀ i ∈ S, m - m_sub ≤ i.1 then
        let I : Finset (Fin m_sub) := Finset.univ.filter
          (fun j : Fin m_sub => embedLastIdx hm j ∈ S)
        target.1.coeff I
      else 0⟩
  have hlift_map : ∀ I : Finset (Fin m_sub),
      liftPoly.coeff (I.map (embedLastIdx hm)) = target.1.coeff I := by
    intro I
    have hall : ∀ i ∈ I.map (embedLastIdx hm), m - m_sub ≤ i.1 := by
      intro i hi
      rw [Finset.mem_map] at hi
      obtain ⟨j, _, rfl⟩ := hi
      simp
    dsimp only [liftPoly]
    rw [dif_pos hall]
    congr 1
    ext j; simp
  have hlift_deg : BoolPoly.IsDegLe D liftPoly := by
    intro S hS
    dsimp only [liftPoly]
    split_ifs with hall
    · let I : Finset (Fin m_sub) := Finset.univ.filter
        (fun j : Fin m_sub => embedLastIdx hm j ∈ S)
      have hmap : I.map (embedLastIdx hm) = S := by
        ext i
        simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, hEq⟩ => hEq ▸ hj, fun hiS => ?_⟩
        have hge := hall i hiS
        refine ⟨⟨i.1 - (m - m_sub), by omega⟩, ?_, ?_⟩
        · convert hiS; ext; simp; omega
        · ext; simp; omega
      have hIcard : S.card = I.card := by rw [← hmap, Finset.card_map]
      exact target.2 I (by omega)
    · rfl
  refine ⟨⟨liftPoly, hlift_deg⟩, ?_⟩
  ext I
  dsimp [restrictPoly]
  split_ifs with hle
  · exact hlift_map I
  · exact (target.2 I (Nat.lt_of_not_le hle)).symm

/-- Evaluation of `RM(D, m)` on the radius-`dStar` Hamming ball `𝒳_{≤ d*}` (`dStar ≤ D`, `m_sub ≤ m`)
is surjective onto `𝔽₂^{M(d*, m_sub)}`. -/
lemma hammingBall_eval_surjective {dStar D m_sub m : ℕ} (hd : dStar ≤ D) (hm : m_sub ≤ m) :
    Function.Surjective (fun (Q : RM D m) (J : {J : Finset (Fin m_sub) // J.card ≤ dStar}) =>
      Q.1.eval (embedLastVec hm (indVec J.1))) := by
  intro y
  let G := hammingBallMat dStar m_sub
  let c := G.transpose.mulVec y
  let target : RM dStar m_sub := (rmCoeffEquiv dStar m_sub).symm c
  obtain ⟨Q, hQ⟩ := restrict_lowDeg_surjective hd hm target
  refine ⟨Q, ?_⟩
  ext J
  dsimp only
  rw [eval_embedLastVec hm Q.1 (indVec J.1)]
  have hev : (restrictPoly (embedLastIdx hm) Q.1).eval (indVec J.1) =
      target.1.eval (indVec J.1) := by
    unfold BoolPoly.eval
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [BoolPoly.prod_indVec_eq]
    by_cases hsub : I ⊆ J.1
    · have hle : I.card ≤ dStar := (Finset.card_le_card hsub).trans J.2
      have hcoeff := congrFun (congrArg BoolPoly.coeff (congrArg Subtype.val hQ)) I
      dsimp at hcoeff
      rw [if_pos hle] at hcoeff
      rw [hcoeff]
    · simp [hsub]
  rw [hev]
  have htarget_ev : target.1.eval (indVec J.1) = (G.transpose.mulVec c) J := by
    unfold BoolPoly.eval Matrix.mulVec dotProduct
    let emb : {I : Finset (Fin m_sub) // I.card ≤ dStar} ↪ Finset (Fin m_sub) :=
      ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hcI : target.1.coeff I.1 = c I := by
        change rmCoeffEquiv dStar m_sub ((rmCoeffEquiv dStar m_sub).symm c) I = c I
        simp
      dsimp [emb, G, hammingBallMat]
      rw [hcI, mul_comm]
    · intro I _ hnot
      have hgt : dStar < I.card := by
        by_contra hle
        apply hnot
        rw [Finset.mem_map]
        exact ⟨⟨I, Nat.le_of_not_lt hle⟩, Finset.mem_univ _, rfl⟩
      simp [target.2 I hgt]
  rw [htarget_ev]
  have hG2 : G.transpose * G.transpose = 1 := by
    rw [← Matrix.transpose_mul, hammingBallMat_mul_self, Matrix.transpose_one]
  simp [c, Matrix.mulVec_mulVec, hG2]

/-- **Lemma 4.3 (Hamming-Ball Information Sets and Statistical Injectivity, `thm:triangular-lattice`).**
1. `G_{𝒳_{≤ d*}}` has unit diagonal, vanishes whenever `I` strictly follows `J` in any `(card, ·)`
   linear order, and satisfies `G² = I` over `𝔽₂` (invertible).
2. Under `E ← ℰ_RM(d*, m, h_mask, L_sum)`, `(E(𝟎, ρ))_{ρ ∈ 𝒳_{≤ d*}}` are `M(d*, m_sub)`
   mutually independent `Ber(p)` bits.
3. For every worst-case secret `s ∈ 𝔽₂^n` and every subset `𝒮 ⊆ 𝒳_{≤ d*}` of size `N_chk = |𝒮|`
   (`h_mask ≥ 2`), the statistical-injectivity failure probability is at most
   `2^n · exp(-(1 - 2p)² N_chk / 8)`. -/
private lemma lem_triangular_lattice_item1 (dStar m_sub : ℕ) :
    (∀ I, hammingBallMat dStar m_sub I I = 1) ∧
    (∀ I J, (J.1.card < I.1.card ∨ (J.1.card = I.1.card ∧ I ≠ J)) →
      hammingBallMat dStar m_sub I J = 0) ∧
    hammingBallMat dStar m_sub * hammingBallMat dStar m_sub = 1 := by
  refine ⟨hammingBallMat_diag dStar m_sub, ?_, hammingBallMat_mul_self dStar m_sub⟩
  intro I J hlt
  apply hammingBallMat_zero_of_not_subset
  intro hsubIJ
  rcases hlt with hcard | ⟨heq, hne⟩
  · exact Nat.not_le_of_gt hcard (Finset.card_le_card hsubIJ)
  · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsubIJ (by omega)))
/-- Statistical injectivity bound (Item 3 of Lemma 4.3). -/
private lemma lem_triangular_lattice_item3 {dStar m_sub m n h_mask L_sum : ℕ}
    (hsub : m_sub ≤ m) (hh : 2 ≤ h_mask)
    (s : Fin n → F2) {N_chk : ℕ}
    (sel : Fin N_chk ↪ {J : Finset (Fin m_sub) // J.card ≤ dStar}) :
    let p := ermRate h_mask L_sum
    ((FinDist.unifType (Fin n → RM (h_mask * dStar) m)).prod
      (ERM dStar m h_mask L_sum)).prob
      (fun ⟨U, E⟩ =>
        let xPt := fun r : Fin N_chk => embedLastVec hsub (indVec (sel r).1)
        let Yev := fun r : Fin N_chk =>
          (∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)
        let wS := fun s' : Fin n → F2 =>
          wt (fun r : Fin N_chk => Yev r + ∑ i : Fin n, s' i * (U i).1.eval (xPt r))
        ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤ (wS s : ℝ) ∨
        ∃ s' : Fin n → F2, s' ≠ s ∧ (wS s' : ℝ) ≤ ((1 + 2 * p) / 4) * (N_chk : ℝ)) ≤
      (2 : ℝ) ^ n * Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) := by
  dsimp
  set p := ermRate h_mask L_sum
  have hp0 : 0 ≤ p := ermRate_nonneg (by omega) L_sum
  have hp_half : p < 1 / 2 := ermRate_lt_half hh L_sum
  have hp1 : p ≤ 1 := ermRate_le_one hh L_sum
  set γ : ℝ := (1 - 2 * p) / 4
  have hγ : 0 ≤ γ := by simp only [γ]; linarith
  have hpγ : p + γ = (1 + 2 * p) / 4 := by simp only [γ]; ring
  have hhalf_sub : (1 / 2 : ℝ) - γ = (1 + 2 * p) / 4 := by simp only [γ]; ring
  have hexp_eq : -2 * γ ^ 2 * (N_chk : ℝ) = -(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8 := by
    simp only [γ]; ring
  let xPt := fun r : Fin N_chk => embedLastVec hsub (indVec (sel r).1)
  let dJoint := (FinDist.unifType (Fin n → RM (h_mask * dStar) m)).prod
    (ERM dStar m h_mask L_sum)
  have hE_sel :
      (ERM dStar m h_mask L_sum).map (fun E (r : Fin N_chk) => E.1.eval (xPt r)) =
        FinDist.berVec N_chk p hp0 hp1 := by
    classical
    refine erm_surjective_eval_ber hh L_sum xPt ?_
    intro y
    have hball_surj := hammingBall_eval_surjective (le_rfl : dStar ≤ dStar) hsub
    obtain ⟨Q, hQ⟩ := hball_surj (fun J =>
      if h : ∃ r : Fin N_chk, sel r = J then y (Classical.choose h) else 0)
    refine ⟨Q, ?_⟩
    ext r
    have hJr := congrFun hQ (sel r)
    have hex : ∃ r' : Fin N_chk, sel r' = sel r := ⟨r, rfl⟩
    have hr' : Classical.choose hex = r := sel.injective (Classical.choose_spec hex)
    dsimp [xPt] at hJr ⊢
    rw [dif_pos hex, hr'] at hJr
    exact hJr
  have h_s_bound :
      dJoint.prob (fun ⟨U, E⟩ =>
        ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤
          (wt (fun r : Fin N_chk =>
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
            ∑ i : Fin n, s i * (U i).1.eval (xPt r)) : ℝ)) ≤
      Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) := by
    have hcancel : ∀ (U : Fin n → RM (h_mask * dStar) m) (E : RM (h_mask * dStar) m),
        (fun r : Fin N_chk =>
          ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
          ∑ i : Fin n, s i * (U i).1.eval (xPt r)) =
        (fun r : Fin N_chk => E.1.eval (xPt r)) := by
      intro U E; ext r
      have hself := f2_add_self (∑ i : Fin n, s i * (U i).1.eval (xPt r))
      calc
        _ = E.1.eval (xPt r) +
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) +
             (∑ i : Fin n, s i * (U i).1.eval (xPt r))) := by ring
        _ = E.1.eval (xPt r) := by rw [hself, add_zero]
    have hprob_eq :
        dJoint.prob (fun ⟨U, E⟩ =>
          ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤
            (wt (fun r : Fin N_chk =>
              ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
              ∑ i : Fin n, s i * (U i).1.eval (xPt r)) : ℝ)) =
        (FinDist.berVec N_chk p hp0 hp1).prob
          (fun e => (p + γ) * (N_chk : ℝ) ≤ (wt e : ℝ)) := by
      rw [← hE_sel, FinDist.prob_map, hpγ]
      unfold dJoint FinDist.prob
      rw [FinDist.expect_prod]
      simp_rw [hcancel, FinDist.expect_const]
    rw [hprob_eq, ← hexp_eq]
    exact FinDist.hoeffding_berVec_ge N_chk hp0 hp1 hγ
  have hd_le : dStar ≤ h_mask * dStar := Nat.le_mul_of_pos_left dStar (by omega)
  have h_wrong_bound : ∀ s' : Fin n → F2, s' ≠ s →
      dJoint.prob (fun ⟨U, E⟩ =>
        (wt (fun r : Fin N_chk =>
          ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
          ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) : ℝ) ≤
          ((1 + 2 * p) / 4) * (N_chk : ℝ)) ≤
      Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) := by
    intro s' hs'
    have hex_i : ∃ i₀ : Fin n, s i₀ + s' i₀ ≠ 0 := by
      by_contra hall
      apply hs'; ext i
      by_contra hne
      have h1 : s i + s' i ≠ 0 := by
        rcases f2_eq_zero_or_one (s i) with h0 | h1 <;>
          rcases f2_eq_zero_or_one (s' i) with h0' | h1'
        · exact (hne (h0'.trans h0.symm)).elim
        · rw [h0, h1']; exact f2_one_ne_zero
        · rw [h1, h0']; simp
        · exact (hne (h1'.trans h1.symm)).elim
      exact hall ⟨i, h1⟩
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hsi₀ : s i₀ + s' i₀ = 1 := by
      rcases f2_eq_zero_or_one (s i₀ + s' i₀) with h0 | h1
      · exact (hi₀ h0).elim
      · exact h1
    have hfixedE : ∀ E : RM (h_mask * dStar) m,
        (FinDist.unifType (Fin n → RM (h_mask * dStar) m)).map
          (fun U (r : Fin N_chk) =>
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
            ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) =
        FinDist.berVec N_chk (1 / 2) (by norm_num) (by norm_num) := by
      intro E
      let linU : (Fin n → RM (h_mask * dStar) m) →+ (Fin N_chk → F2) :=
        { toFun := fun U r => ∑ i : Fin n, (s i + s' i) * (U i).1.eval (xPt r)
          map_zero' := by ext r; simp
          map_add' := fun _ _ => by ext r; simp [mul_add, Finset.sum_add_distrib] }
      have hlinU_surj : Function.Surjective linU := by
        classical
        intro target
        have hball_surj := hammingBall_eval_surjective hd_le hsub
        let fullTarget : {J : Finset (Fin m_sub) // J.card ≤ dStar} → F2 := fun J =>
          if h : ∃ r : Fin N_chk, sel r = J then target (Classical.choose h) else 0
        obtain ⟨Q₀, hQ₀⟩ := hball_surj fullTarget
        refine ⟨fun i => if i = i₀ then Q₀ else 0, ?_⟩
        ext r
        change (∑ i : Fin n, (s i + s' i) * ((if i = i₀ then Q₀ else 0) :
          RM (h_mask * dStar) m).1.eval (xPt r)) = target r
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte, hsi₀, one_mul]
          have hJ := congrFun hQ₀ (sel r)
          dsimp [fullTarget, xPt] at hJ ⊢
          have hex : ∃ r' : Fin N_chk, sel r' = sel r := ⟨r, rfl⟩
          rw [dif_pos hex] at hJ
          have hr' : Classical.choose hex = r := sel.injective (Classical.choose_spec hex)
          rwa [hr'] at hJ
        · intro i _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      let shiftE : (Fin N_chk → F2) ≃ (Fin N_chk → F2) :=
        Equiv.addRight (fun r => E.1.eval (xPt r))
      have hrew_map :
          (fun (U : Fin n → RM (h_mask * dStar) m) (r : Fin N_chk) =>
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
            ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) =
          shiftE ∘ linU := by
        ext U r
        dsimp [shiftE, linU]
        have hsum : (∑ i : Fin n, s i * (U i).1.eval (xPt r)) +
            (∑ i : Fin n, s' i * (U i).1.eval (xPt r)) =
            ∑ i : Fin n, (s i + s' i) * (U i).1.eval (xPt r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm
        calc
          ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
              ∑ i : Fin n, s' i * (U i).1.eval (xPt r)
            = ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) +
                ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) + E.1.eval (xPt r) := by ring
          _ = (∑ i : Fin n, (s i + s' i) * (U i).1.eval (xPt r)) + E.1.eval (xPt r) := by
                rw [hsum]
      have hber_half : FinDist.unifType (Fin N_chk → F2) =
          FinDist.berVec N_chk (1 / 2) (by norm_num) (by norm_num) := by
        ext v
        simp only [FinDist.berVec, FinDist.pmf_piFintype, FinDist.pmf_unifType,
          Fintype.card_pi, ZMod.card]
        have hhalf : ∀ r : Fin N_chk,
            (FinDist.ber (1 / 2) (by norm_num) (by norm_num)).pmf (v r) = (2 : ℝ)⁻¹ := by
          intro r
          rcases f2_eq_zero_or_one (v r) with h0 | h1
          · rw [h0, FinDist.pmf_ber_zero]; norm_num
          · rw [h1, FinDist.pmf_ber_one]; norm_num
        simp_rw [hhalf]
        simp [Finset.prod_inv_distrib]
      rw [hrew_map]
      have hcomp_m :
          (FinDist.unifType (Fin n → RM (h_mask * dStar) m)).map (shiftE ∘ linU) =
          ((FinDist.unifType (Fin n → RM (h_mask * dStar) m)).map linU).map shiftE := by
        ext z
        rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
          FinDist.prob_map, FinDist.prob_map]
        rfl
      rw [hcomp_m, FinDist.map_surjective_addHom_unifType linU hlinU_surj,
        FinDist.map_bijective_unifType shiftE shiftE.bijective, hber_half]
    have hprob_eq :
        dJoint.prob (fun ⟨U, E⟩ =>
          (wt (fun r : Fin N_chk =>
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
            ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) : ℝ) ≤
            ((1 + 2 * p) / 4) * (N_chk : ℝ)) =
        (FinDist.berVec N_chk (1 / 2) (by norm_num) (by norm_num)).prob
          (fun v => (wt v : ℝ) ≤ ((1 / 2 : ℝ) - γ) * (N_chk : ℝ)) := by
      rw [← hhalf_sub]
      unfold dJoint FinDist.prob
      rw [expect_prod_swap]
      have hconstE : ∀ E : RM (h_mask * dStar) m,
          (FinDist.unifType (Fin n → RM (h_mask * dStar) m)).expect (fun a =>
            @ite ℝ ((fun x : (Fin n → RM (h_mask * dStar) m) × RM (h_mask * dStar) m =>
              match x with
              | (U, E') =>
                (wt (fun r : Fin N_chk =>
                  ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E'.1.eval (xPt r)) +
                  ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) : ℝ) ≤
                ((1 / 2 : ℝ) - γ) * (N_chk : ℝ)) (a, E))
              (Classical.propDecidable _) 1 0) =
          (FinDist.berVec N_chk (1 / 2) (by norm_num) (by norm_num)).prob
            (fun v => (wt v : ℝ) ≤ ((1 / 2 : ℝ) - γ) * (N_chk : ℝ)) := by
        intro E
        rw [← hfixedE E, FinDist.prob_map]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun U _ => ?_
        by_cases h : (wt (fun r : Fin N_chk =>
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
            ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) : ℝ) ≤ ((1 / 2 : ℝ) - γ) * (N_chk : ℝ)
        · rw [@if_pos _ _ h]
        · rw [@if_neg _ _ h]
      rw [FinDist.expect_congr _ (fun E _ => hconstE E), FinDist.expect_const]
      rfl
    rw [hprob_eq, ← hexp_eq]
    exact FinDist.hoeffding_berVec_le N_chk (by norm_num) (by norm_num) hγ
  let wrongSet : Finset (Fin n → F2) := Finset.univ.erase s
  have hcard_wrong : wrongSet.card + 1 = 2 ^ n := by
    have := Finset.card_erase_add_one (Finset.mem_univ s)
    simpa [wrongSet, Fintype.card_pi] using this
  refine (FinDist.prob_or_le dJoint _ _).trans ?_
  have hex_iff :
      dJoint.prob (fun ⟨U, E⟩ =>
        ∃ s' : Fin n → F2, s' ≠ s ∧
          (wt (fun r : Fin N_chk =>
            ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
            ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) : ℝ) ≤
            ((1 + 2 * p) / 4) * (N_chk : ℝ)) ≤
      ∑ s' ∈ wrongSet, dJoint.prob (fun ⟨U, E⟩ =>
        (wt (fun r : Fin N_chk =>
          ((∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)) +
          ∑ i : Fin n, s' i * (U i).1.eval (xPt r)) : ℝ) ≤
          ((1 + 2 * p) / 4) * (N_chk : ℝ)) := by
    refine (FinDist.prob_mono dJoint ?_).trans
      (FinDist.prob_exists_finset_le dJoint wrongSet _)
    intro ⟨_U, _E⟩ ⟨s', hs', hw⟩
    exact ⟨s', Finset.mem_erase.mpr ⟨hs', Finset.mem_univ s'⟩, hw⟩
  calc
    _ ≤ Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) +
        ∑ s' ∈ wrongSet, Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) := by
          refine add_le_add h_s_bound (hex_iff.trans ?_)
          exact Finset.sum_le_sum fun s' hs' => h_wrong_bound s' (Finset.mem_erase.mp hs').1
    _ = ((wrongSet.card : ℝ) + 1) * Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) := by
          simp; ring
    _ = (2 : ℝ) ^ n * Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8) := by
          have hcast : (wrongSet.card : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast hcard_wrong
          rw [hcast]

theorem lem_triangular_lattice {dStar m_sub m n h_mask L_sum : ℕ}
    (_hd : 1 ≤ dStar) (hsub : m_sub ≤ m) (hh : 2 ≤ h_mask) :
    let G := hammingBallMat dStar m_sub
    let p := ermRate h_mask L_sum
    ((∀ I, G I I = 1) ∧
     (∀ I J, (J.1.card < I.1.card ∨ (J.1.card = I.1.card ∧ I ≠ J)) → G I J = 0) ∧
     G * G = 1) ∧
    ((ERM dStar m h_mask L_sum).map
      (fun E (J : {J : Finset (Fin m_sub) // J.card ≤ dStar}) =>
        E.1.eval (embedLastVec hsub (indVec J.1))) =
      FinDist.piFintype (fun _ =>
        FinDist.ber p (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum))) ∧
    (∀ (s : Fin n → F2) {N_chk : ℕ}
       (sel : Fin N_chk ↪ {J : Finset (Fin m_sub) // J.card ≤ dStar}),
      ((FinDist.unifType (Fin n → RM (h_mask * dStar) m)).prod
        (ERM dStar m h_mask L_sum)).prob
        (fun ⟨U, E⟩ =>
          let xPt := fun r : Fin N_chk => embedLastVec hsub (indVec (sel r).1)
          let Yev := fun r : Fin N_chk =>
            (∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)
          let wS := fun s' : Fin n → F2 =>
            wt (fun r : Fin N_chk => Yev r + ∑ i : Fin n, s' i * (U i).1.eval (xPt r))
          ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤ (wS s : ℝ) ∨
          ∃ s' : Fin n → F2, s' ≠ s ∧ (wS s' : ℝ) ≤ ((1 + 2 * p) / 4) * (N_chk : ℝ)) ≤
        (2 : ℝ) ^ n * Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8)) := by
  dsimp
  refine ⟨lem_triangular_lattice_item1 dStar m_sub,
    erm_surjective_eval_ber hh L_sum
      (fun J : {J : Finset (Fin m_sub) // J.card ≤ dStar} => embedLastVec hsub (indVec J.1))
      (hammingBall_eval_surjective le_rfl hsub),
    fun s _ sel => lem_triangular_lattice_item3 hsub hh s sel⟩

/-! ## Section 4.2 (cont.): Multi-Column to Single-Column Hybrid (Lemma 4.5) -/

/-- General `k`-column product hybrid simulator: given `idx ∈ Fin k`, places `chall` at coordinate
`idx`, draws `< idx` from `dReal`, and draws `> idx` from `dUnif`. -/
def prodColSimDist {α : Type*} [Fintype α] (k : ℕ)
    (dReal dUnif : FinDist α) (idx : Fin k) (chall : α) : FinDist (Fin k → α) :=
  (FinDist.piFintype fun _ : Fin k => dReal).bind fun rVec =>
    (FinDist.piFintype fun _ : Fin k => dUnif).map fun uVec =>
      fun j : Fin k =>
        if j.1 < idx.1 then rVec j else if j = idx then chall else uVec j

lemma prodColSimDist_bind_eq {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (dReal dUnif : FinDist α) (idx : Fin k) :
    dReal.bind (prodColSimDist k dReal dUnif idx) =
      FinDist.piFintype (fun j : Fin k => if j.1 < idx.1 + 1 then dReal else dUnif) ∧
    dUnif.bind (prodColSimDist k dReal dUnif idx) =
      FinDist.piFintype (fun j : Fin k => if j.1 < idx.1 then dReal else dUnif) := by
  have hgen : ∀ (dMid : FinDist α),
      dMid.bind (prodColSimDist k dReal dUnif idx) =
        FinDist.piFintype (fun j : Fin k =>
          if j.1 < idx.1 then dReal else if j = idx then dMid else dUnif) := by
    intro dMid
    ext w
    rw [← FinDist.prob_eq_pmf, FinDist.pmf_piFintype]
    unfold prodColSimDist FinDist.prob
    simp only [FinDist.expect_bind, FinDist.expect_map]
    have hind : ∀ (c : α) (rVec uVec : Fin k → α),
        (@ite ℝ ((fun j : Fin k =>
            if j.1 < idx.1 then rVec j else if j = idx then c else uVec j) = w)
          (Classical.propDecidable _) 1 0) =
        (if c = w idx then (1 : ℝ) else 0) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1),
          if rVec j = w j then (1 : ℝ) else 0) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
          if uVec j = w j then (1 : ℝ) else 0) := by
      intro c rVec uVec
      by_cases hall : (fun j : Fin k =>
          if j.1 < idx.1 then rVec j else if j = idx then c else uVec j) = w
      · rw [if_pos hall]
        have hc : c = w idx := by have := congrFun hall idx; simpa using this
        have hr : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1), rVec j = w j := by
          intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          have := congrFun hall j; simpa [hlt] using this
        have hu : ∀ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
            uVec j = w j := by
          intro j hj
          have hcond := (Finset.mem_filter.mp hj).2
          have := congrFun hall j; simpa [hcond.1, hcond.2] using this
        rw [if_pos hc,
          Finset.prod_eq_one (fun j hj => if_pos (hr j hj)),
          Finset.prod_eq_one (fun j hj => if_pos (hu j hj))]
        ring
      · rw [if_neg hall]
        have hex : ∃ j : Fin k,
            (if j.1 < idx.1 then rVec j else if j = idx then c else uVec j) ≠ w j :=
          Function.ne_iff.mp hall
        obtain ⟨j, hj⟩ := hex
        by_cases hlt : j.1 < idx.1
        · simp only [hlt, ↓reduceIte] at hj
          have hp0 : (∏ j' ∈ Finset.univ.filter (fun j' : Fin k => j'.1 < idx.1),
              if rVec j' = w j' then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩) (if_neg hj)
          rw [hp0]; ring
        · by_cases heq : j = idx
          · subst heq
            simp only [lt_irrefl, ↓reduceIte] at hj
            rw [if_neg hj]; ring
          · simp only [hlt, heq, ↓reduceIte] at hj
            have hp0 : (∏ j' ∈ Finset.univ.filter (fun j' : Fin k => ¬ j'.1 < idx.1 ∧ j' ≠ idx),
                if uVec j' = w j' then (1 : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, heq⟩)
                (if_neg hj)
            rw [hp0]; ring
    have hexp_c : ∀ c : α,
        (FinDist.piFintype fun _ : Fin k => dReal).expect (fun rVec =>
          (FinDist.piFintype fun _ : Fin k => dUnif).expect (fun uVec =>
            @ite ℝ ((fun j : Fin k =>
                if j.1 < idx.1 then rVec j else if j = idx then c else uVec j) = w)
              (Classical.propDecidable _) 1 0)) =
        (if c = w idx then (1 : ℝ) else 0) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1), dReal.pmf (w j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
          dUnif.pmf (w j)) := by
      intro c
      rw [FinDist.expect_congr _ (fun rVec _ =>
        FinDist.expect_congr _ (fun uVec _ => hind c rVec uVec))]
      simp_rw [FinDist.expect_smul,
        FinDist.expect_piFintype_prod (fun _ : Fin k => dUnif) _
          (fun j x => if x = w j then (1 : ℝ) else 0)]
      have h1 : ∀ j, dUnif.expect (fun x => if x = w j then (1 : ℝ) else 0) = dUnif.pmf (w j) :=
        fun j => expect_ite_eq_pmf dUnif (w j) _
      have h2 : ∀ j, dReal.expect (fun x => if x = w j then (1 : ℝ) else 0) = dReal.pmf (w j) :=
        fun j => expect_ite_eq_pmf dReal (w j) _
      simp_rw [h1]
      have hpull_r :
          (FinDist.piFintype fun _ : Fin k => dReal).expect (fun rVec =>
            ((if c = w idx then (1 : ℝ) else 0) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1),
                if rVec j = w j then (1 : ℝ) else 0) *
            ∏ x ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
              dUnif.pmf (w x)) =
          ((if c = w idx then (1 : ℝ) else 0) *
            ∏ x ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
              dUnif.pmf (w x)) *
          (FinDist.piFintype fun _ : Fin k => dReal).expect (fun rVec =>
            ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1),
              if rVec j = w j then (1 : ℝ) else 0) := by
        rw [← FinDist.expect_smul]
        refine FinDist.expect_congr _ fun _ _ => by ring
      rw [hpull_r,
        FinDist.expect_piFintype_prod (fun _ : Fin k => dReal) _
          (fun j x => if x = w j then (1 : ℝ) else 0)]
      simp_rw [h2]
      ring
    refine (FinDist.expect_congr dMid (fun c _ => hexp_c c)).trans ?_
    have hmid_exp :
        dMid.expect (fun c =>
          (if c = w idx then (1 : ℝ) else 0) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1), dReal.pmf (w j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
            dUnif.pmf (w j))) =
        dMid.pmf (w idx) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1), dReal.pmf (w j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
          dUnif.pmf (w j)) := by
      have hc0 : dMid.expect (fun c => if c = w idx then (1 : ℝ) else 0) = dMid.pmf (w idx) :=
        expect_ite_eq_pmf dMid (w idx) _
      calc
        _ = ((∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < idx.1), dReal.pmf (w j)) *
             (∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx),
                dUnif.pmf (w j))) *
            dMid.expect (fun c => if c = w idx then (1 : ℝ) else 0) := by
              rw [← FinDist.expect_smul]
              refine FinDist.expect_congr _ fun _ _ => by ring
        _ = _ := by rw [hc0]; ring
    rw [hmid_exp]
    let S_lt := Finset.univ.filter (fun j : Fin k => j.1 < idx.1)
    let S_gt := Finset.univ.filter (fun j : Fin k => ¬ j.1 < idx.1 ∧ j ≠ idx)
    have hpart_k : (Finset.univ : Finset (Fin k)) = insert idx (S_lt ∪ S_gt) := by
      ext j
      simp only [S_lt, S_gt, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      by_cases h1 : j = idx
      · left; exact h1
      · right
        by_cases h2 : j.1 < idx.1
        · left; exact h2
        · right; exact ⟨h2, h1⟩
    have hnot_idx : idx ∉ S_lt ∪ S_gt := by simp [S_lt, S_gt]
    have hdisj_lt_gt : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
    conv_rhs => rw [hpart_k, Finset.prod_insert hnot_idx, Finset.prod_union hdisj_lt_gt]
    have hidx_val :
        (if idx.1 < idx.1 then dReal else if idx = idx then dMid else dUnif).pmf (w idx) =
        dMid.pmf (w idx) := by simp
    have hlt_val :
        (∏ j ∈ S_lt, (if j.1 < idx.1 then dReal else if j = idx then dMid else dUnif).pmf (w j)) =
        ∏ j ∈ S_lt, dReal.pmf (w j) :=
      Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    have hgt_val :
        (∏ j ∈ S_gt, (if j.1 < idx.1 then dReal else if j = idx then dMid else dUnif).pmf (w j)) =
        ∏ j ∈ S_gt, dUnif.pmf (w j) :=
      Finset.prod_congr rfl fun j hj => by
        have h := (Finset.mem_filter.mp hj).2; simp [h.1, h.2]
    rw [hidx_val, hlt_val, hgt_val]; ring
  refine ⟨?_, ?_⟩
  · rw [hgen dReal]
    congr 1; ext j
    by_cases hlt : j.1 < idx.1
    · have hlt1 : j.1 < idx.1 + 1 := by omega
      simp [hlt, hlt1]
    · by_cases heq : j = idx
      · subst heq; simp
      · have hnot1 : ¬ j.1 < idx.1 + 1 := by
          have hne_val : j.1 ≠ idx.1 := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, hnot1]
  · rw [hgen dUnif]
    congr 1; ext j
    by_cases hlt : j.1 < idx.1
    · simp [hlt]
    · by_cases heq : j = idx <;> simp [hlt, heq]

/-- Telescoping identity for the average over `idx ← Unif(Fin k)` of `prodColSimDist`. -/
lemma prodColSim_expect_diff {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (hk : 1 ≤ k)
    (dReal dUnif : FinDist α) (g : (Fin k → α) → ℝ) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    dReal.expect (fun c =>
      (FinDist.unifType (Fin k)).expect (fun idx =>
        (prodColSimDist k dReal dUnif idx c).expect g)) -
    dUnif.expect (fun c =>
      (FinDist.unifType (Fin k)).expect (fun idx =>
        (prodColSimDist k dReal dUnif idx c).expect g)) =
    ((FinDist.piFintype fun _ : Fin k => dReal).expect g -
     (FinDist.piFintype fun _ : Fin k => dUnif).expect g) / (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let H : ℕ → ℝ := fun m =>
    (FinDist.piFintype (fun j : Fin k => if j.1 < m then dReal else dUnif)).expect g
  have hswap : ∀ dMid : FinDist α,
      dMid.expect (fun c =>
        (FinDist.unifType (Fin k)).expect (fun idx =>
          (prodColSimDist k dReal dUnif idx c).expect g)) =
      (k : ℝ)⁻¹ * ∑ idx : Fin k, (dMid.bind (prodColSimDist k dReal dUnif idx)).expect g := by
    intro dMid
    simp_rw [FinDist.expect_fintype (FinDist.unifType (Fin k)), FinDist.pmf_unifType,
      Fintype.card_fin, ← Finset.mul_sum, FinDist.expect_smul, FinDist.expect_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => (FinDist.expect_bind _ _ _).symm
  rw [hswap dReal, hswap dUnif, ← mul_sub, ← Finset.sum_sub_distrib]
  have hstep : ∀ idx : Fin k,
      (dReal.bind (prodColSimDist k dReal dUnif idx)).expect g -
      (dUnif.bind (prodColSimDist k dReal dUnif idx)).expect g =
      H (idx.1 + 1) - H idx.1 := by
    intro idx
    have ⟨hR, hU⟩ := prodColSimDist_bind_eq k dReal dUnif idx
    rw [hR, hU]
  simp_rw [hstep]
  have htel : (∑ idx : Fin k, (H (idx.1 + 1) - H idx.1)) = H k - H 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m => H (m + 1) - H m)]
    exact Finset.sum_range_sub H k
  rw [htel]
  have hHk : H k = (FinDist.piFintype fun _ : Fin k => dReal).expect g := by
    dsimp [H]; congr 2; funext j; exact if_pos j.2
  have hH0 : H 0 = (FinDist.piFintype fun _ : Fin k => dUnif).expect g := by
    dsimp [H]
  rw [hHk, hH0, div_eq_inv_mul]

/-- Single-column conditional real distribution given fixed public matrix tuple `U`. -/
def dprmlpnSingleColGivenU (n : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ)
    (U : ∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n) :
    FinDist (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2) :=
  ((FinDist.unifType (Fin n → F2)).prod
    (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map fun col =>
    fun ι I => (U ι).mulVec col.1 I + (col.2 ι).1.coeff I.1

/-- Explicit single-call randomized simulator reducing `k`-column `DPRMLPN` to `1`-column `DPRMLPN`. -/
def colHybridSimAcc (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ)
    (acc : (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) → ℝ) :
    (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1) → ℝ :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  fun chall =>
    let U := fun ι : Fin c => (chall ι).1
    let cCol := fun ι : Fin c => fun I => (chall ι).2 I 0
    let dReal := dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U
    let dUnif := FinDist.unifType
      (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)
    (FinDist.unifType (Fin k)).expect fun idx =>
      (prodColSimDist k dReal dUnif idx cCol).expect fun cols =>
        acc (fun ι => (U ι, fun I j => cols j ι I))

/-- Explicit coin space and straight-line `𝔽₂`-affine simulator kernel for `Lemma 4.5` (`lem:column`). -/
abbrev ColHybridCoins (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask : ℕ) :=
  Fin k ×
  (Fin k → (Fin n → F2) × (∀ ι : Fin c, RM (h_mask * dStar) (mVec ι))) ×
  (Fin k → ∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)

def colHybridCoinsDist (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ) : FinDist (ColHybridCoins n k mVec dStar h_mask) :=
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (FinDist.unifType (Fin k)).prod
    ((FinDist.piFintype fun _ : Fin k =>
        (FinDist.unifType (Fin n → F2)).prod
        (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).prod
      (FinDist.piFintype fun _ : Fin k =>
        FinDist.unifType (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)))

def colHybridKernel (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (chall : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1) :
    FinDist (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) :=
  (colHybridCoinsDist n k hk mVec dStar h_mask L_sum).map fun ω ι =>
    ((chall ι).1,
     fun I j =>
       if j.1 < ω.1.1 then
         ((chall ι).1).mulVec (ω.2.1 j).1 I + ((ω.2.1 j).2 ι).1.coeff I.1
       else if j = ω.1 then
         (chall ι).2 I 0
       else
         ω.2.2 j ι I)

def colHybridTimeOvhd (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask : ℕ) : ℕ :=
  k * (n + 1) * ((∑ ι : Fin c, Fintype.card {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar}) + 1)

def colHybridDistinguisher (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)) :
    FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1) :=
  pullDistinguisherPrelim D (colHybridKernel n k hk mVec dStar h_mask L_sum)
    (colHybridTimeOvhd n k mVec dStar h_mask)

lemma colHybridDistinguisher_acc_eq (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)) :
    (colHybridDistinguisher n k hk mVec dStar h_mask L_sum D).acc =
      colHybridSimAcc n k hk mVec dStar h_mask L_sum D.acc := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  funext chall
  dsimp [colHybridDistinguisher, pullDistinguisherPrelim, colHybridKernel, colHybridCoinsDist,
    colHybridSimAcc]
  rw [FinDist.expect_map, FinDist.expect_prod]
  refine FinDist.expect_congr _ fun idx _ => ?_
  rw [FinDist.expect_prod]
  unfold prodColSimDist dprmlpnSingleColGivenU
  rw [piFintype_map, FinDist.expect_bind, FinDist.expect_map]
  refine FinDist.expect_congr _ fun rCols _ => ?_
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ fun uCols _ => ?_
  congr 1; funext ι; refine Prod.ext rfl (funext fun I => funext fun j => ?_)
  by_cases hlt : j.1 < idx.1
  · simp [hlt]
  · by_cases heq : j = idx <;> simp [hlt, heq]

lemma colHybridDistinguisher_admissible (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k))
    (𝓜 : CompModel) (hAdm : 𝓜.Admissible D) :
    𝓜.Admissible (colHybridDistinguisher n k hk mVec dStar h_mask L_sum D) := by
  refine 𝓜.affine_pull_closed D _ _ hAdm ?_
  let linMap (ω : ColHybridCoins n k mVec dStar h_mask)
      (chall : ∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1) :
      (∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) :=
    fun ι =>
      ((chall ι).1,
       fun I j =>
         if j.1 < ω.1.1 then ((chall ι).1).mulVec (ω.2.1 j).1 I
         else if j = ω.1 then (chall ι).2 I 0
         else 0)
  let constMap (ω : ColHybridCoins n k mVec dStar h_mask) :
      (∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) :=
    fun ι =>
      (0,
       fun I j =>
         if j.1 < ω.1.1 then ((ω.2.1 j).2 ι).1.coeff I.1
         else if j = ω.1 then 0
         else ω.2.2 j ι I)
  have hker_eq : colHybridKernel n k hk mVec dStar h_mask L_sum =
      fun x => (colHybridCoinsDist n k hk mVec dStar h_mask L_sum).map
        (fun ω => linMap ω x + constMap ω) := by
    funext x
    dsimp [colHybridKernel]
    refine congrArg (FinDist.map · _) (funext fun ω => funext fun ι =>
      Prod.ext (by ext; simp [linMap, constMap]) ?_)
    ext I j
    change _ = (linMap ω x ι).2 I j + (constMap ω ι).2 I j
    dsimp [linMap, constMap]
    by_cases hlt : j.1 < ω.1.1
    · simp [hlt]
    · by_cases heq : j = ω.1 <;> simp [hlt, heq]
  rw [hker_eq]
  have hT1 : 1 ≤ colHybridTimeOvhd n k mVec dStar h_mask := by
    unfold colHybridTimeOvhd
    exact Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
  have hw_le : (BitEncoding.bitLen (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1)) ≤
      colHybridTimeOvhd n k mVec dStar h_mask := by
    let M_ι (ι : Fin c) := Fintype.card {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar}
    change (∑ ι : Fin c, (M_ι ι * n + M_ι ι * 1)) ≤ k * (n + 1) * ((∑ ι : Fin c, M_ι ι) + 1)
    have hsum_eq : (∑ ι : Fin c, (M_ι ι * n + M_ι ι * 1)) = (n + 1) * ∑ ι : Fin c, M_ι ι := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ι _ => by ring
    rw [hsum_eq]
    calc
      (n + 1) * (∑ ι : Fin c, M_ι ι)
        ≤ (1 * (n + 1)) * ((∑ ι : Fin c, M_ι ι) + 1) := by
          rw [one_mul]
          exact Nat.mul_le_mul_left (n + 1) (Nat.le_succ _)
      _ ≤ (k * (n + 1)) * ((∑ ι : Fin c, M_ι ι) + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (n + 1) hk)
  refine isAffineBitKernel_of_affineMap _ linMap constMap hT1 hw_le (fun ω => ?_) (fun ω x y => ?_)
  · funext ι; refine Prod.ext rfl ?_
    ext I j
    change (linMap ω 0 ι).2 I j = 0
    dsimp [linMap]
    by_cases hlt : j.1 < ω.1.1
    · simp [hlt, Matrix.mulVec, dotProduct]
    · by_cases heq : j = ω.1 <;> simp [hlt, heq]
  · funext ι; refine Prod.ext rfl ?_
    ext I j
    change (linMap ω (x + y) ι).2 I j = (linMap ω x ι).2 I j + (linMap ω y ι).2 I j
    dsimp [linMap]
    by_cases hlt : j.1 < ω.1.1
    · simp only [hlt, ↓reduceIte]; rw [← Pi.add_apply, ← Matrix.add_mulVec]
    · by_cases heq : j = ω.1
      · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
      · simp [hlt, heq]

/-- **Lemma 4.5 (Multi-Column to Single-Column Reduction, `lem:column`).**
Any distinguisher for `k`-column `DPRMLPN` (`k ≥ 1`) with advantage `ε` yields a single-invocation
distinguisher `D₁ = colHybridDistinguisher ... D` for `1`-column `DPRMLPN` preserving `𝓜.Admissible`,
with `acc ∈ [0, 1]`, additive time `D.time + colHybridTimeOvhd`, and exact advantage `ε / k`. -/
theorem lem_column (n k : ℕ) (hk : 1 ≤ k) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)) :
    let simAcc := colHybridSimAcc n k hk mVec dStar h_mask L_sum D.acc
    let D₁ := colHybridDistinguisher n k hk mVec dStar h_mask L_sum D
    (∀ chall, 0 ≤ simAcc chall ∧ simAcc chall ≤ 1) ∧
    (FinDist.adv
      (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
      (DPRMLPNUnif n 1 mVec dStar h_mask) simAcc =
    FinDist.adv
      (DPRMLPNReal n k mVec dStar h_mask L_sum)
      (DPRMLPNUnif n k mVec dStar h_mask) D.acc / (k : ℝ)) ∧
    (D₁.acc = simAcc ∧
     D₁.time = D.time + colHybridTimeOvhd n k mVec dStar h_mask ∧
     ∀ 𝓜 : CompModel, 𝓜.Admissible D → 𝓜.Admissible D₁) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  dsimp
  set simAcc := colHybridSimAcc n k hk mVec dStar h_mask L_sum D.acc
  have hbounds : ∀ chall, 0 ≤ simAcc chall ∧ simAcc chall ≤ 1 := by
    intro chall
    constructor
    · refine FinDist.expect_nonneg _ fun _ => FinDist.expect_nonneg _ fun _ => D.acc_nonneg _
    · calc
        simAcc chall ≤ (FinDist.unifType (Fin k)).expect (fun _ => 1) := by
          refine FinDist.expect_mono _ fun _ => ?_
          calc
            _ ≤ FinDist.expect _ (fun _ => (1 : ℝ)) :=
                FinDist.expect_mono _ fun _ => D.acc_le_one _
            _ = 1 := FinDist.expect_const _ 1
        _ = 1 := FinDist.expect_const _ 1
  refine ⟨hbounds, ?_,
    ⟨colHybridDistinguisher_acc_eq n k hk mVec dStar h_mask L_sum D, rfl,
     colHybridDistinguisher_admissible n k hk mVec dStar h_mask L_sum D⟩⟩
  have hReal_fact : ∀ (r : ℕ) (g : (∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) r) → ℝ),
      (DPRMLPNReal n r mVec dStar h_mask L_sum).expect g =
      (FinDist.unifType (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n)).expect fun U =>
        (FinDist.piFintype fun _ : Fin r =>
          dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U).expect fun cols =>
          g (fun ι => (U ι, Matrix.of (fun I j => cols j ι I))) := by
    intro r g
    unfold DPRMLPNReal dprmlpnSingleColGivenU
    rw [FinDist.expect_bind, FinDist.piFintype_unifType]
    let eU : (∀ ι : Fin c, Fin n → RM (h_mask * dStar) (mVec ι)) ≃
        (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n) :=
      Equiv.piCongrRight fun ι =>
        Equiv.ofBijective _ (coeffMatrix_bijective (h_mask * dStar) (mVec ι) n)
    rw [← FinDist.map_bijective_unifType eU eU.bijective, FinDist.expect_map]
    refine FinDist.expect_congr _ fun U _ => ?_
    rw [FinDist.expect_map]
    have heU : ∀ ι : Fin c, eU U ι = coeffMatrix (U ι) := fun _ => rfl
    simp_rw [heU]
    rw [piFintype_map, FinDist.expect_map]
    rfl
  have hUnif_fact : ∀ (r : ℕ) (g : (∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) r) → ℝ),
      (DPRMLPNUnif n r mVec dStar h_mask).expect g =
      (FinDist.unifType (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n)).expect fun U =>
        (FinDist.piFintype fun _ : Fin r =>
          FinDist.unifType
            (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)).expect
          fun cols => g (fun ι => (U ι, Matrix.of (fun I j => cols j ι I))) := by
    intro r g
    unfold DPRMLPNUnif
    simp_rw [FinDist.piFintype_unifType]
    let eSplit :
        ((∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n) ×
         (Fin r → ∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)) ≃
        (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n ×
          CoeffMat (h_mask * dStar) (mVec ι) r) :=
      { toFun := fun p ι => (p.1 ι, Matrix.of (fun I j => p.2 j ι I))
        invFun := fun M => (fun ι => (M ι).1, fun j ι I => (M ι).2 I j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← FinDist.map_bijective_unifType eSplit eSplit.bijective, FinDist.expect_map]
    have hprod_unif :
        FinDist.unifType
          ((∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n) ×
           (Fin r → ∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)) =
        (FinDist.unifType (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n)).prod
          (FinDist.unifType
            (Fin r → ∀ ι : Fin c,
              {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)) := by
      ext ⟨u, v⟩
      rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
        Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
    rw [hprod_unif, FinDist.expect_prod]
    rfl
  have hFin1 : ∀ {β : Type} [Fintype β] [DecidableEq β] (d : FinDist β) (h : (Fin 1 → β) → ℝ),
      (FinDist.piFintype fun _ : Fin 1 => d).expect h =
        d.expect (fun x => h (fun _ => x)) := by
    intro β _ _ d h
    have hmap : FinDist.piFintype (fun _ : Fin 1 => d) =
        d.map (fun x (_ : Fin 1) => x) := by
      ext f
      rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      have hfilt : Finset.univ.filter (fun x : β => (fun _ : Fin 1 => x) = f) = {f 0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx => congrFun hx 0, fun hx => by ext i; rw [Fin.eq_zero i, hx]⟩
      rw [hfilt, Finset.sum_singleton]
    rw [hmap, FinDist.expect_map]
  unfold FinDist.adv
  rw [hReal_fact 1 simAcc, hUnif_fact 1 simAcc,
      hReal_fact k D.acc, hUnif_fact k D.acc,
      ← FinDist.expect_sub, ← FinDist.expect_sub]
  have hU_pointwise : ∀ U : ∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n,
      (FinDist.piFintype fun _ : Fin 1 =>
        dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U).expect
          (fun cols => simAcc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I)))) -
      (FinDist.piFintype fun _ : Fin 1 =>
        FinDist.unifType
          (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)).expect
          (fun cols => simAcc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I)))) =
      ((FinDist.piFintype fun _ : Fin k =>
          dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U).expect
          (fun cols => D.acc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I)))) -
       (FinDist.piFintype fun _ : Fin k =>
          FinDist.unifType
            (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)).expect
          (fun cols => D.acc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I))))) / (k : ℝ) := by
    intro U
    rw [hFin1 (dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U),
        hFin1 (FinDist.unifType
          (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2))]
    exact prodColSim_expect_diff k hk
      (dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U)
      (FinDist.unifType
        (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2))
      (fun cols => D.acc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I))))
  have hEq :
      (FinDist.unifType (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n)).expect
        (fun U =>
          (FinDist.piFintype fun _ : Fin 1 =>
            dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U).expect
              (fun cols => simAcc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I)))) -
          (FinDist.piFintype fun _ : Fin 1 =>
            FinDist.unifType
              (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)).expect
              (fun cols => simAcc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I))))) =
      ((FinDist.unifType (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n)).expect
        (fun U =>
          (FinDist.piFintype fun _ : Fin k =>
            dprmlpnSingleColGivenU n mVec dStar h_mask L_sum U).expect
              (fun cols => D.acc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I)))) -
          (FinDist.piFintype fun _ : Fin k =>
            FinDist.unifType
              (∀ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ h_mask * dStar} → F2)).expect
              (fun cols => D.acc (fun ι => (U ι, Matrix.of (fun I j => cols j ι I)))))) /
        (k : ℝ) := by
    rw [FinDist.expect_congr _ (fun U _ => hU_pointwise U), div_eq_inv_mul, ← FinDist.expect_smul]
    refine FinDist.expect_congr _ fun _ _ => by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [hEq, abs_div, abs_of_pos hk_pos]

/-! ## Section 4.3: Equivalence to Standard LPN in Restricted Models (Theorem 4.6, Corollary 4.7) -/

/-- Propositional association-list lookup (requiring `[DecidableEq K]`, avoiding `LawfulBEq`). -/
def assocLookup {K V : Type*} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | (k, v) :: xs, q => if q = k then some v else assocLookup xs q

lemma assocLookup_mem {K V : Type*} [DecidableEq K] :
    ∀ {xs : List (K × V)} {q : K} {v : V}, assocLookup xs q = some v → (q, v) ∈ xs
  | [], _, _, h => by simp [assocLookup] at h
  | (k, v₀) :: xs, q, v, h => by
      simp only [assocLookup] at h
      split_ifs at h with hqk
      · subst hqk; simp at h; subst h; exact List.Mem.head _
      · exact List.Mem.tail _ (assocLookup_mem h)

lemma assocLookup_none {K V : Type*} [DecidableEq K] :
    ∀ {xs : List (K × V)} {q : K}, assocLookup xs q = none → q ∉ xs.map Prod.fst
  | [], _, _ => by simp
  | (k, v₀) :: xs, q, h => by
      simp only [assocLookup] at h
      by_cases hqk : q = k
      · simp [hqk] at h
      · simp only [hqk, ↓reduceIte] at h
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hqk, assocLookup_none h⟩

/-- Adaptive classical evaluation-query tree making point queries `(ι, x)` to `c` tables. -/
inductive EvalQueryTree (c : ℕ) (mVec : Fin c → ℕ) (n k : ℕ) (Out : Type) where
  | leaf (out : Out)
  | query (ι : Fin c) (x : Fin (mVec ι) → F2)
      (next : ((Fin n → F2) × (Fin k → F2)) → EvalQueryTree c mVec n k Out)

namespace EvalQueryTree

/-- Per-table distinct-query budget predicate `|(seen ι) ∪ {x}| ≤ B` along every adaptive branch. -/
def RespectsBudget {c : ℕ} {mVec : Fin c → ℕ} {n k : ℕ} {Out : Type}
    (B : ℕ) (seen : ∀ ι : Fin c, Finset (Fin (mVec ι) → F2)) :
    EvalQueryTree c mVec n k Out → Prop
  | .leaf _ => True
  | .query ι x next =>
      (insert x (seen ι)).card ≤ B ∧
      ∀ ans, RespectsBudget B (Function.update seen ι (insert x (seen ι))) (next ans)

/-- Run `T` against an abstract point-evaluation oracle `F : (Σ ι, Fin (mVec ι) → F2) → Ans`. -/
def runWithOracle {c : ℕ} {mVec : Fin c → ℕ} {n k : ℕ} {Out : Type}
    (F : (Σ ι : Fin c, Fin (mVec ι) → F2) → ((Fin n → F2) × (Fin k → F2))) :
    EvalQueryTree c mVec n k Out → Out
  | .leaf out => out
  | .query ι x next => runWithOracle F (next (F ⟨ι, x⟩))

/-- Run `T` directly by evaluating concrete `RM(D, m_ι)` coefficient matrices at queried points. -/
def runOnTables {c : ℕ} {mVec : Fin c → ℕ} {n k D : ℕ} {Out : Type}
    (M : ∀ ι : Fin c, CoeffMat D (mVec ι) n × CoeffMat D (mVec ι) k) :
    EvalQueryTree c mVec n k Out → Out
  | .leaf out => out
  | .query ι x next =>
      let uEv : Fin n → F2 := fun i =>
        ((rmCoeffEquiv D (mVec ι)).symm (fun I => (M ι).1 I i)).1.eval x
      let yEv : Fin k → F2 := fun j =>
        ((rmCoeffEquiv D (mVec ι)).symm (fun I => (M ι).2 I j)).1.eval x
      runOnTables M (next (uEv, yEv))

lemma runOnTables_eq_runWithOracle {c : ℕ} {mVec : Fin c → ℕ} {n k D : ℕ} {Out : Type}
    (M : ∀ ι : Fin c, CoeffMat D (mVec ι) n × CoeffMat D (mVec ι) k)
    (T : EvalQueryTree c mVec n k Out) :
    T.runOnTables M =
      T.runWithOracle (fun q =>
        (fun i => ((rmCoeffEquiv D (mVec q.1)).symm (fun I => (M q.1).1 I i)).1.eval q.2,
         fun j => ((rmCoeffEquiv D (mVec q.1)).symm (fun I => (M q.1).2 I j)).1.eval q.2)) := by
  induction T with
  | leaf _ => rfl
  | query _ _ _ ih => dsimp [runOnTables, runWithOracle]; rw [ih]

/-- Run `T` from a pre-drawn `N`-sample `k`-column `DLPN` challenge `(A, Y_lpn)`, caching repeated
queries `(ι, x)` and consuming one fresh row per distinct `(ι, x)` query. -/
def runFromLPNAux {c : ℕ} {mVec : Fin c → ℕ} {n k N : ℕ} {Out : Type}
    (samples : Matrix (Fin N) (Fin n) F2 × Matrix (Fin N) (Fin k) F2)
    (hist : List ((Σ ι : Fin c, Fin (mVec ι) → F2) × ((Fin n → F2) × (Fin k → F2)))) :
    EvalQueryTree c mVec n k Out → Out
  | .leaf out => out
  | .query ι x next =>
      let q : Σ ι' : Fin c, Fin (mVec ι') → F2 := ⟨ι, x⟩
      match @assocLookup _ _ (Sigma.instDecidableEqSigma) hist q with
      | some ans => runFromLPNAux samples hist (next ans)
      | none =>
          let ans : (Fin n → F2) × (Fin k → F2) :=
            if h : hist.length < N then
              (fun i => samples.1 ⟨hist.length, h⟩ i,
               fun j => samples.2 ⟨hist.length, h⟩ j)
            else (0, 0)
          runFromLPNAux samples (hist ++ [(q, ans)]) (next ans)

def runFromLPN {c : ℕ} {mVec : Fin c → ℕ} {n k N : ℕ} {Out : Type}
    (T : EvalQueryTree c mVec n k Out)
    (samples : Matrix (Fin N) (Fin n) F2 × Matrix (Fin N) (Fin k) F2) : Out :=
  runFromLPNAux samples [] T

end EvalQueryTree

/-- **Theorem 4.6 (Bounded Evaluation Queries Reduce to Standard LPN, `thm:eval-query`).**
Let `T_ev = 2^{d* + 1} - 1` and `h_mask ≥ 2`. For every adaptive evaluation-query adversary tree `T`
making at most `T_ev` distinct point queries per table `ι ∈ [c]`, its output distribution when
interacting with `DPRMLPN` (real or uniform) is identically equal to its output distribution when
simulated from `c · T_ev` samples of `k`-column `DLPN_{n, c T_ev, p}` (real or uniform) via the
cached evaluation simulator `EvalQueryTree.runFromLPN`. -/
theorem thm_eval_query (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ)
    {dStar h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ)
    {Out : Type} [DecidableEq Out]
    (T : EvalQueryTree c mVec n k Out)
    (hT : T.RespectsBudget (2 ^ (dStar + 1) - 1) (fun _ => ∅)) :
    let T_ev := 2 ^ (dStar + 1) - 1
    let p := ermRate h_mask L_sum
    ((DPRMLPNReal n k mVec dStar h_mask L_sum).map (fun M => T.runOnTables M) =
      (MultiColDLPNReal n (c * T_ev) k p
        (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)).map T.runFromLPN) ∧
    ((DPRMLPNUnif n k mVec dStar h_mask).map (fun M => T.runOnTables M) =
      (MultiColDLPNUnif n (c * T_ev) k).map T.runFromLPN) := by
  dsimp
  set T_ev := 2 ^ (dStar + 1) - 1
  set p := ermRate h_mask L_sum
  have hp0 : 0 ≤ p := ermRate_nonneg (by omega) L_sum
  have hp1 : p ≤ 1 := ermRate_le_one hh L_sum
  have hd_le : dStar ≤ h_mask * dStar := Nat.le_mul_of_pos_left dStar (by omega)
  have hTev_le_D : T_ev ≤ 2 ^ ((h_mask * dStar) + 1) - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd_le)) 1
  let Query := Σ ι : Fin c, Fin (mVec ι) → F2
  let Ans := (Fin n → F2) × (Fin k → F2)
  have htree_gen : ∀ {Ω₁ Ω₂ : Type} (d₁ : FinDist Ω₁) (evalOracle : Ω₁ → Query → Ans)
      (d₂ : FinDist Ω₂) (evalRows : Ω₂ → Fin (c * T_ev) → Ans),
      (∀ (hist : List (Query × Ans)),
        (hist.map Prod.fst).Nodup →
        (∀ ι : Fin c, ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length ≤ T_ev) →
        (hlen : hist.length ≤ c * T_ev) →
        d₁.prob (fun ω₁ => ∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) =
        d₂.prob (fun ω₂ => ∀ r : Fin hist.length,
          evalRows ω₂ ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ = (hist.get r).2)) →
      ∀ (T' : EvalQueryTree c mVec n k Out)
        (hist : List (Query × Ans))
        (seen : ∀ ι : Fin c, Finset (Fin (mVec ι) → F2)),
        (hist.map Prod.fst).Nodup →
        (∀ ι : Fin c, ∀ x, x ∈ seen ι ↔ (⟨ι, x⟩ : Query) ∈ hist.map Prod.fst) →
        (∀ ι : Fin c, (seen ι).card ≤ T_ev) →
        T'.RespectsBudget T_ev seen →
        ∀ out₀ : Out,
          d₁.prob (fun ω₁ =>
            (∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧
            T'.runWithOracle (evalOracle ω₁) = out₀) =
          d₂.prob (fun ω₂ =>
            (∀ r : Fin hist.length,
              if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ∧
            EvalQueryTree.runFromLPNAux
              (Matrix.of (fun r i => (evalRows ω₂ r).1 i),
               Matrix.of (fun r j => (evalRows ω₂ r).2 j)) hist T' = out₀) := by
    intro Ω₁ Ω₂ d₁ evalOracle d₂ evalRows hmatch T'
    have hcount_hist : ∀ (hist : List (Query × Ans))
        (seen : ∀ ι : Fin c, Finset (Fin (mVec ι) → F2)),
        (hist.map Prod.fst).Nodup →
        (∀ ι : Fin c, ∀ x, x ∈ seen ι ↔ (⟨ι, x⟩ : Query) ∈ hist.map Prod.fst) →
        (∀ ι : Fin c, (seen ι).card ≤ T_ev) →
        (∀ ι : Fin c, ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length ≤ T_ev) ∧
        hist.length ≤ c * T_ev := by
      intro hist seen hnodup hseen hcard
      have hper : ∀ ι : Fin c,
          ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length ≤ T_ev := by
        intro ι
        have hnd_f : ((hist.map Prod.fst).filter (fun q => q.1 = ι)).Nodup :=
          hnodup.filter _
        rw [← List.toFinset_card_of_nodup hnd_f]
        refine (Finset.card_le_card (t := (seen ι).map
          ⟨fun x => (⟨ι, x⟩ : Query), fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩) ?_).trans ?_
        · intro q hq
          rw [List.mem_toFinset, List.mem_filter] at hq
          rcases q with ⟨ι', x'⟩
          have hEq : ι' = ι := of_decide_eq_true hq.2
          subst hEq
          rw [Finset.mem_map]
          exact ⟨x', (hseen ι' x').mpr hq.1, rfl⟩
        · rw [Finset.card_map]; exact hcard ι
      refine ⟨hper, ?_⟩
      have hsum_len : (hist.map Prod.fst).length ≤ ∑ _ι : Fin c, T_ev := by
        rw [← List.toFinset_card_of_nodup hnodup]
        calc
          (hist.map Prod.fst).toFinset.card
            ≤ ((Finset.univ : Finset (Fin c)).biUnion
                (fun ι => (hist.map Prod.fst).toFinset.filter (fun q => q.1 = ι))).card := by
                refine Finset.card_le_card fun q hq => ?_
                rw [Finset.mem_biUnion]
                exact ⟨q.1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
          _ ≤ ∑ ι : Fin c, ((hist.map Prod.fst).toFinset.filter (fun q => q.1 = ι)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _ι : Fin c, T_ev := by
                refine Finset.sum_le_sum fun ι _ => ?_
                have hnd_f : ((hist.map Prod.fst).filter (fun q => q.1 = ι)).Nodup :=
                  hnodup.filter _
                have heq_fs :
                    (hist.map Prod.fst).toFinset.filter (fun q => q.1 = ι) =
                    ((hist.map Prod.fst).filter (fun q => q.1 = ι)).toFinset := by
                  ext q; simp
                rw [heq_fs, List.toFinset_card_of_nodup hnd_f]
                exact hper ι
      simpa using hsum_len
    have nodup_snoc : ∀ {α : Type} {l : List α} {a : α},
        l.Nodup → a ∉ l → (l ++ [a]).Nodup := by
      intro α l a hnd ha
      induction l with
      | nil => simp
      | cons b bs ih =>
          rw [List.cons_append, List.nodup_cons]
          rw [List.nodup_cons] at hnd
          rw [List.mem_cons, not_or] at ha
          refine ⟨?_, ih hnd.2 ha.2⟩
          rw [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hnd.1, Ne.symm ha.1⟩
    have get_snoc_lt : ∀ {α : Type} (l : List α) (a : α) (i : ℕ) (hi : i < l.length)
        (hi' : i < (l ++ [a]).length),
        (l ++ [a]).get ⟨i, hi'⟩ = l.get ⟨i, hi⟩ := by
      intro α l a
      induction l with
      | nil => intro i hi; exact (Nat.not_lt_zero i hi).elim
      | cons _ bs ih =>
          intro i hi hi'
          cases i with
          | zero => rfl
          | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
    have get_snoc_eq : ∀ {α : Type} (l : List α) (a : α)
        (hi' : l.length < (l ++ [a]).length),
        (l ++ [a]).get ⟨l.length, hi'⟩ = a := by
      intro α l a
      induction l with
      | nil => intro _; rfl
      | cons _ bs ih => intro hi'; exact ih (Nat.lt_of_succ_lt_succ hi')
    induction T' with
    | leaf o =>
        intro hist seen hnodup hseen hcard _ out₀
        obtain ⟨hper, hlen⟩ := hcount_hist hist seen hnodup hseen hcard
        by_cases ho : o = out₀
        · subst ho
          have hL : d₁.prob (fun ω₁ => (∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧ o = o) =
              d₁.prob (fun ω₁ => ∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) := by
            unfold FinDist.prob; simp
          have hR : d₂.prob (fun ω₂ =>
              (∀ r : Fin hist.length,
                if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ∧
                o = o) =
              d₂.prob (fun ω₂ => ∀ r : Fin hist.length,
                evalRows ω₂ ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ = (hist.get r).2) := by
            unfold FinDist.prob
            refine FinDist.expect_congr _ fun ω₂ _ => ?_
            have hiff :
                ((∀ r : Fin hist.length,
                  if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ∧
                  True) ↔
                (∀ r : Fin hist.length,
                  evalRows ω₂ ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ = (hist.get r).2) := by
              simp only [and_true]
              refine forall_congr' fun r => ?_
              rw [dif_pos (lt_of_lt_of_le r.2 hlen)]
            by_cases h1 : ∀ r : Fin hist.length,
                evalRows ω₂ ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ = (hist.get r).2
            · have h2 := (and_true _).mp (hiff.mpr h1)
              rw [@if_pos _ _ ⟨h2, rfl⟩, @if_pos _ _ h1]
            · have h2 : ¬ ((∀ r : Fin hist.length,
                  if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ∧
                  o = o) :=
                fun ⟨h, _⟩ => h1 (hiff.mp ⟨h, trivial⟩)
              rw [@if_neg _ _ h2, @if_neg _ _ h1]
          dsimp only [EvalQueryTree.runWithOracle, EvalQueryTree.runFromLPNAux]
          rw [hL, hR]
          exact hmatch hist hnodup hper hlen
        · unfold FinDist.prob EvalQueryTree.runWithOracle EvalQueryTree.runFromLPNAux
          simp [ho, FinDist.expect_const]
    | query ι x next ih =>
        intro hist seen hnodup hseen hcard hbud out₀
        rcases hbud with ⟨hins_le, hnext_bud⟩
        let q : Query := ⟨ι, x⟩
        cases hlook : @assocLookup _ _ (Sigma.instDecidableEqSigma) hist q with
        | some ans₀ =>
            have hmem_pair : (q, ans₀) ∈ hist := assocLookup_mem hlook
            have hmem_q : q ∈ hist.map Prod.fst := List.mem_map_of_mem hmem_pair
            have hseen_upd : Function.update seen ι (insert x (seen ι)) = seen := by
              ext ι' y
              by_cases hι : ι' = ι
              · subst hι
                simp only [Function.update_self, Finset.mem_insert]
                exact ⟨fun h => h.elim (fun hy => hy ▸ (hseen ι' x).mpr hmem_q) id, Or.inr⟩
              · simp [Function.update_of_ne hι]
            have hbud' : (next ans₀).RespectsBudget T_ev seen := by
              simpa [hseen_upd] using hnext_bud ans₀
            have hL :
                d₁.prob (fun ω₁ =>
                  (∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧
                  (next ans₀).runWithOracle (evalOracle ω₁) = out₀) =
                d₁.prob (fun ω₁ =>
                  (∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧
                  (EvalQueryTree.query ι x next).runWithOracle (evalOracle ω₁) = out₀) := by
              unfold FinDist.prob
              refine FinDist.expect_congr _ fun ω₁ _ => ?_
              by_cases hF : ∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2
              · have hFq : evalOracle ω₁ ⟨ι, x⟩ = ans₀ := hF (q, ans₀) hmem_pair
                have hrun : (EvalQueryTree.query ι x next).runWithOracle (evalOracle ω₁) =
                    (next ans₀).runWithOracle (evalOracle ω₁) := by
                  dsimp [EvalQueryTree.runWithOracle]; rw [hFq]
                by_cases hout : (next ans₀).runWithOracle (evalOracle ω₁) = out₀
                · rw [@if_pos _ _ ⟨hF, hout⟩, @if_pos _ _ ⟨hF, hrun.trans hout⟩]
                · rw [@if_neg _ _ (fun h => hout h.2),
                      @if_neg _ _ (fun h => hout (hrun.symm.trans h.2))]
              · rw [@if_neg _ _ (not_and_of_not_left _ hF), @if_neg _ _ (not_and_of_not_left _ hF)]
            rw [← hL]
            simpa [EvalQueryTree.runFromLPNAux, q, hlook] using
              ih ans₀ hist seen hnodup hseen hcard hbud' out₀
        | none =>
            have hnot_q : q ∉ hist.map Prod.fst := assocLookup_none hlook
            let seen' := Function.update seen ι (insert x (seen ι))
            have hnd' : ∀ ans : Ans, ((hist ++ [(q, ans)]).map Prod.fst).Nodup := by
              intro ans
              rw [List.map_append]
              exact nodup_snoc hnodup hnot_q
            have hseen' : ∀ (ans : Ans) (ι' : Fin c) (y : Fin (mVec ι') → F2),
                y ∈ seen' ι' ↔ (⟨ι', y⟩ : Query) ∈ (hist ++ [(q, ans)]).map Prod.fst := by
              intro ans ι' y
              rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton]
              by_cases hι : ι' = ι
              · subst hι
                simp only [seen', Function.update_self, Finset.mem_insert, hseen ι' y, q,
                  Sigma.mk.inj_iff, true_and, heq_eq_eq]
                tauto
              · simp only [seen', Function.update_of_ne hι, hseen ι' y, q, Sigma.mk.inj_iff,
                  hι, false_and, or_false]
            have hcard' : ∀ ι' : Fin c, (seen' ι').card ≤ T_ev := by
              intro ι'
              by_cases hι : ι' = ι
              · subst hι; simpa [seen'] using hins_le
              · simpa [seen', Function.update_of_ne hι] using hcard ι'
            have hlt_N : hist.length < c * T_ev := by
              have ⟨_, hlen1⟩ := hcount_hist (hist ++ [(q, (0, 0))]) seen'
                (hnd' (0, 0)) (hseen' (0, 0)) hcard'
              rw [List.length_append, List.length_singleton] at hlen1
              omega
            have hL_sum :
                d₁.prob (fun ω₁ =>
                  (∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧
                  (EvalQueryTree.query ι x next).runWithOracle (evalOracle ω₁) = out₀) =
                ∑ ans : Ans, d₁.prob (fun ω₁ =>
                  (∀ entry ∈ hist ++ [(q, ans)], evalOracle ω₁ entry.1 = entry.2) ∧
                  (next ans).runWithOracle (evalOracle ω₁) = out₀) := by
              unfold FinDist.prob
              rw [← FinDist.expect_finset_sum]
              refine FinDist.expect_congr _ fun ω₁ _ => ?_
              rw [Finset.sum_eq_single (evalOracle ω₁ q)]
              · have hiff :
                    ((∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧
                      (EvalQueryTree.query ι x next).runWithOracle (evalOracle ω₁) = out₀) ↔
                    ((∀ entry ∈ hist ++ [(q, evalOracle ω₁ q)], evalOracle ω₁ entry.1 = entry.2) ∧
                      (next (evalOracle ω₁ q)).runWithOracle (evalOracle ω₁) = out₀) := by
                  dsimp [EvalQueryTree.runWithOracle]
                  refine and_congr ?_ Iff.rfl
                  simp only [List.mem_append, List.mem_singleton]
                  exact ⟨fun h entry he => he.elim (h entry) (fun hEq => by subst hEq; rfl),
                         fun h entry he => h entry (Or.inl he)⟩
                by_cases h1 : (∀ entry ∈ hist, evalOracle ω₁ entry.1 = entry.2) ∧
                    (EvalQueryTree.query ι x next).runWithOracle (evalOracle ω₁) = out₀
                · rw [@if_pos _ _ h1, @if_pos _ _ (hiff.mp h1)]
                · rw [@if_neg _ _ h1, @if_neg _ _ (mt hiff.mpr h1)]
              · intro ans _ hne
                refine @if_neg _ _ ?_ _ _ _
                rintro ⟨hall, _⟩
                exact hne (hall (q, ans) (List.mem_append_right _ (List.Mem.head _))).symm
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            have hR_sum :
                d₂.prob (fun ω₂ =>
                  (∀ r : Fin hist.length,
                    if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ∧
                  EvalQueryTree.runFromLPNAux
                    (Matrix.of (fun r i => (evalRows ω₂ r).1 i),
                     Matrix.of (fun r j => (evalRows ω₂ r).2 j))
                    hist (EvalQueryTree.query ι x next) = out₀) =
                ∑ ans : Ans, d₂.prob (fun ω₂ =>
                  (∀ r : Fin (hist ++ [(q, ans)]).length,
                    if h : r.1 < c * T_ev then
                      evalRows ω₂ ⟨r.1, h⟩ = ((hist ++ [(q, ans)]).get r).2
                    else False) ∧
                  EvalQueryTree.runFromLPNAux
                    (Matrix.of (fun r i => (evalRows ω₂ r).1 i),
                     Matrix.of (fun r j => (evalRows ω₂ r).2 j))
                    (hist ++ [(q, ans)]) (next ans) = out₀) := by
              unfold FinDist.prob
              rw [← FinDist.expect_finset_sum]
              refine FinDist.expect_congr _ fun ω₂ _ => ?_
              let ansω : Ans := evalRows ω₂ ⟨hist.length, hlt_N⟩
              have hansω_eq :
                  ((fun i => (evalRows ω₂ ⟨hist.length, hlt_N⟩).1 i),
                   (fun j => (evalRows ω₂ ⟨hist.length, hlt_N⟩).2 j)) = ansω :=
                Prod.ext rfl rfl
              rw [Finset.sum_eq_single ansω]
              · have hstep_aux :
                    EvalQueryTree.runFromLPNAux
                      (Matrix.of (fun r i => (evalRows ω₂ r).1 i),
                       Matrix.of (fun r j => (evalRows ω₂ r).2 j))
                      hist (EvalQueryTree.query ι x next) =
                    EvalQueryTree.runFromLPNAux
                      (Matrix.of (fun r i => (evalRows ω₂ r).1 i),
                       Matrix.of (fun r j => (evalRows ω₂ r).2 j))
                      (hist ++ [(q, ansω)]) (next ansω) := by
                  simp only [EvalQueryTree.runFromLPNAux, q, hlook, dif_pos hlt_N,
                    Matrix.of_apply, hansω_eq]
                have hiff :
                    (∀ r : Fin hist.length,
                      if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ↔
                    (∀ r : Fin (hist ++ [(q, ansω)]).length,
                      if h : r.1 < c * T_ev then
                        evalRows ω₂ ⟨r.1, h⟩ = ((hist ++ [(q, ansω)]).get r).2
                      else False) := by
                  constructor
                  · intro h r
                    by_cases hr_lt : r.1 < hist.length
                    · have hprev := h ⟨r.1, hr_lt⟩
                      rw [dif_pos (lt_trans hr_lt hlt_N)] at hprev ⊢
                      rw [get_snoc_lt hist (q, ansω) r.1 hr_lt r.2]
                      exact hprev
                    · have hr_len : r.1 < hist.length + 1 := by
                        simpa only [List.length_append, List.length_singleton] using r.2
                      have hr_eq : r.1 = hist.length := by omega
                      have hr' : r = ⟨hist.length, by simp⟩ := Fin.ext hr_eq
                      subst hr'
                      rw [dif_pos hlt_N, get_snoc_eq hist (q, ansω)]
                  · intro h r
                    have hr' : r.1 < (hist ++ [(q, ansω)]).length := by
                      rw [List.length_append, List.length_singleton]; omega
                    have hcurr := h ⟨r.1, hr'⟩
                    rw [dif_pos (lt_trans r.2 hlt_N)] at hcurr ⊢
                    rw [get_snoc_lt hist (q, ansω) r.1 r.2 hr'] at hcurr
                    exact hcurr
                by_cases hA : (∀ r : Fin hist.length,
                    if h : r.1 < c * T_ev then evalRows ω₂ ⟨r.1, h⟩ = (hist.get r).2 else False) ∧
                    EvalQueryTree.runFromLPNAux
                      (Matrix.of (fun r i => (evalRows ω₂ r).1 i),
                       Matrix.of (fun r j => (evalRows ω₂ r).2 j))
                      (hist ++ [(q, ansω)]) (next ansω) = out₀
                · rw [@if_pos _ _ ⟨hA.1, hstep_aux.trans hA.2⟩,
                      @if_pos _ _ ⟨hiff.mp hA.1, hA.2⟩]
                · rw [@if_neg _ _ (fun ⟨h1, h2⟩ => hA ⟨h1, hstep_aux.symm.trans h2⟩),
                      @if_neg _ _ (fun ⟨h1, h2⟩ => hA ⟨hiff.mpr h1, h2⟩)]
              · intro ans _ hne
                refine @if_neg _ _ ?_ _ _ _
                rintro ⟨hall, _⟩
                have hlast := hall ⟨hist.length, by simp⟩
                rw [dif_pos hlt_N, get_snoc_eq hist (q, ans)] at hlast
                exact hne hlast.symm
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            rw [hL_sum, hR_sum]
            refine Finset.sum_congr rfl fun ans _ => ?_
            exact ih ans (hist ++ [(q, ans)]) seen' (hnd' ans) (hseen' ans) hcard'
              (hnext_bud ans) out₀
  have hlist_forall : ∀ {α : Type} (l : List α) (P : α → Prop),
      (∀ e ∈ l, P e) ↔ (∀ r : Fin l.length, P (l.get r)) := fun l P =>
    ⟨fun h r => h _ (List.get_mem l r),
     fun h e he => by obtain ⟨r, rfl⟩ := List.mem_iff_get.mp he; exact h r⟩
  have hhist_real : ∀ (S' : Matrix (Fin n) (Fin k) F2)
      (hist : List (Query × Ans)),
      (hist.map Prod.fst).Nodup →
      (∀ ι : Fin c, ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length ≤ T_ev) →
      (hlen : hist.length ≤ c * T_ev) →
      ((FinDist.piFintype fun ι : Fin c =>
          FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).prod
        (FinDist.piFintype fun _ : Fin k =>
          FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).prob
        (fun ⟨U, E⟩ =>
          ∀ entry ∈ hist,
            ((fun i => (U entry.1.1 i).1.eval entry.1.2),
             (fun j => (∑ i : Fin n, S' i j * (U entry.1.1 i).1.eval entry.1.2) +
                       (E j entry.1.1).1.eval entry.1.2)) = entry.2) =
      ((FinDist.unifType (Matrix (Fin (c * T_ev)) (Fin n) F2)).prod
        (FinDist.berMat (c * T_ev) k p hp0 hp1)).prob
        (fun ⟨A, Elpn⟩ =>
          ∀ r : Fin hist.length,
            ((fun i => A ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ i),
             (fun j => (A * S' + Elpn) ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j)) = (hist.get r).2) := by
    intro S' hist hnodup hper hlen
    let rowWeight : Ans → ℝ := fun ans =>
      ((2 : ℝ) ^ n)⁻¹ *
      (FinDist.berVec k p hp0 hp1).pmf
        (fun j => ans.2 j - ∑ i : Fin n, S' i j * ans.1 i)
    have hlpn_eq :
        ((FinDist.unifType (Matrix (Fin (c * T_ev)) (Fin n) F2)).prod
          (FinDist.berMat (c * T_ev) k p hp0 hp1)).prob
          (fun ⟨A, Elpn⟩ =>
            ∀ r : Fin hist.length,
              ((fun i => A ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ i),
               (fun j => (A * S' + Elpn) ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j)) = (hist.get r).2) =
        ∏ r : Fin hist.length, rowWeight (hist.get r).2 := by
      let dRow : FinDist ((Fin n → F2) × (Fin k → F2)) :=
        (FinDist.unifType (Fin n → F2)).prod (FinDist.berVec k p hp0 hp1)
      have hrow_pmf : ∀ ans : Ans,
          dRow.expect (fun row =>
            if (row.1, fun j => (∑ i : Fin n, row.1 i * S' i j) + row.2 j) = ans
            then (1 : ℝ) else 0) =
          rowWeight ans := by
        intro ⟨a₀, y₀⟩
        unfold dRow rowWeight
        rw [FinDist.expect_prod]
        have hinner : ∀ a : Fin n → F2,
            (FinDist.berVec k p hp0 hp1).expect (fun e =>
              if (a, fun j => (∑ i : Fin n, a i * S' i j) + e j) = (a₀, y₀)
              then (1 : ℝ) else 0) =
            (FinDist.berVec k p hp0 hp1).pmf
              (fun j => y₀ j - ∑ i : Fin n, S' i j * a₀ i) *
              (if a = a₀ then (1 : ℝ) else 0) := by
          intro a
          by_cases ha : a = a₀
          · subst ha
            rw [if_pos rfl, mul_one]
            have hmul : ∀ j : Fin k, (∑ i : Fin n, a i * S' i j) = ∑ i : Fin n, S' i j * a i :=
              fun j => Finset.sum_congr rfl fun i _ => mul_comm _ _
            have hiff : ∀ e : Fin k → F2,
                ((a, fun j => (∑ i : Fin n, a i * S' i j) + e j) = (a, y₀)) ↔
                (e = fun j => y₀ j - ∑ i : Fin n, S' i j * a i) := by
              intro e
              simp only [Prod.mk.injEq, true_and, funext_iff, hmul]
              exact forall_congr' fun j =>
                ⟨fun h => by rw [← h, add_sub_cancel_left],
                 fun h => by rw [h, add_sub_cancel]⟩
            refine (FinDist.expect_congr _ fun e _ => ?_).trans
              (expect_ite_eq_pmf _ _ (fun _ => inferInstance))
            by_cases he : e = fun j => y₀ j - ∑ i : Fin n, S' i j * a i
            · rw [if_pos ((hiff e).mpr he), if_pos he]
            · rw [if_neg (mt (hiff e).mp he), if_neg he]
          · rw [if_neg ha, mul_zero]
            refine (FinDist.expect_congr _ fun e _ => ?_).trans (FinDist.expect_const _ 0)
            exact if_neg (fun h => ha (Prod.mk.inj h).1)
        rw [FinDist.expect_congr _ (fun a _ => hinner a), FinDist.expect_smul,
          expect_ite_eq_pmf (FinDist.unifType (Fin n → F2)) a₀ _,
          FinDist.pmf_unifType, Fintype.card_pi, ZMod.card]
        simp only [Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      have hmat_eq :
          (FinDist.unifType (Matrix (Fin (c * T_ev)) (Fin n) F2)).prod
            (FinDist.berMat (c * T_ev) k p hp0 hp1) =
          (FinDist.piFintype fun _ : Fin (c * T_ev) => dRow).map
            (fun rows => (Matrix.of (fun r i => (rows r).1 i),
                          Matrix.of (fun r j => (rows r).2 j))) := by
        ext ⟨A, Elpn⟩
        rw [FinDist.pmf_map_fintype, pmf_prod_eq]
        have hfilt : Finset.univ.filter
            (fun rows : Fin (c * T_ev) → (Fin n → F2) × (Fin k → F2) =>
              (Matrix.of (fun r i => (rows r).1 i),
               Matrix.of (fun r j => (rows r).2 j)) = (A, Elpn)) =
            {fun r => (fun i => A r i, fun j => Elpn r j)} := by
          ext rows
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, ← Matrix.ext_iff, Matrix.of_apply, funext_iff]
          exact ⟨fun ⟨h1, h2⟩ r => Prod.ext (funext (h1 r)) (funext (h2 r)),
                 fun h => ⟨fun r i => congrFun (congrArg Prod.fst (h r)) i,
                           fun r j => congrFun (congrArg Prod.snd (h r)) j⟩⟩
        rw [hfilt, Finset.sum_singleton, FinDist.pmf_piFintype]
        simp_rw [dRow, pmf_prod_eq, Finset.prod_mul_distrib]
        congr 1
        · rw [FinDist.pmf_unifType]
          change ((Fintype.card (Fin (c * T_ev) → Fin n → F2) : ℝ))⁻¹ = _
          simp only [FinDist.pmf_unifType, Fintype.card_pi, ZMod.card, Finset.prod_const,
            Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
        · unfold FinDist.berMat
          change ((FinDist.piFintype fun _ : Fin (c * T_ev) × Fin k => FinDist.ber p hp0 hp1).map
            (fun f => Matrix.of (fun r j => f (r, j)))).pmf Elpn = _
          rw [FinDist.pmf_map_fintype]
          have hEfilt : Finset.univ.filter
              (fun f : Fin (c * T_ev) × Fin k → F2 =>
                Matrix.of (fun r j => f (r, j)) = Elpn) =
              {fun p_idx => Elpn p_idx.1 p_idx.2} := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              ← Matrix.ext_iff, Matrix.of_apply, funext_iff, Prod.forall]
          rw [hEfilt, Finset.sum_singleton, FinDist.pmf_piFintype]
          simp_rw [FinDist.berVec, FinDist.pmf_piFintype]
          rw [Fintype.prod_prod_type]
      rw [hmat_eq, FinDist.prob_map]
      let embRow : Fin hist.length ↪ Fin (c * T_ev) :=
        ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hlen⟩, fun ⦃_ _⦄ h => Fin.ext (Fin.mk.inj h)⟩
      let gRow : Fin (c * T_ev) → ((Fin n → F2) × (Fin k → F2)) → ℝ := fun idx row =>
        if h : idx.1 < hist.length then
          if (row.1, fun j => (∑ i : Fin n, row.1 i * S' i j) + row.2 j) =
             (hist.get ⟨idx.1, h⟩).2 then 1 else 0
        else 1
      have hr_dif : ∀ (r : Fin hist.length) (row : (Fin n → F2) × (Fin k → F2)),
          gRow (embRow r) row =
            if (row.1, fun j => (∑ i : Fin n, row.1 i * S' i j) + row.2 j) =
               (hist.get r).2 then (1 : ℝ) else 0 := by
        intro r row
        change (if h : r.1 < hist.length then
            if (row.1, fun j => (∑ i : Fin n, row.1 i * S' i j) + row.2 j) =
               (hist.get ⟨r.1, h⟩).2 then (1 : ℝ) else 0
          else 1) = _
        rw [dif_pos r.2]
      have hrew_ind : ∀ rows : Fin (c * T_ev) → (Fin n → F2) × (Fin k → F2),
          (@ite ℝ (∀ r : Fin hist.length,
              ((fun i => (rows ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).1 i),
               (fun j => (Matrix.of (fun r' i => (rows r').1 i) * S' +
                 Matrix.of (fun r' j' => (rows r').2 j'))
                 ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j)) = (hist.get r).2)
            (Classical.propDecidable _) 1 0) =
          ∏ idx ∈ (Finset.univ : Finset (Fin hist.length)).map embRow, gRow idx (rows idx) := by
        intro rows
        have hmat_mul : ∀ r : Fin hist.length,
            (fun j => (Matrix.of (fun r' i => (rows r').1 i) * S' +
              Matrix.of (fun r' j' => (rows r').2 j'))
              ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j) =
            (fun j => (∑ i : Fin n, (rows ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).1 i * S' i j) +
              (rows ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).2 j) := by
          intro r; ext j; simp [Matrix.add_apply, Matrix.mul_apply]
        by_cases hall : ∀ r : Fin hist.length,
            ((fun i => (rows ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).1 i),
             (fun j => (Matrix.of (fun r' i => (rows r').1 i) * S' +
               Matrix.of (fun r' j' => (rows r').2 j'))
               ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j)) = (hist.get r).2
        · rw [@if_pos _ _ hall, Finset.prod_map]
          symm
          refine Finset.prod_eq_one fun r _ => ?_
          have hr := hall r
          rw [hmat_mul r] at hr
          rw [hr_dif r (rows (embRow r))]
          exact if_pos hr
        · rw [@if_neg _ _ hall, Finset.prod_map]
          push Not at hall
          obtain ⟨r, hr⟩ := hall
          rw [hmat_mul r] at hr
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          rw [hr_dif r (rows (embRow r))]
          exact if_neg hr
      unfold FinDist.prob
      dsimp only [Matrix.of_apply]
      refine (FinDist.expect_congr _ (fun rows _ => hrew_ind rows)).trans ?_
      rw [FinDist.expect_piFintype_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [FinDist.expect_congr _ (fun row _ => hr_dif r row)]
      exact hrow_pmf (hist.get r).2
    have htbl_eq :
        ((FinDist.piFintype fun ι : Fin c =>
            FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).prod
          (FinDist.piFintype fun _ : Fin k =>
            FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).prob
          (fun ⟨U, E⟩ =>
            ∀ entry ∈ hist,
              ((fun i => (U entry.1.1 i).1.eval entry.1.2),
               (fun j => (∑ i : Fin n, S' i j * (U entry.1.1 i).1.eval entry.1.2) +
                         (E j entry.1.1).1.eval entry.1.2)) = entry.2) =
        ∏ r : Fin hist.length, rowWeight (hist.get r).2 := by
      classical
      let dTable : ∀ ι : Fin c,
          FinDist ((Fin n → RM (h_mask * dStar) (mVec ι)) ×
            (Fin k → RM (h_mask * dStar) (mVec ι))) := fun ι =>
        (FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).prod
          (FinDist.piFintype fun _ : Fin k => ERM dStar (mVec ι) h_mask L_sum)
      have hfactor_tables :
          ((FinDist.piFintype fun ι : Fin c =>
              FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).prod
            (FinDist.piFintype fun _ : Fin k =>
              FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)) =
          (FinDist.piFintype dTable).map
            (fun T => (fun ι => (T ι).1, fun j ι => (T ι).2 j)) := by
        ext ⟨U, E⟩
        rw [FinDist.pmf_map_fintype, pmf_prod_eq]
        have hfilt : Finset.univ.filter
            (fun T : ∀ ι : Fin c, (Fin n → RM (h_mask * dStar) (mVec ι)) ×
                (Fin k → RM (h_mask * dStar) (mVec ι)) =>
              ((fun ι => (T ι).1, fun j ι => (T ι).2 j) :
                (∀ ι, Fin n → RM (h_mask * dStar) (mVec ι)) ×
                (Fin k → ∀ ι, RM (h_mask * dStar) (mVec ι))) = (U, E)) =
            {fun ι => (U ι, fun j => E j ι)} := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, funext_iff]
          exact ⟨fun ⟨h1, h2⟩ ι => Prod.ext (funext (h1 ι)) (funext fun j => h2 j ι),
                 fun h => ⟨fun ι i => congrFun (congrArg Prod.fst (h ι)) i,
                           fun j ι => congrFun (congrArg Prod.snd (h ι)) j⟩⟩
        rw [hfilt, Finset.sum_singleton]
        symm
        have hprod_dTable : ∀ ι : Fin c,
            (dTable ι).pmf (U ι, fun j => E j ι) =
            (FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).pmf (U ι) *
              (FinDist.piFintype fun _ : Fin k => ERM dStar (mVec ι) h_mask L_sum).pmf
                (fun j => E j ι) :=
          fun ι => pmf_prod_eq _ _ _ _
        rw [FinDist.pmf_piFintype, Finset.prod_congr rfl (fun ι _ => hprod_dTable ι),
          Finset.prod_mul_distrib]
        congr 1
        · simp only [FinDist.pmf_piFintype]
        · simp only [FinDist.pmf_piFintype]
          rw [Finset.prod_comm]
      rw [hfactor_tables, FinDist.prob_map]
      let idxOfTable : Fin c → Finset (Fin hist.length) := fun ι =>
        Finset.univ.filter (fun r : Fin hist.length => (hist.get r).1.1 = ι)
      let castPt : ∀ {ι : Fin c} (q : Query), q.1 = ι → (Fin (mVec ι) → F2) :=
        fun q h => h ▸ q.2
      have hcastPt_inj : ∀ {ι : Fin c} (q₁ q₂ : Query) (hq₁ : q₁.1 = ι) (hq₂ : q₂.1 = ι),
          castPt q₁ hq₁ = castPt q₂ hq₂ → q₁ = q₂ := by
        intro ι ⟨ι₁, x₁⟩ ⟨ι₂, x₂⟩ hq₁ hq₂ hEq
        dsimp at hq₁ hq₂; subst hq₁; subst hq₂
        dsimp [castPt] at hEq; rw [hEq]
      let ptSub : ∀ (ι : Fin c), {r : Fin hist.length // r ∈ idxOfTable ι} → (Fin (mVec ι) → F2) :=
        fun _ r => castPt (hist.get r.1).1 (Finset.mem_filter.mp r.2).2
      have hcastPt_eval : ∀ (T : ∀ ι : Fin c,
            (Fin n → RM (h_mask * dStar) (mVec ι)) × (Fin k → RM (h_mask * dStar) (mVec ι)))
          (q : Query) {ι : Fin c} (hq : q.1 = ι),
          ((fun i => ((T q.1).1 i).1.eval q.2),
           (fun j => (∑ i : Fin n, S' i j * ((T q.1).1 i).1.eval q.2) +
                     ((T q.1).2 j).1.eval q.2)) =
          ((fun i => ((T ι).1 i).1.eval (castPt q hq)),
           (fun j => (∑ i : Fin n, S' i j * ((T ι).1 i).1.eval (castPt q hq)) +
                     ((T ι).2 j).1.eval (castPt q hq))) := by
        intro T ⟨ι', x'⟩ ι hq; dsimp at hq; subst hq; rfl
      have hall_iff : ∀ T : ∀ ι : Fin c,
          (Fin n → RM (h_mask * dStar) (mVec ι)) × (Fin k → RM (h_mask * dStar) (mVec ι)),
          (@ite ℝ (∀ entry ∈ hist,
              ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
               (fun j => (∑ i : Fin n, S' i j * ((T entry.1.1).1 i).1.eval entry.1.2) +
                         ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2)
            (Classical.propDecidable _) 1 0) =
          ∏ ι ∈ (Finset.univ : Finset (Fin c)),
            @ite ℝ (∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
              ((fun i => ((T ι).1 i).1.eval (ptSub ι r)),
               (fun j => (∑ i : Fin n, S' i j * ((T ι).1 i).1.eval (ptSub ι r)) +
                         ((T ι).2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
              (Classical.propDecidable _) 1 0 := by
        intro T
        have heq_prop :
            (∀ entry ∈ hist,
              ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
               (fun j => (∑ i : Fin n, S' i j * ((T entry.1.1).1 i).1.eval entry.1.2) +
                         ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2) ↔
            (∀ ι : Fin c, ∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
              ((fun i => ((T ι).1 i).1.eval (ptSub ι r)),
               (fun j => (∑ i : Fin n, S' i j * ((T ι).1 i).1.eval (ptSub ι r)) +
                         ((T ι).2 j).1.eval (ptSub ι r))) = (hist.get r.1).2) := by
          rw [hlist_forall]
          constructor
          · intro h ι r
            exact (hcastPt_eval T (hist.get r.1).1 (Finset.mem_filter.mp r.2).2).symm.trans (h r.1)
          · intro h r
            have hr_mem : r ∈ idxOfTable (hist.get r).1.1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
            exact (hcastPt_eval T (hist.get r).1 (Finset.mem_filter.mp hr_mem).2).trans
              (h (hist.get r).1.1 ⟨r, hr_mem⟩)
        by_cases hP : ∀ entry ∈ hist,
            ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
             (fun j => (∑ i : Fin n, S' i j * ((T entry.1.1).1 i).1.eval entry.1.2) +
                       ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2
        · rw [@if_pos _ _ hP]
          symm
          exact Finset.prod_eq_one fun ι _ => @if_pos _ _ (heq_prop.mp hP ι) _ _ _
        · rw [@if_neg _ _ hP]
          obtain ⟨ι, hι⟩ := not_forall.mp (mt heq_prop.mpr hP)
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ ι) (@if_neg _ _ hι _ _ _)
      unfold FinDist.prob
      dsimp only
      refine (FinDist.expect_congr _ (fun T _ => hall_iff T)).trans ?_
      rw [FinDist.expect_piFintype_prod dTable Finset.univ
        (fun ι Ti => @ite ℝ (∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
            ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
             (fun j => (∑ i : Fin n, S' i j * (Ti.1 i).1.eval (ptSub ι r)) +
                       (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
          (Classical.propDecidable _) 1 0)]
      have hsingle_tbl : ∀ ι : Fin c,
          (dTable ι).expect (fun Ti =>
            @ite ℝ (∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
              ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
               (fun j => (∑ i : Fin n, S' i j * (Ti.1 i).1.eval (ptSub ι r)) +
                         (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
              (Classical.propDecidable _) 1 0) =
          ∏ r ∈ idxOfTable ι, rowWeight (hist.get r).2 := by
        intro ι
        let Sub := {r : Fin hist.length // r ∈ idxOfTable ι}
        let eFin : Fin (Fintype.card Sub) ≃ Sub := (Fintype.equivFin Sub).symm
        let pts : Fin (Fintype.card Sub) → (Fin (mVec ι) → F2) :=
          fun u => ptSub ι (eFin u)
        have hpts_inj : Function.Injective pts := by
          intro u₁ u₂ hEq
          apply eFin.injective; apply Subtype.ext
          have hqEq : (hist.get (eFin u₁).1).1 = (hist.get (eFin u₂).1).1 :=
            hcastPt_inj _ _ _ _ hEq
          have get_map_fst : ∀ (l : List (Query × Ans)) (i : ℕ) (hi : i < l.length)
              (hi' : i < (l.map Prod.fst).length),
              (l.map Prod.fst).get ⟨i, hi'⟩ = (l.get ⟨i, hi⟩).1 := by
            intro l
            induction l with
            | nil => intro i hi; exact (Nat.not_lt_zero i hi).elim
            | cons _ bs ih =>
                intro i hi hi'
                cases i with
                | zero => rfl
                | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
          have hmap_get : ∀ r : Fin hist.length,
              (hist.map Prod.fst).get
                (Fin.cast (by simp : hist.length = (hist.map Prod.fst).length) r) =
                (hist.get r).1 := fun r =>
            get_map_fst hist r.1 r.2 (by rw [List.length_map]; exact r.2)
          have hcast := (List.Nodup.get_inj_iff hnodup).mp
            ((hmap_get _).trans (hqEq.trans (hmap_get _).symm))
          exact Fin.ext (by simpa using congrArg Fin.val hcast)
        have hcard_le : Fintype.card Sub ≤ T_ev := by
          rw [Fintype.card_coe (idxOfTable ι)]
          have hlen_filt : (idxOfTable ι).card =
              ((List.finRange hist.length).filter (fun r => (hist.get r).1.1 = ι)).length := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange hist.length).filter _)]
            congr 1; ext r
            simp [idxOfTable]
          have hmap_filt :
              ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length =
              ((List.finRange hist.length).filter (fun r => (hist.get r).1.1 = ι)).length := by
            conv_lhs => rw [← List.map_get_finRange hist, List.map_map, List.filter_map]
            rw [List.length_map]; rfl
          rw [hlen_filt, ← hmap_filt]
          exact hper ι
        have hU_pts :
            (FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).map
              (fun Ui (u : Fin (Fintype.card Sub)) (i : Fin n) => (Ui i).1.eval (pts u)) =
            FinDist.piFintype (fun _ : Fin (Fintype.card Sub) => FinDist.unifType (Fin n → F2)) := by
          rw [FinDist.piFintype_unifType]
          let evU : (Fin n → RM (h_mask * dStar) (mVec ι)) →+
              (Fin (Fintype.card Sub) → Fin n → F2) :=
            { toFun := fun Ui u i => (Ui i).1.eval (pts u)
              map_zero' := by ext u i; simp
              map_add' := fun _ _ => by ext u i; simp }
          have hsurjU : Function.Surjective evU := by
            intro target
            have hs1 := rm_dual_eval_surjective (D := h_mask * dStar) pts hpts_inj
              (hcard_le.trans hTev_le_D)
            refine ⟨fun i => Classical.choose (hs1 (fun u => target u i)), ?_⟩
            ext u i
            exact congrFun (Classical.choose_spec (hs1 (fun u' => target u' i))) u
          exact FinDist.map_surjective_addHom_unifType evU hsurjU
        have hE_pts :
            (FinDist.piFintype fun _ : Fin k => ERM dStar (mVec ι) h_mask L_sum).map
              (fun Ei (u : Fin (Fintype.card Sub)) (j : Fin k) => (Ei j).1.eval (pts u)) =
            FinDist.piFintype (fun _ : Fin (Fintype.card Sub) =>
              FinDist.berVec k p hp0 hp1) := by
          have h1col := erm_dual_indep_ber (m := mVec ι) (L_sum := L_sum) hh pts hpts_inj hcard_le
          have hswap_map :
              (FinDist.piFintype fun _ : Fin k => ERM dStar (mVec ι) h_mask L_sum).map
                (fun Ei (u : Fin (Fintype.card Sub)) (j : Fin k) => (Ei j).1.eval (pts u)) =
              ((FinDist.piFintype fun _ : Fin k =>
                (ERM dStar (mVec ι) h_mask L_sum).map (fun E u => E.1.eval (pts u)))).map
                (fun cols u j => cols j u) := by
            rw [piFintype_map]
            ext w
            rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
              FinDist.prob_map, FinDist.prob_map]
          rw [hswap_map, h1col]
          ext w
          rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype]
          have hfiltE : Finset.univ.filter
              (fun cols : Fin k → Fin (Fintype.card Sub) → F2 => (fun u j => cols j u) = w) =
              {fun j u => w u j} := by
            ext cols
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              funext_iff]
            exact ⟨fun h j u => h u j, fun h u j => h j u⟩
          rw [hfiltE, Finset.sum_singleton, FinDist.pmf_piFintype]
          simp_rw [FinDist.berVec, FinDist.pmf_piFintype]
          rw [Finset.prod_comm]
        unfold dTable
        rw [FinDist.expect_prod]
        have hrew_Ti : ∀ (Ui : Fin n → RM (h_mask * dStar) (mVec ι))
            (Ei : Fin k → RM (h_mask * dStar) (mVec ι)),
            (@ite ℝ (∀ r : Sub,
                ((fun i => (Ui i).1.eval (ptSub ι r)),
                 (fun j => (∑ i : Fin n, S' i j * (Ui i).1.eval (ptSub ι r)) +
                           (Ei j).1.eval (ptSub ι r))) = (hist.get r.1).2)
              (Classical.propDecidable _) 1 0) =
            ∏ u ∈ (Finset.univ : Finset (Fin (Fintype.card Sub))),
              (if (fun i => (Ui i).1.eval (pts u)) = (hist.get (eFin u).1).2.1 then (1 : ℝ) else 0) *
              (if (fun j => (Ei j).1.eval (pts u)) =
                  (fun j => (hist.get (eFin u).1).2.2 j -
                    ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i)
                then (1 : ℝ) else 0) := by
          intro Ui Ei
          by_cases hall : ∀ r : Sub,
              ((fun i => (Ui i).1.eval (ptSub ι r)),
               (fun j => (∑ i : Fin n, S' i j * (Ui i).1.eval (ptSub ι r)) +
                         (Ei j).1.eval (ptSub ι r))) = (hist.get r.1).2
          · rw [@if_pos _ _ hall]
            symm
            refine Finset.prod_eq_one fun u _ => ?_
            have hu := hall (eFin u)
            have hu1 : (fun i => (Ui i).1.eval (pts u)) = (hist.get (eFin u).1).2.1 :=
              congrArg Prod.fst hu
            have hu2 : (fun j => (Ei j).1.eval (pts u)) =
                (fun j => (hist.get (eFin u).1).2.2 j -
                  ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i) := by
              ext j
              have hj : (∑ i : Fin n, S' i j * (Ui i).1.eval (pts u)) + (Ei j).1.eval (pts u) =
                  (hist.get (eFin u).1).2.2 j := congrFun (congrArg Prod.snd hu) j
              have hsum : (∑ i : Fin n, S' i j * (Ui i).1.eval (pts u)) =
                  ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [congrFun hu1 i]
              rw [← hj, hsum, add_sub_cancel_left]
            rw [if_pos hu1, if_pos hu2, mul_one]
          · rw [@if_neg _ _ hall]
            obtain ⟨r, hr_ne⟩ := not_forall.mp hall
            let u₀ : Fin (Fintype.card Sub) := eFin.symm r
            have hu₀_eq : eFin u₀ = r := eFin.apply_symm_apply r
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
            by_cases hu1 : (fun i => (Ui i).1.eval (pts u₀)) = (hist.get (eFin u₀).1).2.1
            · have hu2 : (fun j => (Ei j).1.eval (pts u₀)) ≠
                  (fun j => (hist.get (eFin u₀).1).2.2 j -
                    ∑ i : Fin n, S' i j * (hist.get (eFin u₀).1).2.1 i) := by
                intro hEq2
                apply hr_ne
                rw [← hu₀_eq]
                refine Prod.ext hu1 (funext fun j => ?_)
                have hj : (Ei j).1.eval (pts u₀) =
                    (hist.get (eFin u₀).1).2.2 j -
                      ∑ i : Fin n, S' i j * (hist.get (eFin u₀).1).2.1 i :=
                  congrFun hEq2 j
                have hsum : (∑ i : Fin n, S' i j * (Ui i).1.eval (pts u₀)) =
                    ∑ i : Fin n, S' i j * (hist.get (eFin u₀).1).2.1 i := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [congrFun hu1 i]
                change (∑ i : Fin n, S' i j * (Ui i).1.eval (pts u₀)) +
                    (Ei j).1.eval (pts u₀) = (hist.get (eFin u₀).1).2.2 j
                rw [hsum, hj, add_sub_cancel]
              rw [if_neg hu2, mul_zero]
            · rw [if_neg hu1, zero_mul]
        have hEi_val :
            (FinDist.piFintype fun _ : Fin k => ERM dStar (mVec ι) h_mask L_sum).expect
              (fun Ei => ∏ u ∈ (Finset.univ : Finset (Fin (Fintype.card Sub))),
                if (fun j => (Ei j).1.eval (pts u)) =
                  (fun j => (hist.get (eFin u).1).2.2 j -
                    ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i)
                then (1 : ℝ) else 0) =
            ∏ u : Fin (Fintype.card Sub),
              (FinDist.berVec k p hp0 hp1).pmf
                (fun j => (hist.get (eFin u).1).2.2 j -
                  ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i) := by
          have := congrArg (fun d => d.expect (fun M =>
              ∏ u ∈ (Finset.univ : Finset (Fin (Fintype.card Sub))),
                if M u = (fun j => (hist.get (eFin u).1).2.2 j -
                  ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i) then (1 : ℝ) else 0)) hE_pts
          rw [FinDist.expect_map,
            FinDist.expect_piFintype_prod
              (fun _ : Fin (Fintype.card Sub) => FinDist.berVec k p hp0 hp1) Finset.univ
              (fun u v => if v = (fun j => (hist.get (eFin u).1).2.2 j -
                ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i) then (1 : ℝ) else 0)] at this
          rw [this]
          refine Finset.prod_congr rfl fun u _ => expect_ite_eq_pmf _ _ _
        have hUi_val :
            (FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).expect
              (fun Ui => ∏ u ∈ (Finset.univ : Finset (Fin (Fintype.card Sub))),
                if (fun i => (Ui i).1.eval (pts u)) = (hist.get (eFin u).1).2.1
                then (1 : ℝ) else 0) =
            ∏ _u : Fin (Fintype.card Sub), ((2 : ℝ) ^ n)⁻¹ := by
          have := congrArg (fun d => d.expect (fun M =>
              ∏ u ∈ (Finset.univ : Finset (Fin (Fintype.card Sub))),
                if M u = (hist.get (eFin u).1).2.1 then (1 : ℝ) else 0)) hU_pts
          rw [FinDist.expect_map,
            FinDist.expect_piFintype_prod
              (fun _ : Fin (Fintype.card Sub) => FinDist.unifType (Fin n → F2)) Finset.univ
              (fun u v => if v = (hist.get (eFin u).1).2.1 then (1 : ℝ) else 0)] at this
          rw [this]
          refine Finset.prod_congr rfl fun u _ => ?_
          rw [expect_ite_eq_pmf _ _ _, FinDist.pmf_unifType, Fintype.card_pi, ZMod.card]
          simp
        have hUi_Ei_step : ∀ Ui : Fin n → RM (h_mask * dStar) (mVec ι),
            (FinDist.piFintype fun _ : Fin k => ERM dStar (mVec ι) h_mask L_sum).expect
              (fun Ei => @ite ℝ (∀ r : Sub,
                ((fun i => (Ui i).1.eval (ptSub ι r)),
                 (fun j => (∑ i : Fin n, S' i j * (Ui i).1.eval (ptSub ι r)) +
                           (Ei j).1.eval (ptSub ι r))) = (hist.get r.1).2)
                (Classical.propDecidable _) 1 0) =
            (∏ u : Fin (Fintype.card Sub),
              (FinDist.berVec k p hp0 hp1).pmf
                (fun j => (hist.get (eFin u).1).2.2 j -
                  ∑ i : Fin n, S' i j * (hist.get (eFin u).1).2.1 i)) *
            (∏ u : Fin (Fintype.card Sub),
              if (fun i => (Ui i).1.eval (pts u)) = (hist.get (eFin u).1).2.1
              then (1 : ℝ) else 0) := by
          intro Ui
          rw [FinDist.expect_congr _
              (fun Ei _ => (hrew_Ti Ui Ei).trans Finset.prod_mul_distrib),
            FinDist.expect_smul, hEi_val, mul_comm]
        rw [FinDist.expect_congr _ (fun Ui _ => hUi_Ei_step Ui), FinDist.expect_smul,
          hUi_val, mul_comm, ← Finset.prod_mul_distrib]
        calc
          (∏ u : Fin (Fintype.card Sub), rowWeight (hist.get (eFin u).1).2)
            = ∏ s : Sub, rowWeight (hist.get s.1).2 :=
                Fintype.prod_equiv eFin _ _ (fun _ => rfl)
          _ = ∏ r ∈ idxOfTable ι, rowWeight (hist.get r).2 :=
                Finset.prod_coe_sort (idxOfTable ι) (fun r => rowWeight (hist.get r).2)
      simp_rw [hsingle_tbl]
      rw [← Finset.prod_biUnion]
      · refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext r; simp [idxOfTable]
      · intro ι₁ _ ι₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [htbl_eq, hlpn_eq]
  have hhist_unif : ∀ (hist : List (Query × Ans)),
      (hist.map Prod.fst).Nodup →
      (∀ ι : Fin c, ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length ≤ T_ev) →
      (hlen : hist.length ≤ c * T_ev) →
      (FinDist.unifType
        (∀ ι : Fin c, (Fin n → RM (h_mask * dStar) (mVec ι)) ×
          (Fin k → RM (h_mask * dStar) (mVec ι)))).prob
        (fun T =>
          ∀ entry ∈ hist,
            ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
             (fun j => ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2) =
      (FinDist.unifType
        (Matrix (Fin (c * T_ev)) (Fin n) F2 × Matrix (Fin (c * T_ev)) (Fin k) F2)).prob
        (fun ⟨A, Ylpn⟩ =>
          ∀ r : Fin hist.length,
            ((fun i => A ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ i),
             (fun j => Ylpn ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j)) = (hist.get r).2) := by
    intro hist hnodup hper hlen
    let uWeight : ℝ := ((2 : ℝ) ^ n * (2 : ℝ) ^ k)⁻¹
    have hlpn_u :
        (FinDist.unifType
          (Matrix (Fin (c * T_ev)) (Fin n) F2 × Matrix (Fin (c * T_ev)) (Fin k) F2)).prob
          (fun ⟨A, Ylpn⟩ =>
            ∀ r : Fin hist.length,
              ((fun i => A ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ i),
               (fun j => Ylpn ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ j)) = (hist.get r).2) =
        ∏ _r : Fin hist.length, uWeight := by
      let eRows : (Fin (c * T_ev) → Ans) ≃
          (Matrix (Fin (c * T_ev)) (Fin n) F2 × Matrix (Fin (c * T_ev)) (Fin k) F2) :=
        { toFun := fun R => (Matrix.of (fun r i => (R r).1 i), Matrix.of (fun r j => (R r).2 j))
          invFun := fun ⟨A, Y⟩ r => (fun i => A r i, fun j => Y r j)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← FinDist.map_bijective_unifType eRows eRows.bijective, FinDist.prob_map,
        ← FinDist.piFintype_unifType]
      let embRow : Fin hist.length ↪ Fin (c * T_ev) :=
        ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 hlen⟩, fun ⦃_ _⦄ h => Fin.ext (Fin.mk.inj h)⟩
      let gRow : Fin (c * T_ev) → Ans → ℝ := fun idx row =>
        if h : idx.1 < hist.length then
          if row = (hist.get ⟨idx.1, h⟩).2 then 1 else 0
        else 1
      have hr_dif : ∀ (r : Fin hist.length) (row : Ans),
          gRow (embRow r) row =
            if row = (hist.get r).2 then (1 : ℝ) else 0 := by
        intro r row
        change (if h : r.1 < hist.length then
            if row = (hist.get ⟨r.1, h⟩).2 then (1 : ℝ) else 0
          else 1) = _
        rw [dif_pos r.2]
      have hrew_ind : ∀ R : Fin (c * T_ev) → Ans,
          (@ite ℝ (∀ r : Fin hist.length,
              ((fun i => (R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).1 i),
               (fun j => (R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).2 j)) = (hist.get r).2)
            (Classical.propDecidable _) 1 0) =
          ∏ idx ∈ (Finset.univ : Finset (Fin hist.length)).map embRow, gRow idx (R idx) := by
        intro R
        have hR : ∀ r : Fin hist.length,
            ((fun i => (R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).1 i),
             (fun j => (R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).2 j)) =
            R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩ := fun _ => Prod.ext rfl rfl
        by_cases hall : ∀ r : Fin hist.length,
            ((fun i => (R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).1 i),
             (fun j => (R ⟨r.1, lt_of_lt_of_le r.2 hlen⟩).2 j)) = (hist.get r).2
        · rw [@if_pos _ _ hall, Finset.prod_map]
          symm
          refine Finset.prod_eq_one fun r _ => ?_
          have hr := hall r; rw [hR r] at hr
          rw [hr_dif r (R (embRow r))]; exact if_pos hr
        · rw [@if_neg _ _ hall, Finset.prod_map]
          push Not at hall; obtain ⟨r, hr⟩ := hall; rw [hR r] at hr
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          rw [hr_dif r (R (embRow r))]; exact if_neg hr
      unfold FinDist.prob
      dsimp only [eRows, Matrix.of_apply]
      refine (FinDist.expect_congr _ (fun R _ => hrew_ind R)).trans ?_
      rw [FinDist.expect_piFintype_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [FinDist.expect_congr _ (fun row _ => hr_dif r row)]
      rw [expect_ite_eq_pmf _ _ _, FinDist.pmf_unifType, Fintype.card_prod,
        Fintype.card_pi, Fintype.card_pi, ZMod.card]
      simp [uWeight]
    have htbl_u :
        (FinDist.unifType
          (∀ ι : Fin c, (Fin n → RM (h_mask * dStar) (mVec ι)) ×
            (Fin k → RM (h_mask * dStar) (mVec ι)))).prob
          (fun T =>
            ∀ entry ∈ hist,
              ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
               (fun j => ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2) =
        ∏ _r : Fin hist.length, uWeight := by
      rw [← FinDist.piFintype_unifType]
      let idxOfTable : Fin c → Finset (Fin hist.length) := fun ι =>
        Finset.univ.filter (fun r : Fin hist.length => (hist.get r).1.1 = ι)
      let castPt : ∀ {ι : Fin c} (q : Query), q.1 = ι → (Fin (mVec ι) → F2) :=
        fun q h => h ▸ q.2
      have hcastPt_inj : ∀ {ι : Fin c} (q₁ q₂ : Query) (hq₁ : q₁.1 = ι) (hq₂ : q₂.1 = ι),
          castPt q₁ hq₁ = castPt q₂ hq₂ → q₁ = q₂ := by
        intro ι ⟨ι₁, x₁⟩ ⟨ι₂, x₂⟩ hq₁ hq₂ hEq
        dsimp at hq₁ hq₂; subst hq₁; subst hq₂
        dsimp [castPt] at hEq; rw [hEq]
      let ptSub : ∀ (ι : Fin c), {r : Fin hist.length // r ∈ idxOfTable ι} → (Fin (mVec ι) → F2) :=
        fun _ r => castPt (hist.get r.1).1 (Finset.mem_filter.mp r.2).2
      have hcastPt_u : ∀ (T : ∀ ι : Fin c,
            (Fin n → RM (h_mask * dStar) (mVec ι)) × (Fin k → RM (h_mask * dStar) (mVec ι)))
          (q : Query) {ι : Fin c} (hq : q.1 = ι),
          ((fun i => ((T q.1).1 i).1.eval q.2),
           (fun j => ((T q.1).2 j).1.eval q.2)) =
          ((fun i => ((T ι).1 i).1.eval (castPt q hq)),
           (fun j => ((T ι).2 j).1.eval (castPt q hq))) := by
        intro T ⟨ι', x'⟩ ι hq; dsimp at hq; subst hq; rfl
      have hall_iff : ∀ T : ∀ ι : Fin c,
          (Fin n → RM (h_mask * dStar) (mVec ι)) × (Fin k → RM (h_mask * dStar) (mVec ι)),
          (@ite ℝ (∀ entry ∈ hist,
              ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
               (fun j => ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2)
            (Classical.propDecidable _) 1 0) =
          ∏ ι ∈ (Finset.univ : Finset (Fin c)),
            @ite ℝ (∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
              ((fun i => ((T ι).1 i).1.eval (ptSub ι r)),
               (fun j => ((T ι).2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
              (Classical.propDecidable _) 1 0 := by
        intro T
        have heq_prop :
            (∀ entry ∈ hist,
              ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
               (fun j => ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2) ↔
            (∀ ι : Fin c, ∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
              ((fun i => ((T ι).1 i).1.eval (ptSub ι r)),
               (fun j => ((T ι).2 j).1.eval (ptSub ι r))) = (hist.get r.1).2) := by
          rw [hlist_forall]
          exact ⟨fun h ι r =>
                   (hcastPt_u T (hist.get r.1).1 (Finset.mem_filter.mp r.2).2).symm.trans (h r.1),
                 fun h r => by
                   have hr_mem : r ∈ idxOfTable (hist.get r).1.1 :=
                     Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
                   exact (hcastPt_u T (hist.get r).1 (Finset.mem_filter.mp hr_mem).2).trans
                     (h (hist.get r).1.1 ⟨r, hr_mem⟩)⟩
        by_cases hP : ∀ entry ∈ hist,
            ((fun i => ((T entry.1.1).1 i).1.eval entry.1.2),
             (fun j => ((T entry.1.1).2 j).1.eval entry.1.2)) = entry.2
        · rw [@if_pos _ _ hP]; symm
          exact Finset.prod_eq_one fun ι _ => @if_pos _ _ (heq_prop.mp hP ι) _ _ _
        · rw [@if_neg _ _ hP]
          obtain ⟨ι, hι⟩ := not_forall.mp (mt heq_prop.mpr hP)
          symm; exact Finset.prod_eq_zero (Finset.mem_univ ι) (@if_neg _ _ hι _ _ _)
      unfold FinDist.prob
      dsimp only
      refine (FinDist.expect_congr _ (fun T _ => hall_iff T)).trans ?_
      rw [FinDist.expect_piFintype_prod
        (fun ι : Fin c => FinDist.unifType
          ((Fin n → RM (h_mask * dStar) (mVec ι)) × (Fin k → RM (h_mask * dStar) (mVec ι))))
        Finset.univ
        (fun ι Ti => @ite ℝ (∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
            ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
             (fun j => (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
          (Classical.propDecidable _) 1 0)]
      have hsingle_u : ∀ ι : Fin c,
          (FinDist.unifType
            ((Fin n → RM (h_mask * dStar) (mVec ι)) ×
              (Fin k → RM (h_mask * dStar) (mVec ι)))).expect (fun Ti =>
            @ite ℝ (∀ r : {r : Fin hist.length // r ∈ idxOfTable ι},
              ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
               (fun j => (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
              (Classical.propDecidable _) 1 0) =
          ∏ _r ∈ idxOfTable ι, uWeight := by
        intro ι
        let Sub := {r : Fin hist.length // r ∈ idxOfTable ι}
        let eFin : Fin (Fintype.card Sub) ≃ Sub := (Fintype.equivFin Sub).symm
        let pts : Fin (Fintype.card Sub) → (Fin (mVec ι) → F2) :=
          fun u => ptSub ι (eFin u)
        have hpts_inj : Function.Injective pts := by
          intro u₁ u₂ hEq
          apply eFin.injective; apply Subtype.ext
          have hqEq : (hist.get (eFin u₁).1).1 = (hist.get (eFin u₂).1).1 :=
            hcastPt_inj _ _ _ _ hEq
          have get_map_fst : ∀ (l : List (Query × Ans)) (i : ℕ) (hi : i < l.length)
              (hi' : i < (l.map Prod.fst).length),
              (l.map Prod.fst).get ⟨i, hi'⟩ = (l.get ⟨i, hi⟩).1 := by
            intro l
            induction l with
            | nil => intro i hi; exact (Nat.not_lt_zero i hi).elim
            | cons _ bs ih =>
                intro i hi hi'
                cases i with
                | zero => rfl
                | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
          have hmap_get : ∀ r : Fin hist.length,
              (hist.map Prod.fst).get
                (Fin.cast (by simp : hist.length = (hist.map Prod.fst).length) r) =
                (hist.get r).1 := fun r =>
            get_map_fst hist r.1 r.2 (by rw [List.length_map]; exact r.2)
          have hcast := (List.Nodup.get_inj_iff hnodup).mp
            ((hmap_get _).trans (hqEq.trans (hmap_get _).symm))
          exact Fin.ext (by simpa using congrArg Fin.val hcast)
        have hcard_le : Fintype.card Sub ≤ T_ev := by
          rw [Fintype.card_coe (idxOfTable ι)]
          have hlen_filt : (idxOfTable ι).card =
              ((List.finRange hist.length).filter (fun r => (hist.get r).1.1 = ι)).length := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange hist.length).filter _)]
            congr 1; ext r; simp [idxOfTable]
          have hmap_filt :
              ((hist.map Prod.fst).filter (fun q => q.1 = ι)).length =
              ((List.finRange hist.length).filter (fun r => (hist.get r).1.1 = ι)).length := by
            conv_lhs => rw [← List.map_get_finRange hist, List.map_map, List.filter_map]
            rw [List.length_map]; rfl
          rw [hlen_filt, ← hmap_filt]; exact hper ι
        let evUY : ((Fin n → RM (h_mask * dStar) (mVec ι)) ×
            (Fin k → RM (h_mask * dStar) (mVec ι))) →+
            (Fin (Fintype.card Sub) → Ans) :=
          { toFun := fun Ti u =>
              (fun i => (Ti.1 i).1.eval (pts u), fun j => (Ti.2 j).1.eval (pts u))
            map_zero' := by ext u <;> simp
            map_add' := fun _ _ => by ext u <;> simp }
        have hsurjUY : Function.Surjective evUY := by
          intro target
          have hs1 := rm_dual_eval_surjective (D := h_mask * dStar) pts hpts_inj
            (hcard_le.trans hTev_le_D)
          refine ⟨(fun i => Classical.choose (hs1 (fun u => (target u).1 i)),
                   fun j => Classical.choose (hs1 (fun u => (target u).2 j))), ?_⟩
          ext u
          · exact congrFun (Classical.choose_spec (hs1 (fun u' => (target u').1 _))) u
          · exact congrFun (Classical.choose_spec (hs1 (fun u' => (target u').2 _))) u
        have hpush := FinDist.map_surjective_addHom_unifType evUY hsurjUY
        have hrew : ∀ Ti : (Fin n → RM (h_mask * dStar) (mVec ι)) ×
            (Fin k → RM (h_mask * dStar) (mVec ι)),
            (@ite ℝ (∀ r : Sub,
                ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
                 (fun j => (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2)
              (Classical.propDecidable _) 1 0) =
            if evUY Ti = (fun u => (hist.get (eFin u).1).2) then 1 else 0 := by
          intro Ti
          have hiff :
              (∀ r : Sub,
                ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
                 (fun j => (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2) ↔
              evUY Ti = (fun u => (hist.get (eFin u).1).2) := by
            rw [funext_iff]
            exact ⟨fun h u => h (eFin u),
                   fun h r => by have := h (eFin.symm r); simpa [evUY, pts] using this⟩
          by_cases h1 : ∀ r : Sub,
              ((fun i => (Ti.1 i).1.eval (ptSub ι r)),
               (fun j => (Ti.2 j).1.eval (ptSub ι r))) = (hist.get r.1).2
          · rw [@if_pos _ _ h1, if_pos (hiff.mp h1)]
          · rw [@if_neg _ _ h1, if_neg (mt hiff.mpr h1)]
        rw [FinDist.expect_congr _ (fun Ti _ => hrew Ti)]
        have := congrArg (fun d => d.expect
          (fun W => if W = (fun u => (hist.get (eFin u).1).2) then (1 : ℝ) else 0)) hpush
        rw [FinDist.expect_map] at this
        rw [this, expect_ite_eq_pmf _ _ _, FinDist.pmf_unifType, Fintype.card_pi,
          Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, ZMod.card]
        simp only [Finset.prod_const, Finset.card_fin, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
        rw [← inv_pow, Fintype.card_coe]
      simp_rw [hsingle_u]
      rw [← Finset.prod_biUnion]
      · refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext r; simp [idxOfTable]
      · intro ι₁ _ ι₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [htbl_u, hlpn_u]
  refine ⟨?_, ?_⟩
  · ext out₀
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob_map]
    have hReal_lhs :
        (DPRMLPNReal n k mVec dStar h_mask L_sum).prob (fun M => T.runOnTables M = out₀) =
        (FinDist.unifType (Matrix (Fin n) (Fin k) F2)).expect fun S' =>
          ((FinDist.piFintype fun ι : Fin c =>
              FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).prod
            (FinDist.piFintype fun _ : Fin k =>
              FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).prob
            (fun ⟨U, E⟩ =>
              T.runWithOracle (fun q =>
                ((fun i => (U q.1 i).1.eval q.2),
                 (fun j => (∑ i : Fin n, S' i j * (U q.1 i).1.eval q.2) +
                           (E j q.1).1.eval q.2))) = out₀) := by
      unfold DPRMLPNReal FinDist.prob
      rw [FinDist.expect_bind]
      simp_rw [FinDist.expect_map, EvalQueryTree.runOnTables_eq_runWithOracle]
      have hCols_eq :
          (FinDist.piFintype fun _ : Fin k =>
            (FinDist.unifType (Fin n → F2)).prod
              (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)) =
          ((FinDist.unifType (Matrix (Fin n) (Fin k) F2)).prod
            (FinDist.piFintype fun _ : Fin k =>
              FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map
            (fun ⟨S', E⟩ j => (fun i => S' i j, E j)) := by
        classical
        ext cols
        rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
        have hfilt : Finset.univ.filter
            (fun se : Matrix (Fin n) (Fin k) F2 ×
                (Fin k → ∀ ι : Fin c, RM (h_mask * dStar) (mVec ι)) =>
              (fun j => (fun i => se.1 i j, se.2 j)) = cols) =
            {(Matrix.of (fun i j => (cols j).1 i), fun j => (cols j).2)} := by
          ext ⟨S', E⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, ← Matrix.ext_iff, Matrix.of_apply, funext_iff]
          exact ⟨fun h => ⟨fun i j => (Prod.mk.inj (h j)).1 |> fun f => congrFun f i,
                           fun j ι => (Prod.mk.inj (h j)).2 |> fun f => congrFun f ι⟩,
                 fun ⟨h1, h2⟩ j => Prod.ext (funext fun i => h1 i j) (funext fun ι => h2 j ι)⟩
        rw [hfilt, Finset.sum_singleton, pmf_prod_eq, FinDist.pmf_piFintype]
        simp_rw [pmf_prod_eq', Finset.prod_mul_distrib]
        congr 1
        have hcardM : Fintype.card (Matrix (Fin n) (Fin k) F2) =
            Fintype.card (Fin n → Fin k → F2) := rfl
        simp only [FinDist.pmf_unifType, hcardM, Fintype.card_pi, ZMod.card, Finset.prod_const,
          Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, inv_pow, ← pow_mul, mul_comm n k]
      simp_rw [hCols_eq, FinDist.expect_map]
      have hswap_outer :
          (FinDist.piFintype fun ι : Fin c =>
            FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).expect (fun U =>
            ((FinDist.unifType (Matrix (Fin n) (Fin k) F2)).prod
              (FinDist.piFintype fun _ : Fin k =>
                FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).expect
              (fun se =>
                if T.runWithOracle (fun q =>
                  ((fun i => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                      (fun I => coeffMatrix (U q.1) I i)).1.eval q.2),
                   (fun j => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                      (fun I => (coeffMatrix (U q.1)).mulVec (fun i => se.1 i j) I +
                        (se.2 j q.1).1.coeff I.1)).1.eval q.2))) = out₀
                then (1 : ℝ) else 0)) =
          ((FinDist.unifType (Matrix (Fin n) (Fin k) F2)).prod
            (FinDist.piFintype fun _ : Fin k =>
              FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).expect
            (fun se =>
              (FinDist.piFintype fun ι : Fin c =>
                FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).expect (fun U =>
                if T.runWithOracle (fun q =>
                  ((fun i => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                      (fun I => coeffMatrix (U q.1) I i)).1.eval q.2),
                   (fun j => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                      (fun I => (coeffMatrix (U q.1)).mulVec (fun i => se.1 i j) I +
                        (se.2 j q.1).1.coeff I.1)).1.eval q.2))) = out₀
                then (1 : ℝ) else 0)) := by
        rw [← FinDist.expect_prod
          (FinDist.piFintype fun ι : Fin c =>
            FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι)))
          ((FinDist.unifType (Matrix (Fin n) (Fin k) F2)).prod
            (FinDist.piFintype fun _ : Fin k =>
              FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum))
          (fun p =>
          if T.runWithOracle (fun q =>
            ((fun i => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                (fun I => coeffMatrix (p.1 q.1) I i)).1.eval q.2),
             (fun j => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                (fun I => (coeffMatrix (p.1 q.1)).mulVec (fun i => p.2.1 i j) I +
                  (p.2.2 j q.1).1.coeff I.1)).1.eval q.2))) = out₀
          then (1 : ℝ) else 0), expect_prod_swap]
      rw [hswap_outer, FinDist.expect_prod]
      refine FinDist.expect_congr _ fun S' _ => ?_
      rw [expect_prod_swap]
      refine FinDist.expect_congr _ fun E _ => FinDist.expect_congr _ fun U _ => ?_
      have horacle_eq :
          (fun q : Query =>
            ((fun i => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                (fun I => coeffMatrix (U q.1) I i)).1.eval q.2),
             (fun j => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                (fun I => (coeffMatrix (U q.1)).mulVec (fun i => S' i j) I +
                  (E j q.1).1.coeff I.1)).1.eval q.2))) =
          (fun q : Query =>
            ((fun i => (U q.1 i).1.eval q.2),
             (fun j => (∑ i : Fin n, S' i j * (U q.1 i).1.eval q.2) +
                       (E j q.1).1.eval q.2))) := by
        ext q
        · rename_i i
          have hU : (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
              (fun I => coeffMatrix (U q.1) I i) = U q.1 i :=
            (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm_apply_apply (U q.1 i)
          exact congrArg (fun P : RM (h_mask * dStar) (mVec q.1) => P.1.eval q.2) hU
        · rename_i j
          let linP : RM (h_mask * dStar) (mVec q.1) :=
            ⟨(∑ i : Fin n, S' i j • (U q.1 i).1) + (E j q.1).1, by
              refine BoolPoly.isDegLe_add
                (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                  BoolPoly.isDegLe_smul _ (U q.1 i).2)
                (E j q.1).2⟩
          have hlinP : (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
              (fun I => (coeffMatrix (U q.1)).mulVec (fun i => S' i j) I +
                (E j q.1).1.coeff I.1) = linP := by
            apply (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).injective
            rw [(rmCoeffEquiv (h_mask * dStar) (mVec q.1)).apply_symm_apply]
            ext I
            simp [rmCoeffEquiv, linP, coeffMatrix, Matrix.mulVec, dotProduct, mul_comm]
          dsimp only
          have hlinP_ev :
              ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                (fun I => (coeffMatrix (U q.1)).mulVec (fun i => S' i j) I +
                  (E j q.1).1.coeff I.1)).1.eval q.2 = linP.1.eval q.2 :=
            congrArg (fun P : RM (h_mask * dStar) (mVec q.1) => P.1.eval q.2) hlinP
          rw [hlinP_ev]
          simp [linP, BoolPoly.eval_add, BoolPoly.eval_finset_sum]
      by_cases h : T.runWithOracle
          (fun q => ((fun i => (U q.1 i).1.eval q.2),
                     (fun j => (∑ i : Fin n, S' i j * (U q.1 i).1.eval q.2) +
                               (E j q.1).1.eval q.2))) = out₀
      · have h' : T.runWithOracle
            (fun q =>
              ((fun i => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                  (fun I => coeffMatrix (U q.1) I i)).1.eval q.2),
               (fun j => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                  (fun I => (coeffMatrix (U q.1)).mulVec (fun i => S' i j) I +
                    (E j q.1).1.coeff I.1)).1.eval q.2))) = out₀ := by
          rw [horacle_eq]; exact h
        rw [@if_pos _ _ h', @if_pos _ _ h]
      · have h' : ¬ T.runWithOracle
            (fun q =>
              ((fun i => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                  (fun I => coeffMatrix (U q.1) I i)).1.eval q.2),
               (fun j => ((rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
                  (fun I => (coeffMatrix (U q.1)).mulVec (fun i => S' i j) I +
                    (E j q.1).1.coeff I.1)).1.eval q.2))) = out₀ := by
          rw [horacle_eq]; exact h
        rw [@if_neg _ _ h', @if_neg _ _ h]
    have hReal_rhs :
        (MultiColDLPNReal n (c * T_ev) k p hp0 hp1).prob (fun S => T.runFromLPN S = out₀) =
        (FinDist.unifType (Matrix (Fin n) (Fin k) F2)).expect fun S' =>
          ((FinDist.unifType (Matrix (Fin (c * T_ev)) (Fin n) F2)).prod
            (FinDist.berMat (c * T_ev) k p hp0 hp1)).prob
            (fun ⟨A, Elpn⟩ => T.runFromLPN (A, A * S' + Elpn) = out₀) := by
      unfold MultiColDLPNReal FinDist.prob
      simp_rw [FinDist.expect_bind, FinDist.expect_map]
      have hlpn_ite : ∀ (A : Matrix (Fin (c * T_ev)) (Fin n) F2)
          (S' : Matrix (Fin n) (Fin k) F2) (E : Matrix (Fin (c * T_ev)) (Fin k) F2),
          @ite ℝ (T.runFromLPN (A, A * S' + E) = out₀)
            (Classical.propDecidable ((fun S => T.runFromLPN S = out₀) (A, A * S' + E))) 1 0 =
          if T.runFromLPN (A, A * S' + E) = out₀ then (1 : ℝ) else 0 := by
        intro A S' E
        by_cases h : T.runFromLPN (A, A * S' + E) = out₀
        · rw [@if_pos _ _ h, if_pos h]
        · rw [@if_neg _ _ h, if_neg h]
      simp_rw [hlpn_ite]
      refine (FinDist.expect_prod
        (FinDist.unifType (Matrix (Fin (c * T_ev)) (Fin n) F2))
        (FinDist.unifType (Matrix (Fin n) (Fin k) F2))
        (fun p_AS => (FinDist.berMat (c * T_ev) k p hp0 hp1).expect fun E =>
          if T.runFromLPN (p_AS.1, p_AS.1 * p_AS.2 + E) = out₀ then (1 : ℝ) else 0)).symm.trans ?_
      rw [expect_prod_swap]
      refine FinDist.expect_congr _ fun S' _ => ?_
      rw [FinDist.expect_prod]
    rw [hReal_lhs, hReal_rhs]
    refine FinDist.expect_congr _ fun S' _ => ?_
    have hinst := htree_gen
      ((FinDist.piFintype fun ι : Fin c =>
          FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).prod
        (FinDist.piFintype fun _ : Fin k =>
          FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum))
      (fun ⟨U, E⟩ q =>
        ((fun i => (U q.1 i).1.eval q.2),
         (fun j => (∑ i : Fin n, S' i j * (U q.1 i).1.eval q.2) +
                   (E j q.1).1.eval q.2)))
      ((FinDist.unifType (Matrix (Fin (c * T_ev)) (Fin n) F2)).prod
        (FinDist.berMat (c * T_ev) k p hp0 hp1))
      (fun ⟨A, Elpn⟩ r =>
        (fun i => A r i, fun j => (A * S' + Elpn) r j))
      (hhist_real S') T [] (fun _ => ∅) List.nodup_nil (fun _ _ => by simp)
      (fun _ => by simp) hT out₀
    unfold FinDist.prob at hinst ⊢
    refine (FinDist.expect_congr _ fun a _ => ?_).trans (hinst.trans
      (FinDist.expect_congr _ fun a _ => ?_))
    · by_cases h : T.runWithOracle
          (fun q => ((fun i => (a.1 q.1 i).1.eval q.2),
                     (fun j => (∑ i : Fin n, S' i j * (a.1 q.1 i).1.eval q.2) +
                               (a.2 j q.1).1.eval q.2))) = out₀
      · rw [@if_pos _ _ h, @if_pos _ _ ⟨by simp, h⟩]
      · rw [@if_neg _ _ h, @if_neg _ _ (fun h' => h h'.2)]
    · have hmat : (Matrix.of (fun r i => a.1 r i),
          Matrix.of (fun r j => (a.1 * S' + a.2) r j)) = (a.1, a.1 * S' + a.2) :=
        Prod.ext rfl rfl
      unfold EvalQueryTree.runFromLPN
      by_cases h : EvalQueryTree.runFromLPNAux (a.1, a.1 * S' + a.2) [] T = out₀
      · rw [@if_pos _ _ ⟨fun r => Fin.elim0 r, by simpa only [hmat] using h⟩, @if_pos _ _ h]
      · rw [@if_neg _ _ (fun h' => h (by simpa only [hmat] using h'.2)), @if_neg _ _ h]
  · ext out₀
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob_map]
    unfold DPRMLPNUnif MultiColDLPNUnif
    let eCoeff :
        (∀ ι : Fin c, (Fin n → RM (h_mask * dStar) (mVec ι)) ×
          (Fin k → RM (h_mask * dStar) (mVec ι))) ≃
        (∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n ×
          CoeffMat (h_mask * dStar) (mVec ι) k) :=
      Equiv.piCongrRight fun ι =>
        Equiv.prodCongr
          (Equiv.ofBijective _ (coeffMatrix_bijective (h_mask * dStar) (mVec ι) n))
          (Equiv.ofBijective _ (coeffMatrix_bijective (h_mask * dStar) (mVec ι) k))
    rw [← FinDist.map_bijective_unifType eCoeff eCoeff.bijective, FinDist.prob_map]
    have hinst := htree_gen
      (FinDist.unifType
        (∀ ι : Fin c, (Fin n → RM (h_mask * dStar) (mVec ι)) ×
          (Fin k → RM (h_mask * dStar) (mVec ι))))
      (fun T q =>
        ((fun i => ((T q.1).1 i).1.eval q.2),
         (fun j => ((T q.1).2 j).1.eval q.2)))
      (FinDist.unifType
        (Matrix (Fin (c * T_ev)) (Fin n) F2 × Matrix (Fin (c * T_ev)) (Fin k) F2))
      (fun ⟨A, Ylpn⟩ r => (fun i => A r i, fun j => Ylpn r j))
      hhist_unif T [] (fun _ => ∅) List.nodup_nil (fun _ _ => by simp)
      (fun _ => by simp) hT out₀
    have hrun_eq : ∀ Ti : ∀ ι : Fin c,
        (Fin n → RM (h_mask * dStar) (mVec ι)) × (Fin k → RM (h_mask * dStar) (mVec ι)),
        T.runOnTables (eCoeff Ti) =
        T.runWithOracle (fun q =>
          ((fun i => ((Ti q.1).1 i).1.eval q.2),
           (fun j => ((Ti q.1).2 j).1.eval q.2))) := by
      intro Ti
      rw [EvalQueryTree.runOnTables_eq_runWithOracle]
      congr 1; ext q
      · rename_i i
        have h1 : (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
            (fun I => (eCoeff Ti q.1).1 I i) = (Ti q.1).1 i :=
          (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm_apply_apply ((Ti q.1).1 i)
        exact congrArg (fun P : RM (h_mask * dStar) (mVec q.1) => P.1.eval q.2) h1
      · rename_i j
        have h2 : (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm
            (fun I => (eCoeff Ti q.1).2 I j) = (Ti q.1).2 j :=
          (rmCoeffEquiv (h_mask * dStar) (mVec q.1)).symm_apply_apply ((Ti q.1).2 j)
        exact congrArg (fun P : RM (h_mask * dStar) (mVec q.1) => P.1.eval q.2) h2
    unfold FinDist.prob at hinst ⊢
    refine (FinDist.expect_congr _ fun Ti _ => ?_).trans (hinst.trans
      (FinDist.expect_congr _ fun a _ => ?_))
    · by_cases h : T.runWithOracle
          (fun q => ((fun i => ((Ti q.1).1 i).1.eval q.2),
                     (fun j => ((Ti q.1).2 j).1.eval q.2))) = out₀
      · rw [@if_pos _ _ ((hrun_eq Ti).trans h), @if_pos _ _ ⟨by simp, h⟩]
      · rw [@if_neg _ _ (fun h' => h ((hrun_eq Ti).symm.trans h')),
            @if_neg _ _ (fun h' => h h'.2)]
    · have hmat : (Matrix.of (fun r i => a.1 r i), Matrix.of (fun r j => a.2 r j)) = a :=
        Prod.ext rfl rfl
      unfold EvalQueryTree.runFromLPN
      by_cases h : EvalQueryTree.runFromLPNAux a [] T = out₀
      · rw [@if_pos _ _ ⟨fun r => Fin.elim0 r, by simpa only [hmat] using h⟩, @if_pos _ _ h]
      · rw [@if_neg _ _ (fun h' => h (by simpa only [hmat] using h'.2)), @if_neg _ _ h]

/-- Randomized evaluation-query lifting (`Theorem 4.6`, `thm:eval-query`):
any randomized adaptive evaluation-query adversary represented as a finite distribution
`dT : FinDist (EvalQueryTree c mVec n k Out)` supported on budget-`T_ev` trees produces
identical output distributions against `DPRMLPN` and `c · T_ev`-sample `MultiColDLPN`. -/
theorem thm_eval_query_rand (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ)
    {dStar h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ)
    {Out : Type} [DecidableEq Out]
    (dT : FinDist (EvalQueryTree c mVec n k Out))
    (hsupp : ∀ T ∈ dT.pmf.support, T.RespectsBudget (2 ^ (dStar + 1) - 1) (fun _ => ∅)) :
    let T_ev := 2 ^ (dStar + 1) - 1
    let p := ermRate h_mask L_sum
    (dT.bind (fun T => (DPRMLPNReal n k mVec dStar h_mask L_sum).map T.runOnTables) =
      dT.bind (fun T =>
        (MultiColDLPNReal n (c * T_ev) k p
          (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)).map T.runFromLPN)) ∧
    (dT.bind (fun T => (DPRMLPNUnif n k mVec dStar h_mask).map T.runOnTables) =
      dT.bind (fun T => (MultiColDLPNUnif n (c * T_ev) k).map T.runFromLPN)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext y
    rw [FinDist.pmf_bind, FinDist.pmf_bind]
    exact FinDist.expect_congr dT fun T hT =>
      congrArg (fun d => d.pmf y) (thm_eval_query n k mVec hh L_sum T (hsupp T hT)).1
  · ext y
    rw [FinDist.pmf_bind, FinDist.pmf_bind]
    exact FinDist.expect_congr dT fun T hT =>
      congrArg (fun d => d.pmf y) (thm_eval_query n k mVec hh L_sum T (hsupp T hT)).2

/-- Extract the degree-`≤ dStar` ANF submatrix `π_{≤ d*}(M) ∈ 𝔽₂^{M(d*, m) × r}` (`dStar ≤ D`). -/
def lowDegCoeffMat {dStar D m r : ℕ} (hd : dStar ≤ D) (M : CoeffMat D m r) :
    CoeffMat dStar m r :=
  fun I j => M ⟨I.1, I.2.trans hd⟩ j

/-- **Corollary 4.7 (Isomorphism of the Low-Degree Component to Standard LPN, `cor:low-deg-lpn`).**
Let `L_ι = G_{𝒳_{≤ d*}}ᵀ ∈ GL_{M(d*, m_ι)}(𝔽₂)` for `ι ∈ [c]` (`h_mask ≥ 2`), and let
`N_low = ∑_{ι=1}^c M(d*, m_ι)`. For every numbering `eIdx : Fin N_low ≃ Σ ι, {I // |I| ≤ d*}`,
stacking the transformed low-degree blocks `(L_ι · π_{≤ d*}(U_ι), L_ι · π_{≤ d*}(Y_ι))_{ι ∈ [c]}`
yields the exact `k`-column `DLPN_{n, N_low, p}` distribution (both real and uniform). -/
theorem cor_low_deg_lpn (n k : ℕ) {c : ℕ} (mVec : Fin c → ℕ)
    {dStar h_mask : ℕ} (hh : 2 ≤ h_mask) (L_sum : ℕ)
    (eIdx : Fin (∑ ι : Fin c, rmDim dStar (mVec ι)) ≃
      (Σ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ dStar})) :
    let hd : dStar ≤ h_mask * dStar := Nat.le_mul_of_pos_left dStar (by omega)
    let L : ∀ ι : Fin c,
        Matrix {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}
               {I : Finset (Fin (mVec ι)) // I.card ≤ dStar} F2 :=
      fun ι => (hammingBallMat dStar (mVec ι)).transpose
    let N_low := ∑ ι : Fin c, rmDim dStar (mVec ι)
    let p := ermRate h_mask L_sum
    let projLow : (∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) →
        Matrix (Fin N_low) (Fin n) F2 × Matrix (Fin N_low) (Fin k) F2 :=
      fun M =>
        (Matrix.of (fun r i =>
           let q := eIdx r
           (L q.1 * lowDegCoeffMat hd (M q.1).1) q.2 i),
         Matrix.of (fun r j =>
           let q := eIdx r
           (L q.1 * lowDegCoeffMat hd (M q.1).2) q.2 j))
    (∀ ι : Fin c,
      (∀ I, L ι I I = 1) ∧
      (∀ J I, (J.1.card < I.1.card ∨ (J.1.card = I.1.card ∧ I ≠ J)) → L ι J I = 0) ∧
      L ι * L ι = 1) ∧
    ((DPRMLPNReal n k mVec dStar h_mask L_sum).map projLow =
      MultiColDLPNReal n N_low k p
        (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)) ∧
    ((DPRMLPNUnif n k mVec dStar h_mask).map projLow =
      MultiColDLPNUnif n N_low k) := by
  dsimp
  have hd : dStar ≤ h_mask * dStar := Nat.le_mul_of_pos_left dStar (by omega)
  let L : ∀ ι : Fin c,
      Matrix {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}
             {I : Finset (Fin (mVec ι)) // I.card ≤ dStar} F2 :=
    fun ι => (hammingBallMat dStar (mVec ι)).transpose
  let N_low := ∑ ι : Fin c, rmDim dStar (mVec ι)
  set p := ermRate h_mask L_sum
  have hp0 : 0 ≤ p := ermRate_nonneg (by omega) L_sum
  have hp1 : p ≤ 1 := ermRate_le_one hh L_sum
  have hL_props : ∀ ι : Fin c,
      (∀ I, L ι I I = 1) ∧
      (∀ J I, (J.1.card < I.1.card ∨ (J.1.card = I.1.card ∧ I ≠ J)) → L ι J I = 0) ∧
      L ι * L ι = 1 := by
    intro ι
    refine ⟨fun I => hammingBallMat_diag dStar (mVec ι) I, ?_, ?_⟩
    · intro J I hlt
      change hammingBallMat dStar (mVec ι) I J = 0
      apply hammingBallMat_zero_of_not_subset
      intro hsubIJ
      rcases hlt with hcard | ⟨heq, hne⟩
      · exact Nat.not_le_of_gt hcard (Finset.card_le_card hsubIJ)
      · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsubIJ (by omega)))
    · change (hammingBallMat dStar (mVec ι)).transpose *
          (hammingBallMat dStar (mVec ι)).transpose = 1
      rw [← Matrix.transpose_mul, hammingBallMat_mul_self, Matrix.transpose_one]
  have hL_eval : ∀ (ι : Fin c) {r : ℕ}
      (P : Fin r → RM (h_mask * dStar) (mVec ι))
      (J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}) (l : Fin r),
      (L ι * lowDegCoeffMat hd (coeffMatrix P)) J l = (P l).1.eval (indVec J.1) := by
    intro ι r P J l
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, hammingBallMat,
      lowDegCoeffMat, coeffMatrix, BoolPoly.eval, BoolPoly.prod_indVec_eq]
    let emb : {I : Finset (Fin (mVec ι)) // I.card ≤ dStar} ↪ Finset (Fin (mVec ι)) :=
      ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun I _ => by dsimp [emb]; ring
    · intro I _ hnot
      by_cases hsub : I ⊆ J.1
      · exfalso; apply hnot
        rw [Finset.mem_map]
        exact ⟨⟨I, (Finset.card_le_card hsub).trans J.2⟩, Finset.mem_univ _, rfl⟩
      · simp [hsub]
  have hembed_id : ∀ {m : ℕ} (v : Fin m → F2), embedLastVec (le_rfl : m ≤ m) v = v := by
    intro m v; ext i; simp [embedLastVec]
  refine ⟨hL_props, ?_, ?_⟩
  · have hU_all :
        (FinDist.piFintype fun ι : Fin c =>
          FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).map
          (fun U => Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
            (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1))) =
        FinDist.unifType (Matrix (Fin N_low) (Fin n) F2) := by
      rw [FinDist.piFintype_unifType]
      let evAllU : (∀ ι : Fin c, Fin n → RM (h_mask * dStar) (mVec ι)) →+
          Matrix (Fin N_low) (Fin n) F2 :=
        { toFun := fun U => Matrix.of (fun r i => (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1))
          map_zero' := by ext r i; simp
          map_add' := fun _ _ => by ext r i; simp }
      have hsurjAllU : Function.Surjective evAllU := by
        intro A
        have hs : ∀ (ι : Fin c) (i : Fin n),
            ∃ Q : RM (h_mask * dStar) (mVec ι),
              ∀ J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar},
                Q.1.eval (indVec J.1) = A (eIdx.symm ⟨ι, J⟩) i := by
          intro ι i
          obtain ⟨Q, hQ⟩ := hammingBall_eval_surjective hd (le_rfl : mVec ι ≤ mVec ι)
            (fun J => A (eIdx.symm ⟨ι, J⟩) i)
          refine ⟨Q, fun J => ?_⟩
          have hJ := congrFun hQ J
          simpa [hembed_id] using hJ
        refine ⟨fun ι i => Classical.choose (hs ι i), ?_⟩
        ext r i
        dsimp [evAllU]
        have hspec := Classical.choose_spec (hs (eIdx r).1 i) (eIdx r).2
        simpa using hspec
      exact FinDist.map_surjective_addHom_unifType evAllU hsurjAllU
    have hE_col :
        (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum).map
          (fun E (r : Fin N_low) => (E (eIdx r).1).1.eval (indVec (eIdx r).2.1)) =
        FinDist.berVec N_low p hp0 hp1 := by
      have htbl : ∀ ι : Fin c,
          (ERM dStar (mVec ι) h_mask L_sum).map
            (fun E (J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}) =>
              E.1.eval (indVec J.1)) =
          FinDist.piFintype (fun _ => FinDist.ber p hp0 hp1) := by
        intro ι
        exact erm_surjective_eval_ber hh L_sum
          (fun J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar} => indVec J.1) (by
          intro y
          obtain ⟨Q, hQ⟩ := hammingBall_eval_surjective (le_rfl : dStar ≤ dStar)
            (le_rfl : mVec ι ≤ mVec ι) y
          refine ⟨Q, ?_⟩
          ext J
          simpa [hembed_id] using congrFun hQ J)
      ext v
      rw [← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.berVec, FinDist.pmf_piFintype]
      have hprod_sigma :
          (∏ r : Fin N_low, (FinDist.ber p hp0 hp1).pmf (v r)) =
          ∏ ι : Fin c, ∏ J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar},
            (FinDist.ber p hp0 hp1).pmf (v (eIdx.symm ⟨ι, J⟩)) := by
        calc
          (∏ r : Fin N_low, (FinDist.ber p hp0 hp1).pmf (v r))
            = ∏ q : (Σ ι : Fin c, {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}),
                (FinDist.ber p hp0 hp1).pmf (v (eIdx.symm q)) :=
              Fintype.prod_equiv eIdx _ _ (fun r => by simp)
          _ = _ := Fintype.prod_sigma _
      rw [hprod_sigma]
      have hind_E : ∀ E : ∀ ι : Fin c, RM (h_mask * dStar) (mVec ι),
          (@ite ℝ ((fun r : Fin N_low => (E (eIdx r).1).1.eval (indVec (eIdx r).2.1)) = v)
            (Classical.propDecidable _) 1 0) =
          ∏ ι ∈ (Finset.univ : Finset (Fin c)),
            if (fun J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar} =>
                  (E ι).1.eval (indVec J.1)) =
               (fun J => v (eIdx.symm ⟨ι, J⟩))
            then (1 : ℝ) else 0 := by
        intro E
        by_cases hv : (fun r : Fin N_low => (E (eIdx r).1).1.eval (indVec (eIdx r).2.1)) = v
        · rw [@if_pos _ _ hv]
          symm
          refine Finset.prod_eq_one fun ι _ => if_pos ?_
          ext J
          have := congrFun hv (eIdx.symm ⟨ι, J⟩)
          rw [eIdx.apply_symm_apply] at this
          exact this
        · rw [@if_neg _ _ hv]
          obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ (eIdx r₀).1) (if_neg ?_)
          intro hEq
          have := congrFun hEq (eIdx r₀).2
          rw [eIdx.symm_apply_apply] at this
          exact hr₀ this
      unfold FinDist.prob
      refine (FinDist.expect_congr _ (fun E _ => hind_E E)).trans ?_
      rw [FinDist.expect_piFintype_prod
        (fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum) Finset.univ
        (fun ι Ei => if (fun J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar} =>
            Ei.1.eval (indVec J.1)) = (fun J => v (eIdx.symm ⟨ι, J⟩)) then (1 : ℝ) else 0)]
      refine Finset.prod_congr rfl fun ι _ => ?_
      have h1 := congrArg (fun d => d.pmf (fun J => v (eIdx.symm ⟨ι, J⟩))) (htbl ι)
      rw [← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.pmf_piFintype] at h1
      rw [← h1, FinDist.prob]
      refine FinDist.expect_congr _ fun Ei _ => ?_
      by_cases hEq : (fun J : {J : Finset (Fin (mVec ι)) // J.card ≤ dStar} =>
          Ei.1.eval (indVec J.1)) = (fun J => v (eIdx.symm ⟨ι, J⟩))
      · rw [if_pos hEq, @if_pos _ _ hEq]
      · rw [if_neg hEq, @if_neg _ _ hEq]
    ext ⟨A₀, Y₀⟩
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    unfold DPRMLPNReal MultiColDLPNReal FinDist.prob
    rw [FinDist.expect_bind, FinDist.expect_bind]
    simp_rw [FinDist.expect_map, FinDist.expect_bind, FinDist.expect_map]
    have hproj_eq : ∀ (U : ∀ ι : Fin c, Fin n → RM (h_mask * dStar) (mVec ι))
        (cols : Fin k → (Fin n → F2) × (∀ ι : Fin c, RM (h_mask * dStar) (mVec ι))),
        (Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
           (L (eIdx r).1 * lowDegCoeffMat hd (coeffMatrix (U (eIdx r).1))) (eIdx r).2 i),
         Matrix.of (fun (r : Fin N_low) (j : Fin k) =>
           (L (eIdx r).1 * lowDegCoeffMat hd
             (fun I j' => (coeffMatrix (U (eIdx r).1)).mulVec (cols j').1 I +
               ((cols j').2 (eIdx r).1).1.coeff I.1)) (eIdx r).2 j)) =
        (Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
           (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1)),
         Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
           (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1)) *
           Matrix.of (fun i j => (cols j).1 i) +
         Matrix.of (fun (r : Fin N_low) (j : Fin k) =>
           ((cols j).2 (eIdx r).1).1.eval (indVec (eIdx r).2.1))) := by
      intro U cols
      refine Prod.ext ?_ ?_
      · ext r i; exact hL_eval (eIdx r).1 (U (eIdx r).1) (eIdx r).2 i
      · ext r j
        let Pcol : Fin k → RM (h_mask * dStar) (mVec (eIdx r).1) := fun j' =>
          ⟨(∑ i : Fin n, (cols j').1 i • (U (eIdx r).1 i).1) + ((cols j').2 (eIdx r).1).1,
            BoolPoly.isDegLe_add
              (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                BoolPoly.isDegLe_smul _ (U (eIdx r).1 i).2)
              ((cols j').2 (eIdx r).1).2⟩
        have hcoeffP : (fun I j' => (coeffMatrix (U (eIdx r).1)).mulVec (cols j').1 I +
            ((cols j').2 (eIdx r).1).1.coeff I.1) = coeffMatrix Pcol := by
          ext I j'; simp [Pcol, coeffMatrix, Matrix.mulVec, dotProduct, mul_comm]
        have hmul_eq :
            L (eIdx r).1 * lowDegCoeffMat hd
              (fun I j' => (coeffMatrix (U (eIdx r).1)).mulVec (cols j').1 I +
                ((cols j').2 (eIdx r).1).1.coeff I.1) =
            L (eIdx r).1 * lowDegCoeffMat hd (coeffMatrix Pcol) := by
          rw [hcoeffP]
        have hPcol_ev : (Pcol j).1.eval (indVec (eIdx r).2.1) =
            (Matrix.of (fun (r' : Fin N_low) (i : Fin n) =>
              (U (eIdx r').1 i).1.eval (indVec (eIdx r').2.1)) *
             Matrix.of (fun i j' => (cols j').1 i) +
             Matrix.of (fun (r' : Fin N_low) (j' : Fin k) =>
              ((cols j').2 (eIdx r').1).1.eval (indVec (eIdx r').2.1))) r j := by
          simp [Pcol, BoolPoly.eval_add, BoolPoly.eval_finset_sum, Matrix.add_apply,
            Matrix.mul_apply, mul_comm]
        exact (congrFun (congrFun hmul_eq (eIdx r).2) j).trans
          ((hL_eval (eIdx r).1 Pcol (eIdx r).2 j).trans hPcol_ev)
    have hproj_exp :
        (FinDist.piFintype fun ι : Fin c =>
          FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).expect (fun U =>
          (FinDist.piFintype fun _ : Fin k =>
            (FinDist.unifType (Fin n → F2)).prod
            (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).expect fun cols =>
            @ite ℝ ((fun M =>
              (Matrix.of (fun r i =>
                 (L (eIdx r).1 * lowDegCoeffMat hd (M (eIdx r).1).1) (eIdx r).2 i),
               Matrix.of (fun r j =>
                 (L (eIdx r).1 * lowDegCoeffMat hd (M (eIdx r).1).2) (eIdx r).2 j)))
              (fun ι =>
                (coeffMatrix (U ι),
                 fun I j => (coeffMatrix (U ι)).mulVec (cols j).1 I +
                   ((cols j).2 ι).1.coeff I.1)) = (A₀, Y₀))
              (Classical.propDecidable _) 1 0) =
        (FinDist.piFintype fun ι : Fin c =>
          FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).expect (fun U =>
          (FinDist.piFintype fun _ : Fin k =>
            (FinDist.unifType (Fin n → F2)).prod
            (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).expect fun cols =>
            @ite ℝ ((Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
                       (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1)),
                     Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
                       (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1)) *
                       Matrix.of (fun i j => (cols j).1 i) +
                     Matrix.of (fun (r : Fin N_low) (j : Fin k) =>
                       ((cols j).2 (eIdx r).1).1.eval (indVec (eIdx r).2.1))) = (A₀, Y₀))
              (Classical.propDecidable _) 1 0) := by
      refine FinDist.expect_congr _ fun U _ => FinDist.expect_congr _ fun cols _ => ?_
      by_cases h :
          (Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
             (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1)),
           Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
             (U (eIdx r).1 i).1.eval (indVec (eIdx r).2.1)) *
             Matrix.of (fun i j => (cols j).1 i) +
           Matrix.of (fun (r : Fin N_low) (j : Fin k) =>
             ((cols j).2 (eIdx r).1).1.eval (indVec (eIdx r).2.1))) = (A₀, Y₀)
      · have h' := (hproj_eq U cols).trans h
        rw [@if_pos _ _ h', @if_pos _ _ h]
      · have h' : ¬ (Matrix.of (fun (r : Fin N_low) (i : Fin n) =>
             (L (eIdx r).1 * lowDegCoeffMat hd (coeffMatrix (U (eIdx r).1))) (eIdx r).2 i),
           Matrix.of (fun (r : Fin N_low) (j : Fin k) =>
             (L (eIdx r).1 * lowDegCoeffMat hd
               (fun I j' => (coeffMatrix (U (eIdx r).1)).mulVec (cols j').1 I +
                 ((cols j').2 (eIdx r).1).1.coeff I.1)) (eIdx r).2 j)) = (A₀, Y₀) :=
          fun h0 => h ((hproj_eq U cols).symm.trans h0)
        rw [@if_neg _ _ h', @if_neg _ _ h]
    rw [hproj_exp]
    have hpushU := congrArg (fun d => d.expect (fun A =>
        (FinDist.piFintype fun _ : Fin k =>
          (FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).expect fun cols =>
          @ite ℝ ((A, A * Matrix.of (fun i j => (cols j).1 i) +
            Matrix.of (fun r j => ((cols j).2 (eIdx r).1).1.eval (indVec (eIdx r).2.1))) =
            (A₀, Y₀)) (Classical.propDecidable _) 1 0)) hU_all
    rw [FinDist.expect_map] at hpushU
    rw [hpushU]
    refine FinDist.expect_congr _ fun A _ => ?_
    have hpushCols :
        (FinDist.piFintype fun _ : Fin k =>
          (FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map
          (fun cols => (Matrix.of (fun i j => (cols j).1 i),
                        Matrix.of (fun r j =>
                          ((cols j).2 (eIdx r).1).1.eval (indVec (eIdx r).2.1)))) =
        (FinDist.unifType (Matrix (Fin n) (Fin k) F2)).prod
          (FinDist.berMat N_low k p hp0 hp1) := by
      let fCol := fun col : (Fin n → F2) × (∀ ι : Fin c, RM (h_mask * dStar) (mVec ι)) =>
        (col.1, fun r : Fin N_low => (col.2 (eIdx r).1).1.eval (indVec (eIdx r).2.1))
      have h1Col :
          ((FinDist.unifType (Fin n → F2)).prod
            (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map fCol =
          (FinDist.unifType (Fin n → F2)).prod (FinDist.berVec N_low p hp0 hp1) := by
        ext ⟨s_c, e_c⟩
        rw [← FinDist.prob_eq_pmf, FinDist.prob_map, pmf_prod_eq, ← hE_col,
          ← FinDist.prob_eq_pmf
            ((FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum).map
              (fun E (r : Fin N_low) => (E (eIdx r).1).1.eval (indVec (eIdx r).2.1))) e_c,
          FinDist.prob_map]
        unfold FinDist.prob
        rw [FinDist.expect_prod]
        have hinner : ∀ s' : Fin n → F2,
            (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum).expect
              (fun E => @ite ℝ (fCol (s', E) = (s_c, e_c)) (Classical.propDecidable _) 1 0) =
            ((FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum).expect
              (fun E => @ite ℝ
                ((fun r : Fin N_low => (E (eIdx r).1).1.eval (indVec (eIdx r).2.1)) = e_c)
                (Classical.propDecidable _) 1 0)) *
              (if s' = s_c then (1 : ℝ) else 0) := by
          intro s'
          by_cases hs : s' = s_c
          · subst hs; rw [if_pos rfl, mul_one]
            refine FinDist.expect_congr _ fun E _ => ?_
            by_cases he : (fun r : Fin N_low =>
                (E (eIdx r).1).1.eval (indVec (eIdx r).2.1)) = e_c
            · rw [@if_pos _ _ (show fCol (s', E) = (s', e_c) from Prod.ext rfl he),
                @if_pos _ _ he]
            · rw [@if_neg _ _ (fun h => he (Prod.mk.inj h).2), @if_neg _ _ he]
          · rw [if_neg hs, mul_zero]
            refine (FinDist.expect_congr _ fun E _ => ?_).trans (FinDist.expect_const _ 0)
            exact @if_neg _ _ (fun h => hs (Prod.mk.inj h).1) _ _ _
        rw [FinDist.expect_congr _ (fun s' _ => hinner s'), FinDist.expect_smul,
          expect_ite_eq_pmf _ _ _, mul_comm]
      have hcomp_cols :
          (FinDist.piFintype fun _ : Fin k =>
            (FinDist.unifType (Fin n → F2)).prod
            (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map
            (fun cols => (Matrix.of (fun i j => (cols j).1 i),
                          Matrix.of (fun r j =>
                            ((cols j).2 (eIdx r).1).1.eval (indVec (eIdx r).2.1)))) =
          ((FinDist.piFintype fun _ : Fin k =>
            ((FinDist.unifType (Fin n → F2)).prod
              (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map fCol)).map
            (fun cols' => (Matrix.of (fun i j => (cols' j).1 i),
                           Matrix.of (fun r j => (cols' j).2 r))) := by
        rw [piFintype_map]
        ext z
        rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
          FinDist.prob_map, FinDist.prob_map]
      rw [hcomp_cols, h1Col]
      ext ⟨S', Elpn⟩
      rw [FinDist.pmf_map_fintype, pmf_prod_eq]
      have hfilt_se :
          Finset.univ.filter (fun cols' : Fin k → (Fin n → F2) × (Fin N_low → F2) =>
            (Matrix.of (fun i j => (cols' j).1 i),
             Matrix.of (fun r j => (cols' j).2 r)) = (S', Elpn)) =
          {fun j => (fun i => S' i j, fun r => Elpn r j)} := by
        ext cols'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, ← Matrix.ext_iff, Matrix.of_apply, funext_iff]
        exact ⟨fun ⟨h1, h2⟩ j => Prod.ext (funext fun i => h1 i j) (funext fun r => h2 r j),
               fun h => ⟨fun i j => congrFun (congrArg Prod.fst (h j)) i,
                         fun r j => congrFun (congrArg Prod.snd (h j)) r⟩⟩
      rw [hfilt_se, Finset.sum_singleton, FinDist.pmf_piFintype]
      simp_rw [pmf_prod_eq', Finset.prod_mul_distrib]
      congr 1
      · have hcardM : Fintype.card (Matrix (Fin n) (Fin k) F2) =
            Fintype.card (Fin n → Fin k → F2) := rfl
        simp only [FinDist.pmf_unifType, hcardM, Fintype.card_pi, ZMod.card, Finset.prod_const,
          Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, inv_pow, ← pow_mul, mul_comm n k]
      · have hberMat_def : FinDist.berMat N_low k p hp0 hp1 =
            (FinDist.piFintype (fun _ : Fin N_low × Fin k => FinDist.ber p hp0 hp1)).map
              (fun f => Matrix.of (fun i j => f (i, j))) := rfl
        rw [hberMat_def]
        symm
        rw [FinDist.pmf_map_fintype]
        have hEfilt : Finset.univ.filter
            (fun f : Fin N_low × Fin k → F2 => Matrix.of (fun i j => f (i, j)) = Elpn) =
            {fun p_idx => Elpn p_idx.1 p_idx.2} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            ← Matrix.ext_iff, Matrix.of_apply, funext_iff, Prod.forall]
        rw [hEfilt, Finset.sum_singleton, FinDist.pmf_piFintype]
        simp_rw [FinDist.berVec, FinDist.pmf_piFintype]
        rw [Fintype.prod_prod_type, Finset.prod_comm]
    have h2 := congrArg (fun d => d.expect (fun se =>
        @ite ℝ ((A, A * se.1 + se.2) = (A₀, Y₀)) (Classical.propDecidable _) 1 0)) hpushCols
    rw [FinDist.expect_map, FinDist.expect_prod] at h2
    exact h2
  · unfold DPRMLPNUnif MultiColDLPNUnif
    let projHom : (∀ ι : Fin c,
        CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k) →+
        Matrix (Fin N_low) (Fin n) F2 × Matrix (Fin N_low) (Fin k) F2 :=
      { toFun := fun M =>
          (Matrix.of (fun r i =>
             (L (eIdx r).1 * lowDegCoeffMat hd (M (eIdx r).1).1) (eIdx r).2 i),
           Matrix.of (fun r j =>
             (L (eIdx r).1 * lowDegCoeffMat hd (M (eIdx r).1).2) (eIdx r).2 j))
        map_zero' := by
          refine Prod.ext ?_ ?_
          · ext r l
            have h0 : lowDegCoeffMat hd ((0 : ∀ ι : Fin c,
                CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)
                (eIdx r).1).1 = 0 := rfl
            dsimp only [Matrix.of_apply]
            rw [h0, Matrix.mul_zero]
            rfl
          · ext r l
            have h0 : lowDegCoeffMat hd ((0 : ∀ ι : Fin c,
                CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)
                (eIdx r).1).2 = 0 := rfl
            dsimp only [Matrix.of_apply]
            rw [h0, Matrix.mul_zero]
            rfl
        map_add' := fun M₁ M₂ => by
          have hadd : ∀ {r' : ℕ} (ι : Fin c)
              (A B : CoeffMat (h_mask * dStar) (mVec ι) r'),
              lowDegCoeffMat hd (A + B) = lowDegCoeffMat hd A + lowDegCoeffMat hd B := by
            intro r' ι A B; ext I l; rfl
          refine Prod.ext ?_ ?_ <;> (ext r l; simp [hadd, Matrix.mul_add]) }
    have hsurj : Function.Surjective projHom := by
      rintro ⟨A, Y⟩
      let liftMat : ∀ {r' : ℕ} (ι : Fin c), CoeffMat dStar (mVec ι) r' →
          CoeffMat (h_mask * dStar) (mVec ι) r' := fun {r'} ι B I l =>
        if hI : I.1.card ≤ dStar then B ⟨I.1, hI⟩ l else 0
      have hlow_lift : ∀ {r' : ℕ} (ι : Fin c) (B : CoeffMat dStar (mVec ι) r'),
          lowDegCoeffMat hd (liftMat ι B) = B := by
        intro r' ι B; ext I l; simp [lowDegCoeffMat, liftMat, I.2]
      refine ⟨fun ι =>
        (liftMat ι (L ι * Matrix.of (fun J i => A (eIdx.symm ⟨ι, J⟩) i)),
         liftMat ι (L ι * Matrix.of (fun J j => Y (eIdx.symm ⟨ι, J⟩) j))), ?_⟩
      refine Prod.ext ?_ ?_
      · ext r i
        dsimp [projHom]
        rw [hlow_lift, ← Matrix.mul_assoc, (hL_props (eIdx r).1).2.2, Matrix.one_mul]
        simp
      · ext r j
        dsimp [projHom]
        rw [hlow_lift, ← Matrix.mul_assoc, (hL_props (eIdx r).1).2.2, Matrix.one_mul]
        simp
    exact FinDist.map_surjective_addHom_unifType projHom hsurj

end RMCompactHE
