/- Shared distributions, encodings and assumption statements used by the
   encryption construction and its conditional security proofs. -/
import Mathlib.Algebra.Field.ZMod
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

end RMCompactHE
