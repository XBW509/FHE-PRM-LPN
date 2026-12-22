/-
  RMCompactHE/Prelim.lean
  Section 3 (Preliminaries):
  - Lemma 3.1 (`lem_lucas_maj`): Majority as a degree-`2^{r-1}` elementary symmetric polynomial
  - Lemma 3.2 (`lem_vandermonde`): Linear index bits, indicator degree `≤ a`, and `min(k, n)`-wise
    independence from Vandermonde evaluation over `𝔽_{2^a}`
  - Definition 3.3 (`SLPN`, `DLPNReal`, `DLPNUnif`, `NormalFormDLPNReal`, `MultiColDLPNReal`)
  - Assumption 3.4 (`SubexpLowNoiseLPNAssumption`)
  - Definition 3.5 (`LeveledHESpec`, `RelaxedLeveledHESpec`, `MultiHopFHESpec`)
-/
import RMCompactHE.ReedMuller
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## Section 3.2: Majority as a Symmetric Polynomial (Lemma 3.1) -/

/-- Strict majority function `Maj_k(y) = 𝟏{wt(y) > k / 2}` over `𝔽₂`. -/
def majBool {k : ℕ} (y : Fin k → F2) : F2 :=
  if k < 2 * wt y then 1 else 0

/-- Elementary symmetric function `σ_d(y) = ∑_{|A| = d} ∏_{t ∈ A} y_t` over `𝔽₂`. -/
def elemSym (d : ℕ) {k : ℕ} (y : Fin k → F2) : F2 :=
  ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard d, ∏ t ∈ A, y t

/-- Elementary symmetric multilinear polynomial `σ_d ∈ 𝔹_k`. -/
def elemSymPoly (d k : ℕ) : BoolPoly k :=
  ⟨fun A => if A.card = d then 1 else 0⟩

lemma eval_elemSymPoly (d k : ℕ) (y : Fin k → F2) :
    (elemSymPoly d k).eval y = elemSym d y := by
  unfold BoolPoly.eval elemSymPoly elemSym
  dsimp
  have hrew : ∀ A : Finset (Fin k),
      (if A.card = d then (1 : F2) else 0) * (∏ t ∈ A, y t) =
        if A.card = d then ∏ t ∈ A, y t else 0 := by
    intro A; by_cases h : A.card = d <;> simp [h]
  simp_rw [hrew]
  rw [← Finset.sum_filter]
  congr 1
  ext A
  simp [Finset.mem_powersetCard]

lemma elemSym_eq_choose_wt (d : ℕ) {k : ℕ} (y : Fin k → F2) :
    elemSym d y = ((wt y).choose d : F2) := by
  unfold elemSym
  let S₁ := Finset.univ.filter (fun t : Fin k => y t ≠ 0)
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin k)).powersetCard d,
      (∏ t ∈ A, y t) = if A ⊆ S₁ then (1 : F2) else 0 := by
    intro A _
    by_cases hsub : A ⊆ S₁
    · rw [if_pos hsub]
      refine Finset.prod_eq_one fun t ht => ?_
      have hne : y t ≠ 0 := (Finset.mem_filter.mp (hsub ht)).2
      rcases f2_eq_zero_or_one (y t) with h0 | h1
      · exact (hne h0).elim
      · exact h1
    · rw [if_neg hsub]
      rw [Finset.not_subset] at hsub
      obtain ⟨t, htA, htnot⟩ := hsub
      have hy0 : y t = 0 := by
        by_contra hne
        exact htnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
      exact Finset.prod_eq_zero htA hy0
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : ((Finset.univ : Finset (Fin k)).powersetCard d).filter (fun A => A ⊆ S₁) =
      S₁.powersetCard d := by
    ext A
    simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt]
  simp [wt, S₁]

private lemma choose_pow_two_mod_two :
    ∀ (s w : ℕ), w < 2 ^ (s + 1) → (w.choose (2 ^ s) : F2) = if 2 ^ s ≤ w then 1 else 0
  | 0, w, hw => by
      have hw' : w = 0 ∨ w = 1 := by
        have : 2 ^ 1 = 2 := rfl
        omega
      rcases hw' with rfl | rfl <;> simp
  | s + 1, w, hw => by
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := w) (k := 2 ^ (s + 1)) (p := 2)
      have hk_mod : 2 ^ (s + 1) % 2 = 0 := by
        rw [pow_succ']; exact Nat.mul_mod_right 2 (2 ^ s)
      have hk_div : 2 ^ (s + 1) / 2 = 2 ^ s := by
        rw [pow_succ']; exact Nat.mul_div_right (2 ^ s) (by decide)
      rw [hk_mod, hk_div, Nat.choose_zero_right, one_mul] at hmod
      have hcast : (w.choose (2 ^ (s + 1)) : F2) = ((w / 2).choose (2 ^ s) : F2) :=
        (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hmod
      have hw_div : w / 2 < 2 ^ (s + 1) := by
        have : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := pow_succ' 2 (s + 1)
        omega
      rw [hcast, choose_pow_two_mod_two s (w / 2) hw_div]
      have hiff : 2 ^ s ≤ w / 2 ↔ 2 ^ (s + 1) ≤ w := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
        omega
      by_cases hle : 2 ^ (s + 1) ≤ w
      · simp [hle, hiff.mpr hle]
      · simp [hle, mt hiff.mp hle]

/-- **Lemma 3.1 (Majority as a Symmetric Polynomial, `lem:lucas-maj`).**
For any integer `r ≥ 1` with `ℓ = 2^r - 1` and `h_maj = 2^{r-1}`, every `y ∈ 𝔽₂^ℓ` satisfies
`Maj_ℓ(y) = σ_{h_maj}(y)`, and the multilinear ANF degree of `Maj_ℓ` equals `2^{r-1}`. -/
theorem lem_lucas_maj {r : ℕ} (hr : 1 ≤ r) :
    let ℓ := 2 ^ r - 1
    let h_maj := 2 ^ (r - 1)
    (∀ y : Fin ℓ → F2, majBool y = elemSym h_maj y) ∧
    BoolPoly.ofEval (@majBool ℓ) = elemSymPoly h_maj ℓ ∧
    BoolPoly.algDeg (BoolPoly.ofEval (@majBool ℓ)) = h_maj := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  dsimp
  set ℓ := 2 ^ (s + 1) - 1
  set h_maj := 2 ^ s
  have hfun : ∀ y : Fin ℓ → F2, majBool y = elemSym h_maj y := by
    intro y
    rw [elemSym_eq_choose_wt]
    have hwt_le : wt y ≤ ℓ := by
      unfold wt
      exact (Finset.card_le_univ _).trans (by simp)
    have hwt_lt : wt y < 2 ^ (s + 1) := by
      have hpos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    rw [choose_pow_two_mod_two s (wt y) hwt_lt]
    unfold majBool
    have hiff : ℓ < 2 * wt y ↔ 2 ^ s ≤ wt y := by
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
      omega
    by_cases hle : 2 ^ s ≤ wt y
    · simp [hle, hiff.mpr hle]
    · simp [hle, mt hiff.mp hle]
  have hpoly : BoolPoly.ofEval (@majBool ℓ) = elemSymPoly h_maj ℓ := by
    apply BoolPoly.eval_injective
    ext y
    rw [BoolPoly.eval_ofEval, eval_elemSymPoly]
    exact hfun y
  refine ⟨hfun, hpoly, ?_⟩
  rw [hpoly]
  apply le_antisymm
  · rw [BoolPoly.algDeg_le_iff]
    intro I hI
    simp [elemSymPoly, ne_of_gt hI]
  · have hle_ℓ : h_maj ≤ ℓ := by
      have hpow : 2 ^ (s + 1) = 2 * h_maj := pow_succ' 2 s
      have hpos : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
      omega
    have hcard_univ : h_maj ≤ (Finset.univ : Finset (Fin ℓ)).card := by simpa using hle_ℓ
    obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hcard_univ
    calc
      h_maj = A.card := hAcard.symm
      _ ≤ (elemSymPoly h_maj ℓ).algDeg :=
          BoolPoly.le_algDeg_of_coeff_ne_zero (f := elemSymPoly h_maj ℓ) (I := A)
            (by simp [elemSymPoly, hAcard])

/-! ## Section 3.3: Bounded-Independence Coordinate Sampling (Lemma 3.2) -/

/-- Unpack `α ∈ 𝔽₂^{k a}` into `k` blocks in `(𝔽₂^a)^k`. -/
def seedUnpack {k a : ℕ} (α : Fin (k * a) → F2) : Fin k → (Fin a → F2) :=
  fun ι β => α (finProdFinEquiv (ι, β))

/-- Vandermonde coordinate sampler `w_j(α) = ∑_{ι=0}^{k-1} α_ι θ_j^ι ∈ 𝔽_{2^a} ≅ 𝔽₂^a`. -/
def vandermondeIdx {a k : ℕ} {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (α : Fin (k * a) → F2) (j : Fin (2 ^ a)) : Fin a → F2 :=
  phi (∑ ι : Fin k, phi.symm (seedUnpack α ι) * (theta j) ^ ι.1)

/-- Homogeneous degree-1 polynomial representation in `𝔹_{m}` of any `𝔽₂`-linear functional. -/
def homogLinPoly {m : ℕ} (L : (Fin m → F2) →+ F2) : BoolPoly m :=
  ∑ r : Fin m, L (Pi.single r 1) • BoolPoly.var r

lemma eval_homogLinPoly {m : ℕ} (L : (Fin m → F2) →+ F2) (x : Fin m → F2) :
    (homogLinPoly L).eval x = L x := by
  unfold homogLinPoly
  rw [BoolPoly.eval_finset_sum]
  have hx : x = ∑ r : Fin m, Pi.single r (x r) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [BoolPoly.eval_smul, BoolPoly.eval_var]
  rcases f2_eq_zero_or_one (x r) with h0 | h1
  · simp [h0]
  · simp [h1]

lemma homogLinPoly_coeff_empty {m : ℕ} (L : (Fin m → F2) →+ F2) :
    (homogLinPoly L).coeff ∅ = 0 := by
  unfold homogLinPoly
  rw [BoolPoly.sum_coeff]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp [BoolPoly.var, BoolPoly.monom]

lemma isDegLe_one_homogLinPoly {m : ℕ} (L : (Fin m → F2) →+ F2) :
    BoolPoly.IsDegLe 1 (homogLinPoly L) := by
  unfold homogLinPoly
  refine BoolPoly.isDegLe_finset_sum _ _ fun r _ => ?_
  exact BoolPoly.isDegLe_smul _ (BoolPoly.isDegLe_var r)

/-- Additive homomorphism `α ↦ w_{j, β}(α)` for Lemma 3.2. -/
def vandermondeBitAddHom {a k : ℕ} {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (j : Fin (2 ^ a)) (β : Fin a) : (Fin (k * a) → F2) →+ F2 where
  toFun α := vandermondeIdx phi theta α j β
  map_zero' := by
    have h0 : seedUnpack (0 : Fin (k * a) → F2) = 0 := rfl
    simp [vandermondeIdx, h0]
  map_add' α₁ α₂ := by
    have hadd : ∀ ι, seedUnpack (α₁ + α₂) ι = seedUnpack α₁ ι + seedUnpack α₂ ι :=
      fun _ => rfl
    simp only [vandermondeIdx, hadd, map_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]

/-- Homogeneous linear polynomial `w_{j, β}(α) ∈ 𝔹_{k a}`. -/
def vandermondeBitPoly {a : ℕ} (k : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (j : Fin (2 ^ a)) (β : Fin a) : BoolPoly (k * a) :=
  homogLinPoly (vandermondeBitAddHom phi theta j β)

/-- Indicator polynomial `Ind_{i}(w_j(α)) = ∏_{β=1}^a (w_{j,β}(α) + 1 + i_β) ∈ 𝔹_{k a}`. -/
def vandermondeIndPoly {a : ℕ} (k : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (j : Fin (2 ^ a)) (iVec : Fin a → F2) : BoolPoly (k * a) :=
  ∏ β : Fin a, (vandermondeBitPoly k phi theta j β + (1 + iVec β) • (1 : BoolPoly (k * a)))

private lemma finDist_map_comp {X Y Z : Type*} (d : FinDist X) (f : X → Y) (g : Y → Z) :
    d.map (g ∘ f) = (d.map f).map g := by
  ext z
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_map, FinDist.prob_map]
  rfl

/-- **Lemma 3.2 (Linear Index Bits and `k`-Wise Independence, `lem:vandermonde`).**
1. Each bit `α ↦ w_{j, β}(α)` is represented by a homogeneous linear polynomial of degree `≤ 1`
   with zero constant term over `𝔽₂^{k a}`.
2. Each coordinate indicator `Ind_i(w_j(α))` evaluates to `𝟏{w_j(α) = i}` and has degree `≤ a`.
3. Under `α ← Unif(𝔽₂^{k a})`, any `k' ≤ min(k, 2^a)` distinct coordinates are jointly uniform
   over `(𝔽₂^a)^{k'}`. -/
theorem lem_vandermonde {a : ℕ} (k : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K) :
    (∀ (j : Fin (2 ^ a)) (β : Fin a),
      BoolPoly.IsDegLe 1 (vandermondeBitPoly k phi theta j β) ∧
      (vandermondeBitPoly k phi theta j β).coeff ∅ = 0 ∧
      ∀ α : Fin (k * a) → F2,
        (vandermondeBitPoly k phi theta j β).eval α = vandermondeIdx phi theta α j β) ∧
    (∀ (j : Fin (2 ^ a)) (iVec : Fin a → F2),
      BoolPoly.IsDegLe a (vandermondeIndPoly k phi theta j iVec) ∧
      ∀ α : Fin (k * a) → F2,
        (vandermondeIndPoly k phi theta j iVec).eval α =
          if vandermondeIdx phi theta α j = iVec then 1 else 0) ∧
    (∀ {k' : ℕ} (_hk' : k' ≤ min k (2 ^ a)) (sel : Fin k' ↪ Fin (2 ^ a)),
      (FinDist.unifType (Fin (k * a) → F2)).map
        (fun α (u : Fin k') => vandermondeIdx phi theta α (sel u)) =
      FinDist.unifType (Fin k' → (Fin a → F2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j β
    exact ⟨isDegLe_one_homogLinPoly _, homogLinPoly_coeff_empty _,
      fun α => eval_homogLinPoly _ α⟩
  · intro j iVec
    refine ⟨?_, ?_⟩
    · unfold vandermondeIndPoly
      have hdeg := BoolPoly.isDegLe_finset_prod (Finset.univ : Finset (Fin a))
        (fun _ => 1)
        (fun β => vandermondeBitPoly k phi theta j β + (1 + iVec β) • (1 : BoolPoly (k * a)))
        (fun β _ => BoolPoly.isDegLe_add (isDegLe_one_homogLinPoly _)
          (BoolPoly.isDegLe_smul _ (BoolPoly.isDegLe_one 1)))
      simpa using hdeg
    · intro α
      unfold vandermondeIndPoly
      rw [BoolPoly.eval_finset_prod]
      have hbit : ∀ β : Fin a,
          (vandermondeBitPoly k phi theta j β + (1 + iVec β) • (1 : BoolPoly (k * a))).eval α =
            if vandermondeIdx phi theta α j β = iVec β then 1 else 0 := by
        intro β
        simp only [BoolPoly.eval_add, BoolPoly.eval_smul, BoolPoly.eval_one, mul_one,
          vandermondeBitPoly, eval_homogLinPoly]
        change vandermondeIdx phi theta α j β + (1 + iVec β) = _
        rcases f2_eq_zero_or_one (vandermondeIdx phi theta α j β) with hw | hw <;>
          rcases f2_eq_zero_or_one (iVec β) with hi | hi <;>
          rw [hw, hi] <;> decide
      simp_rw [hbit]
      by_cases heq : vandermondeIdx phi theta α j = iVec
      · rw [if_pos heq]
        exact Finset.prod_eq_one fun β _ => by simp [heq]
      · rw [if_neg heq]
        have hex : ∃ β : Fin a, vandermondeIdx phi theta α j β ≠ iVec β := by
          by_contra hall
          apply heq; ext β; by_contra hne; exact hall ⟨β, hne⟩
        obtain ⟨β, hβ⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])
  · intro k' hk' sel
    have hk'k : k' ≤ k := le_trans hk' (Nat.min_le_left k (2 ^ a))
    -- Bijection `(Fin (k * a) → F2) ≃ (Fin k → K)` built by equivalence composition
    let eUnpack : (Fin (k * a) → F2) ≃ (Fin k → Fin a → F2) :=
      (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl F2)).trans (Equiv.curry (Fin k) (Fin a) F2)
    let eSeed : (Fin (k * a) → F2) ≃ (Fin k → K) :=
      eUnpack.trans (Equiv.arrowCongr (Equiv.refl (Fin k)) phi.symm.toEquiv)
    -- `K`-linear Vandermonde evaluation map `(Fin k → K) →ₗ[K] (Fin k' → K)`
    let Vlin : (Fin k → K) →ₗ[K] (Fin k' → K) :=
      { toFun := fun c u => ∑ ι : Fin k, c ι * (theta (sel u)) ^ ι.1
        map_add' := fun c₁ c₂ => by
          ext u; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext u
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ι _ => by ring }
    have hV_surj : Function.Surjective Vlin := by
      intro y
      let pts : Fin k' → K := fun u => theta (sel u)
      let Vmat : Matrix (Fin k') (Fin k') K := Matrix.vandermonde pts
      have hdet_ne : Vmat.det ≠ 0 := by
        rw [Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun u _ => ?_
        refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
        rw [Finset.mem_Ioi] at hv
        refine sub_ne_zero.mpr ?_
        intro hEq
        exact hv.ne (sel.injective (theta.injective hEq.symm))
      have hunit : IsUnit Vmat.det := isUnit_iff_ne_zero.mpr hdet_ne
      let cSmall : Fin k' → K := Vmat⁻¹.mulVec y
      have hVmat_eq : Vmat.mulVec cSmall = y := by
        simp [cSmall, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Vmat hunit]
      let cFull : Fin k → K := fun ι =>
        if h : ι.1 < k' then cSmall ⟨ι.1, h⟩ else 0
      refine ⟨cFull, ?_⟩
      ext u
      change (∑ ι : Fin k, cFull ι * (pts u) ^ ι.1) = y u
      rw [← hVmat_eq]
      change _ = (Matrix.vandermonde pts).mulVec cSmall u
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde, Matrix.of_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.map (Fin.castLEEmb hk'k)) (Finset.subset_univ _)]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [cFull, mul_comm]
      · intro ι _ hnot
        have hge : ¬ ι.1 < k' := by
          intro hlt
          apply hnot
          rw [Finset.mem_map]
          exact ⟨⟨ι.1, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
        simp [cFull, hge]
    let eOut : (Fin k' → K) ≃ (Fin k' → (Fin a → F2)) :=
      Equiv.arrowCongr (Equiv.refl (Fin k')) phi.toEquiv
    have hcomp :
        (fun α (u : Fin k') => vandermondeIdx phi theta α (sel u)) =
          (eOut ∘ Vlin) ∘ eSeed := by
      ext α u β
      rfl
    rw [hcomp, finDist_map_comp, finDist_map_comp]
    rw [FinDist.map_bijective_unifType eSeed eSeed.bijective]
    rw [FinDist.map_surjective_linear_unifType Vlin hV_surj]
    exact FinDist.map_bijective_unifType eOut eOut.bijective

/-! ## Section 3.4: Binary LPN and Homomorphic Encryption (Definitions 3.3 & 3.5, Assumption 3.4) -/

/-- **Definition 3.3 (Search Binary LPN, `def:lpn`).**
Instance distribution `(A, A s + e mod 2)` of `LPN_{n, N, p}` for secret `s ∈ 𝔽₂^n`. -/
def SLPN (n N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Fin n → F2) :
    FinDist (Matrix (Fin N) (Fin n) F2 × (Fin N → F2)) :=
  (FinDist.unifType (Matrix (Fin N) (Fin n) F2)).bind fun A =>
    (FinDist.berVec N p hp0 hp1).map fun e => (A, A.mulVec s + e)

/-- **Definition 3.3 (Real Decisional Binary LPN, `def:lpn`).** -/
def DLPNReal (n N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist (Matrix (Fin N) (Fin n) F2 × (Fin N → F2)) :=
  (FinDist.unifType (Fin n → F2)).bind (SLPN n N p hp0 hp1)

/-- **Definition 3.3 (Uniform Challenge for Decisional Binary LPN, `def:lpn`).** -/
def DLPNUnif (n N : ℕ) :
    FinDist (Matrix (Fin N) (Fin n) F2 × (Fin N → F2)) :=
  FinDist.unifType (Matrix (Fin N) (Fin n) F2 × (Fin N → F2))

/-- **Definition 3.3 (Normal-Form Decisional Binary LPN, `def:lpn`).**
Secret `s` is drawn from `Ber(p)^n` instead of `Unif(𝔽₂^n)`. -/
def NormalFormDLPNReal (n N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist (Matrix (Fin N) (Fin n) F2 × (Fin N → F2)) :=
  (FinDist.berVec n p hp0 hp1).bind (SLPN n N p hp0 hp1)

/-- **Definition 3.3 (`k`-Column Real Decisional Binary LPN, `def:lpn`).** -/
def MultiColDLPNReal (n N k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist (Matrix (Fin N) (Fin n) F2 × Matrix (Fin N) (Fin k) F2) :=
  (FinDist.unifType (Matrix (Fin N) (Fin n) F2)).bind fun A =>
    (FinDist.unifType (Matrix (Fin n) (Fin k) F2)).bind fun S =>
      (FinDist.berMat N k p hp0 hp1).map fun E => (A, A * S + E)

/-- **Definition 3.3 (`k`-Column Uniform Challenge for Decisional Binary LPN, `def:lpn`).** -/
def MultiColDLPNUnif (n N k : ℕ) :
    FinDist (Matrix (Fin N) (Fin n) F2 × Matrix (Fin N) (Fin k) F2) :=
  FinDist.unifType (Matrix (Fin N) (Fin n) F2 × Matrix (Fin N) (Fin k) F2)

/-- Low-noise binary LPN rate `p₀(n₀) = 1 / (4 √n₀)`. -/
def lowNoiseRate (n₀ : ℕ) : ℝ :=
  1 / (4 * Real.sqrt (n₀ : ℝ))

lemma lowNoiseRate_nonneg (n₀ : ℕ) : 0 ≤ lowNoiseRate n₀ := by
  unfold lowNoiseRate; positivity

lemma lowNoiseRate_le_one {n₀ : ℕ} (hn₀ : 1 ≤ n₀) : lowNoiseRate n₀ ≤ 1 := by
  unfold lowNoiseRate
  have h1 : (1 : ℝ) ≤ Real.sqrt (n₀ : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn₀)
  have hden : (4 : ℝ) ≤ 4 * Real.sqrt (n₀ : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Standard cryptography negligibility predicate `f(λ) = λ^{-ω(1)}`. -/
def IsNegligible (f : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, |f lam| ≤ 1 / ((lam : ℝ) ^ c)

/-- Gate operation types in a layered fan-in-2 `{XOR, NAND}` Boolean circuit with pass-through wires. -/
inductive GateOp (w_prev : ℕ) where
  | pass (i : Fin w_prev)
  | xorGate (i₀ i₁ : Fin w_prev)
  | nandGate (i₀ i₁ : Fin w_prev)

/-- A layered Boolean circuit `C : 𝔽₂^μ → 𝔽₂` of depth `L`. -/
structure LayeredCircuit (μ L : ℕ) where
  width : Fin (L + 1) → ℕ
  width_zero : width 0 = μ
  width_last_pos : 0 < width (Fin.last L)
  gates : ∀ τ : Fin L, Fin (width τ.succ) → GateOp (width τ.castSucc)
  outWire : Fin (width (Fin.last L))

namespace LayeredCircuit

/-- Total number of gates (including identity pass-through wires) `|C|`. -/
def size {μ L : ℕ} (C : LayeredCircuit μ L) : ℕ :=
  ∑ τ : Fin L, C.width τ.succ

def evalGate {w : ℕ} (vals : Fin w → F2) : GateOp w → F2
  | .pass i => vals i
  | .xorGate i₀ i₁ => vals i₀ + vals i₁
  | .nandGate i₀ i₁ => 1 + vals i₀ * vals i₁

def layerVals {μ L : ℕ} (C : LayeredCircuit μ L) (inp : Fin μ → F2) :
    ∀ t : Fin (L + 1), Fin (C.width t) → F2
  | ⟨0, _⟩ => fun i => inp (Fin.cast C.width_zero i)
  | ⟨t + 1, ht⟩ =>
      let prev := layerVals C inp ⟨t, Nat.lt_of_succ_lt ht⟩
      fun j => evalGate prev (C.gates ⟨t, Nat.lt_succ_iff.mp ht⟩ j)

/-- Plaintext evaluation `C(b) ∈ 𝔽₂` of a layered Boolean circuit. -/
def eval {μ L : ℕ} (C : LayeredCircuit μ L) (inp : Fin μ → F2) : F2 :=
  C.layerVals inp (Fin.last L) C.outWire

private def padOneWidth {μ L : ℕ} (C : LayeredCircuit μ L) (i : Fin ((L + 1) + 1)) : ℕ :=
  if h : i.1 < L + 1 then C.width ⟨i.1, h⟩ else 1

private lemma padOneWidth_lt {μ L : ℕ} (C : LayeredCircuit μ L) {t : ℕ} (ht : t < L + 1) :
    padOneWidth C ⟨t, Nat.lt_succ_of_lt ht⟩ = C.width ⟨t, ht⟩ :=
  dif_pos ht

private lemma padOneWidth_last {μ L : ℕ} (C : LayeredCircuit μ L) :
    padOneWidth C (Fin.last (L + 1)) = 1 :=
  dif_neg (Nat.lt_irrefl (L + 1))

/-- Pad a depth-`L` circuit by one width-`1` pass-through output layer to depth `L + 1`. -/
def padOne {μ L : ℕ} (C : LayeredCircuit μ L) : LayeredCircuit μ (L + 1) where
  width := padOneWidth C
  width_zero := (padOneWidth_lt C (Nat.zero_lt_succ L)).trans C.width_zero
  width_last_pos := by rw [padOneWidth_last]; decide
  gates τ :=
    if h : τ.1 < L then
      fun j =>
        let j' : Fin (C.width ⟨τ.1 + 1, Nat.succ_lt_succ h⟩) :=
          Fin.cast (padOneWidth_lt C (Nat.succ_lt_succ h)) j
        match C.gates ⟨τ.1, h⟩ j' with
        | .pass i => .pass (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt h)).symm i)
        | .xorGate i₀ i₁ =>
            .xorGate (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt h)).symm i₀)
                     (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt h)).symm i₁)
        | .nandGate i₀ i₁ =>
            .nandGate (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt h)).symm i₀)
                      (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt h)).symm i₁)
    else
      fun _ =>
        have hlt : τ.1 < L + 1 := τ.2
        have hEq : (⟨τ.1, hlt⟩ : Fin (L + 1)) = Fin.last L := by ext; dsimp [Fin.last]; omega
        .pass (Fin.cast (padOneWidth_lt C hlt).symm (Fin.cast (congrArg C.width hEq.symm) C.outWire))
  outWire := Fin.cast (padOneWidth_last C).symm (⟨0, by decide⟩ : Fin 1)

private lemma layerVals_padOne_lt {μ L : ℕ} (C : LayeredCircuit μ L) (inp : Fin μ → F2) :
    ∀ (t : ℕ) (ht : t < L + 1) (j : Fin (C.padOne.width ⟨t, Nat.lt_succ_of_lt ht⟩)),
      (C.padOne).layerVals inp ⟨t, Nat.lt_succ_of_lt ht⟩ j =
        C.layerVals inp ⟨t, ht⟩ (Fin.cast (padOneWidth_lt C ht) j)
  | 0, _, _ => by
      unfold layerVals
      rfl
  | t + 1, ht, j => by
      have ht' : t < L := Nat.lt_succ_iff.mp ht
      have ih := layerVals_padOne_lt C inp t (Nat.lt_of_succ_lt ht)
      simp only [layerVals]
      have hg : (C.padOne).gates ⟨t, Nat.lt_succ_of_lt ht'⟩ j =
          (match C.gates ⟨t, ht'⟩ (Fin.cast (padOneWidth_lt C (Nat.succ_lt_succ ht')) j) with
           | .pass i => .pass (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt ht')).symm i)
           | .xorGate i₀ i₁ =>
               .xorGate (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt ht')).symm i₀)
                        (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt ht')).symm i₁)
           | .nandGate i₀ i₁ =>
               .nandGate (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt ht')).symm i₀)
                         (Fin.cast (padOneWidth_lt C (Nat.lt_succ_of_lt ht')).symm i₁)) := by
        dsimp [padOne]
        rw [dif_pos ht']
        cases C.gates ⟨t, ht'⟩ (Fin.cast (padOneWidth_lt C (Nat.succ_lt_succ ht')) j) <;> rfl
      rw [hg]
      cases C.gates ⟨t, ht'⟩ (Fin.cast (padOneWidth_lt C (Nat.succ_lt_succ ht')) j) with
      | pass i =>
          dsimp [evalGate]
          rw [ih]
          congr 1
      | xorGate i₀ i₁ =>
          dsimp [evalGate]
          rw [ih, ih]
          congr 2
      | nandGate i₀ i₁ =>
          dsimp [evalGate]
          rw [ih, ih]
          congr 2

lemma eval_padOne {μ L : ℕ} (C : LayeredCircuit μ L) (inp : Fin μ → F2) :
    C.padOne.eval inp = C.eval inp := by
  unfold eval
  change (C.padOne).layerVals inp ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ C.padOne.outWire = _
  simp only [layerVals]
  have hg : (C.padOne).gates ⟨L, Nat.lt_succ_self L⟩ C.padOne.outWire =
      .pass (Fin.cast (padOneWidth_lt C (Nat.lt_succ_self L)).symm C.outWire) := by
    dsimp [padOne]
    rw [dif_neg (Nat.lt_irrefl L)]
  rw [hg]
  dsimp [evalGate]
  rw [layerVals_padOne_lt C inp L (Nat.lt_succ_self L)]
  rfl

lemma size_padOne {μ L : ℕ} (C : LayeredCircuit μ L) :
    C.padOne.size = C.size + 1 := by
  unfold size
  rw [Fin.sum_univ_castSucc]
  have hinit : ∀ τ : Fin L, C.padOne.width τ.castSucc.succ = C.width τ.succ :=
    fun τ => padOneWidth_lt C τ.succ.2
  simp_rw [hinit]
  have hlast : C.padOne.width (Fin.last L).succ = 1 :=
    padOneWidth_last C
  rw [hlast]

/-- Pad a circuit of depth `L'` by `k` identity pass-through output layers to depth `L' + k`. -/
def padAdd {μ L' : ℕ} (C : LayeredCircuit μ L') : ∀ k : ℕ, LayeredCircuit μ (L' + k)
  | 0 => C
  | k + 1 => (padAdd C k).padOne

lemma eval_padAdd {μ L' : ℕ} (C : LayeredCircuit μ L') (inp : Fin μ → F2) :
    ∀ k : ℕ, (C.padAdd k).eval inp = C.eval inp
  | 0 => rfl
  | k + 1 => (eval_padOne (C.padAdd k) inp).trans (eval_padAdd C inp k)

lemma size_padAdd {μ L' : ℕ} (C : LayeredCircuit μ L') :
    ∀ k : ℕ, (C.padAdd k).size = C.size + k
  | 0 => rfl
  | k + 1 => by rw [padAdd, size_padOne, size_padAdd C k, Nat.add_assoc]

/-- Cast circuit depth along `L₁ = L₂`. -/
def castDepth {μ L₁ L₂ : ℕ} (h : L₁ = L₂) (C : LayeredCircuit μ L₁) : LayeredCircuit μ L₂ :=
  h ▸ C

lemma eval_castDepth {μ L₁ L₂ : ℕ} (h : L₁ = L₂) (C : LayeredCircuit μ L₁) (inp : Fin μ → F2) :
    (C.castDepth h).eval inp = C.eval inp := by
  subst h; rfl

lemma size_castDepth {μ L₁ L₂ : ℕ} (h : L₁ = L₂) (C : LayeredCircuit μ L₁) :
    (C.castDepth h).size = C.size := by
  subst h; rfl

/-- Pad any circuit `C : LayeredCircuit μ L'` of depth `L' ≤ L` to exact depth `L` with semantic
preservation and size `C.size + (L - L')`. -/
def padToDepth {μ L' L : ℕ} (hL : L' ≤ L) (C : LayeredCircuit μ L') : LayeredCircuit μ L :=
  (C.padAdd (L - L')).castDepth (Nat.add_sub_of_le hL)

lemma eval_padToDepth {μ L' L : ℕ} (hL : L' ≤ L) (C : LayeredCircuit μ L') (inp : Fin μ → F2) :
    (C.padToDepth hL).eval inp = C.eval inp :=
  (eval_castDepth _ _ inp).trans (eval_padAdd C inp (L - L'))

lemma size_padToDepth {μ L' L : ℕ} (hL : L' ≤ L) (C : LayeredCircuit μ L') :
    (C.padToDepth hL).size = C.size + (L - L') :=
  (size_castDepth _ _).trans (size_padAdd C (L - L'))

end LayeredCircuit

/-! ## Canonical Bit Encodings, Circuit-Backed Adversary Models, and Non-Vacuity -/

/-- Canonical bit-vector representation `α ≃ (Fin bitLen → F2)` of a cryptographic challenge type,
together with optional `𝔽₂`-linearity on additive challenge spaces. -/
class BitEncoding (α : Type) where
  bitLen : ℕ
  equiv : α ≃ (Fin bitLen → F2)

/-- Split `(Fin (n₁ + n₂) → F2)` into `(Fin n₁ → F2) × (Fin n₂ → F2)` inverse to `Fin.append`. -/
def finAppendEquiv (n₁ n₂ : ℕ) : ((Fin n₁ → F2) × (Fin n₂ → F2)) ≃ (Fin (n₁ + n₂) → F2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n₂ i), fun j => v (Fin.natAdd n₁ j))
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · exact Fin.append_left p.1 p.2 i
    · exact Fin.append_right p.1 p.2 j
  right_inv v := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j

instance instBitEncodingFinVec (m : ℕ) : BitEncoding (Fin m → F2) where
  bitLen := m
  equiv := Equiv.refl _

instance instBitEncodingMatrix (r c : ℕ) : BitEncoding (Matrix (Fin r) (Fin c) F2) where
  bitLen := r * c
  equiv := (Equiv.curry (Fin r) (Fin c) F2).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl F2))

instance instBitEncodingProd {α β : Type} [ba : BitEncoding α] [bb : BitEncoding β] :
    BitEncoding (α × β) where
  bitLen := ba.bitLen + bb.bitLen
  equiv := (Equiv.prodCongr ba.equiv bb.equiv).trans (finAppendEquiv ba.bitLen bb.bitLen)

/-- Helper folding `∀ ι : Fin c, (Fin (w ι) → F2)` into `Fin (∑ ι, w ι) → F2`. -/
def piFinVecEquiv : ∀ {c : ℕ} (w : Fin c → ℕ),
    (∀ ι : Fin c, Fin (w ι) → F2) ≃ (Fin (∑ ι : Fin c, w ι) → F2)
  | 0, _ =>
      { toFun := fun _ i => Fin.elim0 (Fin.cast (by simp) i)
        invFun := fun _ ι => Fin.elim0 ι
        left_inv := fun f => funext fun ι => Fin.elim0 ι
        right_inv := fun v => funext fun i => Fin.elim0 (Fin.cast (by simp) i) }
  | c + 1, w =>
      let eTail := piFinVecEquiv (fun ι : Fin c => w ι.succ)
      let eCons : (∀ ι : Fin (c + 1), Fin (w ι) → F2) ≃
          ((Fin (w 0) → F2) × (∀ ι : Fin c, Fin (w ι.succ) → F2)) :=
        (Fin.consEquiv (fun ι : Fin (c + 1) => Fin (w ι) → F2)).symm
      (eCons.trans (Equiv.prodCongr (Equiv.refl _) eTail)).trans
        ((finAppendEquiv (w 0) (∑ ι : Fin c, w ι.succ)).trans
          (Equiv.arrowCongr (finCongr (Fin.sum_univ_succ w).symm) (Equiv.refl F2)))

instance instBitEncodingPiProd {c : ℕ} {α γ : Fin c → Type}
    [ba : ∀ ι, BitEncoding (α ι)] [bg : ∀ ι, BitEncoding (γ ι)] :
    BitEncoding (∀ ι : Fin c, α ι × γ ι) where
  bitLen := ∑ ι : Fin c, ((ba ι).bitLen + (bg ι).bitLen)
  equiv :=
    (Equiv.piCongrRight fun ι => (@instBitEncodingProd (α ι) (γ ι) (ba ι) (bg ι)).equiv).trans
      (piFinVecEquiv fun ι => (ba ι).bitLen + (bg ι).bitLen)

/-- A distinguisher `D : Distinguisher α` is realized by a concrete randomized `{XOR, NAND}`
`LayeredCircuit (bitLen α + r) L` if `1 + r + L + C.size ≤ D.time` and `D.acc` equals the
acceptance probability of `C` over `r` uniform random coin bits. -/
def IsRandBoolCircuit {α : Type} [be : BitEncoding α] (D : FinDist.Distinguisher α) : Prop :=
  ∃ (r L : ℕ) (C : LayeredCircuit (be.bitLen + r) L),
    1 + r + L + C.size ≤ D.time ∧
    ∀ x : α, D.acc x =
      (FinDist.unifType (Fin r → F2)).expect
        (fun coins => if C.eval (Fin.append (be.equiv x) coins) = 1 then (1 : ℝ) else 0)

/-- Construct an explicit `FinDist.Distinguisher α` from any `LayeredCircuit (bitLen α + r) L`. -/
def distinguisherOfLayeredCircuit {α : Type} [be : BitEncoding α] {r L : ℕ}
    (C : LayeredCircuit (be.bitLen + r) L) : FinDist.Distinguisher α where
  time := 1 + r + L + C.size
  acc x := (FinDist.unifType (Fin r → F2)).expect
    (fun coins => if C.eval (Fin.append (be.equiv x) coins) = 1 then (1 : ℝ) else 0)
  acc_nonneg x := FinDist.expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
  acc_le_one x :=
    (FinDist.expect_mono _ (g₂ := fun _ => (1 : ℝ)) (fun _ => by split_ifs <;> norm_num)).trans
      (by rw [FinDist.expect_const])

lemma isRandBoolCircuit_distinguisherOfLayeredCircuit {α : Type} [be : BitEncoding α] {r L : ℕ}
    (C : LayeredCircuit (be.bitLen + r) L) :
    IsRandBoolCircuit (distinguisherOfLayeredCircuit (α := α) C) :=
  ⟨r, L, C, le_rfl, fun _ => rfl⟩

/-- Explicit `𝔽₂`-affine transformation `(Fin w_in → F2) → (Fin w_out → F2)`. -/
structure AffineBitMap (w_in w_out : ℕ) where
  constBit : Fin w_out → F2
  supp : Fin w_out → Finset (Fin w_in)

def AffineBitMap.eval {w_in w_out : ℕ} (M : AffineBitMap w_in w_out)
    (x : Fin w_in → F2) : Fin w_out → F2 :=
  fun j => M.constBit j + ∑ i ∈ M.supp j, x i

/-- Canonical `AffineBitMap` extracted from any `𝔽₂`-affine map `g`. -/
def affineBitMapOfMap {w_in w_out : ℕ} (g : (Fin w_in → F2) → (Fin w_out → F2)) :
    AffineBitMap w_in w_out where
  constBit j := g 0 j
  supp j := Finset.univ.filter (fun i => g (Pi.single i 1) j + g 0 j ≠ 0)

lemma eval_affineBitMapOfMap {w_in w_out : ℕ} (g : (Fin w_in → F2) → (Fin w_out → F2))
    (haff : ∀ (j : Fin w_out) (x y : Fin w_in → F2), g (x + y) j + g 0 j = (g x j + g 0 j) + (g y j + g 0 j))
    (x : Fin w_in → F2) :
    (affineBitMapOfMap g).eval x = g x := by
  ext j
  let L : (Fin w_in → F2) →+ F2 :=
    { toFun := fun v => g v j + g 0 j
      map_zero' := f2_add_self (g 0 j)
      map_add' := fun u v => haff j u v }
  have hx : x = ∑ i : Fin w_in, Pi.single i (x i) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hLx : L x = ∑ i ∈ (affineBitMapOfMap g).supp j, x i := by
    conv_lhs => rw [hx, map_sum]
    dsimp [affineBitMapOfMap]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases f2_eq_zero_or_one (x i) with h0 | h1 <;>
      rcases f2_eq_zero_or_one (L (Pi.single i 1)) with hl0 | hl1
    · simp [h0]
    · simp [h0]
    · have hsingle : (Pi.single i (1 : F2) : Fin w_in → F2) = Pi.single i (x i) := by rw [h1]
      rw [← hsingle]; dsimp [L] at hl0 ⊢; simp [hl0]
    · have hsingle : (Pi.single i (1 : F2) : Fin w_in → F2) = Pi.single i (x i) := by rw [h1]
      rw [← hsingle]; dsimp [L] at hl1 ⊢; simp [hl1, h1]
  have hrec : g 0 j + L x = g x j := by
    dsimp [L]; rw [add_comm (g x j) (g 0 j), ← add_assoc, f2_add_self, zero_add]
  change g 0 j + ∑ i ∈ (affineBitMapOfMap g).supp j, x i = g x j
  rwa [← hLx]

/-- Single-wire `𝔽₂` map: every output bit is either constant or `c₀ + v i₀` (`fan-in ≤ 1`). -/
def IsSingleWireMap {α β : Type} (beα : BitEncoding α) (beβ : BitEncoding β) (f : α → β) : Prop :=
  ∀ j : Fin beβ.bitLen,
    (∃ c₀ : F2, ∀ v : Fin beα.bitLen → F2, beβ.equiv (f (beα.equiv.symm v)) j = c₀) ∨
    (∃ (c₀ : F2) (i₀ : Fin beα.bitLen),
      ∀ v : Fin beα.bitLen → F2, beβ.equiv (f (beα.equiv.symm v)) j = c₀ + v i₀)

lemma IsSingleWireMap.id {α : Type} (be : BitEncoding α) : IsSingleWireMap be be id :=
  fun j => Or.inr ⟨0, j, fun v => by simp⟩

lemma IsSingleWireMap.const {α β : Type} (beα : BitEncoding α) (beβ : BitEncoding β) (b₀ : β) :
    IsSingleWireMap beα beβ (fun _ => b₀) :=
  fun j => Or.inl ⟨beβ.equiv b₀ j, fun _ => rfl⟩

lemma IsSingleWireMap.comp {α β γ : Type} {beα : BitEncoding α} {beβ : BitEncoding β}
    {beγ : BitEncoding γ} {g : β → γ} {f : α → β}
    (hg : IsSingleWireMap beβ beγ g) (hf : IsSingleWireMap beα beβ f) :
    IsSingleWireMap beα beγ (fun x => g (f x)) := by
  intro k
  rcases hg k with ⟨c₁, hc₁⟩ | ⟨c₁, j₀, hj₀⟩
  ·refine Or.inl ⟨c₁, fun v => ?_⟩
   have h1 := hc₁ (beβ.equiv (f (beα.equiv.symm v)))
   simpa using h1
  · rcases hf j₀ with ⟨c₀, hc₀⟩ | ⟨c₀, i₀, hi₀⟩
    · refine Or.inl ⟨c₁ + c₀, fun v => ?_⟩
      have h1 := hj₀ (beβ.equiv (f (beα.equiv.symm v)))
      simp only [Equiv.symm_apply_apply] at h1
      rw [h1, hc₀ v]
    · refine Or.inr ⟨c₁ + c₀, i₀, fun v => ?_⟩
      have h1 := hj₀ (beβ.equiv (f (beα.equiv.symm v)))
      simp only [Equiv.symm_apply_apply] at h1
      rw [h1, hi₀ v, add_assoc]

lemma IsSingleWireMap.prod {α β₁ β₂ : Type} {beα : BitEncoding α}
    {be₁ : BitEncoding β₁} {be₂ : BitEncoding β₂} {f₁ : α → β₁} {f₂ : α → β₂}
    (h₁ : IsSingleWireMap beα be₁ f₁) (h₂ : IsSingleWireMap beα be₂ f₂) :
    IsSingleWireMap beα (@instBitEncodingProd β₁ β₂ be₁ be₂) (fun x => (f₁ x, f₂ x)) := by
  intro j
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · rcases h₁ j₁ with ⟨c₀, hc₀⟩ | ⟨c₀, i₀, hi₀⟩
    · refine Or.inl ⟨c₀, fun v => ?_⟩
      change Fin.append (be₁.equiv (f₁ (beα.equiv.symm v))) (be₂.equiv (f₂ (beα.equiv.symm v)))
        (Fin.castAdd be₂.bitLen j₁) = c₀
      rw [Fin.append_left]; exact hc₀ v
    · refine Or.inr ⟨c₀, i₀, fun v => ?_⟩
      change Fin.append (be₁.equiv (f₁ (beα.equiv.symm v))) (be₂.equiv (f₂ (beα.equiv.symm v)))
        (Fin.castAdd be₂.bitLen j₁) = c₀ + v i₀
      rw [Fin.append_left]; exact hi₀ v
  · rcases h₂ j₂ with ⟨c₀, hc₀⟩ | ⟨c₀, i₀, hi₀⟩
    · refine Or.inl ⟨c₀, fun v => ?_⟩
      change Fin.append (be₁.equiv (f₁ (beα.equiv.symm v))) (be₂.equiv (f₂ (beα.equiv.symm v)))
        (Fin.natAdd be₁.bitLen j₂) = c₀
      rw [Fin.append_right]; exact hc₀ v
    · refine Or.inr ⟨c₀, i₀, fun v => ?_⟩
      change Fin.append (be₁.equiv (f₁ (beα.equiv.symm v))) (be₂.equiv (f₂ (beα.equiv.symm v)))
        (Fin.natAdd be₁.bitLen j₂) = c₀ + v i₀
      rw [Fin.append_right]; exact hi₀ v

lemma IsSingleWireMap.fst {β₁ β₂ : Type} (be₁ : BitEncoding β₁) (be₂ : BitEncoding β₂) :
    IsSingleWireMap (@instBitEncodingProd β₁ β₂ be₁ be₂) be₁ Prod.fst := by
  intro j₁
  refine Or.inr ⟨0, Fin.castAdd be₂.bitLen j₁, fun v => ?_⟩
  simp only [zero_add]
  let beP := @instBitEncodingProd β₁ β₂ be₁ be₂
  let p := beP.equiv.symm v
  have hv : v = beP.equiv p := (beP.equiv.apply_symm_apply v).symm
  change be₁.equiv p.1 j₁ = v (Fin.castAdd be₂.bitLen j₁)
  rw [hv]
  change be₁.equiv p.1 j₁ = Fin.append (be₁.equiv p.1) (be₂.equiv p.2) (Fin.castAdd be₂.bitLen j₁)
  exact (Fin.append_left _ _ j₁).symm

lemma IsSingleWireMap.snd {β₁ β₂ : Type} (be₁ : BitEncoding β₁) (be₂ : BitEncoding β₂) :
    IsSingleWireMap (@instBitEncodingProd β₁ β₂ be₁ be₂) be₂ Prod.snd := by
  intro j₂
  refine Or.inr ⟨0, Fin.natAdd be₁.bitLen j₂, fun v => ?_⟩
  simp only [zero_add]
  let beP := @instBitEncodingProd β₁ β₂ be₁ be₂
  let p := beP.equiv.symm v
  have hv : v = beP.equiv p := (beP.equiv.apply_symm_apply v).symm
  change be₂.equiv p.2 j₂ = v (Fin.natAdd be₁.bitLen j₂)
  rw [hv]
  change be₂.equiv p.2 j₂ = Fin.append (be₁.equiv p.1) (be₂.equiv p.2) (Fin.natAdd be₁.bitLen j₂)
  exact (Fin.append_right _ _ j₂).symm

lemma piFinVecEquiv_apply_exists {c : ℕ} (w : Fin c → ℕ) :
    ∀ k : Fin (∑ ι : Fin c, w ι), ∃ (ι₀ : Fin c) (r₀ : Fin (w ι₀)),
      ∀ f : ∀ ι : Fin c, Fin (w ι) → F2, piFinVecEquiv w f k = f ι₀ r₀ := by
  induction c with
  | zero => intro k; exact Fin.elim0 (Fin.cast (by simp) k)
  | succ c ih =>
      intro k
      let k' : Fin (w 0 + ∑ ι : Fin c, w ι.succ) := Fin.cast (Fin.sum_univ_succ w) k
      have hk : k = Fin.cast (Fin.sum_univ_succ w).symm k' := by ext; rfl
      rw [hk]
      refine Fin.addCases (fun i₀ => ?_) (fun j₀ => ?_) k'
      · refine ⟨0, i₀, fun f => ?_⟩
        dsimp [piFinVecEquiv, finAppendEquiv]
        change Fin.append (f 0) (piFinVecEquiv (fun ι : Fin c => w ι.succ) (fun ι => f ι.succ))
          (Fin.castAdd _ i₀) = f 0 i₀
        exact Fin.append_left _ _ i₀
      · obtain ⟨ι₁, r₁, hr₁⟩ := ih (fun ι : Fin c => w ι.succ) j₀
        refine ⟨ι₁.succ, r₁, fun f => ?_⟩
        dsimp [piFinVecEquiv, finAppendEquiv]
        change Fin.append (f 0) (piFinVecEquiv (fun ι : Fin c => w ι.succ) (fun ι => f ι.succ))
          (Fin.natAdd (w 0) j₀) = f ι₁.succ r₁
        rw [Fin.append_right]
        exact hr₁ (fun ι => f ι.succ)

lemma piFinVecEquiv_apply_at {c : ℕ} (w : Fin c → ℕ) :
    ∀ (ι₀ : Fin c) (r₀ : Fin (w ι₀)), ∃ k₀ : Fin (∑ ι : Fin c, w ι),
      ∀ f : ∀ ι : Fin c, Fin (w ι) → F2, piFinVecEquiv w f k₀ = f ι₀ r₀ := by
  induction c with
  | zero => intro ι₀; exact Fin.elim0 ι₀
  | succ c ih =>
      intro ι₀
      refine Fin.cases (fun r₀ => ?_) (fun ι₁ r₀ => ?_) ι₀
      · refine ⟨Fin.cast (Fin.sum_univ_succ w).symm (Fin.castAdd _ r₀), fun f => ?_⟩
        dsimp [piFinVecEquiv, finAppendEquiv]
        change Fin.append (f 0) (piFinVecEquiv (fun ι : Fin c => w ι.succ) (fun ι => f ι.succ))
          (Fin.castAdd _ r₀) = f 0 r₀
        exact Fin.append_left _ _ r₀
      · obtain ⟨k₁, hk₁⟩ := ih (fun ι : Fin c => w ι.succ) ι₁ r₀
        refine ⟨Fin.cast (Fin.sum_univ_succ w).symm (Fin.natAdd (w 0) k₁), fun f => ?_⟩
        dsimp [piFinVecEquiv, finAppendEquiv]
        change Fin.append (f 0) (piFinVecEquiv (fun ι : Fin c => w ι.succ) (fun ι => f ι.succ))
          (Fin.natAdd (w 0) k₁) = f ι₁.succ r₀
        rw [Fin.append_right]
        exact hk₁ (fun ι => f ι.succ)

lemma piFinVecEquiv_symm_exists {c : ℕ} (w : Fin c → ℕ) :
    ∀ (ι₀ : Fin c) (r₀ : Fin (w ι₀)), ∃ k₀ : Fin (∑ ι : Fin c, w ι),
      ∀ v : Fin (∑ ι : Fin c, w ι) → F2, (piFinVecEquiv w).symm v ι₀ r₀ = v k₀ := by
  intro ι₀ r₀
  obtain ⟨k₀, hk₀⟩ := piFinVecEquiv_apply_at w ι₀ r₀
  refine ⟨k₀, fun v => ?_⟩
  have h := hk₀ ((piFinVecEquiv w).symm v)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma IsSingleWireMap.piProd {α : Type} {c : ℕ} {β₁ β₂ : Fin c → Type}
    {beα : BitEncoding α} [b₁ : ∀ ι, BitEncoding (β₁ ι)] [b₂ : ∀ ι, BitEncoding (β₂ ι)]
    {f : ∀ ι : Fin c, α → β₁ ι × β₂ ι}
    (hf : ∀ ι : Fin c, IsSingleWireMap beα (@instBitEncodingProd (β₁ ι) (β₂ ι) (b₁ ι) (b₂ ι)) (f ι)) :
    IsSingleWireMap beα (@instBitEncodingPiProd c β₁ β₂ b₁ b₂) (fun x ι => f ι x) := by
  intro k
  obtain ⟨ι₀, r₀, hr₀⟩ := piFinVecEquiv_apply_exists (fun ι => (b₁ ι).bitLen + (b₂ ι).bitLen) k
  rcases hf ι₀ r₀ with ⟨c₀, hc₀⟩ | ⟨c₀, i₀, hi₀⟩
  · refine Or.inl ⟨c₀, fun v => ?_⟩
    exact (hr₀ _).trans (hc₀ v)
  · refine Or.inr ⟨c₀, i₀, fun v => ?_⟩
    exact (hr₀ _).trans (hi₀ v)

lemma IsSingleWireMap.piProdProj {c : ℕ} {β₁ β₂ : Fin c → Type}
    [b₁ : ∀ ι, BitEncoding (β₁ ι)] [b₂ : ∀ ι, BitEncoding (β₂ ι)] (ι₀ : Fin c) :
    IsSingleWireMap (@instBitEncodingPiProd c β₁ β₂ b₁ b₂)
      (@instBitEncodingProd (β₁ ι₀) (β₂ ι₀) (b₁ ι₀) (b₂ ι₀))
      (fun g => g ι₀) := by
  intro r₀
  let w := fun ι : Fin c => (b₁ ι).bitLen + (b₂ ι).bitLen
  obtain ⟨k₀, hk₀⟩ := piFinVecEquiv_apply_at w ι₀ r₀
  refine Or.inr ⟨0, k₀, fun v => ?_⟩
  simp only [zero_add]
  let bePi := @instBitEncodingPiProd c β₁ β₂ b₁ b₂
  let g := bePi.equiv.symm v
  have hv : v = bePi.equiv g := (bePi.equiv.apply_symm_apply v).symm
  change (@instBitEncodingProd (β₁ ι₀) (β₂ ι₀) (b₁ ι₀) (b₂ ι₀)).equiv (g ι₀) r₀ = v k₀
  rw [hv]
  exact (hk₀ (fun ι => (@instBitEncodingProd (β₁ ι) (β₂ ι) (b₁ ι) (b₂ ι)).equiv (g ι))).symm

/-- Convert any `IsSingleWireMap` into an explicit `AffineBitMap` with per-output support size `≤ 1`. -/
def affineBitMapOfSingleWire {α β : Type} (beα : BitEncoding α) (beβ : BitEncoding β)
    (f : α → β) (hf : IsSingleWireMap beα beβ f) : AffineBitMap beα.bitLen beβ.bitLen where
  constBit j :=
    if h : ∃ c₀ : F2, ∀ v, beβ.equiv (f (beα.equiv.symm v)) j = c₀ then
      Classical.choose h
    else
      Classical.choose ((hf j).resolve_left h)
  supp j :=
    if h : ∃ c₀ : F2, ∀ v, beβ.equiv (f (beα.equiv.symm v)) j = c₀ then
      ∅
    else
      {Classical.choose (Classical.choose_spec ((hf j).resolve_left h))}

lemma affineBitMapOfSingleWire_props {α β : Type} (beα : BitEncoding α) (beβ : BitEncoding β)
    (f : α → β) (hf : IsSingleWireMap beα beβ f) :
    (∀ j : Fin beβ.bitLen, ((affineBitMapOfSingleWire beα beβ f hf).supp j).card ≤ 1) ∧
    (∀ x : α, beβ.equiv.symm ((affineBitMapOfSingleWire beα beβ f hf).eval (beα.equiv x)) = f x) := by
  refine ⟨fun j => ?_, fun x => ?_⟩
  · dsimp [affineBitMapOfSingleWire]
    split_ifs <;> simp
  · apply beβ.equiv.injective
    rw [Equiv.apply_symm_apply]
    ext j
    dsimp [AffineBitMap.eval, affineBitMapOfSingleWire]
    by_cases h : ∃ c₀ : F2, ∀ v, beβ.equiv (f (beα.equiv.symm v)) j = c₀
    · rw [dif_pos h, dif_pos h, Finset.sum_empty, add_zero]
      have h1 := Classical.choose_spec h (beα.equiv x)
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    · rw [dif_neg h, dif_neg h, Finset.sum_singleton]
      have h1 := Classical.choose_spec (Classical.choose_spec ((hf j).resolve_left h)) (beα.equiv x)
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm

/-- A straight-line randomized kernel `R : α → FinDist β` is an `𝔽₂`-affine bit kernel of
fan-in budget `T_ovhd` if `1 ≤ T_ovhd` and `R` is induced by a finite distribution over
`AffineBitMap`s each reading at most `T_ovhd` input bits per output bit. -/
def IsAffineBitKernel {α β : Type} (beα : BitEncoding α) (beβ : BitEncoding β)
    (R : α → FinDist β) (T_ovhd : ℕ) : Prop :=
  1 ≤ T_ovhd ∧
  ∃ dAff : FinDist (AffineBitMap beα.bitLen beβ.bitLen),
    (∀ M ∈ dAff.pmf.support, ∀ j : Fin beβ.bitLen, (M.supp j).card ≤ T_ovhd) ∧
    ∀ x : α, R x = dAff.map (fun M => beβ.equiv.symm (M.eval (beα.equiv x)))

private lemma finDist_expect_eq_zero {α : Type*} (d : FinDist α) {g : α → ℝ}
    (h : ∀ a ∈ d.pmf.support, g a = 0) : d.expect g = 0 :=
  (FinDist.expect_congr d h).trans (FinDist.expect_const d 0)

lemma isAffineBitKernel_of_singleWire {α β Ω : Type} (beα : BitEncoding α) (beβ : BitEncoding β)
    (dCoins : FinDist Ω) (sim : Ω → α → β) {T_ovhd : ℕ} (hT : 1 ≤ T_ovhd)
    (hsw : ∀ ω : Ω, IsSingleWireMap beα beβ (sim ω)) :
    IsAffineBitKernel beα beβ (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd := by
  refine ⟨hT, dCoins.map (fun ω => affineBitMapOfSingleWire beα beβ (sim ω) (hsw ω)), ?_, ?_⟩
  · intro M hM j
    by_contra hnot
    have h0 : (dCoins.map (fun ω => affineBitMapOfSingleWire beα beβ (sim ω) (hsw ω))).pmf M = 0 := by
      rw [← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob]
      refine finDist_expect_eq_zero _ fun ω _ => ?_
      have hle1 := ((affineBitMapOfSingleWire_props beα beβ (sim ω) (hsw ω)).1 j).trans hT
      have hne : affineBitMapOfSingleWire beα beβ (sim ω) (hsw ω) ≠ M := by
        intro hEq; rw [hEq] at hle1; exact hnot hle1
      simp [hne]
    exact (Finsupp.mem_support_iff.mp hM) h0
  · intro x
    dsimp only
    rw [← finDist_map_comp]
    refine congrArg (dCoins.map) (funext fun ω => ?_)
    exact ((affineBitMapOfSingleWire_props beα beβ (sim ω) (hsw ω)).2 x).symm

lemma isAffineBitKernel_of_bitLen_le {α β Ω : Type} (beα : BitEncoding α) (beβ : BitEncoding β)
    (dCoins : FinDist Ω) (sim : Ω → α → β) {T_ovhd : ℕ} (hT : 1 ≤ T_ovhd)
    (hw : beα.bitLen ≤ T_ovhd)
    (haff : ∀ (ω : Ω) (j : Fin beβ.bitLen) (u v : Fin beα.bitLen → F2),
      beβ.equiv (sim ω (beα.equiv.symm (u + v))) j + beβ.equiv (sim ω (beα.equiv.symm 0)) j =
        (beβ.equiv (sim ω (beα.equiv.symm u)) j + beβ.equiv (sim ω (beα.equiv.symm 0)) j) +
        (beβ.equiv (sim ω (beα.equiv.symm v)) j + beβ.equiv (sim ω (beα.equiv.symm 0)) j)) :
    IsAffineBitKernel beα beβ (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd := by
  let gOf (ω : Ω) (v : Fin beα.bitLen → F2) : Fin beβ.bitLen → F2 :=
    beβ.equiv (sim ω (beα.equiv.symm v))
  refine ⟨hT, dCoins.map (fun ω => affineBitMapOfMap (gOf ω)), ?_, ?_⟩
  · intro M _ j
    exact (Finset.card_le_univ (M.supp j)).trans (by simpa using hw)
  · intro x
    dsimp only
    rw [← finDist_map_comp]
    refine congrArg (dCoins.map) (funext fun ω => ?_)
    change sim ω x = beβ.equiv.symm ((affineBitMapOfMap (gOf ω)).eval (beα.equiv x))
    rw [eval_affineBitMapOfMap (gOf ω) (haff ω)]
    dsimp [gOf]; simp

/-- ACPS normal-form `DLPN` row-partition and Gaussian-elimination distinguisher
(`security.tex`, citing `\cite{ACPS09}`). -/
def acpsTopA {n₀ m_nf N_tot : ℕ} (hN : n₀ + m_nf ≤ N_tot)
    (A : Matrix (Fin N_tot) (Fin n₀) F2) : Matrix (Fin n₀) (Fin n₀) F2 :=
  fun i j => A ⟨i.1, by omega⟩ j

def acpsTopY {n₀ m_nf N_tot : ℕ} (hN : n₀ + m_nf ≤ N_tot)
    (y : Fin N_tot → F2) : Fin n₀ → F2 :=
  fun i => y ⟨i.1, by omega⟩

def acpsBotA {n₀ m_nf N_tot : ℕ} (hN : n₀ + m_nf ≤ N_tot)
    (A : Matrix (Fin N_tot) (Fin n₀) F2) : Matrix (Fin m_nf) (Fin n₀) F2 :=
  fun r j => A ⟨n₀ + r.1, by omega⟩ j

def acpsBotY {n₀ m_nf N_tot : ℕ} (hN : n₀ + m_nf ≤ N_tot)
    (y : Fin N_tot → F2) : Fin m_nf → F2 :=
  fun r => y ⟨n₀ + r.1, by omega⟩

def acpsDistinguisher {n₀ m_nf N_tot : ℕ} (hN : n₀ + m_nf ≤ N_tot)
    (D_nf : FinDist.Distinguisher (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2))) :
    FinDist.Distinguisher (Matrix (Fin N_tot) (Fin n₀) F2 × (Fin N_tot → F2)) where
  time := D_nf.time + (n₀ ^ 3 + m_nf * n₀ ^ 2)
  acc chall :=
    let A₁ := acpsTopA hN chall.1
    if IsUnit A₁.det then
      let A' := acpsBotA hN chall.1 * A₁⁻¹
      D_nf.acc (A', acpsBotY hN chall.2 + A'.mulVec (acpsTopY hN chall.2))
    else
      (1 / 2 : ℝ)
  acc_nonneg chall := by
    dsimp only
    split_ifs
    · exact D_nf.acc_nonneg _
    · norm_num
  acc_le_one chall := by
    dsimp only
    split_ifs
    · exact D_nf.acc_le_one _
    · norm_num

/-- Pull a distinguisher `D` back along a randomized kernel `R : α → FinDist β` with additive
time overhead `T_ovhd`. -/
def pullDistinguisherPrelim {α β : Type*} (D : FinDist.Distinguisher β)
    (R : α → FinDist β) (T_ovhd : ℕ) : FinDist.Distinguisher α where
  time := D.time + T_ovhd
  acc x := (R x).expect D.acc
  acc_nonneg x := FinDist.expect_nonneg (R x) D.acc_nonneg
  acc_le_one x :=
    (FinDist.expect_mono (R x) D.acc_le_one).trans (by rw [FinDist.expect_const])

/-- A Boolean function `g : (Fin w → F2) → F2` is a `K`-junta if it depends on at most `K`
input coordinates. -/
def IsJunta {w : ℕ} (K : ℕ) (g : (Fin w → F2) → F2) : Prop :=
  ∃ W : Finset (Fin w), W.card ≤ K ∧
    ∀ x₁ x₂ : Fin w → F2, (∀ i ∈ W, x₁ i = x₂ i) → g x₁ = g x₂

/-- An acceptance function `acc : α → ℝ` is a `K`-junta mixture over `be : BitEncoding α` if it
is the expectation of `{0, 1}` indicators under a `FinDist` supported on `K`-juntas. -/
def IsJuntaMixture {α : Type} (be : BitEncoding α) (K : ℕ) (acc : α → ℝ) : Prop :=
  ∃ dG : FinDist ((Fin be.bitLen → F2) → F2),
    (∀ g ∈ dG.pmf.support, IsJunta K g) ∧
    ∀ x : α, acc x = dG.expect (fun g => if g (be.equiv x) = 1 then (1 : ℝ) else 0)

/-- Full parity acceptance distinguisher on `[BitEncoding α]` assigned arbitrary resource tag `T`. -/
def fullParityDist (α : Type) [be : BitEncoding α] (T : ℕ) : FinDist.Distinguisher α where
  time := T
  acc x := if (∑ i : Fin be.bitLen, be.equiv x i) = 1 then (1 : ℝ) else 0
  acc_nonneg _ := by split_ifs <;> norm_num
  acc_le_one _ := by split_ifs <;> norm_num

/-- **Computational Adversary Model (`CompModel`):**
Connects an adversary's acceptance map `D.acc : α → ℝ` to its assigned resource bound `D.time : ℕ`:
- `time_pos`: no adversary runs in zero time (`1 ≤ D.time`);
- `mono_time`: increasing the time budget preserves admissibility;
- `of_randBoolCircuit`: every concrete randomized `{XOR, NAND}` `LayeredCircuit` is admissible;
- `affine_pull_closed`: straight-line randomized `𝔽₂`-affine kernels preserve admissibility;
- `acps_closed`: ACPS `𝔽₂` Gaussian-elimination reduction preserves admissibility;
- `not_fullParity_of_small_time`: resource-boundedness / non-collapse — no admissible distinguisher
  of time `T` can compute full parity across `bitLen α > (2 T + 3)^{T + 2}` input bits. -/
structure CompModel where
  Admissible : ∀ {α : Type} [BitEncoding α], FinDist.Distinguisher α → Prop
  time_pos : ∀ {α : Type} [BitEncoding α] (D : FinDist.Distinguisher α),
    Admissible D → 1 ≤ D.time
  mono_time : ∀ {α : Type} [BitEncoding α] (D₁ D₂ : FinDist.Distinguisher α),
    D₁.acc = D₂.acc → D₁.time ≤ D₂.time → Admissible D₁ → Admissible D₂
  of_randBoolCircuit : ∀ {α : Type} [BitEncoding α] (D : FinDist.Distinguisher α),
    IsRandBoolCircuit D → Admissible D
  affine_pull_closed : ∀ {α β : Type} [beα : BitEncoding α] [beβ : BitEncoding β]
    (D : FinDist.Distinguisher β) (R : α → FinDist β) (T_ovhd : ℕ),
    Admissible D → IsAffineBitKernel beα beβ R T_ovhd →
    Admissible (pullDistinguisherPrelim D R T_ovhd)
  acps_closed : ∀ {n₀ m_nf N_tot : ℕ} (_hn₀ : 1 ≤ n₀) (hN : n₀ + m_nf ≤ N_tot)
    (D_nf : FinDist.Distinguisher (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2))),
    Admissible D_nf → Admissible (acpsDistinguisher hN D_nf)
  not_fullParity_of_small_time : ∀ {α : Type} [be : BitEncoding α] (T : ℕ),
    (2 * T + 3) ^ (T + 2) < be.bitLen →
    ¬ Admissible (fullParityDist α T)

/-- Concrete inductive circuit-and-algebraic realizability relation generating
`ConcreteAlgCircuitModel : CompModel`. -/
inductive ConcreteAdmissible : ∀ {α : Type} [BitEncoding α], FinDist.Distinguisher α → Prop where
  | randBool {α : Type} [BitEncoding α] (D : FinDist.Distinguisher α) :
      IsRandBoolCircuit D → ConcreteAdmissible D
  | mono {α : Type} [BitEncoding α] (D₁ D₂ : FinDist.Distinguisher α) :
      D₁.acc = D₂.acc → D₁.time ≤ D₂.time → ConcreteAdmissible D₁ → ConcreteAdmissible D₂
  | affinePull {α β : Type} [beα : BitEncoding α] [beβ : BitEncoding β]
      (D : FinDist.Distinguisher β) (R : α → FinDist β) (T_ovhd : ℕ) :
      ConcreteAdmissible D → IsAffineBitKernel beα beβ R T_ovhd →
      ConcreteAdmissible (pullDistinguisherPrelim D R T_ovhd)
  | acps {n₀ m_nf N_tot : ℕ} (hn₀ : 1 ≤ n₀) (hN : n₀ + m_nf ≤ N_tot)
      (D_nf : FinDist.Distinguisher (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2))) :
      ConcreteAdmissible D_nf → ConcreteAdmissible (acpsDistinguisher hN D_nf)

private lemma isJunta_mono {w K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {g : (Fin w → F2) → F2}
    (hg : IsJunta K₁ g) : IsJunta K₂ g := by
  rcases hg with ⟨W, hW, heq⟩
  exact ⟨W, hW.trans hK, heq⟩

private lemma isJuntaMixture_mono {α : Type} {be : BitEncoding α} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {acc : α → ℝ} (hm : IsJuntaMixture be K₁ acc) : IsJuntaMixture be K₂ acc := by
  rcases hm with ⟨dG, hsupp, hexp⟩
  exact ⟨dG, fun g hg => isJunta_mono hK (hsupp g hg), hexp⟩

private lemma isJunta_layeredCircuit_layer {w r L : ℕ} (C : LayeredCircuit (w + r) L)
    (coins : Fin r → F2) :
    ∀ (t : ℕ) (ht : t < L + 1) (j : Fin (C.width ⟨t, ht⟩)),
      IsJunta (2 ^ t) (fun x : Fin w → F2 => C.layerVals (Fin.append x coins) ⟨t, ht⟩ j)
  | 0, ht, j => by
      have h0 : (fun x : Fin w → F2 => C.layerVals (Fin.append x coins) ⟨0, ht⟩ j) =
          (fun x : Fin w → F2 => Fin.append x coins (Fin.cast C.width_zero j)) := by
        ext x
        unfold LayeredCircuit.layerVals
        rfl
      rw [h0, pow_zero]
      refine Fin.addCases (motive := fun idx => IsJunta 1 (fun x : Fin w → F2 => Fin.append x coins idx))
        (fun i₀ => ?_) (fun r₀ => ?_) (Fin.cast C.width_zero j)
      · refine ⟨{i₀}, by simp, fun x₁ x₂ hx => ?_⟩
        dsimp only
        rw [Fin.append_left, Fin.append_left]
        exact hx i₀ (Finset.mem_singleton_self i₀)
      · refine ⟨∅, by simp, fun x₁ x₂ _ => ?_⟩
        dsimp only
        rw [Fin.append_right, Fin.append_right]
  | t + 1, ht, j => by
      have ih := isJunta_layeredCircuit_layer C coins t (Nat.lt_of_succ_lt ht)
      simp only [LayeredCircuit.layerVals]
      cases hg : C.gates ⟨t, Nat.lt_succ_iff.mp ht⟩ j with
      | pass i₀ =>
          obtain ⟨W₀, hW₀, heq₀⟩ := ih i₀
          refine ⟨W₀, hW₀.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t)), fun x₁ x₂ hx => ?_⟩
          simp only [LayeredCircuit.evalGate]
          exact heq₀ x₁ x₂ hx
      | xorGate i₀ i₁ =>
          obtain ⟨W₀, hW₀, heq₀⟩ := ih i₀
          obtain ⟨W₁, hW₁, heq₁⟩ := ih i₁
          dsimp only at heq₀ heq₁
          refine ⟨W₀ ∪ W₁, ?_, fun x₁ x₂ hx => ?_⟩
          · calc (W₀ ∪ W₁).card ≤ W₀.card + W₁.card := Finset.card_union_le W₀ W₁
              _ ≤ 2 ^ t + 2 ^ t := Nat.add_le_add hW₀ hW₁
              _ = 2 ^ (t + 1) := by rw [pow_succ', two_mul]
          · simp only [LayeredCircuit.evalGate]
            rw [heq₀ x₁ x₂ (fun i hi => hx i (Finset.mem_union_left _ hi)),
                heq₁ x₁ x₂ (fun i hi => hx i (Finset.mem_union_right _ hi))]
      | nandGate i₀ i₁ =>
          obtain ⟨W₀, hW₀, heq₀⟩ := ih i₀
          obtain ⟨W₁, hW₁, heq₁⟩ := ih i₁
          dsimp only at heq₀ heq₁
          refine ⟨W₀ ∪ W₁, ?_, fun x₁ x₂ hx => ?_⟩
          · calc (W₀ ∪ W₁).card ≤ W₀.card + W₁.card := Finset.card_union_le W₀ W₁
              _ ≤ 2 ^ t + 2 ^ t := Nat.add_le_add hW₀ hW₁
              _ = 2 ^ (t + 1) := by rw [pow_succ', two_mul]
          · simp only [LayeredCircuit.evalGate]
            rw [heq₀ x₁ x₂ (fun i hi => hx i (Finset.mem_union_left _ hi)),
                heq₁ x₁ x₂ (fun i hi => hx i (Finset.mem_union_right _ hi))]

private lemma concreteAdmissible_time_and_junta {α : Type} [be : BitEncoding α]
    (D : FinDist.Distinguisher α) (h : ConcreteAdmissible D) :
    1 ≤ D.time ∧ IsJuntaMixture be ((2 * D.time + 3) ^ (D.time + 2)) D.acc := by
  induction h with
  | @randBool α be D hrc =>
      rcases hrc with ⟨r, L, C, htime, hacc⟩
      have h1 : 1 ≤ D.time := by omega
      refine ⟨h1, ?_⟩
      let dG : FinDist ((Fin be.bitLen → F2) → F2) :=
        (FinDist.unifType (Fin r → F2)).map
          (fun coins (v : Fin be.bitLen → F2) => C.eval (Fin.append v coins))
      have h2L : 2 ^ L ≤ (2 * D.time + 3) ^ (D.time + 2) := by
        calc 2 ^ L ≤ (2 * D.time + 3) ^ L := Nat.pow_le_pow_left (by omega) L
          _ ≤ (2 * D.time + 3) ^ (D.time + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨dG, ?_, fun x => ?_⟩
      · intro g hg
        by_contra hnot
        have h0 : dG.pmf g = 0 := by
          rw [← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob]
          refine finDist_expect_eq_zero _ fun coins _ => ?_
          have hj : IsJunta ((2 * D.time + 3) ^ (D.time + 2))
              (fun v => C.eval (Fin.append v coins)) :=
            isJunta_mono h2L (isJunta_layeredCircuit_layer C coins L (Nat.lt_succ_self L) C.outWire)
          have hne : (fun v => C.eval (Fin.append v coins)) ≠ g := fun hEq => hnot (hEq ▸ hj)
          simp [hne]
        exact (Finsupp.mem_support_iff.mp hg) h0
      · rw [hacc x]; dsimp [dG]; rw [FinDist.expect_map]
  | @mono α be D₁ D₂ heq hle _ ih =>
      refine ⟨ih.1.trans hle, ?_⟩
      have hK : (2 * D₁.time + 3) ^ (D₁.time + 2) ≤ (2 * D₂.time + 3) ^ (D₂.time + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      rw [← heq]
      exact isJuntaMixture_mono hK ih.2
  | @affinePull α β beα beβ D R T_ovhd _ hAff ih =>
      rcases hAff with ⟨hT1, dAff, hAffSupp, hR⟩
      rcases ih.2 with ⟨dG, hdGSupp, hdGExp⟩
      let T_tot := D.time + T_ovhd
      have hpos : 1 ≤ (pullDistinguisherPrelim D R T_ovhd).time := by
        dsimp [pullDistinguisherPrelim]; omega
      refine ⟨hpos, ?_⟩
      let dG' : FinDist ((Fin beα.bitLen → F2) → F2) :=
        (dAff.prod dG).map (fun p (v : Fin beα.bitLen → F2) => p.2 (p.1.eval v))
      have hK_mul : (2 * D.time + 3) ^ (D.time + 2) * T_ovhd ≤
          (2 * T_tot + 3) ^ (T_tot + 2) := by
        calc
          (2 * D.time + 3) ^ (D.time + 2) * T_ovhd
            ≤ (2 * T_tot + 3) ^ (D.time + 2) * (2 * T_tot + 3) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (by dsimp [T_tot]; omega) _)
                (by dsimp [T_tot]; omega)
          _ = (2 * T_tot + 3) ^ (D.time + 3) := (pow_succ (2 * T_tot + 3) (D.time + 2)).symm
          _ ≤ (2 * T_tot + 3) ^ (T_tot + 2) :=
              Nat.pow_le_pow_right (by omega) (by dsimp [T_tot]; omega)
      refine ⟨dG', ?_, fun x => ?_⟩
      · intro g' hg'
        by_contra hnot
        have h0 : dG'.pmf g' = 0 := by
          rw [← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob]
          refine finDist_expect_eq_zero _ fun p hp => ?_
          have hp_supp : p.1 ∈ dAff.pmf.support ∧ p.2 ∈ dG.pmf.support := by
            classical
            have hpmf : 0 < (dAff.prod dG).pmf p :=
              lt_of_le_of_ne ((dAff.prod dG).nonneg p) (Ne.symm (Finsupp.mem_support_iff.mp hp))
            have h1 : (dAff.prod dG).pmf p = dAff.pmf p.1 * dG.pmf p.2 := by
              rw [← FinDist.prob_eq_pmf, FinDist.prod, FinDist.prob_bind]
              simp_rw [FinDist.prob_map]
              have hpr : ∀ a, dG.prob (fun b => (a, b) = p) =
                  (if a = p.1 then (1 : ℝ) else 0) * dG.pmf p.2 := by
                intro a
                by_cases ha : a = p.1
                · subst ha
                  rw [if_pos rfl, one_mul, ← FinDist.prob_eq_pmf]
                  refine congrArg dG.prob (funext fun b => propext ?_)
                  cases p; simp
                · rw [if_neg ha, zero_mul]
                  unfold FinDist.prob
                  refine finDist_expect_eq_zero _ fun b _ => ?_
                  have hnep : (a, b) ≠ p := fun hEq => ha (congrArg Prod.fst hEq)
                  simp [hnep]
              rw [FinDist.expect_congr dAff (fun a _ => hpr a)]
              have hmul_r : dAff.expect (fun a => (if a = p.1 then (1 : ℝ) else 0) * dG.pmf p.2) =
                  dG.pmf p.2 * dAff.expect (fun a => if a = p.1 then (1 : ℝ) else 0) := by
                rw [← FinDist.expect_smul]
                exact FinDist.expect_congr _ fun _ _ => mul_comm _ _
              rw [hmul_r, ← FinDist.prob, FinDist.prob_eq_pmf, mul_comm]
            rw [h1] at hpmf
            exact ⟨Finsupp.mem_support_iff.mpr (fun h0 => by rw [h0, zero_mul] at hpmf; linarith),
                   Finsupp.mem_support_iff.mpr (fun h0 => by rw [h0, mul_zero] at hpmf; linarith)⟩
          obtain ⟨W_out, hW_out, heq_out⟩ := hdGSupp p.2 hp_supp.2
          have hM_bnd := hAffSupp p.1 hp_supp.1
          let W_in : Finset (Fin beα.bitLen) := W_out.biUnion p.1.supp
          have hWin_card : W_in.card ≤ (2 * T_tot + 3) ^ (T_tot + 2) := by
            calc
              W_in.card ≤ ∑ j ∈ W_out, (p.1.supp j).card := Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ W_out, T_ovhd := Finset.sum_le_sum (fun j _ => hM_bnd j)
              _ = W_out.card * T_ovhd := by simp
              _ ≤ ((2 * D.time + 3) ^ (D.time + 2)) * T_ovhd := Nat.mul_le_mul_right _ hW_out
              _ ≤ (2 * T_tot + 3) ^ (T_tot + 2) := hK_mul
          have hj_comp : IsJunta ((2 * T_tot + 3) ^ (T_tot + 2)) (fun v => p.2 (p.1.eval v)) := by
            refine ⟨W_in, hWin_card, fun x₁ x₂ hx => heq_out _ _ fun j hj => ?_⟩
            dsimp [AffineBitMap.eval]
            congr 1
            exact Finset.sum_congr rfl fun i hi =>
              hx i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
          have hne : (fun v => p.2 (p.1.eval v)) ≠ g' := fun hEq => hnot (hEq ▸ hj_comp)
          simp [hne]
        exact (Finsupp.mem_support_iff.mp hg') h0
      · dsimp [pullDistinguisherPrelim, dG']
        rw [hR x, FinDist.expect_map, FinDist.expect_map, FinDist.expect_prod]
        refine FinDist.expect_congr dAff fun M _ => ?_
        rw [hdGExp (beβ.equiv.symm (M.eval (beα.equiv x))), Equiv.apply_symm_apply]
  | @acps n₀ m_nf N_tot hn₀ hN D_nf _ ih =>
      rcases ih.2 with ⟨dG, _, hdGExp⟩
      let beα : BitEncoding (Matrix (Fin N_tot) (Fin n₀) F2 × (Fin N_tot → F2)) := inferInstance
      let beβ : BitEncoding (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2)) := inferInstance
      let T_ovhd := n₀ ^ 3 + m_nf * n₀ ^ 2
      let T_tot := D_nf.time + T_ovhd
      have hpos : 1 ≤ (acpsDistinguisher hN D_nf).time := by
        dsimp [acpsDistinguisher]
        have : 1 ≤ n₀ ^ 3 := Nat.one_le_pow 3 n₀ hn₀
        omega
      refine ⟨hpos, ?_⟩
      let stepFn (p : ((Fin beβ.bitLen → F2) → F2) × F2) (v : Fin beα.bitLen → F2) : F2 :=
        let chall := beα.equiv.symm v
        let A₁ := acpsTopA hN chall.1
        if IsUnit A₁.det then
          let A' := acpsBotA hN chall.1 * A₁⁻¹
          p.1 (beβ.equiv (A', acpsBotY hN chall.2 + A'.mulVec (acpsTopY hN chall.2)))
        else
          p.2
      let dG' : FinDist ((Fin beα.bitLen → F2) → F2) :=
        (dG.prod (FinDist.unifType F2)).map stepFn
      -- Active input bit set `W_acps` of size `≤ (n₀ + m_nf) * (n₀ + 1) ≤ (2 T_tot + 3)^{T_tot + 2}`:
      let W_mat : Finset (Fin (N_tot * n₀)) :=
        ((Finset.univ : Finset (Fin (n₀ + m_nf))).product (Finset.univ : Finset (Fin n₀))).image
          (fun p => finProdFinEquiv (⟨p.1.1, lt_of_lt_of_le p.1.2 hN⟩, p.2))
      let W_vec : Finset (Fin N_tot) :=
        (Finset.univ : Finset (Fin (n₀ + m_nf))).image (fun r => ⟨r.1, lt_of_lt_of_le r.2 hN⟩)
      let W_acps : Finset (Fin (N_tot * n₀ + N_tot)) :=
        W_mat.image (Fin.castAdd N_tot) ∪ W_vec.image (Fin.natAdd (N_tot * n₀))
      have hW_card : W_acps.card ≤ (2 * T_tot + 3) ^ (T_tot + 2) := by
        have hm_card : W_mat.card ≤ (n₀ + m_nf) * n₀ :=
          Finset.card_image_le.trans (by simp)
        have hv_card : W_vec.card ≤ n₀ + m_nf :=
          Finset.card_image_le.trans (by simp)
        have htot_card : W_acps.card ≤ (n₀ + m_nf) * (n₀ + 1) := by
          calc
            W_acps.card ≤ (W_mat.image (Fin.castAdd N_tot)).card +
                (W_vec.image (Fin.natAdd (N_tot * n₀))).card := Finset.card_union_le _ _
            _ ≤ W_mat.card + W_vec.card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ ≤ (n₀ + m_nf) * n₀ + (n₀ + m_nf) := Nat.add_le_add hm_card hv_card
            _ = (n₀ + m_nf) * (n₀ + 1) := by ring
        have hT_dom : (n₀ + m_nf) * (n₀ + 1) ≤ 2 * T_tot + 3 := by
          have hn2 : n₀ * (n₀ + 1) ≤ 2 * n₀ ^ 3 := by
            have : 1 ≤ n₀ ^ 2 := Nat.one_le_pow 2 n₀ hn₀
            nlinarith
          have hm2 : m_nf * (n₀ + 1) ≤ 2 * (m_nf * n₀ ^ 2) := by
            have : 1 ≤ n₀ := hn₀
            nlinarith
          dsimp [T_tot, T_ovhd]; linarith
        have hpow_ge : 2 * T_tot + 3 ≤ (2 * T_tot + 3) ^ (T_tot + 2) :=
          Nat.le_self_pow (by omega) _
        exact htot_card.trans (hT_dom.trans hpow_ge)
      have hstep_junta : ∀ p, IsJunta ((2 * T_tot + 3) ^ (T_tot + 2)) (stepFn p) := by
        intro p
        refine ⟨W_acps, hW_card, fun x₁ x₂ hx => ?_⟩
        have htopA : acpsTopA hN (beα.equiv.symm x₁).1 = acpsTopA hN (beα.equiv.symm x₂).1 := by
          ext i j
          have hmem : Fin.castAdd N_tot (finProdFinEquiv (⟨i.1, by omega⟩, j)) ∈ W_acps := by
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
              ⟨(⟨i.1, by omega⟩, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩)
          exact hx _ hmem
        have hbotA : acpsBotA hN (beα.equiv.symm x₁).1 = acpsBotA hN (beα.equiv.symm x₂).1 := by
          ext r j
          have hmem : Fin.castAdd N_tot (finProdFinEquiv (⟨n₀ + r.1, by omega⟩, j)) ∈ W_acps := by
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
              ⟨(⟨n₀ + r.1, by omega⟩, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, rfl⟩)
          exact hx _ hmem
        have htopY : acpsTopY hN (beα.equiv.symm x₁).2 = acpsTopY hN (beα.equiv.symm x₂).2 := by
          ext i
          have hmem : Fin.natAdd (N_tot * n₀) ⟨i.1, by omega⟩ ∈ W_acps :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
              ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩)
          exact hx _ hmem
        have hbotY : acpsBotY hN (beα.equiv.symm x₁).2 = acpsBotY hN (beα.equiv.symm x₂).2 := by
          ext r
          have hmem : Fin.natAdd (N_tot * n₀) ⟨n₀ + r.1, by omega⟩ ∈ W_acps :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr
              ⟨⟨n₀ + r.1, by omega⟩, Finset.mem_univ _, rfl⟩, rfl⟩)
          exact hx _ hmem
        dsimp [stepFn]
        rw [htopA, hbotA, htopY, hbotY]
      refine ⟨dG', ?_, fun chall => ?_⟩
      · intro g' hg'
        by_contra hnot
        have h0 : dG'.pmf g' = 0 := by
          rw [← FinDist.prob_eq_pmf, FinDist.prob_map, FinDist.prob]
          refine finDist_expect_eq_zero _ fun p _ => ?_
          have hne : stepFn p ≠ g' := fun hEq => hnot (hEq ▸ hstep_junta p)
          simp [hne]
        exact (Finsupp.mem_support_iff.mp hg') h0
      · dsimp [acpsDistinguisher, dG']
        rw [FinDist.expect_map, FinDist.expect_prod]
        have hhalf : (FinDist.unifType F2).expect (fun b => if b = 1 then (1 : ℝ) else 0) = 1 / 2 := by
          rw [FinDist.expect_fintype]
          have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
          rw [huniv, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
          simp [FinDist.pmf_unifType]
        dsimp [stepFn]
        simp only [Equiv.symm_apply_apply]
        by_cases hu : IsUnit (acpsTopA hN chall.1).det
        · simp only [if_pos hu, FinDist.expect_const]
          exact hdGExp _
        · simp only [if_neg hu, hhalf, FinDist.expect_const]

/-- **Non-Collapse Theorem for `IsJuntaMixture`:**
No `K`-junta mixture on `be : BitEncoding α` with `K < be.bitLen` can equal the full-parity
indicator across all inputs `x : α`. -/
theorem juntaMixture_ne_fullParity {α : Type} (be : BitEncoding α) {K : ℕ} (hK : K < be.bitLen) :
    ¬ IsJuntaMixture be K (fullParityDist α 0).acc := by
  rintro ⟨dG, hsupp, hexp⟩
  -- Pick `g₀ ∈ dG.pmf.support`:
  have hex_supp : ∃ g₀, g₀ ∈ dG.pmf.support := by
    by_contra hnone
    push Not at hnone
    have hsum := dG.sum_one
    rw [Finsupp.sum, Finset.sum_eq_zero (fun g hg => (hnone g hg).elim)] at hsum
    norm_num at hsum
  obtain ⟨g₀, hg₀⟩ := hex_supp
  have hpmf_pos : 0 < dG.pmf g₀ :=
    lt_of_le_of_ne (dG.nonneg g₀) (Ne.symm (Finsupp.mem_support_iff.mp hg₀))
  obtain ⟨W, hW_card, hW_eq⟩ := hsupp g₀ hg₀
  have hnot_univ : W ≠ Finset.univ := by
    intro hEq
    have := congrArg Finset.card hEq
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hex_out : ∃ i₀ : Fin be.bitLen, i₀ ∉ W := by
    by_contra hall; push Not at hall
    exact hnot_univ (Finset.eq_univ_of_forall hall)
  obtain ⟨i₀, hi₀⟩ := hex_out
  -- Evaluate at `v₀ = 0` (`parity = 0`) and `v₁ = Pi.single i₀ 1` (`parity = 1`):
  have hg₀_zero : g₀ 0 = 0 := by
    have h0 := hexp (be.equiv.symm 0)
    dsimp [fullParityDist] at h0
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, Finset.sum_const_zero,
      show ((0 : F2) = 1) ↔ False by decide, ↓reduceIte] at h0
    by_contra hne0
    rcases f2_eq_zero_or_one (g₀ 0) with hz | h1
    · exact hne0 hz
    · have hterm_le : dG.pmf g₀ * 1 ≤
          dG.expect (fun g => if g 0 = 1 then (1 : ℝ) else 0) := by
        unfold FinDist.expect Finsupp.sum
        have h := Finset.single_le_sum
          (f := fun g => dG.pmf g * (if g 0 = 1 then (1 : ℝ) else 0))
          (fun g _ => mul_nonneg (dG.nonneg g) (by split_ifs <;> norm_num)) hg₀
        simpa [h1] using h
      linarith
  have hg₀_one : g₀ (Pi.single i₀ 1) = 1 := by
    have h1 := hexp (be.equiv.symm (Pi.single i₀ 1))
    dsimp [fullParityDist] at h1
    have hsum1 : (∑ i : Fin be.bitLen, (Pi.single i₀ (1 : F2) : Fin be.bitLen → F2) i) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; exact Pi.single_eq_of_ne hne 1
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    simp only [Equiv.apply_symm_apply, hsum1, ↓reduceIte] at h1
    by_contra hne1
    rcases f2_eq_zero_or_one (g₀ (Pi.single i₀ 1)) with hz | ho
    · have hdiff : dG.expect (fun g => 1 - (if g (Pi.single i₀ 1) = 1 then (1 : ℝ) else 0)) = 0 := by
        rw [FinDist.expect_sub, FinDist.expect_const, ← h1]; ring
      have hterm_le : dG.pmf g₀ * 1 ≤
          dG.expect (fun g => 1 - (if g (Pi.single i₀ 1) = 1 then (1 : ℝ) else 0)) := by
        unfold FinDist.expect Finsupp.sum
        have h := Finset.single_le_sum
          (f := fun g => dG.pmf g * (1 - if g (Pi.single i₀ 1) = 1 then (1 : ℝ) else 0))
          (fun g _ => mul_nonneg (dG.nonneg g) (by split_ifs <;> norm_num)) hg₀
        simpa [hz] using h
      linarith
    · exact hne1 ho
  have heq01 : g₀ 0 = g₀ (Pi.single i₀ 1) :=
    hW_eq 0 (Pi.single i₀ 1) (fun i hi => by
      have hne : i ≠ i₀ := fun hEq => hi₀ (hEq ▸ hi)
      simp [Pi.single_eq_of_ne hne])
  rw [hg₀_zero, hg₀_one] at heq01
  exact absurd heq01 (by decide)

/-- **Concrete Algebraic-Circuit Adversary Model (`ConcreteAlgCircuitModel : CompModel`):**
Admits all randomized `{XOR, NAND}` `LayeredCircuit`s, is closed under resource monotonicity,
bounded-fan-in `𝔽₂`-affine mixture pullbacks, and the ACPS normal-form reduction, forbids
zero-time adversaries, and excludes full parity when `bitLen > (2 T + 3)^{T + 2}`. -/
def ConcreteAlgCircuitModel : CompModel where
  Admissible D := ConcreteAdmissible D
  time_pos D h := (concreteAdmissible_time_and_junta D h).1
  mono_time D₁ D₂ heq hle h := ConcreteAdmissible.mono D₁ D₂ heq hle h
  of_randBoolCircuit D h := ConcreteAdmissible.randBool D h
  affine_pull_closed D R T_ovhd hD hR := ConcreteAdmissible.affinePull D R T_ovhd hD hR
  acps_closed hn₀ hN D_nf hD := ConcreteAdmissible.acps hn₀ hN D_nf hD
  not_fullParity_of_small_time {α} be T hlt hAdm := by
    have hj := (concreteAdmissible_time_and_junta (fullParityDist α T) hAdm).2
    exact juntaMixture_ne_fullParity be hlt hj

/-- Explicit non-vacuity and resource-separation certificate for any `𝓜 : CompModel`:
1. Zero-time distinguishers never satisfy `𝓜.Admissible`;
2. Every `LayeredCircuit` yields an `𝓜.Admissible` distinguisher;
3. For every budget `T : ℕ`, on `Fin ((2 T + 3)^{T + 2} + 1) → F2`, `fullParityDist` is a valid
   `FinDist.Distinguisher` of time `T` that is **not** `𝓜.Admissible`. -/
theorem not_admissible_fullParity_of_small_time (𝓜 : CompModel) :
    (∀ {α : Type} [BitEncoding α] (D : FinDist.Distinguisher α), D.time = 0 → ¬ 𝓜.Admissible D) ∧
    (∀ {α : Type} [be : BitEncoding α] {r L : ℕ} (C : LayeredCircuit (be.bitLen + r) L),
      𝓜.Admissible (distinguisherOfLayeredCircuit (α := α) C)) ∧
    (∀ T : ℕ,
      let m := (2 * T + 3) ^ (T + 2) + 1
      ¬ 𝓜.Admissible (fullParityDist (Fin m → F2) T)) := by
  refine ⟨fun D h0 hAdm => ?_, fun C => 𝓜.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
    fun T => 𝓜.not_fullParity_of_small_time T (Nat.lt_succ_self _)⟩
  have h1 := 𝓜.time_pos D hAdm
  omega

/-- **Assumption 3.4 (Sub-Exponential Low-Noise Binary LPN, `asm:lpn`).**
In computational adversary model `𝓜 : CompModel`, there exist `ε₀ ∈ (0, 1/2]` and `η₀ > 0`
such that for all `n₀ ≥ 1` and `N ≤ 3 n₀` at `p₀ = 1/(4 √n₀)`, every `𝓜`-admissible time-`T`
distinguisher has `DLPN_{n₀, N, p₀}` advantage at most `(T + 1) · 2^{-η₀ n₀^{ε₀}}`. -/
def SubexpLowNoiseLPNAssumption (𝓜 : CompModel) : Prop :=
  ∃ (ε₀ η₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < η₀ ∧
    ∀ (n₀ N : ℕ) (hn₀ : 1 ≤ n₀), N ≤ 3 * n₀ →
      ∀ D : FinDist.Distinguisher (Matrix (Fin N) (Fin n₀) F2 × (Fin N → F2)),
        𝓜.Admissible D →
        FinDist.adv
          (DLPNReal n₀ N (lowNoiseRate n₀) (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
          (DLPNUnif n₀ N) D.acc ≤
          ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀)

/-- Syntax and operation-count model of a public-key leveled homomorphic encryption scheme over `𝔽₂`. -/
structure LeveledHEScheme where
  PK : ℕ → ℕ → Type
  EVK : ℕ → ℕ → Type
  SK : ℕ → ℕ → Type
  CT0 : ℕ → ℕ → Type
  CTEval : ℕ → ℕ → Type
  [bitPK : ∀ lam L, BitEncoding (PK lam L)]
  [bitEVK : ∀ lam L, BitEncoding (EVK lam L)]
  [bitCT0 : ∀ lam L, BitEncoding (CT0 lam L)]
  keygen : ∀ (lam L : ℕ), FinDist (PK lam L × EVK lam L × SK lam L)
  enc : ∀ {lam L : ℕ}, PK lam L → F2 → FinDist (CT0 lam L)
  eval : ∀ {lam L μ : ℕ}, EVK lam L → LayeredCircuit μ L → (Fin μ → CT0 lam L) → FinDist (CTEval lam L)
  decFresh : ∀ {lam L : ℕ}, SK lam L → CT0 lam L → F2
  decEval : ∀ {lam L : ℕ}, SK lam L → CTEval lam L → F2
  ctEvalBitLen : ℕ → ℕ → ℕ
  pkBitLen : ℕ → ℕ → ℕ
  evkBitLen : ℕ → ℕ → ℕ
  keygenTime : ℕ → ℕ → ℕ
  encTime : ℕ → ℕ → ℕ
  decFreshTime : ℕ → ℕ → ℕ
  decTime : ℕ → ℕ → ℕ
  gateEvalTime : ℕ → ℕ → ℕ

attribute [instance] LeveledHEScheme.bitPK LeveledHEScheme.bitEVK LeveledHEScheme.bitCT0

/-- Total circuit evaluation operation count `(μ + |C| + 1) · gateEvalTime(λ, L)`, accounting for
`μ` initial input conversions, `|C|` internal gates, and the `|C| = 0` base overhead. -/
def LeveledHEScheme.circuitEvalTime (scheme : LeveledHEScheme) (lam L μ C_size : ℕ) : ℕ :=
  (μ + C_size + 1) * scheme.gateEvalTime lam L

/-- IND-CPA experiment distribution `(pk, evk, Enc(pk, b))` for challenge bit `b ∈ 𝔽₂`. -/
def indCpaDist (scheme : LeveledHEScheme) (lam L : ℕ) (b : F2) :
    FinDist (scheme.PK lam L × scheme.EVK lam L × scheme.CT0 lam L) :=
  (scheme.keygen lam L).bind fun ⟨pk, evk, _sk⟩ =>
    (scheme.enc pk b).map fun ct => (pk, evk, ct)

/-- **Definition 3.5 (Leveled Homomorphic Encryption, `def:lhe`).** -/
def LeveledHESpec (scheme : LeveledHEScheme) (𝓜 : CompModel) : Prop :=
  -- Correctness for every polynomial depth `L(λ)` and circuit-size bound `S(λ)`
  (∀ (dL dS : ℕ),
    ∃ errFresh errEval : ℕ → ℝ,
      IsNegligible errFresh ∧ IsNegligible errEval ∧
      ∀ (lam L μ : ℕ) (hμ : 1 ≤ μ), L ≤ lam ^ dL →
        ∀ (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
          ∀ (b : Fin μ → F2),
            ((scheme.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
              scheme.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
                (fun p => scheme.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) ≤ errFresh lam ∧
            ((scheme.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => scheme.enc pk (b i)).bind fun cts =>
                (scheme.eval evk C cts).map fun ctC => (sk, ctC)).prob
                (fun p => scheme.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
  -- Compactness: fixed polynomial independent of `L` and `|C|`
  (∃ (C_ct d_ct : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
    scheme.ctEvalBitLen lam L ≤ C_ct * lam ^ d_ct ∧ scheme.decTime lam L ≤ C_ct * lam ^ d_ct) ∧
  -- Efficiency: `KeyGen = poly(λ, L)`, `Enc = poly(λ)`, `decFresh = poly(λ)`, per-gate `Eval = poly(λ, L)`
  (∃ (C_ef d_ef : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
    scheme.keygenTime lam L ≤ C_ef * (lam + L + 1) ^ d_ef ∧
    scheme.encTime lam L ≤ C_ef * lam ^ d_ef ∧
    scheme.decFreshTime lam L ≤ C_ef * lam ^ d_ef ∧
    scheme.gateEvalTime lam L ≤ C_ef * (lam + L + 1) ^ d_ef) ∧
  -- IND-CPA security against `poly(λ)`-time `𝓜`-admissible distinguishers
  (∀ (dL dAdv : ℕ),
    ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
      ∀ (lam L : ℕ), L ≤ lam ^ dL →
        ∀ D : FinDist.Distinguisher (scheme.PK lam L × scheme.EVK lam L × scheme.CT0 lam L),
          𝓜.Admissible D →
          D.time ≤ lam ^ dAdv →
          FinDist.adv (indCpaDist scheme lam L 1) (indCpaDist scheme lam L 0) D.acc ≤ advBound lam)

/-- Padding and total-evaluation-cost consequence of `LeveledHESpec`:
every circuit `C : LayeredCircuit μ L'` of depth `L' ≤ L` evaluates via `C.padToDepth hL'` with
negligible error, and `scheme.circuitEvalTime lam L μ (C.padToDepth hL').size` is bounded by a
polynomial `C_tot * (lam + L + μ + C.size + 1) ^ d_tot`. -/
theorem leveledHESpec_pad_and_circuitEvalTime {scheme : LeveledHEScheme} {𝓜 : CompModel}
    (hspec : LeveledHESpec scheme 𝓜) :
    (∀ (dL dS : ℕ),
      ∃ errEval : ℕ → ℝ, IsNegligible errEval ∧
        ∀ (lam L L' μ : ℕ) (_hμ : 1 ≤ μ) (hL' : L' ≤ L), L ≤ lam ^ dL →
          ∀ (C : LayeredCircuit μ L'), C.size ≤ lam ^ dS →
            ∀ (b : Fin μ → F2),
              ((scheme.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun i => scheme.enc pk (b i)).bind fun cts =>
                  (scheme.eval evk (C.padToDepth hL') cts).map fun ctC => (sk, ctC)).prob
                  (fun p => scheme.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
    (∃ (C_tot d_tot : ℕ), ∀ (lam L L' μ : ℕ) (hL' : L' ≤ L) (C : LayeredCircuit μ L'), 1 ≤ lam →
      scheme.circuitEvalTime lam L μ (C.padToDepth hL').size ≤
        C_tot * (lam + L + μ + C.size + 1) ^ d_tot) := by
  refine ⟨?_, ?_⟩
  · intro dL dS
    obtain ⟨_, err1, _, herr1, hcorr1⟩ := hspec.1 dL (dS + dL + 1)
    let errPad (lam : ℕ) : ℝ := if lam ≤ 1 then 1 else err1 lam
    have hneg : IsNegligible errPad := by
      intro c
      obtain ⟨lam₀, h₀⟩ := herr1 c
      refine ⟨max 2 lam₀, fun lam hlam => ?_⟩
      have hnot1 : ¬ lam ≤ 1 := by omega
      dsimp [errPad]; rw [if_neg hnot1]
      exact h₀ lam ((le_max_right 2 lam₀).trans hlam)
    refine ⟨errPad, hneg, fun lam L L' μ hμ hL' hL C hS b => ?_⟩
    by_cases hlam_le1 : lam ≤ 1
    · dsimp [errPad]; rw [if_pos hlam_le1]
      exact FinDist.prob_le_one _ _
    · dsimp [errPad]; rw [if_neg hlam_le1]
      have h2 : 2 ≤ lam := by omega
      have hlam1 : 1 ≤ lam := by omega
      have hpad_size : (C.padToDepth hL').size ≤ lam ^ (dS + dL + 1) := by
        rw [LayeredCircuit.size_padToDepth]
        have hd1 : lam ^ dS ≤ lam ^ (dS + dL) := Nat.pow_le_pow_right hlam1 (by omega)
        have hd2 : lam ^ dL ≤ lam ^ (dS + dL) := Nat.pow_le_pow_right hlam1 (by omega)
        calc
          C.size + (L - L') ≤ lam ^ dS + lam ^ dL := Nat.add_le_add hS ((Nat.sub_le L L').trans hL)
          _ ≤ lam ^ (dS + dL) + lam ^ (dS + dL) := Nat.add_le_add hd1 hd2
          _ = 2 * lam ^ (dS + dL) := (two_mul _).symm
          _ ≤ lam * lam ^ (dS + dL) := Nat.mul_le_mul_right _ h2
          _ = lam ^ (dS + dL + 1) := by rw [pow_succ, mul_comm]
      have hev := (hcorr1 lam L μ hμ hL (C.padToDepth hL') hpad_size b).2
      rwa [LayeredCircuit.eval_padToDepth] at hev
  · obtain ⟨C_ef, d_ef, hef⟩ := hspec.2.2.1
    refine ⟨2 * C_ef, d_ef + 1, fun lam L L' μ hL' C hlam => ?_⟩
    dsimp [LeveledHEScheme.circuitEvalTime]
    rw [LayeredCircuit.size_padToDepth]
    let B := lam + L + μ + C.size + 1
    have hg : scheme.gateEvalTime lam L ≤ C_ef * B ^ d_ef :=
      (hef lam L hlam).2.2.2.trans (Nat.mul_le_mul_left C_ef (Nat.pow_le_pow_left (by dsimp [B]; omega) d_ef))
    have hm : μ + (C.size + (L - L')) + 1 ≤ 2 * B := by dsimp [B]; omega
    calc
      (μ + (C.size + (L - L')) + 1) * scheme.gateEvalTime lam L
        ≤ (2 * B) * (C_ef * B ^ d_ef) := Nat.mul_le_mul hm hg
      _ = 2 * C_ef * B ^ (d_ef + 1) := by rw [pow_succ]; ring

/-- **Definition 3.5 (Relaxed-Efficiency Leveled Homomorphic Encryption, `subsec:prelim-defs`).**
Client operations (`|pk|`, `Enc`, `|ct_C|`, `Dec`) remain `poly(λ)`, while server `KeyGen` and
per-gate `Eval` run in quasi-polynomial time `(L + 1) · 2^{Θ(quasiExp(λ))}` and `2^{Θ(quasiExp(λ))}`
respectively, and IND-CPA holds against `poly(λ, |evk|)`-time `𝓜`-admissible adversaries. -/
def RelaxedLeveledHESpec (scheme : LeveledHEScheme) (quasiExp : ℕ → ℝ) (𝓜 : CompModel) : Prop :=
  -- Correctness (both fresh and evaluated ciphertexts)
  (∀ (dL dS : ℕ),
    ∃ errFresh errEval : ℕ → ℝ,
      IsNegligible errFresh ∧ IsNegligible errEval ∧
      ∀ (lam L μ : ℕ) (hμ : 1 ≤ μ), L ≤ lam ^ dL →
        ∀ (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
          ∀ (b : Fin μ → F2),
            ((scheme.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
              scheme.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
                (fun p => scheme.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) ≤ errFresh lam ∧
            ((scheme.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => scheme.enc pk (b i)).bind fun cts =>
                (scheme.eval evk C cts).map fun ctC => (sk, ctC)).prob
                (fun p => scheme.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
  -- Client polynomial bounds (`|pk|`, `Enc`, `decFresh`, `|ct|`, `decEval` independent of `L`)
  (∃ (C_cl d_cl : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
    scheme.pkBitLen lam L ≤ C_cl * lam ^ d_cl ∧
    scheme.encTime lam L ≤ C_cl * lam ^ d_cl ∧
    scheme.decFreshTime lam L ≤ C_cl * lam ^ d_cl ∧
    scheme.ctEvalBitLen lam L ≤ C_cl * lam ^ d_cl ∧
    scheme.decTime lam L ≤ C_cl * lam ^ d_cl) ∧
  -- Two-sided quasi-polynomial server efficiency `2^{Θ(quasiExp(λ))}` and `(L + 1) · 2^{Θ(quasiExp(λ))}`
  (∃ (c_lo c_hi lam₀ : ℕ), 0 < c_lo ∧ c_lo ≤ c_hi ∧
    ∀ lam ≥ lam₀, ∀ L : ℕ,
      (2 : ℝ) ^ ((c_lo : ℝ) * quasiExp lam) ≤ (scheme.gateEvalTime lam L : ℝ) ∧
      (scheme.gateEvalTime lam L : ℝ) ≤ (2 : ℝ) ^ ((c_hi : ℝ) * quasiExp lam) ∧
      ((L : ℝ) + 1) * (2 : ℝ) ^ ((c_lo : ℝ) * quasiExp lam) ≤ (scheme.keygenTime lam L : ℝ) ∧
      (scheme.keygenTime lam L : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((c_hi : ℝ) * quasiExp lam)) ∧
  -- IND-CPA security against `poly(λ, |evk|)`-time `𝓜`-admissible adversaries
  (∀ (dL dAdv : ℕ),
    ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
      ∀ (lam L : ℕ), L ≤ lam ^ dL →
        ∀ D : FinDist.Distinguisher (scheme.PK lam L × scheme.EVK lam L × scheme.CT0 lam L),
          𝓜.Admissible D →
          D.time ≤ (lam + scheme.evkBitLen lam L) ^ dAdv →
          FinDist.adv (indCpaDist scheme lam L 1) (indCpaDist scheme lam L 0) D.acc ≤ advBound lam)

/-- Syntax of an unleveled multi-hop public-key FHE scheme over `𝔽₂`. -/
structure MultiHopFHEScheme where
  PK : ℕ → Type
  EVK : ℕ → Type
  SK : ℕ → Type
  CT0 : ℕ → Type
  CTEval : ℕ → Type
  [bitPK : ∀ lam, BitEncoding (PK lam)]
  [bitEVK : ∀ lam, BitEncoding (EVK lam)]
  [bitCT0 : ∀ lam, BitEncoding (CT0 lam)]
  keygen : ∀ lam : ℕ, FinDist (PK lam × EVK lam × SK lam)
  enc : ∀ {lam : ℕ}, PK lam → F2 → FinDist (CT0 lam)
  inConvert : ∀ {lam : ℕ}, EVK lam → CT0 lam → FinDist (CTEval lam)
  evalHop : ∀ {lam μ L : ℕ}, EVK lam → LayeredCircuit μ L → (Fin μ → CTEval lam) → FinDist (CTEval lam)
  decFresh : ∀ {lam : ℕ}, SK lam → CT0 lam → F2
  decEval : ∀ {lam : ℕ}, SK lam → CTEval lam → F2
  ctEvalBitLen : ℕ → ℕ
  keygenTime : ℕ → ℕ
  encTime : ℕ → ℕ
  decFreshTime : ℕ → ℕ
  decTime : ℕ → ℕ
  gateEvalTime : ℕ → ℕ

attribute [instance] MultiHopFHEScheme.bitPK MultiHopFHEScheme.bitEVK MultiHopFHEScheme.bitCT0

/-- Total multi-hop circuit evaluation operation count `(μ + |C| + 1) · gateEvalTime(λ)`. -/
def MultiHopFHEScheme.circuitEvalTime (scheme : MultiHopFHEScheme) (lam μ C_size : ℕ) : ℕ :=
  (μ + C_size + 1) * scheme.gateEvalTime lam

def fheIndCpaDist (scheme : MultiHopFHEScheme) (lam : ℕ) (b : F2) :
    FinDist (scheme.PK lam × scheme.EVK lam × scheme.CT0 lam) :=
  (scheme.keygen lam).bind fun ⟨pk, evk, _sk⟩ =>
    (scheme.enc pk b).map fun ct => (pk, evk, ct)

/-- **Definition 3.5 (Multi-Hop Fully Homomorphic Encryption, `def:lhe`).** -/
def MultiHopFHESpec (scheme : MultiHopFHEScheme) (𝓜 : CompModel) : Prop :=
  -- Fresh and multi-hop evaluation correctness across chains of polynomial cumulative size
  (∀ (dSize : ℕ),
    ∃ errFresh errHop : ℕ → ℝ, IsNegligible errFresh ∧ IsNegligible errHop ∧
      (∀ (lam : ℕ) (b₀ : F2),
        ((scheme.keygen lam).bind fun ⟨pk, _evk, sk⟩ =>
          (scheme.enc pk b₀).map fun ct₀ => (sk, ct₀)).prob
            (fun p => scheme.decFresh p.1 p.2 ≠ b₀) ≤ errFresh lam) ∧
      (∀ (lam μ L₁ L₂ : ℕ) (_hμ : 1 ≤ μ),
        ∀ (C₁ : LayeredCircuit μ L₁) (C₂ : LayeredCircuit 1 L₂),
          C₁.size + C₂.size ≤ lam ^ dSize →
          ∀ (b : Fin μ → F2),
            ((scheme.keygen lam).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => (scheme.enc pk (b i)).bind (scheme.inConvert evk)).bind fun cts =>
                (scheme.evalHop evk C₁ cts).bind fun ct₁ =>
                  (scheme.evalHop evk C₂ (fun _ => ct₁)).map fun ct₂ => (sk, ct₁, ct₂)).prob
              (fun p => scheme.decEval p.1 p.2.1 ≠ C₁.eval b ∨
                        scheme.decEval p.1 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b)) ≤ errHop lam)) ∧
  -- Compactness & polynomial efficiency independent of circuit depth
  (∃ (C_fhe d_fhe : ℕ), ∀ lam : ℕ, 1 ≤ lam →
    scheme.ctEvalBitLen lam ≤ C_fhe * lam ^ d_fhe ∧
    scheme.keygenTime lam ≤ C_fhe * lam ^ d_fhe ∧
    scheme.encTime lam ≤ C_fhe * lam ^ d_fhe ∧
    scheme.decFreshTime lam ≤ C_fhe * lam ^ d_fhe ∧
    scheme.decTime lam ≤ C_fhe * lam ^ d_fhe ∧
    scheme.gateEvalTime lam ≤ C_fhe * lam ^ d_fhe) ∧
  -- IND-CPA security against `poly(λ)`-time `𝓜`-admissible adversaries
  (∀ dAdv : ℕ,
    ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
      ∀ lam : ℕ,
        ∀ D : FinDist.Distinguisher (scheme.PK lam × scheme.EVK lam × scheme.CT0 lam),
          𝓜.Admissible D →
          D.time ≤ lam ^ dAdv →
          FinDist.adv (fheIndCpaDist scheme lam 1) (fheIndCpaDist scheme lam 0) D.acc ≤ advBound lam)

theorem multiHopFHESpec_circuitEvalTime {scheme : MultiHopFHEScheme} {𝓜 : CompModel}
    (hspec : MultiHopFHESpec scheme 𝓜) :
    ∃ (C_tot d_tot : ℕ), ∀ (lam μ C_size : ℕ), 1 ≤ lam →
      scheme.circuitEvalTime lam μ C_size ≤ C_tot * (lam + μ + C_size + 1) ^ d_tot := by
  obtain ⟨C_fhe, d_fhe, hfhe⟩ := hspec.2.1
  refine ⟨C_fhe, d_fhe + 1, fun lam μ C_size hlam => ?_⟩
  dsimp [MultiHopFHEScheme.circuitEvalTime]
  let B := lam + μ + C_size + 1
  have hg : scheme.gateEvalTime lam ≤ C_fhe * B ^ d_fhe :=
    (hfhe lam hlam).2.2.2.2.2.trans
      (Nat.mul_le_mul_left C_fhe (Nat.pow_le_pow_left (by dsimp [B]; omega) d_fhe))
  have hm : μ + C_size + 1 ≤ B := by dsimp [B]; omega
  calc
    (μ + C_size + 1) * scheme.gateEvalTime lam
      ≤ B * (C_fhe * B ^ d_fhe) := Nat.mul_le_mul hm hg
    _ = C_fhe * B ^ (d_fhe + 1) := by rw [pow_succ]; ring


/-! ### 2. Relaxed Leveled HE Padding & Actual `|evk|` Security (`Prelim.lean`) -/

theorem relaxedLeveledHESpec_pad_and_actualEvk
    {scheme : LeveledHEScheme} {quasiExp : ℕ → ℝ} {𝓜 : CompModel}
    (hspec : RelaxedLeveledHESpec scheme quasiExp 𝓜)
    (hevk_le : ∀ lam L : ℕ, (scheme.bitEVK lam L).bitLen ≤ scheme.evkBitLen lam L) :
    (∀ (dL dS : ℕ),
      ∃ errEval : ℕ → ℝ, IsNegligible errEval ∧
        ∀ (lam L L' μ : ℕ) (_hμ : 1 ≤ μ) (hL' : L' ≤ L), L ≤ lam ^ dL →
          ∀ (C : LayeredCircuit μ L'), C.size ≤ lam ^ dS →
            ∀ (b : Fin μ → F2),
              ((scheme.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun i => scheme.enc pk (b i)).bind fun cts =>
                  (scheme.eval evk (C.padToDepth hL') cts).map fun ctC => (sk, ctC)).prob
                  (fun p => scheme.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
    (∃ (c_hi lam₀ : ℕ), ∀ lam ≥ lam₀, ∀ (L L' μ : ℕ) (hL' : L' ≤ L) (C : LayeredCircuit μ L'),
      (scheme.circuitEvalTime lam L μ (C.padToDepth hL').size : ℝ) ≤
        ((μ + C.size + L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((c_hi : ℝ) * quasiExp lam)) ∧
    (∀ (dL dAdv : ℕ),
      ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
        ∀ (lam L : ℕ), L ≤ lam ^ dL →
          ∀ D : FinDist.Distinguisher (scheme.PK lam L × scheme.EVK lam L × scheme.CT0 lam L),
            𝓜.Admissible D →
            D.time ≤ (lam + (scheme.bitEVK lam L).bitLen) ^ dAdv →
            FinDist.adv (indCpaDist scheme lam L 1) (indCpaDist scheme lam L 0) D.acc ≤
              advBound lam) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dL dS
    obtain ⟨_, err1, _, herr1, hcorr1⟩ := hspec.1 dL (dS + dL + 1)
    let errPad (lam : ℕ) : ℝ := if lam ≤ 1 then 1 else err1 lam
    have hneg : IsNegligible errPad := by
      intro c
      obtain ⟨lam₀, h₀⟩ := herr1 c
      refine ⟨max 2 lam₀, fun lam hlam => ?_⟩
      dsimp [errPad]; rw [if_neg (by omega)]
      exact h₀ lam ((le_max_right 2 lam₀).trans hlam)
    refine ⟨errPad, hneg, fun lam L L' μ hμ hL' hL C hS b => ?_⟩
    by_cases hlam1 : lam ≤ 1
    · dsimp [errPad]; rw [if_pos hlam1]; exact FinDist.prob_le_one _ _
    · dsimp [errPad]; rw [if_neg hlam1]
      have hpad_size : (C.padToDepth hL').size ≤ lam ^ (dS + dL + 1) := by
        rw [LayeredCircuit.size_padToDepth]
        have hd1 : lam ^ dS ≤ lam ^ (dS + dL) := Nat.pow_le_pow_right (by omega) (by omega)
        have hd2 : lam ^ dL ≤ lam ^ (dS + dL) := Nat.pow_le_pow_right (by omega) (by omega)
        calc
          C.size + (L - L') ≤ lam ^ dS + lam ^ dL := Nat.add_le_add hS ((Nat.sub_le L L').trans hL)
          _ ≤ 2 * lam ^ (dS + dL) := by omega
          _ ≤ lam * lam ^ (dS + dL) := Nat.mul_le_mul_right _ (by omega)
          _ = lam ^ (dS + dL + 1) := by rw [pow_succ, mul_comm]
      have hev := (hcorr1 lam L μ hμ hL (C.padToDepth hL') hpad_size b).2
      rwa [LayeredCircuit.eval_padToDepth] at hev
  · obtain ⟨c_lo, c_hi, lam₀, _, _, hserv⟩ := hspec.2.2.1
    refine ⟨c_hi, lam₀, fun lam hlam L L' μ hL' C => ?_⟩
    dsimp [LeveledHEScheme.circuitEvalTime]
    rw [LayeredCircuit.size_padToDepth]
    push_cast
    exact mul_le_mul (by exact_mod_cast (show μ + (C.size + (L - L')) + 1 ≤ μ + C.size + L + 1 by omega))
      (hserv lam hlam L).2.1 (Nat.cast_nonneg _) (by positivity)
  · intro dL dAdv
    obtain ⟨advBound, hneg, hsec⟩ := hspec.2.2.2 dL dAdv
    refine ⟨advBound, hneg, fun lam L hL D hAdm hT => ?_⟩
    apply hsec lam L hL D hAdm
    exact hT.trans (Nat.pow_le_pow_left (Nat.add_le_add_left (hevk_le lam L) lam) dAdv)


end RMCompactHE
