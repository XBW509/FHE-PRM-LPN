/-
  RMCompactHE/SearchToDecision.lean
  Section 4.2 (Worst-Case Search to Average-Case Decision Reduction for PRM-LPN):
  - Theorem 4.4 (`thm_search_to_decision`, `thm:search-to-decision`):
    Zero-`1/M`-loss linear-code randomized predictor `prmPredDist`, exact `2 × 2` codeword mix,
    pairwise-independent Goldreich–Levin list decoding `glCombinedDist`, and Hamming-ball
    injectivity verification `prmLearn` recovering every worst-case secret `s ∈ 𝔽₂^n` with
    probability at least `(3/8) ε - 2^{-n}`.
-/
import RMCompactHE.HardnessDefs

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## Characteristic-2 Module & `FinDist` Combinators -/

private lemma module_f2_add_self {M : Type*} [AddCommGroup M] [Module F2 M] (m : M) :
    m + m = 0 := by
  calc
    m + m = (1 : F2) • m + (1 : F2) • m := by simp
    _ = ((1 : F2) + 1) • m := (add_smul (1 : F2) 1 m).symm
    _ = (0 : F2) • m := by
          have h11 : (1 : F2) + 1 = 0 := by decide
          rw [h11]
    _ = 0 := zero_smul F2 m

private lemma module_f2_neg_eq_self {M : Type*} [AddCommGroup M] [Module F2 M] (m : M) :
    -m = m :=
  neg_eq_iff_add_eq_zero.mpr (module_f2_add_self m)

private lemma module_f2_add_cancel_right {M : Type*} [AddCommGroup M] [Module F2 M] (a b : M) :
    (a + b) + b = a := by
  rw [add_assoc, module_f2_add_self, add_zero]

private lemma map_map {α β γ : Type*} (f : α → β) (g : β → γ) (d : FinDist α) :
    (d.map f).map g = d.map (g ∘ f) := by
  ext c
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_map, FinDist.prob_map]
  rfl

private lemma ite_congr_iff {P Q : Prop} {hP : Decidable P} {hQ : Decidable Q}
    {α : Type*} {a b : α} (hiff : P ↔ Q) :
    @ite α P hP a b = @ite α Q hQ a b := by
  by_cases h : P
  · rw [@if_pos P hP h, @if_pos Q hQ (hiff.mp h)]
  · rw [@if_neg P hP h, @if_neg Q hQ (fun hq => h (hiff.mpr hq))]

private lemma map_fst_prod {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) :
    (d₁.prod d₂).map Prod.fst = d₁ := by
  ext a
  rw [← expect_ite_eq_pmf _ a (fun _ => Classical.propDecidable _),
      ← expect_ite_eq_pmf d₁ a (fun _ => Classical.propDecidable _),
      FinDist.expect_map, FinDist.expect_prod]
  refine FinDist.expect_congr d₁ fun x _ =>
    (FinDist.expect_congr d₂ fun _ _ => ?_).trans (FinDist.expect_const d₂ _)
  exact ite_congr_iff Iff.rfl

private lemma map_snd_prod {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) :
    (d₁.prod d₂).map Prod.snd = d₂ := by
  ext b
  rw [← expect_ite_eq_pmf _ b (fun _ => Classical.propDecidable _),
      ← expect_ite_eq_pmf d₂ b (fun _ => Classical.propDecidable _),
      FinDist.expect_map, expect_prod_swap]
  refine FinDist.expect_congr d₂ fun y _ =>
    (FinDist.expect_congr d₁ fun _ _ => ?_).trans (FinDist.expect_const d₁ _)
  exact ite_congr_iff Iff.rfl

private lemma unifType_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    FinDist.unifType (α × β) = (FinDist.unifType α).prod (FinDist.unifType β) := by
  ext ⟨a, b⟩
  rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]

private lemma bind_const {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) :
    d₁.bind (fun _ => d₂) = d₂ := by
  ext b
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  unfold FinDist.prob
  rw [FinDist.expect_bind, FinDist.expect_const]

private lemma expect_piFintype_single {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {γ : Type*} [Fintype γ] (d : Idx → FinDist γ) (i₀ : Idx) (g : γ → ℝ) :
    (FinDist.piFintype d).expect (fun f => g (f i₀)) = (d i₀).expect g := by
  have h := FinDist.expect_piFintype_prod d ({i₀} : Finset Idx) (fun _ x => g x)
  simpa using h

private lemma expect_piFintype_pair {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {γ : Type*} [Fintype γ] (d : Idx → FinDist γ) {i₁ i₂ : Idx} (hne : i₁ ≠ i₂)
    (g₁ g₂ : γ → ℝ) :
    (FinDist.piFintype d).expect (fun f => g₁ (f i₁) * g₂ (f i₂)) =
      ((d i₁).expect g₁) * ((d i₂).expect g₂) := by
  have h := FinDist.expect_piFintype_prod d ({i₁, i₂} : Finset Idx)
    (fun i x => if i = i₁ then g₁ x else g₂ x)
  rw [Finset.prod_pair hne] at h
  have hrew : ∀ f : ∀ i, (fun _ => γ) i,
      (∏ i ∈ ({i₁, i₂} : Finset Idx), (if i = i₁ then g₁ (f i) else g₂ (f i))) =
      g₁ (f i₁) * g₂ (f i₂) := by
    intro f
    rw [Finset.prod_pair hne, if_pos rfl, if_neg hne.symm]
  rw [FinDist.expect_congr _ (fun f _ => hrew f)] at h
  simpa [hne.symm] using h

private lemma prob_and_not_ge {α : Type*} (d : FinDist α) (P Q : α → Prop) :
    d.prob P - d.prob Q ≤ d.prob (fun a => P a ∧ ¬ Q a) := by
  have h1 : d.prob P ≤ d.prob (fun a => (P a ∧ ¬ Q a) ∨ Q a) :=
    FinDist.prob_mono d fun a hp => by
      by_cases hq : Q a
      · exact Or.inr hq
      · exact Or.inl ⟨hp, hq⟩
  have h2 := FinDist.prob_or_le d (fun a => P a ∧ ¬ Q a) Q
  linarith

/-! ## Step 1: Sparse Elementary Shear Transformations `T_v` and `(T_v⁻¹)ᵀ` -/

/-- Swap coordinates `⟨0, hn⟩` and `jStar` on `Fin n → M`. -/
def swapVecEquiv {n : ℕ} (hn : 1 ≤ n) (jStar : Fin n) (M : Type*) :
    (Fin n → M) ≃ (Fin n → M) where
  toFun x i := x (Equiv.swap ⟨0, hn⟩ jStar i)
  invFun x i := x (Equiv.swap ⟨0, hn⟩ jStar i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- Unit upper-triangular primal shear on `𝔽₂^n` placing `⟨w, x⟩` in coordinate `0`. -/
def shearPrimal {n : ℕ} (hn : 1 ≤ n) (w : Fin n → F2) (x : Fin n → F2) : Fin n → F2 :=
  fun i => if i = ⟨0, hn⟩ then ∑ k : Fin n, w k * x k else x i

lemma shearPrimal_invol {n : ℕ} (hn : 1 ≤ n) {w : Fin n → F2} (hw : w ⟨0, hn⟩ = 1)
    (x : Fin n → F2) :
    shearPrimal hn w (shearPrimal hn w x) = x := by
  let i0 : Fin n := ⟨0, hn⟩
  ext i
  unfold shearPrimal
  change (if i = i0 then ∑ k : Fin n, w k * (if k = i0 then ∑ l : Fin n, w l * x l else x k)
    else if i = i0 then ∑ l : Fin n, w l * x l else x i) = x i
  by_cases hi : i = i0
  · rw [if_pos hi, hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl]
    have hrest : (∑ k ∈ Finset.univ.erase i0,
        w k * (if k = i0 then ∑ l : Fin n, w l * x l else x k)) =
        ∑ k ∈ Finset.univ.erase i0, w k * x k :=
      Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
    rw [hrest, ← Finset.add_sum_erase Finset.univ (fun l => w l * x l) (Finset.mem_univ i0)]
    have hw0 : w i0 = 1 := hw
    rw [hw0, one_mul, one_mul, add_assoc, f2_add_self, add_zero]
  · rw [if_neg hi, if_neg hi]

def shearPrimalEquiv {n : ℕ} (hn : 1 ≤ n) {w : Fin n → F2} (hw : w ⟨0, hn⟩ = 1) :
    (Fin n → F2) ≃ (Fin n → F2) where
  toFun := shearPrimal hn w
  invFun := shearPrimal hn w
  left_inv := shearPrimal_invol hn hw
  right_inv := shearPrimal_invol hn hw

/-- Dual transpose-inverse shear `((shearPrimal w)⁻¹)ᵀ` on `Fin n → M` over any `𝔽₂`-module `M`. -/
def shearDual {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M] [Module F2 M]
    (w : Fin n → F2) (U : Fin n → M) : Fin n → M :=
  fun k => if k = ⟨0, hn⟩ then U ⟨0, hn⟩ else U k + (w k) • U ⟨0, hn⟩

lemma shearDual_invol {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M] [Module F2 M]
    (w : Fin n → F2) (U : Fin n → M) :
    shearDual hn w (shearDual hn w U) = U := by
  let i0 : Fin n := ⟨0, hn⟩
  ext k
  unfold shearDual
  change (if k = i0 then (if i0 = i0 then U i0 else U i0 + (w i0) • U i0)
    else (if k = i0 then U i0 else U k + (w k) • U i0) +
      (w k) • (if i0 = i0 then U i0 else U i0 + (w i0) • U i0)) = U k
  by_cases hk : k = i0
  · rw [if_pos hk, if_pos rfl, hk]
  · rw [if_neg hk, if_neg hk, if_pos rfl, module_f2_add_cancel_right]

def shearDualEquiv (M : Type*) [AddCommGroup M] [Module F2 M] {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → F2) :
    (Fin n → M) ≃ (Fin n → M) where
  toFun := shearDual hn w
  invFun := shearDual hn w
  left_inv := shearDual_invol hn w
  right_inv := shearDual_invol hn w

lemma shear_pairing {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M] [Module F2 M]
    {w : Fin n → F2} (hw : w ⟨0, hn⟩ = 1) (x : Fin n → F2) (U : Fin n → M) :
    (∑ k : Fin n, (shearPrimal hn w x k) • (shearDual hn w U k)) =
      ∑ k : Fin n, (x k) • (U k) := by
  let i0 : Fin n := ⟨0, hn⟩
  rw [← Finset.add_sum_erase Finset.univ
        (fun k => (shearPrimal hn w x k) • (shearDual hn w U k)) (Finset.mem_univ i0),
      ← Finset.add_sum_erase Finset.univ (fun k => (x k) • (U k)) (Finset.mem_univ i0)]
  have h0 : (shearPrimal hn w x i0) • (shearDual hn w U i0) =
      (x i0) • (U i0) + ∑ k ∈ Finset.univ.erase i0, (x k) • ((w k) • U i0) := by
    have hsp : shearPrimal hn w x i0 = ∑ k : Fin n, w k * x k := if_pos rfl
    have hsd : shearDual hn w U i0 = U i0 := if_pos rfl
    rw [hsp, hsd, ← Finset.add_sum_erase Finset.univ (fun k => w k * x k) (Finset.mem_univ i0)]
    have hw0 : w i0 = 1 := hw
    rw [hw0, one_mul, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, mul_smul]
  have hrest : (∑ k ∈ Finset.univ.erase i0, (shearPrimal hn w x k) • (shearDual hn w U k)) =
      (∑ k ∈ Finset.univ.erase i0, (x k) • (U k)) +
      (∑ k ∈ Finset.univ.erase i0, (x k) • ((w k) • U i0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ i0 := Finset.ne_of_mem_erase hk
    have hsp : shearPrimal hn w x k = x k := if_neg hne
    have hsd : shearDual hn w U k = U k + (w k) • U i0 := if_neg hne
    rw [hsp, hsd, smul_add]
  rw [h0, hrest]
  set A := (x i0) • U i0
  set B := ∑ k ∈ Finset.univ.erase i0, (x k) • U k
  set C := ∑ k ∈ Finset.univ.erase i0, (x k) • ((w k) • U i0)
  calc
    (A + C) + (B + C) = (A + B) + (C + C) := by abel
    _ = A + B := by rw [module_f2_add_self C, add_zero]

/-- Elementary invertible transformation `T_v ∈ GL_n(𝔽₂)` placing `⟨v, s⟩` in coordinate `0`. -/
def tvPrimalEquiv {n : ℕ} (hn : 1 ≤ n) {v : Fin n → F2} {jStar : Fin n} (hv : v jStar = 1) :
    (Fin n → F2) ≃ (Fin n → F2) :=
  (swapVecEquiv hn jStar F2).trans
    (shearPrimalEquiv hn (w := swapVecEquiv hn jStar F2 v)
      (by simp [swapVecEquiv, hv]))

/-- Dual transformation `(T_v⁻¹)ᵀ` on `Fin n → M` for any `𝔽₂`-module `M`. -/
def tvDualEquiv (M : Type*) [AddCommGroup M] [Module F2 M] {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → F2) (jStar : Fin n) :
    (Fin n → M) ≃ (Fin n → M) :=
  (swapVecEquiv hn jStar M).trans
    (shearDualEquiv M hn (swapVecEquiv hn jStar F2 v))

lemma tvPrimalEquiv_zero {n : ℕ} (hn : 1 ≤ n) {v : Fin n → F2} {jStar : Fin n}
    (hv : v jStar = 1) (s : Fin n → F2) :
    tvPrimalEquiv hn hv s ⟨0, hn⟩ = dot v s := by
  dsimp [tvPrimalEquiv, shearPrimalEquiv, shearPrimal, swapVecEquiv]
  exact Equiv.sum_comp (Equiv.swap ⟨0, hn⟩ jStar) (fun i => v i * s i)

lemma tv_pairing {n : ℕ} (hn : 1 ≤ n) {M : Type*} [AddCommGroup M] [Module F2 M]
    {v : Fin n → F2} {jStar : Fin n} (hv : v jStar = 1)
    (s : Fin n → F2) (U : Fin n → M) :
    (∑ k : Fin n, (tvPrimalEquiv hn hv s k) • (tvDualEquiv M hn v jStar U k)) =
      ∑ i : Fin n, (s i) • (U i) := by
  dsimp [tvPrimalEquiv, tvDualEquiv, shearPrimalEquiv, shearDualEquiv]
  rw [shear_pairing hn (by simp [swapVecEquiv, hv])]
  dsimp [swapVecEquiv]
  exact Equiv.sum_comp (Equiv.swap ⟨0, hn⟩ jStar) (fun i => (s i) • (U i))

/-! ## Step 2: Column-Space Representation and Zero-Loss Predictor `prmPredDist` -/

abbrev STDColVec (D m : ℕ) :=
  {I : Finset (Fin m) // I.card ≤ D} → F2

def colsOfMat {D m r : ℕ} (A : CoeffMat D m r) : Fin r → STDColVec D m :=
  fun j I => A I j

def matOfCols {D m r : ℕ} (C : Fin r → STDColVec D m) : CoeffMat D m r :=
  Matrix.of (fun I j => C j I)

def matColsEquiv (D m r : ℕ) : CoeffMat D m r ≃ (Fin r → STDColVec D m) where
  toFun := colsOfMat
  invFun := matOfCols
  left_inv _ := rfl
  right_inv _ := rfl

lemma matOfCols_mulVec {D m n : ℕ} (C : Fin n → STDColVec D m) (s : Fin n → F2) :
    (matOfCols C).mulVec s = ∑ i : Fin n, (s i) • (C i) := by
  ext I
  simp [matOfCols, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Noise coefficient distribution `Coeff(E)` for `E ← ℰ_RM(d*, m, h_mask, L_sum)`. -/
def ermCoeffDist (dStar m h_mask L_sum : ℕ) : FinDist (STDColVec (h_mask * dStar) m) :=
  (ERM dStar m h_mask L_sum).map (fun E I => E.1.coeff I.1)

lemma sprmlpn_eq_col (n : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ)
    (s : Fin n → F2) :
    SPRMLPN n mVec dStar h_mask L_sum s =
      ((FinDist.unifType (∀ ι : Fin c, Fin n → STDColVec (h_mask * dStar) (mVec ι))).prod
        (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum)).map
        (fun ⟨Ucol, Ecol⟩ ι =>
          (matOfCols (Ucol ι), (∑ i : Fin n, (s i) • (Ucol ι i)) + Ecol ι)) := by
  classical
  let DStar := h_mask * dStar
  have hsingle : ∀ ι : Fin c,
      ((FinDist.unifType (Fin n → RM DStar (mVec ι))).bind fun U =>
        (ERM dStar (mVec ι) h_mask L_sum).map fun E =>
          (coeffMatrix U, fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1)) =
      ((FinDist.unifType (Fin n → STDColVec DStar (mVec ι))).prod
        (ermCoeffDist dStar (mVec ι) h_mask L_sum)).map
        (fun ⟨u, e⟩ => (matOfCols u, (∑ i : Fin n, (s i) • (u i)) + e)) := by
    intro ι
    let eRM : (Fin n → RM DStar (mVec ι)) ≃ (Fin n → STDColVec DStar (mVec ι)) :=
      (Equiv.ofBijective _ (coeffMatrix_bijective DStar (mVec ι) n)).trans
        (matColsEquiv DStar (mVec ι) n)
    ext inst
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    unfold FinDist.prob ermCoeffDist
    rw [FinDist.expect_bind, FinDist.expect_prod,
      ← FinDist.map_bijective_unifType eRM eRM.bijective, FinDist.expect_map]
    refine FinDist.expect_congr _ fun U _ => ?_
    rw [FinDist.expect_map, FinDist.expect_map]
    refine FinDist.expect_congr _ fun E _ => ?_
    have hmat : matOfCols (eRM U) = coeffMatrix U := rfl
    have hmul : (∑ i : Fin n, (s i) • (eRM U i)) = (coeffMatrix U).mulVec s := by
      rw [← matOfCols_mulVec, hmat]
    have hpair_eq :
        (matOfCols (eRM U), (∑ i : Fin n, (s i) • (eRM U i)) + fun I => E.1.coeff I.1) =
        (coeffMatrix U, fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1) := by
      refine Prod.ext hmat ?_
      ext I
      change ((∑ i : Fin n, (s i) • (eRM U i)) I) + E.1.coeff I.1 = _
      rw [hmul]
    dsimp only
    by_cases h : (coeffMatrix U, fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1) = inst
    · rw [@if_pos _ _ h, @if_pos _ _ (hpair_eq.trans h)]
    · rw [@if_neg _ _ h, @if_neg _ _ (fun h' => h (hpair_eq.symm.trans h'))]
  unfold SPRMLPN
  rw [show (FinDist.piFintype fun ι : Fin c =>
        (FinDist.unifType (Fin n → RM DStar (mVec ι))).bind fun U =>
          (ERM dStar (mVec ι) h_mask L_sum).map fun E =>
            (coeffMatrix U, fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1)) =
      FinDist.piFintype (fun ι : Fin c =>
        ((FinDist.unifType (Fin n → STDColVec DStar (mVec ι))).prod
          (ermCoeffDist dStar (mVec ι) h_mask L_sum)).map
          (fun ⟨u, e⟩ => (matOfCols u, (∑ i : Fin n, (s i) • (u i)) + e)))
      from congrArg FinDist.piFintype (funext hsingle)]
  let eSwap :
      ((∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)) ×
       (∀ ι : Fin c, STDColVec DStar (mVec ι))) ≃
      (∀ ι : Fin c, (Fin n → STDColVec DStar (mVec ι)) × STDColVec DStar (mVec ι)) :=
    { toFun := fun p ι => (p.1 ι, p.2 ι)
      invFun := fun f => (fun ι => (f ι).1, fun ι => (f ι).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hprod_eq :
      (FinDist.unifType (∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι))).prod
        (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum) =
      (FinDist.piFintype fun ι : Fin c =>
        (FinDist.unifType (Fin n → STDColVec DStar (mVec ι))).prod
          (ermCoeffDist dStar (mVec ι) h_mask L_sum)).map eSwap.symm := by
    ext ⟨Ucol, Ecol⟩
    rw [pmf_prod_eq, FinDist.pmf_map_fintype]
    have hfilt : Finset.univ.filter
        (fun f : ∀ ι : Fin c, (Fin n → STDColVec DStar (mVec ι)) × STDColVec DStar (mVec ι) =>
          eSwap.symm f = (Ucol, Ecol)) = {eSwap (Ucol, Ecol)} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Equiv.symm_apply_eq]
    rw [hfilt, Finset.sum_singleton, ← FinDist.piFintype_unifType,
      FinDist.pmf_piFintype, FinDist.pmf_piFintype, FinDist.pmf_piFintype]
    have heSwap : ∀ ι, eSwap (Ucol, Ecol) ι = (Ucol ι, Ecol ι) := fun _ => rfl
    simp_rw [heSwap, pmf_prod_eq]
    exact Finset.prod_mul_distrib.symm
  rw [hprod_eq, map_map]
  ext inst
  rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
  simp_rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype, Finset.sum_filter]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp [Function.comp, eSwap]
  by_cases hf : (fun ι => (matOfCols (f ι).1, (∑ i : Fin n, (s i) • (f ι).1 i) + (f ι).2)) = inst
  · rw [if_pos hf]
    exact Finset.prod_congr rfl fun ι _ => if_pos (congrFun hf ι)
  · rw [if_neg hf]
    obtain ⟨ι₀, hι₀⟩ := Function.ne_iff.mp hf
    exact Finset.prod_eq_zero (Finset.mem_univ ι₀) (if_neg hι₀)

lemma dprmlpn1_real_eq_col (n : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask L_sum : ℕ) :
    DPRMLPNReal n 1 mVec dStar h_mask L_sum =
      ((FinDist.unifType (∀ ι : Fin c, Fin n → STDColVec (h_mask * dStar) (mVec ι))).prod
        ((FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum))).map
        (fun ⟨Ucol, s', Ecol⟩ ι =>
          (matOfCols (Ucol ι),
           matOfCols (fun _ : Fin 1 => (∑ i : Fin n, (s' i) • (Ucol ι i)) + Ecol ι))) := by
  let DStar := h_mask * dStar
  ext chall
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
  unfold FinDist.prob DPRMLPNReal ermCoeffDist
  rw [FinDist.expect_bind, FinDist.expect_prod, FinDist.piFintype_unifType]
  let eU : (∀ ι : Fin c, Fin n → RM DStar (mVec ι)) ≃
      (∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)) :=
    Equiv.piCongrRight fun ι =>
      (Equiv.ofBijective _ (coeffMatrix_bijective DStar (mVec ι) n)).trans
        (matColsEquiv DStar (mVec ι) n)
  rw [← FinDist.map_bijective_unifType eU eU.bijective, FinDist.expect_map]
  refine FinDist.expect_congr _ fun U _ => ?_
  rw [FinDist.expect_map, FinDist.expect_prod]
  let eFin1 : (Fin 1 → (Fin n → F2) × (∀ ι : Fin c, RM DStar (mVec ι))) ≃
      ((Fin n → F2) × (∀ ι : Fin c, RM DStar (mVec ι))) :=
    Equiv.funUnique (Fin 1) _
  have h1 :
      FinDist.piFintype (fun _ : Fin 1 =>
        (FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)) =
      ((FinDist.unifType (Fin n → F2)).prod
        (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).map eFin1.symm := by
    ext cols
    rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
    have hfilt : Finset.univ.filter (fun p => eFin1.symm p = cols) = {eFin1 cols} := by
      ext p; simp [Equiv.symm_apply_eq]
    rw [hfilt, Finset.sum_singleton]
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [huniv1, Finset.prod_singleton]
    rfl
  rw [h1, FinDist.expect_map, FinDist.expect_prod]
  refine FinDist.expect_congr _ fun s' _ => ?_
  have hpi_map :
      (FinDist.piFintype fun ι : Fin c =>
        (ERM dStar (mVec ι) h_mask L_sum).map
          (fun (E : RM DStar (mVec ι))
            (I : {I : Finset (Fin (mVec ι)) // I.card ≤ DStar}) => E.1.coeff I.1)) =
      (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum).map
        (fun (E : ∀ ι : Fin c, RM DStar (mVec ι)) (ι : Fin c)
          (I : {I : Finset (Fin (mVec ι)) // I.card ≤ DStar}) => (E ι).1.coeff I.1) := by
    ext Ecol
    rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
    simp_rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype, Finset.sum_filter]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    by_cases hE : (fun ι I => (E ι).1.coeff I.1) = Ecol
    · rw [if_pos hE]
      exact Finset.prod_congr rfl fun ι _ => if_pos (congrFun hE ι)
    · rw [if_neg hE]
      obtain ⟨ι₀, hι₀⟩ := Function.ne_iff.mp hE
      exact Finset.prod_eq_zero (Finset.mem_univ ι₀) (if_neg hι₀)
  rw [hpi_map, FinDist.expect_map]
  refine FinDist.expect_congr _ fun E _ => ?_
  have hEq :
      (fun ι : Fin c =>
        (coeffMatrix (U ι),
         (fun I (j : Fin 1) =>
           (coeffMatrix (U ι)).mulVec ((eFin1.symm (s', E) j).1) I +
           ((eFin1.symm (s', E) j).2 ι).1.coeff I.1 : CoeffMat DStar (mVec ι) 1))) =
      (fun ι : Fin c =>
        (matOfCols (eU U ι),
         matOfCols (fun _ : Fin 1 =>
           (∑ i : Fin n, (s' i) • (eU U ι i)) + fun I => (E ι).1.coeff I.1))) := by
    funext ι
    have hmat : matOfCols (eU U ι) = coeffMatrix (U ι) := rfl
    have hmul : (∑ i : Fin n, (s' i) • (eU U ι i)) = (coeffMatrix (U ι)).mulVec s' := by
      rw [← matOfCols_mulVec, hmat]
    refine Prod.ext hmat.symm ?_
    ext I j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change (coeffMatrix (U ι)).mulVec s' I + (E ι).1.coeff I.1 =
      ((∑ i : Fin n, (s' i) • (eU U ι i)) +
        fun (K : {K : Finset (Fin (mVec ι)) // K.card ≤ DStar}) => (E ι).1.coeff K.1) I
    rw [hmul]; rfl
  exact ite_congr_iff ⟨fun h => hEq.symm.trans h, fun h => hEq.trans h⟩

lemma dprmlpn1_unif_eq_col (n : ℕ) {c : ℕ} (mVec : Fin c → ℕ) (dStar h_mask : ℕ) :
    DPRMLPNUnif n 1 mVec dStar h_mask =
      (FinDist.unifType
        ((∀ ι : Fin c, Fin n → STDColVec (h_mask * dStar) (mVec ι)) ×
         (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map
        (fun ⟨Ucol, Ycol⟩ ι =>
          (matOfCols (Ucol ι), matOfCols (fun _ : Fin 1 => Ycol ι))) := by
  let DStar := h_mask * dStar
  unfold DPRMLPNUnif
  let eAll :
      ((∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)) ×
       (∀ ι : Fin c, STDColVec DStar (mVec ι))) ≃
      (∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) 1) :=
    { toFun := fun ⟨Ucol, Ycol⟩ ι =>
        (matOfCols (Ucol ι), matOfCols (fun _ : Fin 1 => Ycol ι))
      invFun := fun M =>
        (fun ι => colsOfMat (M ι).1, fun ι I => (M ι).2 I 0)
      left_inv := fun ⟨Ucol, Ycol⟩ => rfl
      right_inv := fun M => by
        funext ι; refine Prod.ext rfl ?_
        ext I j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; rfl }
  exact (FinDist.map_bijective_unifType eAll eAll.bijective).symm

/-- Build the randomized single-column `DPRMLPN` challenge `(Coeff(U'_ι), Coeff(Y'_ι))_{ι ∈ [c]}`
from search instance `I`, query `v ≠ 0` with pivot `v jStar = 1`, bit `b`, mask secret `r`, and
codewords `Rcol`. -/
def buildPredChall {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ} {DStar : ℕ}
    (v : Fin n → F2) (jStar : Fin n)
    (I : ∀ ι : Fin c, CoeffMat DStar (mVec ι) n × STDColVec DStar (mVec ι))
    (b : F2) (r : Fin n → F2) (Rcol : ∀ ι : Fin c, STDColVec DStar (mVec ι)) :
    ∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) 1 :=
  fun ι =>
    let uTilde := tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1)
    let uPrime : Fin n → STDColVec DStar (mVec ι) := fun i =>
      if i = ⟨0, hn⟩ then uTilde i + Rcol ι else uTilde i
    let yPrime : STDColVec DStar (mVec ι) :=
      (I ι).2 + b • (Rcol ι) + ∑ i : Fin n, (r i) • (uPrime i)
    (matOfCols uPrime, matOfCols (fun _ : Fin 1 => yPrime))

/-- Conditioned on `b = ⟨v, s⟩`, `buildPredChall` over random `(I, r, Rcol)` produces
`DPRMLPNReal n 1` identically. -/
lemma buildPredChall_eq_real {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ) (s : Fin n → F2) {v : Fin n → F2} {jStar : Fin n}
    (hv : v jStar = 1) :
    ((SPRMLPN n mVec dStar h_mask L_sum s).bind fun I =>
      ((FinDist.unifType (Fin n → F2)).prod
        (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map fun ⟨r, Rcol⟩ =>
          buildPredChall hn v jStar I (dot v s) r Rcol) =
      DPRMLPNReal n 1 mVec dStar h_mask L_sum := by
  let DStar := h_mask * dStar
  let i0 : Fin n := ⟨0, hn⟩
  let ts : Fin n → F2 := tvPrimalEquiv hn hv s
  have hts0 : ts i0 = dot v s := tvPrimalEquiv_zero hn hv s
  let UType := ∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)
  let RType := ∀ ι : Fin c, STDColVec DStar (mVec ι)
  have hadd_inv : ∀ (R : RType) (U : UType),
      (fun ι (i : Fin n) => if i = i0 then (if i = i0 then U ι i + R ι else U ι i) + R ι
        else (if i = i0 then U ι i + R ι else U ι i)) = U := by
    intro R U; ext ι i
    by_cases hi : i = i0
    · simp [hi, module_f2_add_cancel_right]
    · simp [hi]
  let eUR : (UType × (Fin n → F2) × RType) ≃ ((UType × (Fin n → F2)) × RType) :=
    { toFun := fun ⟨Ucol, r, Rcol⟩ =>
        let UPrime : UType := fun ι i =>
          let uTilde := tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι)
          if i = i0 then uTilde i + Rcol ι else uTilde i
        ((UPrime, ts + r), Rcol)
      invFun := fun ⟨⟨UPrime, s'⟩, Rcol⟩ =>
        let Ucol : UType := fun ι =>
          (tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar).symm
            (fun i => if i = i0 then UPrime ι i + Rcol ι else UPrime ι i)
        (Ucol, ts + s', Rcol)
      left_inv := fun ⟨Ucol, r, Rcol⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · funext ι
          change (tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar).symm
              (fun i =>
                if i = i0 then
                  (if i = i0 then tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι) i + Rcol ι
                   else tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι) i) + Rcol ι
                else
                  if i = i0 then tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι) i + Rcol ι
                  else tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι) i) =
            Ucol ι
          rw [congrFun (hadd_inv Rcol
                (fun ι' => tvDualEquiv (STDColVec DStar (mVec ι')) hn v jStar (Ucol ι'))) ι,
              Equiv.symm_apply_apply]
        · ext i; change (ts + (ts + r)) i = r i; simp [← add_assoc, f2_add_self]
      right_inv := fun ⟨⟨UPrime, s'⟩, Rcol⟩ => by
        dsimp only
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext ι
          simp_rw [Equiv.apply_symm_apply]
          exact congrFun (hadd_inv Rcol UPrime) ι
        · ext i; simp [← add_assoc, f2_add_self] }
  have halg : ∀ (Ucol : UType) (Ecol : RType) (r : Fin n → F2) (Rcol : RType),
      buildPredChall hn v jStar
        (fun ι => (matOfCols (Ucol ι), (∑ i : Fin n, (s i) • (Ucol ι i)) + Ecol ι))
        (dot v s) r Rcol =
      (fun ι =>
        (matOfCols ((eUR (Ucol, r, Rcol)).1.1 ι),
         matOfCols (fun _ : Fin 1 =>
           (∑ i : Fin n, ((eUR (Ucol, r, Rcol)).1.2 i) • ((eUR (Ucol, r, Rcol)).1.1 ι i)) +
             Ecol ι))) := by
    intro Ucol Ecol r Rcol
    funext ι
    refine Prod.ext rfl ?_
    dsimp [buildPredChall, eUR]
    have hcols : colsOfMat (matOfCols (Ucol ι)) = Ucol ι := rfl
    rw [hcols]
    set uTilde := tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι)
    set uPrime : Fin n → STDColVec DStar (mVec ι) :=
      fun i => if i = i0 then uTilde i + Rcol ι else uTilde i
    congr 1; funext _
    have hpair : (∑ i : Fin n, (s i) • (Ucol ι i)) = ∑ i : Fin n, (ts i) • (uTilde i) :=
      (tv_pairing hn hv s (Ucol ι)).symm
    have hshift : (∑ i : Fin n, (ts i) • (uTilde i)) + (dot v s) • (Rcol ι) =
        ∑ i : Fin n, (ts i) • (uPrime i) := by
      rw [← hts0,
          ← Finset.add_sum_erase Finset.univ (fun i => (ts i) • (uTilde i)) (Finset.mem_univ i0),
          ← Finset.add_sum_erase Finset.univ (fun i => (ts i) • (uPrime i)) (Finset.mem_univ i0)]
      have h0 : uPrime i0 = uTilde i0 + Rcol ι := if_pos rfl
      have hrest : (∑ i ∈ Finset.univ.erase i0, (ts i) • (uPrime i)) =
          ∑ i ∈ Finset.univ.erase i0, (ts i) • (uTilde i) :=
        Finset.sum_congr rfl fun i hi => by
          have : uPrime i = uTilde i := if_neg (Finset.ne_of_mem_erase hi)
          rw [this]
      rw [h0, hrest, smul_add]
      abel
    have hsum_ts_r :
        (∑ i : Fin n, (ts i) • (uPrime i)) + (∑ i : Fin n, (r i) • (uPrime i)) =
        ∑ i : Fin n, ((ts + r) i) • (uPrime i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.add_apply, add_smul]
    rw [hpair]
    calc
      ((∑ i : Fin n, (ts i) • uTilde i) + Ecol ι) + (dot v s) • Rcol ι +
          ∑ i : Fin n, (r i) • uPrime i
        = (((∑ i : Fin n, (ts i) • uTilde i) + (dot v s) • Rcol ι) +
            ∑ i : Fin n, (r i) • uPrime i) + Ecol ι := by abel
      _ = (∑ i : Fin n, ((ts + r) i) • uPrime i) + Ecol ι := by rw [hshift, hsum_ts_r]
  rw [sprmlpn_eq_col, dprmlpn1_real_eq_col]
  have hur_push :
      ((FinDist.unifType UType).prod
        ((FinDist.unifType (Fin n → F2)).prod (FinDist.unifType RType))).map
        (fun x => (eUR x).1) =
      (FinDist.unifType UType).prod (FinDist.unifType (Fin n → F2)) := by
    rw [← unifType_prod, ← unifType_prod]
    have h1 := FinDist.map_bijective_unifType eUR eUR.bijective
    have h2 : (FinDist.unifType (UType × (Fin n → F2) × RType)).map (fun x => (eUR x).1) =
        ((FinDist.unifType (UType × (Fin n → F2) × RType)).map eUR).map Prod.fst := by
      rw [map_map]; rfl
    rw [h2, h1, unifType_prod, map_fst_prod, unifType_prod]
  ext chall
  rw [← expect_ite_eq_pmf _ chall (fun _ => Classical.propDecidable _),
      ← expect_ite_eq_pmf _ chall (fun _ => Classical.propDecidable _)]
  have hswap_rhs :
      (((FinDist.unifType UType).prod
        ((FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum))).map
        (fun ⟨Ucol, s', Ecol⟩ ι =>
          (matOfCols (Ucol ι),
           matOfCols (fun _ : Fin 1 => (∑ i : Fin n, (s' i) • (Ucol ι i)) + Ecol ι)))).expect
        (fun x => @ite ℝ (x = chall) (Classical.propDecidable _) 1 0) =
      (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum).expect
        (fun Ecol =>
          ((FinDist.unifType UType).prod (FinDist.unifType (Fin n → F2))).expect
            (fun us =>
              @ite ℝ ((fun ι => (matOfCols (us.1 ι),
                matOfCols (fun _ : Fin 1 => (∑ i : Fin n, (us.2 i) • (us.1 ι i)) + Ecol ι))) = chall)
                (Classical.propDecidable _) 1 0)) := by
    rw [FinDist.expect_map]
    let gFn : UType → (Fin n → F2) → RType → ℝ := fun Ucol s' Ecol =>
      @ite ℝ ((fun ι => (matOfCols (Ucol ι),
        matOfCols (fun _ : Fin 1 => (∑ i : Fin n, (s' i) • (Ucol ι i)) + Ecol ι))) = chall)
        (Classical.propDecidable _) 1 0
    trans ((FinDist.unifType UType).prod
      ((FinDist.unifType (Fin n → F2)).prod
        (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum))).expect
      (fun x => gFn x.1 x.2.1 x.2.2)
    · refine FinDist.expect_congr _ fun a _ => ?_
      rcases a with ⟨_, _, _⟩
      exact ite_congr_iff Iff.rfl
    rw [FinDist.expect_prod]
    have hinner : ∀ Ucol : UType,
        ((FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum)).expect
          (fun p => gFn Ucol p.1 p.2) =
        (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum).expect
          (fun Ecol => (FinDist.unifType (Fin n → F2)).expect (fun s' => gFn Ucol s' Ecol)) :=
      fun Ucol => expect_prod_swap _ _ (fun p => gFn Ucol p.1 p.2)
    rw [FinDist.expect_congr _ (fun Ucol _ => hinner Ucol),
      ← FinDist.expect_prod (FinDist.unifType UType)
        (FinDist.piFintype fun ι : Fin c => ermCoeffDist dStar (mVec ι) h_mask L_sum)
        (fun p => (FinDist.unifType (Fin n → F2)).expect (fun s' => gFn p.1 s' p.2)),
      expect_prod_swap]
    refine FinDist.expect_congr _ fun Ecol _ => ?_
    exact (FinDist.expect_prod (FinDist.unifType UType) (FinDist.unifType (Fin n → F2))
      (fun us => gFn us.1 us.2 Ecol)).symm
  rw [hswap_rhs, FinDist.expect_bind, FinDist.expect_map, expect_prod_swap]
  refine FinDist.expect_congr _ fun Ecol _ => ?_
  symm
  rw [← hur_push, FinDist.expect_map, FinDist.expect_prod]
  refine FinDist.expect_congr _ fun Ucol _ => ?_
  rw [FinDist.expect_map]
  refine FinDist.expect_congr _ fun ⟨r, Rcol⟩ _ => ?_
  have heq_alg := halg Ucol Ecol r Rcol
  exact ite_congr_iff ⟨fun h => heq_alg.trans h, fun h => heq_alg.symm.trans h⟩

private lemma h2x2_f2_ident (α C u0 R : F2) :
    ((α + 1) * (u0 + R) + ((α * u0 + (α + 1) * R + C) + C) = u0) ∧
    (α * (u0 + R) + ((α * u0 + (α + 1) * R + C) + C) = R) ∧
    (((α + 1) * u0 + (R + C)) + (α * u0 + (R + C)) = u0) ∧
    (α * ((α + 1) * u0 + (R + C)) + (α + 1) * (α * u0 + (R + C)) + C = R) := by
  revert α C u0 R
  decide

private lemma h0_comb_f2_ident (z r0 u0 R0 : F2) :
    z * u0 + (z + 1) * R0 + (r0 * u0 + r0 * R0) =
      (z + r0) * u0 + (z + r0 + 1) * R0 := by
  revert z r0 u0 R0
  decide

private def eMixSingle {n DStar m : ℕ} (hn : 1 ≤ n)
    (v : Fin n → F2) (jStar : Fin n) (ts : Fin n → F2) (z : F2)
    (Ecol : STDColVec DStar m) (r : Fin n → F2) :
    ((Fin n → STDColVec DStar m) × STDColVec DStar m) ≃
    ((Fin n → STDColVec DStar m) × STDColVec DStar m) :=
  let i0 : Fin n := ⟨0, hn⟩
  let α : F2 := z + r i0
  let restOf : (Fin n → STDColVec DStar m) → STDColVec DStar m :=
    fun w => (∑ i ∈ Finset.univ.erase i0, (ts i + r i) • w i) + Ecol
  { toFun := fun ⟨u, R⟩ =>
      let uT := tvDualEquiv (STDColVec DStar m) hn v jStar u
      let uP : Fin n → STDColVec DStar m := fun i => if i = i0 then uT i + R else uT i
      let yP : STDColVec DStar m := α • (uT i0) + (α + 1) • R + restOf uT
      (uP, yP)
    invFun := fun ⟨uP, yP⟩ =>
      let uT : Fin n → STDColVec DStar m := fun i =>
        if i = i0 then (α + 1) • (uP i0) + (yP + restOf uP) else uP i
      let R : STDColVec DStar m := α • (uP i0) + (yP + restOf uP)
      ((tvDualEquiv (STDColVec DStar m) hn v jStar).symm uT, R)
    left_inv := fun ⟨u, R⟩ => by
      have hrest :
          restOf (fun i =>
            if i = i0 then tvDualEquiv (STDColVec DStar m) hn v jStar u i + R
            else tvDualEquiv (STDColVec DStar m) hn v jStar u i) =
          restOf (tvDualEquiv (STDColVec DStar m) hn v jStar u) := by
        dsimp only [restOf]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi)]
      have hu0P :
          (if i0 = i0 then tvDualEquiv (STDColVec DStar m) hn v jStar u i0 + R
           else tvDualEquiv (STDColVec DStar m) hn v jStar u i0) =
          tvDualEquiv (STDColVec DStar m) hn v jStar u i0 + R := if_pos rfl
      refine Prod.ext ?_ ?_
      · dsimp only
        have huT :
            (fun i : Fin n =>
              if i = i0 then
                (α + 1) •
                  (if i0 = i0 then tvDualEquiv (STDColVec DStar m) hn v jStar u i0 + R
                   else tvDualEquiv (STDColVec DStar m) hn v jStar u i0) +
                  ((α • tvDualEquiv (STDColVec DStar m) hn v jStar u i0 + (α + 1) • R +
                     restOf (tvDualEquiv (STDColVec DStar m) hn v jStar u)) +
                   restOf (fun i' =>
                     if i' = i0 then tvDualEquiv (STDColVec DStar m) hn v jStar u i' + R
                     else tvDualEquiv (STDColVec DStar m) hn v jStar u i'))
              else
                if i = i0 then tvDualEquiv (STDColVec DStar m) hn v jStar u i + R
                else tvDualEquiv (STDColVec DStar m) hn v jStar u i) =
            tvDualEquiv (STDColVec DStar m) hn v jStar u := by
          funext i
          by_cases hi : i = i0
          · rw [if_pos hi, hi, hu0P, hrest]
            ext K
            exact (h2x2_f2_ident α (restOf (tvDualEquiv (STDColVec DStar m) hn v jStar u) K)
              (tvDualEquiv (STDColVec DStar m) hn v jStar u i0 K) (R K)).1
          · rw [if_neg hi, if_neg hi]
        rw [huT, Equiv.symm_apply_apply]
      · dsimp only
        rw [hu0P, hrest]
        ext K
        exact (h2x2_f2_ident α (restOf (tvDualEquiv (STDColVec DStar m) hn v jStar u) K)
          (tvDualEquiv (STDColVec DStar m) hn v jStar u i0 K) (R K)).2.1
    right_inv := fun ⟨uP, yP⟩ => by
      have hrest :
          restOf (fun i =>
            if i = i0 then (α + 1) • uP i0 + (yP + restOf uP) else uP i) =
          restOf uP := by
        dsimp only [restOf]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (Finset.ne_of_mem_erase hi)]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [Equiv.apply_symm_apply]
        funext i
        by_cases hi : i = i0
        · rw [if_pos hi, if_pos hi, hi]
          ext K
          exact (h2x2_f2_ident α (restOf uP K) (uP i0 K) (yP K)).2.2.1
        · rw [if_neg hi, if_neg hi]
      · dsimp only
        rw [Equiv.apply_symm_apply]
        have hu0T :
            (if i0 = i0 then (α + 1) • uP i0 + (yP + restOf uP) else uP i0) =
            (α + 1) • uP i0 + (yP + restOf uP) := if_pos rfl
        rw [hu0T, hrest]
        ext K
        exact (h2x2_f2_ident α (restOf uP K) (uP i0 K) (yP K)).2.2.2 }

private def eMixAll {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (mVec : Fin c → ℕ) (DStar : ℕ)
    (v : Fin n → F2) (jStar : Fin n) (ts : Fin n → F2) (z : F2)
    (Ecol : ∀ ι : Fin c, STDColVec DStar (mVec ι)) (r : Fin n → F2) :
    ((∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)) ×
     (∀ ι : Fin c, STDColVec DStar (mVec ι))) ≃
    ((∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)) ×
     (∀ ι : Fin c, STDColVec DStar (mVec ι))) :=
  { toFun := fun ⟨Ucol, Rcol⟩ =>
      (fun ι => (eMixSingle hn v jStar ts z (Ecol ι) r (Ucol ι, Rcol ι)).1,
       fun ι => (eMixSingle hn v jStar ts z (Ecol ι) r (Ucol ι, Rcol ι)).2)
    invFun := fun ⟨U', Y'⟩ =>
      (fun ι => ((eMixSingle hn v jStar ts z (Ecol ι) r).symm (U' ι, Y' ι)).1,
       fun ι => ((eMixSingle hn v jStar ts z (Ecol ι) r).symm (U' ι, Y' ι)).2)
    left_inv := fun ⟨Ucol, Rcol⟩ => by
      dsimp only
      refine Prod.ext (funext fun ι => ?_) (funext fun ι => ?_) <;>
        simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    right_inv := fun ⟨U', Y'⟩ => by
      dsimp only
      refine Prod.ext (funext fun ι => ?_) (funext fun ι => ?_) <;>
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] }

/-- Conditioned on `b = ⟨v, s⟩ + 1`, `buildPredChall` over random `(I, r, Rcol)` produces
`DPRMLPNUnif n 1` identically via the determinant-1 `2 × 2` codeword mix. -/
lemma buildPredChall_eq_unif {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ) (s : Fin n → F2) {v : Fin n → F2} {jStar : Fin n}
    (hv : v jStar = 1) :
    ((SPRMLPN n mVec dStar h_mask L_sum s).bind fun I =>
      ((FinDist.unifType (Fin n → F2)).prod
        (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map fun ⟨r, Rcol⟩ =>
          buildPredChall hn v jStar I (dot v s + 1) r Rcol) =
      DPRMLPNUnif n 1 mVec dStar h_mask := by
  let DStar := h_mask * dStar
  let i0 : Fin n := ⟨0, hn⟩
  let z : F2 := dot v s
  let ts : Fin n → F2 := tvPrimalEquiv hn hv s
  have hts0 : ts i0 = z := tvPrimalEquiv_zero hn hv s
  let UType := ∀ ι : Fin c, Fin n → STDColVec DStar (mVec ι)
  let RType := ∀ ι : Fin c, STDColVec DStar (mVec ι)
  have halg : ∀ (Ucol : UType) (Ecol : RType) (r : Fin n → F2) (Rcol : RType),
      buildPredChall hn v jStar
        (fun ι => (matOfCols (Ucol ι), (∑ i : Fin n, (s i) • (Ucol ι i)) + Ecol ι))
        (z + 1) r Rcol =
      (fun ι =>
        (matOfCols ((eMixAll hn mVec DStar v jStar ts z Ecol r (Ucol, Rcol)).1 ι),
         matOfCols (fun _ : Fin 1 =>
           (eMixAll hn mVec DStar v jStar ts z Ecol r (Ucol, Rcol)).2 ι))) := by
    intro Ucol Ecol r Rcol
    funext ι
    refine Prod.ext rfl ?_
    dsimp only [buildPredChall, eMixAll, eMixSingle]
    have hcols : colsOfMat (matOfCols (Ucol ι)) = Ucol ι := rfl
    rw [hcols]
    set uTilde := tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (Ucol ι)
    set uPrime : Fin n → STDColVec DStar (mVec ι) :=
      fun i => if i = i0 then uTilde i + Rcol ι else uTilde i
    congr 1; funext _
    have hpair : (∑ i : Fin n, (s i) • (Ucol ι i)) = ∑ i : Fin n, (ts i) • (uTilde i) :=
      (tv_pairing hn hv s (Ucol ι)).symm
    rw [hpair,
        ← Finset.add_sum_erase Finset.univ (fun i => (ts i) • (uTilde i)) (Finset.mem_univ i0),
        ← Finset.add_sum_erase Finset.univ (fun i => (r i) • (uPrime i)) (Finset.mem_univ i0)]
    have hu0 : uPrime i0 = uTilde i0 + Rcol ι := if_pos rfl
    have hrest_r : (∑ i ∈ Finset.univ.erase i0, (r i) • (uPrime i)) =
        ∑ i ∈ Finset.univ.erase i0, (r i) • (uTilde i) :=
      Finset.sum_congr rfl fun i hi => by
        have : uPrime i = uTilde i := if_neg (Finset.ne_of_mem_erase hi)
        rw [this]
    have hrest_comb :
        (∑ i ∈ Finset.univ.erase i0, (ts i) • (uTilde i)) +
        (∑ i ∈ Finset.univ.erase i0, (r i) • (uTilde i)) =
        ∑ i ∈ Finset.univ.erase i0, (ts i + r i) • (uTilde i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (add_smul (ts i) (r i) (uTilde i)).symm
    rw [hts0, hu0, hrest_r, smul_add]
    have h0_comb :
        z • uTilde i0 + (z + 1) • Rcol ι + ((r i0) • uTilde i0 + (r i0) • Rcol ι) =
        (z + r i0) • uTilde i0 + (z + r i0 + 1) • Rcol ι := by
      ext K
      exact h0_comb_f2_ident z (r i0) (uTilde i0 K) (Rcol ι K)
    calc
      (z • uTilde i0 + (∑ i ∈ Finset.univ.erase i0, (ts i) • uTilde i) + Ecol ι) +
          (z + 1) • Rcol ι + ((r i0) • uTilde i0 + (r i0) • Rcol ι +
          ∑ i ∈ Finset.univ.erase i0, (r i) • uTilde i)
        = (z • uTilde i0 + (z + 1) • Rcol ι + ((r i0) • uTilde i0 + (r i0) • Rcol ι)) +
          ((∑ i ∈ Finset.univ.erase i0, (ts i) • uTilde i) +
           (∑ i ∈ Finset.univ.erase i0, (r i) • uTilde i)) + Ecol ι := by abel
      _ = (z + r i0) • uTilde i0 + (z + r i0 + 1) • Rcol ι +
          ((∑ i ∈ Finset.univ.erase i0, (ts i + r i) • uTilde i) + Ecol ι) := by
            rw [h0_comb, hrest_comb]; abel
  rw [sprmlpn_eq_col]
  ext chall
  rw [← expect_ite_eq_pmf _ chall (fun _ => Classical.propDecidable _),
      ← expect_ite_eq_pmf _ chall (fun _ => Classical.propDecidable _),
      FinDist.expect_bind, FinDist.expect_map, expect_prod_swap]
  have hconst_Ecol : ∀ Ecol : RType,
      (FinDist.unifType UType).expect (fun Ucol =>
        (((FinDist.unifType (Fin n → F2)).prod (FinDist.unifType RType)).map fun ⟨r, Rcol⟩ =>
          buildPredChall hn v jStar
            (fun ι => (matOfCols (Ucol ι), (∑ i : Fin n, (s i) • (Ucol ι i)) + Ecol ι))
            (z + 1) r Rcol).expect
          (fun c' => @ite ℝ (c' = chall) (Classical.propDecidable _) 1 0)) =
      (DPRMLPNUnif n 1 mVec dStar h_mask).expect
        (fun c' => @ite ℝ (c' = chall) (Classical.propDecidable _) 1 0) := by
    intro Ecol
    let gMix : UType → (Fin n → F2) → RType → ℝ := fun Ucol r Rcol =>
      @ite ℝ ((fun ι =>
        (matOfCols ((eMixAll hn mVec DStar v jStar ts z Ecol r (Ucol, Rcol)).1 ι),
         matOfCols (fun _ : Fin 1 =>
           (eMixAll hn mVec DStar v jStar ts z Ecol r (Ucol, Rcol)).2 ι))) = chall)
        (Classical.propDecidable _) 1 0
    have hstep1 :
        (FinDist.unifType UType).expect (fun Ucol =>
          (((FinDist.unifType (Fin n → F2)).prod (FinDist.unifType RType)).map fun ⟨r, Rcol⟩ =>
            buildPredChall hn v jStar
              (fun ι => (matOfCols (Ucol ι), (∑ i : Fin n, (s i) • (Ucol ι i)) + Ecol ι))
              (z + 1) r Rcol).expect
            (fun c' => @ite ℝ (c' = chall) (Classical.propDecidable _) 1 0)) =
        (FinDist.unifType UType).expect (fun Ucol =>
          (FinDist.unifType (Fin n → F2)).expect (fun r =>
            (FinDist.unifType RType).expect (fun Rcol => gMix Ucol r Rcol))) := by
      refine FinDist.expect_congr _ fun Ucol _ => ?_
      rw [FinDist.expect_map, FinDist.expect_prod]
      refine FinDist.expect_congr _ fun r _ => FinDist.expect_congr _ fun Rcol _ => ?_
      dsimp only [gMix]
      have heq_alg := halg Ucol Ecol r Rcol
      by_cases h :
          (fun ι =>
            (matOfCols ((eMixAll hn mVec DStar v jStar ts z Ecol r (Ucol, Rcol)).1 ι),
             matOfCols (fun _ : Fin 1 =>
               (eMixAll hn mVec DStar v jStar ts z Ecol r (Ucol, Rcol)).2 ι))) = chall
      · rw [@if_pos _ _ (heq_alg.trans h), @if_pos _ _ h]
      · rw [@if_neg _ _ (fun h' => h (heq_alg.symm.trans h')), @if_neg _ _ h]
    have hswap_r :
        (FinDist.unifType UType).expect (fun Ucol =>
          (FinDist.unifType (Fin n → F2)).expect (fun r =>
            (FinDist.unifType RType).expect (fun Rcol => gMix Ucol r Rcol))) =
        (FinDist.unifType (Fin n → F2)).expect (fun r =>
          ((FinDist.unifType UType).prod (FinDist.unifType RType)).expect
            (fun ur => gMix ur.1 r ur.2)) := by
      rw [← FinDist.expect_prod (FinDist.unifType UType) (FinDist.unifType (Fin n → F2))
            (fun p => (FinDist.unifType RType).expect (fun Rcol => gMix p.1 p.2 Rcol)),
          expect_prod_swap]
      refine FinDist.expect_congr _ fun r _ => ?_
      exact (FinDist.expect_prod (FinDist.unifType UType) (FinDist.unifType RType)
        (fun ur => gMix ur.1 r ur.2)).symm
    have hconst_r : ∀ r : Fin n → F2,
        ((FinDist.unifType UType).prod (FinDist.unifType RType)).expect
          (fun ur => gMix ur.1 r ur.2) =
        (DPRMLPNUnif n 1 mVec dStar h_mask).expect
          (fun c' => @ite ℝ (c' = chall) (Classical.propDecidable _) 1 0) := by
      intro r
      let eCur := eMixAll hn mVec DStar v jStar ts z Ecol r
      rw [← unifType_prod]
      conv_rhs =>
        rw [dprmlpn1_unif_eq_col, FinDist.expect_map,
          ← FinDist.map_bijective_unifType eCur eCur.bijective,
          FinDist.expect_map]
    rw [hstep1, hswap_r, FinDist.expect_congr _ (fun r _ => hconst_r r), FinDist.expect_const]
  rw [FinDist.expect_congr _ (fun Ecol _ => hconst_Ecol Ecol), FinDist.expect_const]

/-- Canonical nonzero coordinate `jStar : Fin n` of a nonzero binary vector `v : Fin n → F2`. -/
lemma exists_coord_eq_one {n : ℕ} {v : Fin n → F2} (hv : v ≠ 0) :
    ∃ jStar : Fin n, v jStar = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  rcases f2_eq_zero_or_one (v j) with h0 | h1
  · exact (hj h0).elim
  · exact ⟨j, h1⟩

/-- Randomized predictor `Pred_σ(I, v)` from the proof of Theorem 4.4 (`hardness.tex`). -/
def prmPredDist {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ} {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    (σ : F2)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι))
    (v : Fin n → F2) : FinDist F2 :=
  if hv : v = 0 then
    FinDist.pure 0
  else
    let jStar : Fin n := Classical.choose (exists_coord_eq_one hv)
    (FinDist.unifType F2).bind fun b =>
      ((FinDist.unifType (Fin n → F2)).prod
        (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).bind fun pr =>
        let chall := buildPredChall hn v jStar I b pr.1 pr.2
        (FinDist.ber (D.acc chall) (D.acc_nonneg chall) (D.acc_le_one chall)).map fun dBit =>
          b + 1 + (σ + dBit)

/-- Acceptance probability of the sign-flipped distinguisher `Dist_σ(chall) = σ ⊕ Dist(chall)`. -/
def signedAcc {α : Type*} (D : FinDist.Distinguisher α) (σ : F2) (chall : α) : ℝ :=
  if σ = 0 then D.acc chall else 1 - D.acc chall

lemma exists_good_sign {α : Type*} (dReal dUnif : FinDist α) (D : FinDist.Distinguisher α) :
    ∃ σ : F2,
      FinDist.adv dReal dUnif D.acc ≤
        dReal.expect (signedAcc D σ) - dUnif.expect (signedAcc D σ) := by
  by_cases hpos : 0 ≤ dReal.expect D.acc - dUnif.expect D.acc
  · refine ⟨0, ?_⟩
    have hEq : signedAcc D 0 = D.acc := by funext x; simp [signedAcc]
    rw [hEq, FinDist.adv, abs_of_nonneg hpos]
  · refine ⟨1, ?_⟩
    push Not at hpos
    have hEq : signedAcc D 1 = fun x => (1 : ℝ) + (-1 : ℝ) * D.acc x := by
      funext x; simp [signedAcc]; ring
    rw [hEq, FinDist.expect_add, FinDist.expect_const, FinDist.expect_smul,
        FinDist.expect_add, FinDist.expect_const, FinDist.expect_smul,
        FinDist.adv, abs_of_neg hpos]
    linarith

lemma prmPredDist_prob_ge {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    {σ : F2} {ε : ℝ} (hε1 : ε ≤ 1)
    (hσ : ε ≤ (DPRMLPNReal n 1 mVec dStar h_mask L_sum).expect (signedAcc D σ) -
              (DPRMLPNUnif n 1 mVec dStar h_mask).expect (signedAcc D σ))
    (s v : Fin n → F2) :
    1 / 2 + ε / 2 ≤
      ((SPRMLPN n mVec dStar h_mask L_sum s).bind (fun I => prmPredDist hn D σ I v)).prob
        (fun out => out = dot v s) := by
  by_cases hv : v = 0
  · subst hv
    classical
    have hp : ∀ I, prmPredDist hn D σ I 0 = FinDist.pure 0 := fun _ => dif_pos rfl
    simp_rw [hp, bind_const]
    have hdot : dot (0 : Fin n → F2) s = 0 := dot_zero_left s
    rw [hdot]
    unfold FinDist.prob
    rw [FinDist.expect_pure, if_pos rfl]
    linarith
  · let jStar : Fin n := Classical.choose (exists_coord_eq_one hv)
    have hv_j : v jStar = 1 := Classical.choose_spec (exists_coord_eq_one hv)
    let z : F2 := dot v s
    have hf2_z0 : ∀ (u w : F2), (u + 1 + (w + 0) = u) ↔ (w = 1) := by decide
    have hf2_z1 : ∀ (u w : F2), (u + 1 + (w + 1) = u) ↔ (w = 0) := by decide
    have hf2_z10 : ∀ (u w : F2), ((u + 1) + 1 + (w + 0) = u) ↔ (w = 0) := by decide
    have hf2_z11 : ∀ (u w : F2), ((u + 1) + 1 + (w + 1) = u) ↔ (w = 1) := by decide
    have h10 : ((1 : F2) = 0) ↔ False := by decide
    have h01 : ((0 : F2) = 1) ↔ False := by decide
    have hcoin_z : ∀ chall,
        (FinDist.ber (D.acc chall) (D.acc_nonneg chall) (D.acc_le_one chall)).expect
          (fun dBit => if z + 1 + (σ + dBit) = z then (1 : ℝ) else 0) =
        signedAcc D σ chall := by
      intro chall
      rw [FinDist.expect_ber]
      simp only [hf2_z0, hf2_z1]
      rcases f2_eq_zero_or_one σ with rfl | rfl <;> simp [signedAcc, h10, h01]
    have hcoin_z1 : ∀ chall,
        (FinDist.ber (D.acc chall) (D.acc_nonneg chall) (D.acc_le_one chall)).expect
          (fun dBit => if (z + 1) + 1 + (σ + dBit) = z then (1 : ℝ) else 0) =
        1 - signedAcc D σ chall := by
      intro chall
      rw [FinDist.expect_ber]
      simp only [hf2_z10, hf2_z11]
      rcases f2_eq_zero_or_one σ with rfl | rfl <;> simp [signedAcc, h10, h01]
    have hpred_exp : ∀ I,
        (prmPredDist hn D σ I v).expect (fun out => if out = z then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) *
          (((FinDist.unifType (Fin n → F2)).prod
            (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map
            (fun pr => buildPredChall hn v jStar I z pr.1 pr.2)).expect (signedAcc D σ) +
        (1 / 2 : ℝ) *
          (((FinDist.unifType (Fin n → F2)).prod
            (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map
            (fun pr => buildPredChall hn v jStar I (z + 1) pr.1 pr.2)).expect
            (fun chall => 1 - signedAcc D σ chall) := by
      intro I
      have hp : prmPredDist hn D σ I v =
          (FinDist.unifType F2).bind fun b =>
            ((FinDist.unifType (Fin n → F2)).prod
              (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).bind fun pr =>
              let chall := buildPredChall hn v jStar I b pr.1 pr.2
              (FinDist.ber (D.acc chall) (D.acc_nonneg chall) (D.acc_le_one chall)).map fun dBit =>
                b + 1 + (σ + dBit) := dif_neg hv
      rw [hp, FinDist.expect_bind, FinDist.expect_fintype (FinDist.unifType F2)]
      have huniv_z : (Finset.univ : Finset F2) = {z, z + 1} := by
        rcases f2_eq_zero_or_one z with hz0 | hz1
        · rw [hz0]; decide
        · rw [hz1]; decide
      have hne_z : z ≠ z + 1 := by
        rcases f2_eq_zero_or_one z with hz0 | hz1 <;> [rw [hz0]; rw [hz1]] <;> decide
      have hcard_f2 : (Fintype.card F2 : ℝ) = 2 := by
        have h : Fintype.card F2 = 2 := by decide
        exact_mod_cast h
      rw [huniv_z, Finset.sum_pair hne_z, FinDist.pmf_unifType, FinDist.pmf_unifType, hcard_f2]
      simp only [FinDist.expect_bind, FinDist.expect_map]
      simp_rw [hcoin_z, hcoin_z1]
      ring
    unfold FinDist.prob
    rw [FinDist.expect_bind]
    have hite_eq : ∀ I,
        (prmPredDist hn D σ I v).expect
          (fun a => @ite ℝ ((fun out => out = dot v s) a) (Classical.propDecidable _) 1 0) =
        (prmPredDist hn D σ I v).expect (fun a => if a = z then (1 : ℝ) else 0) := by
      intro I; refine FinDist.expect_congr _ fun _ _ => ite_congr_iff Iff.rfl
    rw [FinDist.expect_congr _ (fun I _ => (hite_eq I).trans (hpred_exp I))]
    rw [FinDist.expect_add, FinDist.expect_smul, FinDist.expect_smul]
    have hReal_bind :
        (SPRMLPN n mVec dStar h_mask L_sum s).expect (fun I =>
          (((FinDist.unifType (Fin n → F2)).prod
            (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map
            (fun pr => buildPredChall hn v jStar I z pr.1 pr.2)).expect (signedAcc D σ)) =
        (DPRMLPNReal n 1 mVec dStar h_mask L_sum).expect (signedAcc D σ) := by
      rw [← FinDist.expect_bind]
      exact congrArg (fun d => d.expect (signedAcc D σ))
        (buildPredChall_eq_real hn mVec dStar h_mask L_sum s hv_j)
    have hUnif_bind :
        (SPRMLPN n mVec dStar h_mask L_sum s).expect (fun I =>
          (((FinDist.unifType (Fin n → F2)).prod
            (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map
            (fun pr => buildPredChall hn v jStar I (z + 1) pr.1 pr.2)).expect
            (fun chall => 1 - signedAcc D σ chall)) =
        1 - (DPRMLPNUnif n 1 mVec dStar h_mask).expect (signedAcc D σ) := by
      rw [← FinDist.expect_bind, buildPredChall_eq_unif hn mVec dStar h_mask L_sum s hv_j]
      have hrew : (fun chall => (1 : ℝ) - signedAcc D σ chall) =
          (fun chall => (1 : ℝ) + (-1 : ℝ) * signedAcc D σ chall) := by funext _; ring
      rw [hrew, FinDist.expect_add, FinDist.expect_const, FinDist.expect_smul]
      ring
    rw [hReal_bind, hUnif_bind]
    linarith

/-! ## Step 3: Good-Instance Markov Lemma -/

/-- Instance-conditional prediction accuracy `acc(I) = Pr_{v, pred}[Pred_σ(I, v) = ⟨v, s⟩]`. -/
def instPredAcc {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ} {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    (σ : F2) (s : Fin n → F2)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι)) : ℝ :=
  (FinDist.unifType (Fin n → F2)).expect fun v =>
    (prmPredDist hn D σ I v).prob (fun out => out = dot v s)

lemma prob_good_inst_ge {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ)
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    {σ : F2} {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hσ : ε ≤ (DPRMLPNReal n 1 mVec dStar h_mask L_sum).expect (signedAcc D σ) -
              (DPRMLPNUnif n 1 mVec dStar h_mask).expect (signedAcc D σ))
    (s : Fin n → F2) :
    ε / 2 ≤
      (SPRMLPN n mVec dStar h_mask L_sum s).prob
        (fun I => 1 / 2 + ε / 4 ≤ instPredAcc hn D σ s I) := by
  classical
  let dI := SPRMLPN n mVec dStar h_mask L_sum s
  let accI := instPredAcc hn D σ s
  have hmean : 1 / 2 + ε / 2 ≤ dI.expect accI := by
    have hswap :
        dI.expect accI =
          (FinDist.unifType (Fin n → F2)).expect (fun v =>
            (dI.bind (fun I => prmPredDist hn D σ I v)).prob (fun out => out = dot v s)) := by
      unfold accI instPredAcc FinDist.prob
      simp_rw [FinDist.expect_bind]
      rw [← FinDist.expect_prod dI (FinDist.unifType (Fin n → F2))
            (fun p => (prmPredDist hn D σ p.1 p.2).expect
              (fun a => @ite ℝ ((fun out => out = dot p.2 s) a) (Classical.propDecidable _) 1 0)),
          expect_prod_swap]
    rw [hswap]
    calc
      1 / 2 + ε / 2
        = (FinDist.unifType (Fin n → F2)).expect (fun _ => 1 / 2 + ε / 2) :=
            (FinDist.expect_const _ _).symm
      _ ≤ (FinDist.unifType (Fin n → F2)).expect (fun v =>
            (dI.bind (fun I => prmPredDist hn D σ I v)).prob (fun out => out = dot v s)) :=
            FinDist.expect_mono _ (fun v =>
              prmPredDist_prob_ge hn mVec dStar h_mask L_sum D hε1 hσ s v)
  have hle_one : ∀ I, accI I ≤ 1 := by
    intro I
    calc
      accI I ≤ (FinDist.unifType (Fin n → F2)).expect (fun _ => 1) :=
        FinDist.expect_mono _ (fun v => FinDist.prob_le_one _ _)
      _ = 1 := FinDist.expect_const _ 1
  have hpt : ∀ I,
      accI I ≤ (1 / 2 + ε / 4) +
        (1 / 2 : ℝ) * (if 1 / 2 + ε / 4 ≤ accI I then (1 : ℝ) else 0) := by
    intro I
    by_cases h : 1 / 2 + ε / 4 ≤ accI I
    · rw [if_pos h]; have := hle_one I; linarith
    · rw [if_neg h]; linarith
  have hexp_ub :
      dI.expect accI ≤ (1 / 2 + ε / 4) +
        (1 / 2 : ℝ) * dI.prob (fun I => 1 / 2 + ε / 4 ≤ accI I) := by
    calc
      dI.expect accI ≤ dI.expect (fun I => (1 / 2 + ε / 4) +
          (1 / 2 : ℝ) * (if 1 / 2 + ε / 4 ≤ accI I then (1 : ℝ) else 0)) :=
        FinDist.expect_mono dI hpt
      _ = (1 / 2 + ε / 4) + (1 / 2 : ℝ) * dI.prob (fun I => 1 / 2 + ε / 4 ≤ accI I) := by
        rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_smul, FinDist.prob]
  linarith

/-! ## Step 4: Pairwise-Independent Goldreich–Levin List Decoder -/

/-- Nonzero mask type `NZ t = 𝔽₂^t \ {0}` of size `2^t - 1`. -/
abbrev NZMask (t : ℕ) :=
  {α : Fin t → F2 // α ≠ 0}

lemma card_NZMask (t : ℕ) : Fintype.card (NZMask t) + 1 = 2 ^ t := by
  have h1 : Fintype.card (NZMask t) =
      ((Finset.univ : Finset (Fin t → F2)).erase 0).card := by
    rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin t → F2)).erase 0)]
    intro α; simp [Finset.mem_erase, and_comm]
  rw [h1]
  simpa [Fintype.card_pi] using Finset.card_erase_add_one (Finset.mem_univ (0 : Fin t → F2))

/-- Standard basis vector `e_j ∈ 𝔽₂^n`. -/
def stdBasisF2 {n : ℕ} (j : Fin n) : Fin n → F2 :=
  fun i => if i = j then 1 else 0

lemma dot_stdBasisF2 {n : ℕ} (j : Fin n) (s : Fin n → F2) :
    dot (stdBasisF2 j) s = s j := by
  unfold dot stdBasisF2
  simp

/-- Pairwise-independent query combination `∑_{r < t} α_r V_r ∈ 𝔽₂^n`. -/
def glQuery {t n : ℕ} (V : Fin t → Fin n → F2) (α : NZMask t) : Fin n → F2 :=
  fun i => ∑ r : Fin t, α.1 r * V r i

lemma dot_glQuery_add_basis {t n : ℕ} (V : Fin t → Fin n → F2) (α : NZMask t)
    (j : Fin n) (s : Fin n → F2) :
    dot (glQuery V α + stdBasisF2 j) s =
      dot α.1 (fun r => dot (V r) s) + s j := by
  rw [dot_add_left, dot_stdBasisF2]
  congr 1
  unfold dot glQuery
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

lemma glQuery_single_surjective {t n : ℕ} (α : NZMask t) :
    Function.Surjective (fun V : Fin t → Fin n → F2 => glQuery V α) := by
  intro w
  obtain ⟨r₀, hr₀⟩ := exists_coord_eq_one α.2
  refine ⟨fun r => if r = r₀ then w else 0, ?_⟩
  ext i
  unfold glQuery
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ
        (fun r => α.1 r * (if r = r₀ then w else 0) i) (Finset.mem_univ r₀)]
  rw [hr₀, one_mul, if_pos rfl]
  have hrest : (∑ r ∈ Finset.univ.erase r₀, α.1 r * (if r = r₀ then w else 0) i) = 0 :=
    Finset.sum_eq_zero fun r hr => by simp [Finset.ne_of_mem_erase hr]
  rw [hrest, add_zero]

lemma glQuery_single_unif {t n : ℕ} (α : NZMask t) (j : Fin n) :
    (FinDist.unifType (Fin t → Fin n → F2)).map (fun V => glQuery V α + stdBasisF2 j) =
      FinDist.unifType (Fin n → F2) := by
  let qHom : (Fin t → Fin n → F2) →+ (Fin n → F2) :=
    { toFun := fun V => glQuery V α
      map_zero' := by ext i; simp [glQuery]
      map_add' := fun V₁ V₂ => by
        ext i; simp [glQuery, mul_add, Finset.sum_add_distrib] }
  have h1 := FinDist.map_surjective_addHom_unifType qHom (glQuery_single_surjective α)
  let eShift : (Fin n → F2) ≃ (Fin n → F2) := Equiv.addRight (stdBasisF2 j)
  have h2 := FinDist.map_bijective_unifType eShift eShift.bijective
  have hcomp :
      (FinDist.unifType (Fin t → Fin n → F2)).map (fun V => glQuery V α + stdBasisF2 j) =
      ((FinDist.unifType (Fin t → Fin n → F2)).map qHom).map eShift := by
    rw [map_map]; rfl
  rw [hcomp, h1, h2]

lemma glQuery_pair_surjective {t n : ℕ} {α β : NZMask t} (hne : α ≠ β) :
    Function.Surjective (fun V : Fin t → Fin n → F2 => (glQuery V α, glQuery V β)) := by
  intro ⟨w₁, w₂⟩
  obtain ⟨r₀, hr₀⟩ := exists_coord_eq_one α.2
  have heval_two : ∀ {r₁ : Fin t} (hr10 : r₁ ≠ r₀) (u₀ u₁ : Fin n → F2) (γ : Fin t → F2),
      (fun i => ∑ r : Fin t, γ r * (if r = r₀ then u₀ else if r = r₁ then u₁ else 0) i) =
      (γ r₀) • u₀ + (γ r₁) • u₁ := by
    intro r₁ hr10 u₀ u₁ γ; ext i
    rw [← Finset.add_sum_erase Finset.univ
          (fun r => γ r * (if r = r₀ then u₀ else if r = r₁ then u₁ else 0) i)
          (Finset.mem_univ r₀),
        ← Finset.add_sum_erase (Finset.univ.erase r₀)
          (fun r => γ r * (if r = r₀ then u₀ else if r = r₁ then u₁ else 0) i)
          (Finset.mem_erase.mpr ⟨hr10, Finset.mem_univ r₁⟩)]
    have hzero : (∑ r ∈ (Finset.univ.erase r₀).erase r₁, γ r *
        (if r = r₀ then u₀ else if r = r₁ then u₁ else 0) i) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have h1 : r ≠ r₁ := (Finset.mem_erase.mp hr).1
        have h0 : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [h0, h1]
    rw [hzero, add_zero, if_pos rfl, if_neg hr10, if_pos rfl]
    rfl
  rcases f2_eq_zero_or_one (β.1 r₀) with hb0 | hb1
  · obtain ⟨r₁, hr₁⟩ := exists_coord_eq_one β.2
    have hr10 : r₁ ≠ r₀ := fun h => by rw [h, hb0] at hr₁; exact f2_one_ne_zero hr₁.symm
    refine ⟨fun r =>
      if r = r₀ then w₁ + (α.1 r₁) • w₂ else if r = r₁ then w₂ else 0, Prod.ext ?_ ?_⟩
    · unfold glQuery; dsimp only
      rw [heval_two hr10 (w₁ + (α.1 r₁) • w₂) w₂ α.1, hr₀, one_smul, module_f2_add_cancel_right]
    · unfold glQuery; dsimp only
      rw [heval_two hr10 (w₁ + (α.1 r₁) • w₂) w₂ β.1, hb0, hr₁, zero_smul, zero_add, one_smul]
  · have hdiff_ne : α.1 + β.1 ≠ 0 := by
      intro h0
      apply hne; apply Subtype.ext
      ext r
      have hr := congrFun h0 r
      dsimp at hr
      calc
        α.1 r = (α.1 r + β.1 r) + β.1 r := (module_f2_add_cancel_right _ _).symm
        _ = 0 + β.1 r := by rw [hr]
        _ = β.1 r := zero_add _
    obtain ⟨r₁, hr₁⟩ := exists_coord_eq_one hdiff_ne
    have hr10 : r₁ ≠ r₀ := by
      intro h; rw [h] at hr₁
      change α.1 r₀ + β.1 r₀ = 1 at hr₁
      rw [hr₀, hb1] at hr₁
      exact absurd hr₁ (by decide)
    rcases f2_eq_zero_or_one (α.1 r₁) with ha1_0 | ha1_1
    · have hb1_1 : β.1 r₁ = 1 := by
        change α.1 r₁ + β.1 r₁ = 1 at hr₁
        rw [ha1_0, zero_add] at hr₁; exact hr₁
      refine ⟨fun r => if r = r₀ then w₁ else if r = r₁ then w₁ + w₂ else 0,
        Prod.ext ?_ ?_⟩
      · unfold glQuery; dsimp only
        rw [heval_two hr10 w₁ (w₁ + w₂) α.1, hr₀, ha1_0, one_smul, zero_smul, add_zero]
      · unfold glQuery; dsimp only
        rw [heval_two hr10 w₁ (w₁ + w₂) β.1, hb1, hb1_1, one_smul, one_smul,
          add_comm w₁ (w₁ + w₂), add_comm w₁ w₂, module_f2_add_cancel_right]
    · have hb1_0 : β.1 r₁ = 0 := by
        change α.1 r₁ + β.1 r₁ = 1 at hr₁
        rw [ha1_1] at hr₁
        rcases f2_eq_zero_or_one (β.1 r₁) with h0 | h1
        · exact h0
        · rw [h1] at hr₁; exact absurd hr₁ (by decide)
      refine ⟨fun r => if r = r₀ then w₂ else if r = r₁ then w₂ + w₁ else 0,
        Prod.ext ?_ ?_⟩
      · unfold glQuery; dsimp only
        rw [heval_two hr10 w₂ (w₂ + w₁) α.1, hr₀, ha1_1, one_smul, one_smul,
          add_comm w₂ (w₂ + w₁), add_comm w₂ w₁, module_f2_add_cancel_right]
      · unfold glQuery; dsimp only
        rw [heval_two hr10 w₂ (w₂ + w₁) β.1, hb1, hb1_0, one_smul, zero_smul, add_zero]

lemma glQuery_pair_unif {t n : ℕ} {α β : NZMask t} (hne : α ≠ β) (j : Fin n) :
    (FinDist.unifType (Fin t → Fin n → F2)).map
      (fun V => (glQuery V α + stdBasisF2 j, glQuery V β + stdBasisF2 j)) =
      (FinDist.unifType (Fin n → F2)).prod (FinDist.unifType (Fin n → F2)) := by
  let qHom : (Fin t → Fin n → F2) →+ ((Fin n → F2) × (Fin n → F2)) :=
    { toFun := fun V => (glQuery V α, glQuery V β)
      map_zero' := by refine Prod.ext ?_ ?_ <;> (ext i; simp [glQuery])
      map_add' := fun V₁ V₂ => by
        refine Prod.ext ?_ ?_ <;> (ext i; simp [glQuery, mul_add, Finset.sum_add_distrib]) }
  have h1 := FinDist.map_surjective_addHom_unifType qHom (glQuery_pair_surjective hne)
  let eShift : ((Fin n → F2) × (Fin n → F2)) ≃ ((Fin n → F2) × (Fin n → F2)) :=
    Equiv.addRight (stdBasisF2 j, stdBasisF2 j)
  have h2 := FinDist.map_bijective_unifType eShift eShift.bijective
  have hcomp :
      (FinDist.unifType (Fin t → Fin n → F2)).map
        (fun V => (glQuery V α + stdBasisF2 j, glQuery V β + stdBasisF2 j)) =
      ((FinDist.unifType (Fin t → Fin n → F2)).map qHom).map eShift := by
    rw [map_map]; rfl
  rw [hcomp, h1, h2, unifType_prod]

/-- Majority candidate `cand(g) ∈ 𝔽₂^n` decoded from Goldreich–Levin oracle answers `ans` for
guess `g ∈ 𝔽₂^t`. -/
def glDecodeGuess {t n : ℕ} (ans : Fin n × NZMask t → F2) (g : Fin t → F2) : Fin n → F2 :=
  fun j =>
    let ones := (Finset.univ.filter (fun α : NZMask t => ans (j, α) + dot α.1 g = 1)).card
    if Fintype.card (NZMask t) < 2 * ones then 1 else 0

/-- If coordinate `j` of `glDecodeGuess ans (r ↦ ⟨V_r, s⟩)` differs from `s j`, then at most half
of the `2^t - 1` masks `α ∈ NZMask t` answered `⟨glQuery V α + e_j, s⟩` correctly. -/
lemma glDecodeGuess_err_bound {t n : ℕ} (V : Fin t → Fin n → F2)
    (ans : Fin n × NZMask t → F2) (s : Fin n → F2) (j : Fin n)
    (hwrong : glDecodeGuess ans (fun r => dot (V r) s) j ≠ s j) :
    (∑ α : NZMask t,
      (if ans (j, α) = dot (glQuery V α + stdBasisF2 j) s then (1 : ℝ) else 0)) ≤
      (Fintype.card (NZMask t) : ℝ) / 2 := by
  let gStar : Fin t → F2 := fun r => dot (V r) s
  let Good : Finset (NZMask t) :=
    Finset.univ.filter (fun α => ans (j, α) = dot (glQuery V α + stdBasisF2 j) s)
  let Ones : Finset (NZMask t) :=
    Finset.univ.filter (fun α => ans (j, α) + dot α.1 gStar = 1)
  have hsum_good :
      (∑ α : NZMask t,
        (if ans (j, α) = dot (glQuery V α + stdBasisF2 j) s then (1 : ℝ) else 0)) =
      (Good.card : ℝ) := by
    simp [Good, Finset.sum_boole]
  rw [hsum_good]
  unfold glDecodeGuess at hwrong
  change (if Fintype.card (NZMask t) < 2 * Ones.card then (1 : F2) else 0) ≠ s j at hwrong
  rcases f2_eq_zero_or_one (s j) with hs0 | hs1
  · rw [hs0] at hwrong
    have hlt : Fintype.card (NZMask t) < 2 * Ones.card := by
      by_contra hnot
      rw [if_neg hnot] at hwrong
      exact hwrong rfl
    have hpart : Good ∪ Ones = Finset.univ ∧ Disjoint Good Ones := by
      refine ⟨?_, ?_⟩
      · ext α
        simp only [Good, Ones, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rw [dot_glQuery_add_basis, hs0, add_zero]
        rcases f2_eq_zero_or_one (ans (j, α) + dot α.1 gStar) with h0 | h1
        · left
          calc
            ans (j, α) = (ans (j, α) + dot α.1 gStar) + dot α.1 gStar :=
              (module_f2_add_cancel_right _ _).symm
            _ = 0 + dot α.1 gStar := by rw [h0]
            _ = dot α.1 gStar := zero_add _
        · right; exact h1
      · rw [Finset.disjoint_left]
        intro α hG hO
        have h1 := (Finset.mem_filter.mp hG).2
        have h2 := (Finset.mem_filter.mp hO).2
        rw [dot_glQuery_add_basis, hs0, add_zero] at h1
        rw [h1, f2_add_self] at h2
        exact absurd h2 f2_one_ne_zero.symm
    have hcard_sum : Good.card + Ones.card = Fintype.card (NZMask t) := by
      rw [← Finset.card_union_of_disjoint hpart.2, hpart.1, Finset.card_univ]
    have hle_nat : 2 * Good.card ≤ Fintype.card (NZMask t) := by omega
    have hle_real : (2 : ℝ) * (Good.card : ℝ) ≤ (Fintype.card (NZMask t) : ℝ) := by
      exact_mod_cast hle_nat
    linarith
  · rw [hs1] at hwrong
    have hnot : ¬ Fintype.card (NZMask t) < 2 * Ones.card := by
      intro hlt
      rw [if_pos hlt] at hwrong
      exact hwrong rfl
    have hEq_set : Good = Ones := by
      ext α
      simp only [Good, Ones, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dot_glQuery_add_basis, hs1]
      rcases f2_eq_zero_or_one (ans (j, α)) with ha0 | ha1 <;>
        rcases f2_eq_zero_or_one (dot α.1 gStar) with hd0 | hd1 <;>
        [rw [ha0, hd0]; rw [ha0, hd1]; rw [ha1, hd0]; rw [ha1, hd1]] <;> decide
    rw [hEq_set]
    have hle_nat : 2 * Ones.card ≤ Fintype.card (NZMask t) := Nat.le_of_not_lt hnot
    have hle_real : (2 : ℝ) * (Ones.card : ℝ) ≤ (Fintype.card (NZMask t) : ℝ) := by
      exact_mod_cast hle_nat
    linarith

/-- Single-sign pairwise-independent Goldreich–Levin list decoder making `n (2^t - 1)` predictor
calls and returning a candidate `Finset (Fin n → F2)` of size at most `2^t`. -/
def glSingleDist {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ} {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    (t : ℕ) (σ : F2)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι)) :
    FinDist (Finset (Fin n → F2)) :=
  (FinDist.unifType (Fin t → Fin n → F2)).bind fun V =>
    (FinDist.piFintype fun q : Fin n × NZMask t =>
      prmPredDist hn D σ I (glQuery V q.2 + stdBasisF2 q.1)).map fun ans =>
      Finset.univ.image (glDecodeGuess ans)

/-- Pairwise-independent Goldreich–Levin success bound on any good instance `I` satisfying
`1/2 + ε / 4 ≤ instPredAcc I`: if `16 n / ε^2 ≤ 2^t - 1` (`1 ≤ 2^t - 1`), then `s` lies in
`glSingleDist` with probability at least `3/4`. -/
lemma glSingleDist_prob_ge_three_quarters {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ}
    {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    {t : ℕ} {σ : F2} {ε : ℝ} (hε0 : 0 < ε)
    (hK1 : 1 ≤ Fintype.card (NZMask t))
    (hK_ge : 16 * (n : ℝ) / ε ^ 2 ≤ (Fintype.card (NZMask t) : ℝ))
    (s : Fin n → F2)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι))
    (hgood : 1 / 2 + ε / 4 ≤ instPredAcc hn D σ s I) :
    3 / 4 ≤ (glSingleDist hn D t σ I).prob (fun L => s ∈ L) := by
  classical
  let K : ℕ := Fintype.card (NZMask t)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let dVA : FinDist ((Fin t → Fin n → F2) × (Fin n × NZMask t → F2)) :=
    (FinDist.unifType (Fin t → Fin n → F2)).bind fun V =>
      (FinDist.piFintype fun q : Fin n × NZMask t =>
        prmPredDist hn D σ I (glQuery V q.2 + stdBasisF2 q.1)).map fun ans => (V, ans)
  let μ : ℝ := instPredAcc hn D σ s I
  have hμ_le_one : μ ≤ 1 := by
    calc
      μ ≤ (FinDist.unifType (Fin n → F2)).expect (fun _ => 1) :=
        FinDist.expect_mono _ (fun _ => FinDist.prob_le_one _ _)
      _ = 1 := FinDist.expect_const _ 1
  -- Per-coordinate Chebyshev failure bound `≤ 1 / (4 n)`
  have hcoord_fail : ∀ j : Fin n,
      dVA.prob (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) j ≠ s j) ≤
        1 / (4 * (n : ℝ)) := by
    intro j
    let X : NZMask t → ((Fin t → Fin n → F2) × (Fin n × NZMask t → F2)) → ℝ :=
      fun α ⟨V, ans⟩ => if ans (j, α) = dot (glQuery V α + stdBasisF2 j) s then 1 else 0
    have hX_mean : ∀ α : NZMask t, dVA.expect (X α) = μ := by
      intro α
      unfold dVA
      rw [FinDist.expect_bind]
      have hinner : ∀ V : Fin t → Fin n → F2,
          ((FinDist.piFintype fun q : Fin n × NZMask t =>
            prmPredDist hn D σ I (glQuery V q.2 + stdBasisF2 q.1)).map
            (fun ans => (V, ans))).expect (X α) =
          (prmPredDist hn D σ I (glQuery V α + stdBasisF2 j)).prob
            (fun out => out = dot (glQuery V α + stdBasisF2 j) s) := by
        intro V
        rw [FinDist.expect_map]
        dsimp [X]
        rw [expect_piFintype_single _ (j, α)
          (fun out => if out = dot (glQuery V α + stdBasisF2 j) s then (1 : ℝ) else 0)]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun out _ => ?_
        by_cases h : out = dot (glQuery V α + stdBasisF2 j) s <;> simp [h]
      rw [FinDist.expect_congr _ (fun V _ => hinner V)]
      unfold μ instPredAcc
      rw [← glQuery_single_unif α j, FinDist.expect_map]
    have hX_pair : ∀ {α β : NZMask t}, α ≠ β →
        dVA.expect (fun ω => X α ω * X β ω) = μ ^ 2 := by
      intro α β hne
      unfold dVA
      rw [FinDist.expect_bind]
      have hq_ne : ((j, α) : Fin n × NZMask t) ≠ (j, β) :=
        fun h => hne (Prod.mk.inj h).2
      have hinner : ∀ V : Fin t → Fin n → F2,
          ((FinDist.piFintype fun q : Fin n × NZMask t =>
            prmPredDist hn D σ I (glQuery V q.2 + stdBasisF2 q.1)).map
            (fun ans => (V, ans))).expect (fun ω => X α ω * X β ω) =
          (prmPredDist hn D σ I (glQuery V α + stdBasisF2 j)).prob
            (fun out => out = dot (glQuery V α + stdBasisF2 j) s) *
          (prmPredDist hn D σ I (glQuery V β + stdBasisF2 j)).prob
            (fun out => out = dot (glQuery V β + stdBasisF2 j) s) := by
        intro V
        rw [FinDist.expect_map]
        dsimp [X]
        rw [expect_piFintype_pair _ hq_ne
          (fun out => if out = dot (glQuery V α + stdBasisF2 j) s then (1 : ℝ) else 0)
          (fun out => if out = dot (glQuery V β + stdBasisF2 j) s then (1 : ℝ) else 0)]
        unfold FinDist.prob
        congr 1
        · refine FinDist.expect_congr _ fun out _ => ?_
          by_cases h : out = dot (glQuery V α + stdBasisF2 j) s <;> simp [h]
        · refine FinDist.expect_congr _ fun out _ => ?_
          by_cases h : out = dot (glQuery V β + stdBasisF2 j) s <;> simp [h]
      rw [FinDist.expect_congr _ (fun V _ => hinner V)]
      let pFn : (Fin n → F2) → ℝ := fun v =>
        (prmPredDist hn D σ I v).prob (fun out => out = dot v s)
      change (FinDist.unifType (Fin t → Fin n → F2)).expect
          (fun V => pFn (glQuery V α + stdBasisF2 j) * pFn (glQuery V β + stdBasisF2 j)) = μ ^ 2
      have hpush := congrArg (fun d => d.expect (fun p : (Fin n → F2) × (Fin n → F2) =>
          pFn p.1 * pFn p.2)) (glQuery_pair_unif hne j)
      rw [FinDist.expect_map, FinDist.expect_prod] at hpush
      rw [hpush]
      have hsmul : ∀ v₁ : Fin n → F2,
          (FinDist.unifType (Fin n → F2)).expect (fun v₂ => pFn v₁ * pFn v₂) =
          pFn v₁ * μ := by
        intro v₁; rw [FinDist.expect_smul]; rfl
      rw [FinDist.expect_congr _ (fun v₁ _ => hsmul v₁)]
      have hmul_c : (fun v₁ : Fin n → F2 => pFn v₁ * μ) = (fun v₁ => μ * pFn v₁) := by
        funext v₁; ring
      rw [hmul_c, FinDist.expect_smul]
      change μ * μ = μ ^ 2
      ring
    have hX_var_term : ∀ α : NZMask t,
        dVA.expect (fun ω => (X α ω - μ) * (X α ω - μ)) = μ * (1 - μ) := by
      intro α
      have hsq : ∀ ω, (X α ω - μ) * (X α ω - μ) = (1 - 2 * μ) * X α ω + μ ^ 2 := by
        intro ⟨V, ans⟩
        dsimp [X]
        by_cases h : ans (j, α) = dot (glQuery V α + stdBasisF2 j) s <;> simp [h] <;> ring
      rw [FinDist.expect_congr _ (fun ω _ => hsq ω),
        FinDist.expect_add, FinDist.expect_smul, FinDist.expect_const, hX_mean α]
      ring
    have hX_cov_zero : ∀ {α β : NZMask t}, α ≠ β →
        dVA.expect (fun ω => (X α ω - μ) * (X β ω - μ)) = 0 := by
      intro α β hne
      have hexp : (fun ω => (X α ω - μ) * (X β ω - μ)) =
          (fun ω => X α ω * X β ω + ((-μ) * X α ω + ((-μ) * X β ω + μ ^ 2))) := by
        funext ω; ring
      rw [hexp, FinDist.expect_add, FinDist.expect_add, FinDist.expect_add,
        FinDist.expect_smul, FinDist.expect_smul, FinDist.expect_const,
        hX_pair hne, hX_mean α, hX_mean β]
      ring
    let S : ((Fin t → Fin n → F2) × (Fin n × NZMask t → F2)) → ℝ :=
      fun ω => ∑ α : NZMask t, X α ω
    have hvar :
        dVA.expect (fun ω => (S ω - (K : ℝ) * μ) ^ 2) ≤ (K : ℝ) / 4 := by
      have hdiff : ∀ ω, S ω - (K : ℝ) * μ = ∑ α : NZMask t, (X α ω - μ) := by
        intro ω
        simp [S, Finset.sum_sub_distrib, K]
      have hsq_sum : ∀ ω,
          (S ω - (K : ℝ) * μ) ^ 2 =
            ∑ α : NZMask t, ∑ β : NZMask t, (X α ω - μ) * (X β ω - μ) := by
        intro ω
        rw [hdiff ω, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
      rw [FinDist.expect_congr _ (fun ω _ => hsq_sum ω), FinDist.expect_finset_sum]
      have hrow_sum : ∀ α : NZMask t,
          dVA.expect (fun ω => ∑ β : NZMask t, (X α ω - μ) * (X β ω - μ)) = μ * (1 - μ) := by
        intro α
        rw [FinDist.expect_finset_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
        have herase : (∑ β ∈ Finset.univ.erase α,
            dVA.expect (fun ω => (X α ω - μ) * (X β ω - μ))) = 0 :=
          Finset.sum_eq_zero fun β hβ => hX_cov_zero (Finset.ne_of_mem_erase hβ).symm
        rw [herase, add_zero, hX_var_term α]
      rw [Finset.sum_congr rfl (fun α _ => hrow_sum α)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hμ_quarter : μ * (1 - μ) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (μ - 1 / 2)]
      change (K : ℝ) * (μ * (1 - μ)) ≤ (K : ℝ) / 4
      nlinarith
    have hthresh_pos : 0 < ((K : ℝ) * ε / 4) ^ 2 :=
      sq_pos_of_pos (by positivity)
    have himpl :
        dVA.prob (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) j ≠ s j) ≤
        dVA.prob (fun ω => ((K : ℝ) * ε / 4) ^ 2 ≤ (S ω - (K : ℝ) * μ) ^ 2) := by
      refine FinDist.prob_mono dVA ?_
      intro ⟨V, ans⟩ hwrong
      have hle_half : S (V, ans) ≤ (K : ℝ) / 2 := glDecodeGuess_err_bound V ans s j hwrong
      have hgap : (K : ℝ) * ε / 4 ≤ (K : ℝ) * μ - S (V, ans) := by
        have hKμ : (K : ℝ) * (1 / 2 + ε / 4) ≤ (K : ℝ) * μ :=
          mul_le_mul_of_nonneg_left hgood hK_pos.le
        linarith
      have hgap0 : 0 ≤ (K : ℝ) * ε / 4 := by positivity
      calc
        ((K : ℝ) * ε / 4) ^ 2 ≤ ((K : ℝ) * μ - S (V, ans)) ^ 2 :=
          pow_le_pow_left₀ hgap0 hgap 2
        _ = (S (V, ans) - (K : ℝ) * μ) ^ 2 := by ring
    refine himpl.trans ?_
    refine (FinDist.markov_ge dVA (fun ω => sq_nonneg _) hthresh_pos).trans ?_
    have hdiv1 :
        dVA.expect (fun ω => (S ω - (K : ℝ) * μ) ^ 2) / (((K : ℝ) * ε / 4) ^ 2) ≤
        ((K : ℝ) / 4) / (((K : ℝ) * ε / 4) ^ 2) :=
      div_le_div_of_nonneg_right hvar hthresh_pos.le
    refine hdiv1.trans ?_
    have hKε : 16 * (n : ℝ) ≤ (K : ℝ) * ε ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hε0)] at hK_ge
    have hsimp : ((K : ℝ) / 4) / (((K : ℝ) * ε / 4) ^ 2) = 4 / ((K : ℝ) * ε ^ 2) := by
      have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hεne : ε ≠ 0 := hε0.ne'
      field_simp [hKne, hεne]
    rw [hsimp]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) * ε ^ 2)
      (by positivity : (0 : ℝ) < 4 * (n : ℝ))]
    linarith
  -- Union bound across `j : Fin n`
  have hfail_all :
      dVA.prob (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) ≠ s) ≤ 1 / 4 := by
    calc
      dVA.prob (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) ≠ s)
        ≤ dVA.prob (fun ⟨V, ans⟩ =>
            ∃ j ∈ (Finset.univ : Finset (Fin n)),
              glDecodeGuess ans (fun r => dot (V r) s) j ≠ s j) := by
            refine FinDist.prob_mono dVA fun ⟨V, ans⟩ hne => ?_
            obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
            exact ⟨j, Finset.mem_univ j, hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)),
            dVA.prob (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) j ≠ s j) :=
            FinDist.prob_exists_finset_le dVA Finset.univ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 / (4 * (n : ℝ))) :=
            Finset.sum_le_sum (fun j _ => hcoord_fail j)
      _ = 1 / 4 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
            field_simp [hnne]
  have hsucc_dVA :
      3 / 4 ≤ dVA.prob (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) = s) := by
    have hcomp := FinDist.prob_compl dVA
      (fun ⟨V, ans⟩ => glDecodeGuess ans (fun r => dot (V r) s) = s)
    linarith
  have hmap_gl :
      glSingleDist hn D t σ I =
        dVA.map (fun ⟨_V, ans⟩ => Finset.univ.image (glDecodeGuess ans)) := by
    unfold glSingleDist dVA
    ext L
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    unfold FinDist.prob
    rw [FinDist.expect_bind, FinDist.expect_bind]
    refine FinDist.expect_congr _ fun V _ => ?_
    rw [FinDist.expect_map, FinDist.expect_map]
  rw [hmap_gl, FinDist.prob_map]
  refine hsucc_dVA.trans (FinDist.prob_mono dVA fun ⟨V, ans⟩ hEq => ?_)
  exact Finset.mem_image.mpr ⟨fun r => dot (V r) s, Finset.mem_univ _, hEq⟩

/-- Combined two-sign Goldreich–Levin list decoder `L₀ ∪ L₁`. -/
def glCombinedDist {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ} {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    (t : ℕ)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι)) :
    FinDist (Finset (Fin n → F2)) :=
  ((glSingleDist hn D t 0 I).prod (glSingleDist hn D t 1 I)).map (fun ⟨L₀, L₁⟩ => L₀ ∪ L₁)

lemma glCombinedDist_card_le {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ}
    {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    (t : ℕ)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι))
    {L : Finset (Fin n → F2)} (hL : L ∈ (glCombinedDist hn D t I).pmf.support) :
    L.card ≤ 2 * 2 ^ t := by
  classical
  have hsingle : ∀ (σ : F2) {L' : Finset (Fin n → F2)},
      L' ∈ (glSingleDist hn D t σ I).pmf.support → L'.card ≤ 2 ^ t := by
    intro σ L' hsupp
    have hpos : 0 < (glSingleDist hn D t σ I).pmf L' :=
      lt_of_le_of_ne ((glSingleDist hn D t σ I).nonneg L')
        (Ne.symm (Finsupp.mem_support_iff.mp hsupp))
    rw [← FinDist.prob_eq_pmf] at hpos
    by_contra hgt
    push Not at hgt
    have hzero : (glSingleDist hn D t σ I).prob (fun S => S = L') = 0 := by
      unfold glSingleDist FinDist.prob
      rw [FinDist.expect_bind]
      refine (FinDist.expect_congr _ fun V _ => ?_).trans (FinDist.expect_const _ 0)
      rw [FinDist.expect_map]
      refine (FinDist.expect_congr _ fun ans _ => ?_).trans (FinDist.expect_const _ 0)
      have hcard_img : (Finset.univ.image (glDecodeGuess ans)).card ≤ 2 ^ t := by
        calc
          (Finset.univ.image (glDecodeGuess ans)).card
            ≤ (Finset.univ : Finset (Fin t → F2)).card := Finset.card_image_le
          _ = 2 ^ t := by simp [Fintype.card_pi]
      have hne : Finset.univ.image (glDecodeGuess ans) ≠ L' :=
        fun h => by rw [h] at hcard_img; omega
      exact @if_neg _ _ hne _ _ _
    linarith
  have hpos : 0 < (glCombinedDist hn D t I).pmf L :=
    lt_of_le_of_ne ((glCombinedDist hn D t I).nonneg L)
      (Ne.symm (Finsupp.mem_support_iff.mp hL))
  unfold glCombinedDist at hpos
  rw [← FinDist.prob_eq_pmf, FinDist.prob_map] at hpos
  by_contra hgt
  push Not at hgt
  have hzero :
      ((glSingleDist hn D t 0 I).prod (glSingleDist hn D t 1 I)).prob
        (fun p => p.1 ∪ p.2 = L) = 0 := by
    unfold FinDist.prob
    rw [FinDist.expect_prod]
    refine (FinDist.expect_congr _ fun L₀ hL₀ => ?_).trans (FinDist.expect_const _ 0)
    refine (FinDist.expect_congr _ fun L₁ hL₁ => ?_).trans (FinDist.expect_const _ 0)
    have hc0 := hsingle 0 hL₀
    have hc1 := hsingle 1 hL₁
    have hcu : (L₀ ∪ L₁).card ≤ 2 * 2 ^ t := by
      calc
        (L₀ ∪ L₁).card ≤ L₀.card + L₁.card := Finset.card_union_le L₀ L₁
        _ ≤ 2 * 2 ^ t := by omega
    have hne : L₀ ∪ L₁ ≠ L := fun h => by rw [h] at hcu; omega
    exact @if_neg _ _ hne _ _ _
  linarith

lemma glCombinedDist_prob_ge {n : ℕ} (hn : 1 ≤ n) {c : ℕ} {mVec : Fin c → ℕ}
    {dStar h_mask : ℕ}
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    {t : ℕ} {σ : F2} {ε : ℝ} (hε0 : 0 < ε)
    (hK1 : 1 ≤ Fintype.card (NZMask t))
    (hK_ge : 16 * (n : ℝ) / ε ^ 2 ≤ (Fintype.card (NZMask t) : ℝ))
    (s : Fin n → F2)
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι))
    (hgood : 1 / 2 + ε / 4 ≤ instPredAcc hn D σ s I) :
    3 / 4 ≤ (glCombinedDist hn D t I).prob (fun L => s ∈ L) := by
  unfold glCombinedDist
  rw [FinDist.prob_map]
  rcases f2_eq_zero_or_one σ with rfl | rfl
  · have hproj :
        glSingleDist hn D t 0 I =
          ((glSingleDist hn D t 0 I).prod (glSingleDist hn D t 1 I)).map Prod.fst :=
      (map_fst_prod _ _).symm
    have h0 := glSingleDist_prob_ge_three_quarters hn D hε0 hK1 hK_ge s I hgood
    rw [hproj, FinDist.prob_map] at h0
    exact h0.trans (FinDist.prob_mono _ fun ⟨L₀, _L₁⟩ h => Finset.mem_union_left _ h)
  · have hproj2 :
        ((glSingleDist hn D t 0 I).prod (glSingleDist hn D t 1 I)).map Prod.snd =
          glSingleDist hn D t 1 I := map_snd_prod _ _
    have h1 := glSingleDist_prob_ge_three_quarters hn D hε0 hK1 hK_ge s I hgood
    rw [← hproj2, FinDist.prob_map] at h1
    exact h1.trans (FinDist.prob_mono _ fun ⟨_L₀, L₁⟩ h => Finset.mem_union_right _ h)

/-! ## Step 5: Hamming-Ball Verification and Full Search-to-Decision Theorem (Theorem 4.4) -/

/-- Goldreich–Levin subspace dimension `t(n, ε) = ⌈log₂(⌈16 n / ε²⌉ + 2)⌉`. -/
def glDim (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 (Nat.ceil (16 * (n : ℝ) / ε ^ 2) + 2)

lemma glDim_bounds {n : ℕ} (_hn : 1 ≤ n) {ε : ℝ} (_hε0 : 0 < ε) :
    let t := glDim n ε
    1 ≤ Fintype.card (NZMask t) ∧
    16 * (n : ℝ) / ε ^ 2 ≤ (Fintype.card (NZMask t) : ℝ) ∧
    2 * n * Fintype.card (NZMask t) ≤ 8 * n * (Nat.ceil (16 * (n : ℝ) / ε ^ 2) + 1) := by
  dsimp
  set C := Nat.ceil (16 * (n : ℝ) / ε ^ 2)
  set t := glDim n ε
  have hle_pow : C + 2 ≤ 2 ^ t := Nat.le_pow_clog (by norm_num : 1 < 2) (C + 2)
  have hcard := card_NZMask t
  have hK_ge_nat : C + 1 ≤ Fintype.card (NZMask t) := by omega
  have h1 : 1 ≤ Fintype.card (NZMask t) := by omega
  have h2 : 16 * (n : ℝ) / ε ^ 2 ≤ (Fintype.card (NZMask t) : ℝ) := by
    calc
      16 * (n : ℝ) / ε ^ 2 ≤ (C : ℝ) := Nat.le_ceil _
      _ ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C
      _ ≤ (Fintype.card (NZMask t) : ℝ) := by exact_mod_cast hK_ge_nat
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    rw [h0] at hle_pow; norm_num at hle_pow; omega
  have hpow_ub : 2 ^ t ≤ 2 * (C + 1) + 2 := by
    have hprev : 2 ^ (t - 1) < C + 2 := by
      by_contra hnot
      have hle : t ≤ t - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (Nat.le_of_not_lt hnot)
      omega
    have hsplit : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ, mul_comm]
    omega
  have h3 : 2 * n * Fintype.card (NZMask t) ≤ 8 * n * (C + 1) := by
    have hK_ub : Fintype.card (NZMask t) ≤ 4 * (C + 1) := by omega
    calc
      2 * n * Fintype.card (NZMask t) ≤ 2 * n * (4 * (C + 1)) :=
        Nat.mul_le_mul_left (2 * n) hK_ub
      _ = 8 * n * (C + 1) := by ring
  exact ⟨h1, h2, h3⟩

/-- Number of Hamming-ball verification points `N_chk = ⌈16 n / (1 - 2p)²⌉`. -/
def prmCheckCount (n h_mask L_sum : ℕ) : ℕ :=
  Nat.ceil ((16 / (1 - 2 * ermRate h_mask L_sum) ^ 2) * (n : ℝ))

/-- Canonical subset selection `sel : Fin N_chk ↪ {J ⊆ Fin m₀ // |J| ≤ d*}` when
`N_chk ≤ rmDim d* m₀`. -/
def prmCheckSel {dStar m₀ N_chk : ℕ} (hN : N_chk ≤ rmDim dStar m₀) :
    Fin N_chk ↪ {J : Finset (Fin m₀) // J.card ≤ dStar} :=
  (Fin.castLEEmb (hN.trans (card_monomLe dStar m₀).symm.le)).trans
    (Fintype.equivFin {J : Finset (Fin m₀) // J.card ≤ dStar}).symm.toEmbedding

/-- Residual Hamming weight `w_S(s')` of a candidate secret `s' ∈ 𝔽₂^n` evaluated on the first
table's `N_chk` Hamming-ball points `xPt r = indVec (sel r)`. -/
def prmResidualWt {n c : ℕ} (hc : 1 ≤ c) {mVec : Fin c → ℕ} {dStar h_mask N_chk : ℕ}
    (sel : Fin N_chk ↪ {J : Finset (Fin (mVec ⟨0, hc⟩)) // J.card ≤ dStar})
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι))
    (s' : Fin n → F2) : ℕ :=
  let ι₀ : Fin c := ⟨0, hc⟩
  let DStar := h_mask * dStar
  let U₀ := fun i : Fin n => (rmCoeffEquiv DStar (mVec ι₀)).symm (colsOfMat (I ι₀).1 i)
  let Y₀ := (rmCoeffEquiv DStar (mVec ι₀)).symm (I ι₀).2
  wt (fun r : Fin N_chk =>
    Y₀.1.eval (indVec (sel r).1) + ∑ i : Fin n, s' i * (U₀ i).1.eval (indVec (sel r).1))

/-- Full worst-case search-to-decision learner `Learn(I)` from Theorem 4.4 (`hardness.tex`):
runs two-sign pairwise-independent Goldreich–Levin `glCombinedDist` and outputs a candidate from
the list passing the Hamming-ball threshold `w_S(s') < ((1 + 2p) / 4) N_chk`. -/
def prmLearn (n : ℕ) (hn : 2 ≤ n) {c : ℕ} (hc : 1 ≤ c) (mVec : Fin c → ℕ)
    (dStar : ℕ) (h_mask L_sum : ℕ) (ε : ℝ)
    (hM1 : (16 / (1 - 2 * ermRate h_mask L_sum) ^ 2) * (n : ℝ) ≤
      (rmDim dStar (mVec ⟨0, hc⟩) : ℝ))
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    (I : ∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι)) :
    FinDist (Fin n → F2) :=
  let p := ermRate h_mask L_sum
  let N_chk := prmCheckCount n h_mask L_sum
  let sel := prmCheckSel (Nat.ceil_le.mpr hM1)
  (glCombinedDist (by omega : 1 ≤ n) D (glDim n ε) I).map fun L =>
    let valid := L.filter (fun s' =>
      (prmResidualWt hc sel I s' : ℝ) < ((1 + 2 * p) / 4) * (N_chk : ℝ))
    if h : valid.Nonempty then Classical.choose h else 0

/-- **Theorem 4.4 (Worst-Case Search to Average-Case Decision Reduction for PRM-LPN,
`thm:search-to-decision`).**
Let `n ≥ 2`, `c, d*, L_sum ≥ 1`, `h_mask ≥ 2`, and `m_ι ≥ D* = h_mask · d*`, with
`M(d*, m_1) ≥ (16 / (1 - 2p)²) n`. Any distinguisher `D` for single-column average-case
`DPRMLPN_{n, 1}` with advantage `ε ∈ (0, 1]` yields an explicit randomized learner `prmLearn`
making `2 n (2^{t(n, ε)} - 1) = O(n² / ε²)` distinguisher queries, producing a candidate list of
size `≤ 2 · 2^{t(n, ε)} = O(n / ε²)`, evaluating `N_chk = ⌈16 n / (1 - 2p)²⌉ ≤ M(d*, m_1)`
Hamming-ball check points, and recovering *every* fixed worst-case secret `s ∈ 𝔽₂^n` from a
single `SPRMLPN` instance with probability at least `(3/8) ε - 2^{-n}`. -/
theorem thm_search_to_decision
    (n : ℕ) (hn : 2 ≤ n) {c : ℕ} (hc : 1 ≤ c) (mVec : Fin c → ℕ)
    (dStar : ℕ) (hd : 1 ≤ dStar) (h_mask : ℕ) (hh : 2 ≤ h_mask)
    (L_sum : ℕ) (_hL : 1 ≤ L_sum)
    (_hm : ∀ ι : Fin c, h_mask * dStar ≤ mVec ι)
    (hM1 : (16 / (1 - 2 * ermRate h_mask L_sum) ^ 2) * (n : ℝ) ≤
      (rmDim dStar (mVec ⟨0, hc⟩) : ℝ))
    (D : FinDist.Distinguisher (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hadv : ε ≤ FinDist.adv
      (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
      (DPRMLPNUnif n 1 mVec dStar h_mask) D.acc) :
    let t := glDim n ε
    let N_chk := prmCheckCount n h_mask L_sum
    (2 * n * Fintype.card (NZMask t) ≤ 8 * n * (Nat.ceil (16 * (n : ℝ) / ε ^ 2) + 1)) ∧
    (N_chk ≤ rmDim dStar (mVec ⟨0, hc⟩)) ∧
    (∀ I L, L ∈ (glCombinedDist (by omega : 1 ≤ n) D t I).pmf.support → L.card ≤ 2 * 2 ^ t) ∧
    (∀ s : Fin n → F2,
      (3 / 8 : ℝ) * ε - ((2 : ℝ) ^ n)⁻¹ ≤
        ((SPRMLPN n mVec dStar h_mask L_sum s).bind
          (prmLearn n hn hc mVec dStar h_mask L_sum ε hM1 D)).prob
          (fun sHat => sHat = s)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hK1, hK_ge, hq_bound⟩ := glDim_bounds hn1 hε0
  refine ⟨hq_bound, Nat.ceil_le.mpr hM1,
    fun I L hL => glCombinedDist_card_le hn1 D (glDim n ε) I hL, ?_⟩
  intro s
  obtain ⟨σStar, hσ_adv⟩ := exists_good_sign
    (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
    (DPRMLPNUnif n 1 mVec dStar h_mask) D
  have hσ : ε ≤
      (DPRMLPNReal n 1 mVec dStar h_mask L_sum).expect (signedAcc D σStar) -
      (DPRMLPNUnif n 1 mVec dStar h_mask).expect (signedAcc D σStar) :=
    hadv.trans hσ_adv
  let p := ermRate h_mask L_sum
  let N_chk := prmCheckCount n h_mask L_sum
  let sel := prmCheckSel (Nat.ceil_le.mpr hM1)
  let dJoint := (SPRMLPN n mVec dStar h_mask L_sum s).bind fun I =>
    (glCombinedDist hn1 D (glDim n ε) I).map fun L => (I, L)
  -- Event A: `s ∈ L` has probability `≥ (3/8) ε`.
  have hprob_in_list : (3 / 8 : ℝ) * ε ≤ dJoint.prob (fun ⟨_I, L⟩ => s ∈ L) := by
    unfold dJoint FinDist.prob
    have hpt : ∀ I,
        (3 / 4 : ℝ) * (if 1 / 2 + ε / 4 ≤ instPredAcc hn1 D σStar s I then (1 : ℝ) else 0) ≤
        ((glCombinedDist hn1 D (glDim n ε) I).map (fun L => (I, L))).expect
          (fun p_IL => if s ∈ p_IL.2 then (1 : ℝ) else 0) := by
      intro I
      rw [FinDist.expect_map]
      dsimp only
      by_cases hg : 1 / 2 + ε / 4 ≤ instPredAcc hn1 D σStar s I
      · rw [if_pos hg, mul_one]
        have h34 := glCombinedDist_prob_ge hn1 D hε0 hK1 hK_ge s I hg
        unfold FinDist.prob at h34
        refine h34.trans (le_of_eq (FinDist.expect_congr _ fun L _ => ?_))
        by_cases h : s ∈ L <;> simp [h]
      · rw [if_neg hg, mul_zero]
        exact FinDist.expect_nonneg _ (fun L => by by_cases h : s ∈ L <;> simp [h])
    have hmono := FinDist.expect_mono (SPRMLPN n mVec dStar h_mask L_sum s) hpt
    rw [FinDist.expect_smul] at hmono
    have hgoodI := prob_good_inst_ge hn1 mVec dStar h_mask L_sum D hε0 hε1 hσ s
    unfold FinDist.prob at hgoodI
    have hgood_align :
        (SPRMLPN n mVec dStar h_mask L_sum s).expect
          (fun a => @ite ℝ ((fun I => 1 / 2 + ε / 4 ≤ instPredAcc hn1 D σStar s I) a)
            (Classical.propDecidable _) 1 0) =
        (SPRMLPN n mVec dStar h_mask L_sum s).expect
          (fun I => if 1 / 2 + ε / 4 ≤ instPredAcc hn1 D σStar s I then (1 : ℝ) else 0) :=
      FinDist.expect_congr _ fun _ _ => ite_congr_iff Iff.rfl
    rw [hgood_align] at hgoodI
    have hite_align :
        ((SPRMLPN n mVec dStar h_mask L_sum s).bind fun I =>
          (glCombinedDist hn1 D (glDim n ε) I).map fun L => (I, L)).expect
          (fun a => @ite ℝ ((fun ⟨_I, L⟩ => s ∈ L) a) (Classical.propDecidable _) 1 0) =
        (SPRMLPN n mVec dStar h_mask L_sum s).expect (fun I =>
          ((glCombinedDist hn1 D (glDim n ε) I).map (fun L => (I, L))).expect
            (fun p_IL => if s ∈ p_IL.2 then (1 : ℝ) else 0)) := by
      rw [FinDist.expect_bind]
      refine FinDist.expect_congr _ fun I _ => FinDist.expect_congr _ fun a _ => ?_
      rcases a with ⟨_, _⟩
      exact ite_congr_iff Iff.rfl
    rw [hite_align]
    nlinarith
  -- Event B: Hamming-ball statistical injectivity failure `≤ 2^{-n}` by Lemma 4.3(3).
  let BadCheck : (∀ ι : Fin c,
      CoeffMat (h_mask * dStar) (mVec ι) n × STDColVec (h_mask * dStar) (mVec ι)) → Prop :=
    fun I =>
      ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤ (prmResidualWt hc sel I s : ℝ) ∨
      ∃ s' : Fin n → F2, s' ≠ s ∧
        (prmResidualWt hc sel I s' : ℝ) ≤ ((1 + 2 * p) / 4) * (N_chk : ℝ)
  have hprob_bad :
      dJoint.prob (fun ⟨I, _L⟩ => BadCheck I) ≤ ((2 : ℝ) ^ n)⁻¹ := by
    have hmarg : dJoint.prob (fun ⟨I, _L⟩ => BadCheck I) =
        (SPRMLPN n mVec dStar h_mask L_sum s).prob BadCheck := by
      have hd1 : dJoint.map Prod.fst = SPRMLPN n mVec dStar h_mask L_sum s := by
        unfold dJoint
        ext I₀
        rw [← expect_ite_eq_pmf _ I₀ (fun _ => Classical.propDecidable _),
            ← expect_ite_eq_pmf _ I₀ (fun _ => Classical.propDecidable _),
            FinDist.expect_map, FinDist.expect_bind]
        refine FinDist.expect_congr _ fun I _ => ?_
        rw [FinDist.expect_map]
        refine (FinDist.expect_congr _ fun _ _ => ?_).trans (FinDist.expect_const _ _)
        exact ite_congr_iff Iff.rfl
      rw [← hd1, FinDist.prob_map]
    rw [hmarg]
    let ι₀ : Fin c := ⟨0, hc⟩
    let DStar := h_mask * dStar
    let F_tbl := fun ι : Fin c =>
      (FinDist.unifType (Fin n → RM (h_mask * dStar) (mVec ι))).bind fun U =>
        (ERM dStar (mVec ι) h_mask L_sum).map fun E =>
          (coeffMatrix U, fun I => (coeffMatrix U).mulVec s I + E.1.coeff I.1)
    let dTbl₀ := F_tbl ι₀
    have hproj₀ :
        (SPRMLPN n mVec dStar h_mask L_sum s).map (fun I => I ι₀) = dTbl₀ :=
      FinDist.map_eval_piFintype F_tbl ι₀
    have hbad_tbl₀ :
        (SPRMLPN n mVec dStar h_mask L_sum s).prob BadCheck =
        ((FinDist.unifType (Fin n → RM DStar (mVec ι₀))).prod
          (ERM dStar (mVec ι₀) h_mask L_sum)).prob
          (fun ⟨U, E⟩ =>
            let xPt := fun r : Fin N_chk => embedLastVec le_rfl (indVec (sel r).1)
            let Yev := fun r : Fin N_chk =>
              (∑ i : Fin n, s i * (U i).1.eval (xPt r)) + E.1.eval (xPt r)
            let wS := fun s' : Fin n → F2 =>
              wt (fun r : Fin N_chk => Yev r + ∑ i : Fin n, s' i * (U i).1.eval (xPt r))
            ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤ (wS s : ℝ) ∨
            ∃ s' : Fin n → F2, s' ≠ s ∧ (wS s' : ℝ) ≤ ((1 + 2 * p) / 4) * (N_chk : ℝ)) := by
      have hembed_id : ∀ v : Fin (mVec ι₀) → F2, embedLastVec le_rfl v = v := by
        intro v; ext j; simp [embedLastVec]
      have hw_eq : ∀ (U : Fin n → RM DStar (mVec ι₀)) (E : RM DStar (mVec ι₀))
          (s' : Fin n → F2)
          (I : ∀ ι : Fin c, CoeffMat DStar (mVec ι) n × STDColVec DStar (mVec ι)),
          I ι₀ = (coeffMatrix U, fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1) →
          prmResidualWt hc sel I s' =
            wt (fun r : Fin N_chk =>
              ((∑ i : Fin n, s i * (U i).1.eval (embedLastVec le_rfl (indVec (sel r).1))) +
               E.1.eval (embedLastVec le_rfl (indVec (sel r).1))) +
              ∑ i : Fin n, s' i * (U i).1.eval (embedLastVec le_rfl (indVec (sel r).1))) := by
        intro U E s' I hI₀
        unfold prmResidualWt
        dsimp only
        have hI1 : (I ι₀).1 = coeffMatrix U := congrArg Prod.fst hI₀
        have hI2 : (I ι₀).2 = fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1 :=
          congrArg Prod.snd hI₀
        rw [hI1, hI2]
        have hU_rec : ∀ i : Fin n,
            (rmCoeffEquiv DStar (mVec ι₀)).symm (colsOfMat (coeffMatrix U) i) = U i :=
          fun i => (rmCoeffEquiv DStar (mVec ι₀)).symm_apply_apply (U i)
        let linY : RM DStar (mVec ι₀) :=
          ⟨(∑ i : Fin n, s i • (U i).1) + E.1,
            BoolPoly.isDegLe_add
              (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
        have hY_rec :
            (rmCoeffEquiv DStar (mVec ι₀)).symm
              (fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1) = linY := by
          apply (rmCoeffEquiv DStar (mVec ι₀)).injective
          rw [(rmCoeffEquiv DStar (mVec ι₀)).apply_symm_apply]
          ext K
          simp [rmCoeffEquiv, linY, coeffMatrix, Matrix.mulVec, dotProduct, mul_comm]
        rw [hY_rec]
        congr 1; funext r
        rw [hembed_id]
        have hsum_u :
            (∑ i : Fin n, s' i *
              ((rmCoeffEquiv DStar (mVec ι₀)).symm (colsOfMat (coeffMatrix U) i)).1.eval
                (indVec (sel r).1)) =
            (∑ i : Fin n, s' i * (U i).1.eval (indVec (sel r).1)) :=
          Finset.sum_congr rfl fun i _ => by rw [hU_rec i]
        rw [hsum_u]
        simp [linY, BoolPoly.eval_add, BoolPoly.eval_finset_sum]
      let Bad₀ : (CoeffMat DStar (mVec ι₀) n × STDColVec DStar (mVec ι₀)) → Prop :=
        fun inst₀ =>
          let U₀ := fun i : Fin n => (rmCoeffEquiv DStar (mVec ι₀)).symm (colsOfMat inst₀.1 i)
          let Y₀ := (rmCoeffEquiv DStar (mVec ι₀)).symm inst₀.2
          let w₀ := fun s' : Fin n → F2 =>
            wt (fun r : Fin N_chk =>
              Y₀.1.eval (indVec (sel r).1) + ∑ i : Fin n, s' i * (U₀ i).1.eval (indVec (sel r).1))
          ((1 + 2 * p) / 4) * (N_chk : ℝ) ≤ (w₀ s : ℝ) ∨
          ∃ s' : Fin n → F2, s' ≠ s ∧ (w₀ s' : ℝ) ≤ ((1 + 2 * p) / 4) * (N_chk : ℝ)
      have h1 : (SPRMLPN n mVec dStar h_mask L_sum s).prob BadCheck = dTbl₀.prob Bad₀ := by
        rw [← hproj₀, FinDist.prob_map]; rfl
      rw [h1]
      unfold dTbl₀ FinDist.prob
      rw [FinDist.expect_bind, FinDist.expect_prod]
      refine FinDist.expect_congr _ fun U _ => ?_
      rw [FinDist.expect_map]
      refine FinDist.expect_congr _ fun E _ => ?_
      let fakeI : ∀ ι : Fin c, CoeffMat DStar (mVec ι) n × STDColVec DStar (mVec ι) :=
        fun ι =>
          if hι : ι = ι₀ then
            hι ▸ (coeffMatrix U, fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1)
          else 0
      have hfake : fakeI ι₀ =
          (coeffMatrix U, fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1) := dif_pos rfl
      have hiff :
          Bad₀ (coeffMatrix U, fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1) ↔
          (((1 + 2 * p) / 4) * (N_chk : ℝ) ≤
              (wt (fun r : Fin N_chk =>
                ((∑ i : Fin n, s i * (U i).1.eval (embedLastVec le_rfl (indVec (sel r).1))) +
                 E.1.eval (embedLastVec le_rfl (indVec (sel r).1))) +
                ∑ i : Fin n, s i * (U i).1.eval (embedLastVec le_rfl (indVec (sel r).1))) : ℝ) ∨
           ∃ s' : Fin n → F2, s' ≠ s ∧
              (wt (fun r : Fin N_chk =>
                ((∑ i : Fin n, s i * (U i).1.eval (embedLastVec le_rfl (indVec (sel r).1))) +
                 E.1.eval (embedLastVec le_rfl (indVec (sel r).1))) +
                ∑ i : Fin n, s' i * (U i).1.eval (embedLastVec le_rfl (indVec (sel r).1))) : ℝ) ≤
              ((1 + 2 * p) / 4) * (N_chk : ℝ)) := by
        change BadCheck fakeI ↔ _
        unfold BadCheck
        simp_rw [hw_eq U E _ fakeI hfake]
      by_cases hb : Bad₀ (coeffMatrix U, fun K => (coeffMatrix U).mulVec s K + E.1.coeff K.1)
      · rw [@if_pos _ _ hb, @if_pos _ _ (hiff.mp hb)]
      · rw [@if_neg _ _ hb, @if_neg _ _ (mt hiff.mpr hb)]
    rw [hbad_tbl₀]
    have htri := (lem_triangular_lattice (n := n) (L_sum := L_sum) hd
      (le_rfl : mVec ι₀ ≤ mVec ι₀) hh).2.2 s sel
    refine htri.trans ?_
    have hp_lt : p < 1 / 2 := ermRate_lt_half hh L_sum
    have h12p_pos : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_pos (by linarith)
    have hN_ge : (16 / (1 - 2 * p) ^ 2) * (n : ℝ) ≤ (N_chk : ℝ) := Nat.le_ceil _
    have hexp_le : -(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8 ≤ -2 * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_ge (by positivity : (0 : ℝ) ≤ (1 - 2 * p) ^ 2 / 8)
      have hbase_ne : 1 - 2 * p ≠ 0 := by linarith
      have hsimp : ((1 - 2 * p) ^ 2 / 8) * ((16 / (1 - 2 * p) ^ 2) * (n : ℝ)) = 2 * (n : ℝ) := by
        field_simp [hbase_ne]; ring
      rw [hsimp] at hmul
      linarith
    have he_ge_2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have he2_ge_4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have hexp2n : Real.exp (-2 * (n : ℝ)) = ((Real.exp 2)⁻¹) ^ n := by
      have h1 : -2 * (n : ℝ) = (n : ℝ) * (-2 : ℝ) := by ring
      rw [h1, Real.exp_nat_mul, Real.exp_neg]
    calc
      (2 : ℝ) ^ n * Real.exp (-(1 - 2 * p) ^ 2 * (N_chk : ℝ) / 8)
        ≤ (2 : ℝ) ^ n * Real.exp (-2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = (2 * (Real.exp 2)⁻¹) ^ n := by rw [hexp2n, ← mul_pow]
      _ ≤ (2 * (4 : ℝ)⁻¹) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact inv_anti₀ (by norm_num) he2_ge_4
      _ = ((2 : ℝ) ^ n)⁻¹ := by
          rw [← inv_pow]; norm_num
  -- Combine `s ∈ L` and `¬ BadCheck I` to force `prmLearn` to output `s`.
  have hlearn_eq_dJoint :
      (SPRMLPN n mVec dStar h_mask L_sum s).bind
        (prmLearn n hn hc mVec dStar h_mask L_sum ε hM1 D) =
      dJoint.map (fun ⟨I, L⟩ =>
        let valid := L.filter (fun s' =>
          (prmResidualWt hc sel I s' : ℝ) < ((1 + 2 * p) / 4) * (N_chk : ℝ))
        if h : valid.Nonempty then Classical.choose h else 0) := by
    unfold prmLearn dJoint
    ext sHat
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    unfold FinDist.prob
    rw [FinDist.expect_bind, FinDist.expect_bind]
    refine FinDist.expect_congr _ fun I _ => ?_
    rw [FinDist.expect_map, FinDist.expect_map]
  rw [hlearn_eq_dJoint, FinDist.prob_map]
  calc
    (3 / 8 : ℝ) * ε - ((2 : ℝ) ^ n)⁻¹
      ≤ dJoint.prob (fun ⟨_I, L⟩ => s ∈ L) - dJoint.prob (fun ⟨I, _L⟩ => BadCheck I) :=
          sub_le_sub hprob_in_list hprob_bad
    _ ≤ dJoint.prob (fun ⟨I, L⟩ => s ∈ L ∧ ¬ BadCheck I) :=
          prob_and_not_ge dJoint _ _
    _ ≤ dJoint.prob (fun ⟨I, L⟩ =>
          (let valid := L.filter (fun s' =>
             (prmResidualWt hc sel I s' : ℝ) < ((1 + 2 * p) / 4) * (N_chk : ℝ))
           if h : valid.Nonempty then Classical.choose h else 0) = s) := by
          refine FinDist.prob_mono dJoint fun ⟨I, L⟩ ⟨hmem, hnotBad⟩ => ?_
          dsimp only
          unfold BadCheck at hnotBad
          push Not at hnotBad
          obtain ⟨hws_lt, hall_gt⟩ := hnotBad
          let valid := L.filter (fun s' =>
            (prmResidualWt hc sel I s' : ℝ) < ((1 + 2 * p) / 4) * (N_chk : ℝ))
          have hsing : valid = {s} := by
            ext s'
            simp only [valid, Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨_, hlt⟩ => ?_, fun hEq => ⟨hEq ▸ hmem, hEq ▸ hws_lt⟩⟩
            by_contra hne
            have hgt := hall_gt s' hne
            linarith
          have hne_valid : valid.Nonempty := by rw [hsing]; exact Finset.singleton_nonempty s
          change (if h : valid.Nonempty then Classical.choose h else 0) = s
          rw [dif_pos hne_valid]
          have hchoose_mem : Classical.choose hne_valid ∈ valid :=
            Classical.choose_spec hne_valid
          have hmem_sing : Classical.choose hne_valid ∈ ({s} : Finset (Fin n → F2)) :=
            hsing ▸ hchoose_mem
          exact Finset.mem_singleton.mp hmem_sing


/-! ### 4. Section 4.2 Search-to-Decision Explicit List Bound & `CompModel` Admissibility -/

/-- Explicit `O(n / ε²)` candidate list size bound `2 · 2^{t(n, ε)} ≤ 8 · (⌈16 n / ε²⌉ + 1)`
matching Theorem 4.4 (`hardness.tex`). -/
theorem glDim_list_bound (n : ℕ) {ε : ℝ} (_hε0 : 0 < ε) :
    2 * 2 ^ (glDim n ε) ≤ 8 * (Nat.ceil (16 * (n : ℝ) / ε ^ 2) + 1) := by
  set C := Nat.ceil (16 * (n : ℝ) / ε ^ 2)
  set t := glDim n ε
  have hle_pow : C + 2 ≤ 2 ^ t := Nat.le_pow_clog (by norm_num : 1 < 2) (C + 2)
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have h0 : t = 0 := by omega
    rw [h0] at hle_pow; norm_num at hle_pow; omega
  have hprev : 2 ^ (t - 1) < C + 2 := by
    by_contra hnot
    have hle : t ≤ t - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (Nat.le_of_not_lt hnot)
    omega
  have hsplit : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ, mul_comm]
  omega

/-- Single-query randomized challenge kernel `I ↦ buildPredChall ... I b r Rcol` for Theorem 4.4
(operating on the canonically `BitEncoding`-equipped search instance type
`∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) 1`) is an `𝔽₂`-affine bit kernel
(`IsAffineBitKernel`), so pulling back any `𝓜`-admissible distinguisher preserves `𝓜.Admissible`. -/
theorem isAffineBitKernel_buildPredChall
    {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (mVec : Fin c → ℕ) (DStar : ℕ)
    (v : Fin n → F2) (jStar : Fin n) (b : F2) :
    let ChallType := ∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) 1
    let T_ovhd := (BitEncoding.bitLen ChallType) + 1
    let R : ChallType → FinDist ChallType := fun I =>
      ((FinDist.unifType (Fin n → F2)).prod
        (FinDist.unifType (∀ ι : Fin c, STDColVec DStar (mVec ι)))).map
        (fun ω => buildPredChall hn v jStar (fun ι => ((I ι).1, fun K => (I ι).2 K 0)) b ω.1 ω.2)
    IsAffineBitKernel (inferInstance : BitEncoding ChallType) (inferInstance : BitEncoding ChallType)
      R T_ovhd ∧
    ∀ (𝓜 : CompModel) (D : FinDist.Distinguisher ChallType),
      𝓜.Admissible D → 𝓜.Admissible (pullDistinguisherPrelim D R T_ovhd) := by
  dsimp only
  let ChallType := ∀ ι : Fin c, CoeffMat DStar (mVec ι) n × CoeffMat DStar (mVec ι) 1
  let Ω := (Fin n → F2) × (∀ ι : Fin c, STDColVec DStar (mVec ι))
  let dCoins : FinDist Ω :=
    (FinDist.unifType (Fin n → F2)).prod (FinDist.unifType (∀ ι : Fin c, STDColVec DStar (mVec ι)))
  let linMap (ω : Ω) (I : ChallType) : ChallType := fun ι =>
    let uTilde := tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1)
    let yLin : STDColVec DStar (mVec ι) := (fun K => (I ι).2 K 0) + ∑ i : Fin n, (ω.1 i) • (uTilde i)
    (matOfCols uTilde, matOfCols (fun _ : Fin 1 => yLin))
  let constMap (ω : Ω) : ChallType := fun ι =>
    let uConst : Fin n → STDColVec DStar (mVec ι) := fun i =>
      if i = ⟨0, hn⟩ then ω.2 ι else 0
    let yConst : STDColVec DStar (mVec ι) := b • (ω.2 ι) + (ω.1 ⟨0, hn⟩) • (ω.2 ι)
    (matOfCols uConst, matOfCols (fun _ : Fin 1 => yConst))
  have hdecomp : ∀ (ω : Ω) (I : ChallType),
      buildPredChall hn v jStar (fun ι => ((I ι).1, fun K => (I ι).2 K 0)) b ω.1 ω.2 =
        linMap ω I + constMap ω := by
    intro ω I
    funext ι
    change buildPredChall hn v jStar (fun ι => ((I ι).1, fun K => (I ι).2 K 0)) b ω.1 ω.2 ι =
      linMap ω I ι + constMap ω ι
    dsimp [buildPredChall, linMap, constMap]
    refine Prod.ext ?_ ?_
    · ext K i
      simp only [matOfCols, Matrix.add_apply, Matrix.of_apply]
      split_ifs <;> simp
    · ext K j
      simp only [matOfCols, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ i : Fin n, (ω.1 i) *
          (if i = ⟨0, hn⟩ then
            tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i + ω.2 ι
          else tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i) K) =
        (∑ i : Fin n, (ω.1 i) *
          (tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i K)) +
        (ω.1 ⟨0, hn⟩) * (ω.2 ι K) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
            ← Finset.add_sum_erase Finset.univ
              (fun i => (ω.1 i) * (tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i K))
              (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
        have hrest : (∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (ω.1 i) *
            (if i = ⟨0, hn⟩ then
              tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i + ω.2 ι
            else tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i) K) =
          ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (ω.1 i) *
            (tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (colsOfMat (I ι).1) i K) :=
          Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
        rw [if_pos rfl, hrest, Pi.add_apply]
        ring
      rw [hsum]
      ring
  have htv_zero : ∀ (ι : Fin c),
      tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar 0 = 0 := by
    intro ι
    ext i K
    dsimp [tvDualEquiv, swapVecEquiv, shearDualEquiv, shearDual]
    split_ifs <;> simp
  have htv_add : ∀ (ι : Fin c) (U₁ U₂ : Fin n → STDColVec DStar (mVec ι)),
      tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar (U₁ + U₂) =
        tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar U₁ +
        tvDualEquiv (STDColVec DStar (mVec ι)) hn v jStar U₂ := by
    intro ι U₁ U₂
    ext i K
    dsimp [tvDualEquiv, swapVecEquiv, shearDualEquiv, shearDual]
    split_ifs
    · simp
    · simp; ring
  have hAff : IsAffineBitKernel (inferInstance : BitEncoding ChallType)
      (inferInstance : BitEncoding ChallType)
      (fun I => dCoins.map (fun ω => linMap ω I + constMap ω))
      (BitEncoding.bitLen ChallType + 1) := by
    refine isAffineBitKernel_of_affineMap dCoins linMap constMap (by omega) (by omega) ?_ ?_
    · intro ω
      funext ι
      change linMap ω 0 ι = 0
      dsimp [linMap]
      have hc0 : colsOfMat ((0 : ChallType) ι).1 = 0 := rfl
      have hy0 : (fun K => ((0 : ChallType) ι).2 K 0) = (0 : STDColVec DStar (mVec ι)) := rfl
      rw [hc0, hy0, htv_zero ι]
      refine Prod.ext ?_ ?_
      · ext K i; rfl
      · ext K j; simp [matOfCols]
    · intro ω I₁ I₂
      funext ι
      change linMap ω (I₁ + I₂) ι = linMap ω I₁ ι + linMap ω I₂ ι
      dsimp [linMap]
      have hc_add : colsOfMat ((I₁ + I₂) ι).1 = colsOfMat (I₁ ι).1 + colsOfMat (I₂ ι).1 := rfl
      have hy_add : (fun K => ((I₁ + I₂) ι).2 K 0) =
          (fun K => (I₁ ι).2 K 0) + (fun K => (I₂ ι).2 K 0) := rfl
      rw [hc_add, hy_add, htv_add ι]
      refine Prod.ext ?_ ?_
      · ext K i; rfl
      · ext K j
        simp only [matOfCols, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        ring
  have hR_eq :
      (fun I : ChallType =>
        dCoins.map (fun ω => buildPredChall hn v jStar (fun ι => ((I ι).1, fun K => (I ι).2 K 0)) b ω.1 ω.2)) =
      (fun I : ChallType => dCoins.map (fun ω => linMap ω I + constMap ω)) := by
    funext I; congr 1; funext ω; exact hdecomp ω I
  rw [hR_eq]
  exact ⟨hAff, fun 𝓜 D hD => 𝓜.affine_pull_closed D _ _ hD hAff⟩


end RMCompactHE
