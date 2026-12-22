/-
  RMCompactHE/AlgebraicAttacks.lean
  Sections 5.2 & 5.3 (Partial-Derivative Attack on Odd Factor Degrees & Divided-Power Attack):
  - Theorem 5.3 (`thm_flattening`, `thm:flattening`):
    (1) Low-degree noise (`deg(E) < D`): noiseless top-degree system `π_D(Y) = π_D(U)ᵀ s`
        recovering `s` uniquely with probability `≥ 1 - 2^n · 2^{-choose(m, D)}`;
    (2) Catalecticant / partial-derivative matrix `M_t(f)`, rank lower bound
        `rk(Φ_z) ≥ choose(s - t, D* - t)` and uniform hit probability `≤ 2^{-choose(s - t, D* - t)}`
        for every `z ≠ 0`, right-kernel isolation and secret recovery with failure probability
        `≤ (2^{n choose(s, t) + R_A} + 2^n) · 2^{-choose(s - t, D* - t)}`, Leibniz rank upper bound
        `rk(M_t(π_{D*}(E)|_A)) ≤ R_s(t)`, and odd-degree bound
        `R_s(t) ≤ L_sum (d* + 1)^{h_mask} choose(s, r_0)^{h_mask}` for `d* = 2 r_0 + 1`.
  - Theorem 5.4 (`thm_pfaffian_lpn`, `thm:pfaffian-lpn`):
    (1) Characteristic-two `q`-th exterior divided power `γ_q`, Cartan additivity
        `γ_u(η_1 + η_2) = ∑_{v=0}^u γ_v(η_1) ∧ γ_{u-v}(η_2)`, `γ_u(α ∧ β) = 0` for `u ≥ 2`
        (`d_1, d_2 ≥ 1`), `γ_{L_sum + 1}(∑_{ν=1}^{L_sum} α_ν ∧ β_ν) = 0`, noiseless degree-`q`
        equations over `N_mon = ∑_{k=1}^{min(q, n)} choose(n, k)` secret monomials, greedy
        construction of `S_0` disjoint-leading-block `(q D*)`-subsets, and single-column `DPRMLPN`
        distinguishing advantage `≥ 1 - 2^{N_mon} (1 - 2^{-q})^{S_0}`;
    (2) Full radius-`L_sum` Hamming ball contained in `supp(Coeff(ℰ_RM))` (`L_sum ≤ M(D*, m)`),
        and exact algebraic degree optimality: no nonzero multilinear polynomial of degree `≤ L_sum`
        in all `M(D*, m)` ANF coefficients vanishes identically on `supp(Coeff(ℰ_RM))`.
-/
import RMCompactHE.LinearTests
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

private lemma ite_congr_iff_aa {P Q : Prop} {hP : Decidable P} {hQ : Decidable Q}
    {α : Type*} {a b : α} (hiff : P ↔ Q) :
    @ite α P hP a b = @ite α Q hQ a b := by
  by_cases h : P
  · rw [@if_pos P hP h, @if_pos Q hQ (hiff.mp h)]
  · rw [@if_neg P hP h, @if_neg Q hQ (fun hq => h (hiff.mpr hq))]

/-! ## Section 5.2: Theorem 5.3 (Low-Degree Noise and Odd-Degree Partial-Derivative Attack) -/

/-- Top-degree `D` coefficient matrix `π_D(U) ∈ 𝔽₂^{choose(m, D) × n}` of `U : Fin n → RM D m`. -/
def topDegreeMatrix {D m n : ℕ} (U : Fin n → RM D m) :
    Matrix {I : Finset (Fin m) // I.card = D} (Fin n) F2 :=
  fun I i => (U i).1.coeff I.1

/-- Deterministic recovery from a top-degree system `(M_top, y_top)`: returns a vector `s'`
satisfying `M_top.mulVec s' = y_top` if one exists, and `0` otherwise. -/
def recoverFromTopSystem {D m n : ℕ}
    (M_top : Matrix {I : Finset (Fin m) // I.card = D} (Fin n) F2)
    (y_top : ExtForm D m) : Fin n → F2 :=
  by
    classical
    exact if h : ∃ s' : Fin n → F2, M_top.mulVec s' = y_top then Classical.choose h else 0

/-- Theorem 5.3, Item 1: Low-degree noise (`deg(E) < D`) produces a noiseless top-degree system
`π_D(Y) = π_D(U)ᵀ s` that uniquely recovers `s` with probability `≥ 1 - 2^n · 2^{-choose(m, D)}`. -/
theorem flattening_item1_low_deg
    {d D m n : ℕ} (hd : d < D) (_hDm : D ≤ m)
    (s : Fin n → F2) {E : BoolPoly m} (hE : BoolPoly.IsDegLe d E) :
    (∀ U : Fin n → RM D m,
      homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E) =
        (topDegreeMatrix U).mulVec s) ∧
    1 - ((2 : ℝ) ^ n) * (((2 : ℝ) ^ (m.choose D))⁻¹) ≤
      (FinDist.unifType (Fin n → RM D m)).prob
        (fun U =>
          let y_top := homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E)
          Function.Injective (topDegreeMatrix U).mulVec ∧
          recoverFromTopSystem (topDegreeMatrix U) y_top = s) := by
  have hsys : ∀ U : Fin n → RM D m,
      homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E) = (topDegreeMatrix U).mulVec s := by
    intro U
    rw [homogPart_add, homogPart_zero_of_isDegLe hd hE, add_zero]
    ext I
    simp [homogPart, topDegreeMatrix, Matrix.mulVec, dotProduct, BoolPoly.sum_coeff,
      mul_comm]
  refine ⟨hsys, ?_⟩
  -- Whenever `(topDegreeMatrix U).mulVec` is injective, `recoverFromTopSystem` uniquely outputs `s`!
  have himp_rec : ∀ U : Fin n → RM D m,
      Function.Injective (topDegreeMatrix U).mulVec →
      recoverFromTopSystem (topDegreeMatrix U)
        (homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E)) = s := by
    intro U hinj
    rw [hsys U]
    classical
    have hex : ∃ s' : Fin n → F2, (topDegreeMatrix U).mulVec s' = (topDegreeMatrix U).mulVec s :=
      ⟨s, rfl⟩
    unfold recoverFromTopSystem
    rw [dif_pos hex]
    exact hinj (Classical.choose_spec hex)
  have hprob_eq :
      (FinDist.unifType (Fin n → RM D m)).prob
        (fun U =>
          let y_top := homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E)
          Function.Injective (topDegreeMatrix U).mulVec ∧
          recoverFromTopSystem (topDegreeMatrix U) y_top = s) =
      1 - (FinDist.unifType (Fin n → RM D m)).prob
        (fun U => ¬ Function.Injective (topDegreeMatrix U).mulVec) := by
    have heq_ev :
        (FinDist.unifType (Fin n → RM D m)).prob
          (fun U =>
            let y_top := homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E)
            Function.Injective (topDegreeMatrix U).mulVec ∧
            recoverFromTopSystem (topDegreeMatrix U) y_top = s) =
        (FinDist.unifType (Fin n → RM D m)).prob
          (fun U => Function.Injective (topDegreeMatrix U).mulVec) := by
      unfold FinDist.prob
      exact FinDist.expect_congr _ fun U _ =>
        ite_congr_iff_aa ⟨fun h => h.1, fun h => ⟨h, himp_rec U h⟩⟩
    rw [heq_ev]
    have hc := FinDist.prob_compl (FinDist.unifType (Fin n → RM D m))
      (fun U => Function.Injective (topDegreeMatrix U).mulVec)
    linarith
  rw [hprob_eq]
  -- Push `topDegreeMatrix U` to `Unif({I // I.card = D} → (Fin n → F2))`:
  let RowIdx := {I : Finset (Fin m) // I.card = D}
  have hcard_row : Fintype.card RowIdx = m.choose D := by
    have heq : RowIdx ≃ {I // I ∈ (Finset.univ : Finset (Fin m)).powersetCard D} :=
      { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hpush_top :
      (FinDist.unifType (Fin n → RM D m)).map (fun U (I : RowIdx) (i : Fin n) => (U i).1.coeff I.1) =
      FinDist.unifType (RowIdx → (Fin n → F2)) := by
    have h1 : (FinDist.unifType (Fin n → RM D m)).map (fun U i => homogPart D (U i).1) =
        FinDist.unifType (Fin n → ExtForm D m) := by
      rw [← FinDist.piFintype_unifType (α := fun _ : Fin n => RM D m),
          ← FinDist.piFintype_unifType (α := fun _ : Fin n => ExtForm D m),
          ← map_homogPart_unif_RM D m]
      exact (piFintype_map (FinDist.unifType (RM D m)) (fun Q => homogPart D Q.1)).symm
    let eFlip : (Fin n → ExtForm D m) ≃ (RowIdx → (Fin n → F2)) :=
      { toFun := fun f I i => f i I
        invFun := fun g i I => g I i
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← FinDist.map_bijective_unifType eFlip eFlip.bijective, ← h1, FinDist.map_map]; rfl
  -- Union bound over all nonzero `c : Fin n → F2`: for each `c ≠ 0`, `M_top.mulVec c = 0` has prob `2^{-choose(m, D)}`.
  have hbad_le :
      (FinDist.unifType (Fin n → RM D m)).prob
        (fun U => ¬ Function.Injective (topDegreeMatrix U).mulVec) ≤
      ((2 : ℝ) ^ n) * (((2 : ℝ) ^ (m.choose D))⁻¹) := by
    have himp : ∀ rows : RowIdx → (Fin n → F2),
        ¬ Function.Injective (Matrix.of rows).mulVec →
        ∃ c ∈ (Finset.univ : Finset (Fin n → F2)).erase 0,
          ∀ I : RowIdx, dot (rows I) c = 0 := by
      intro rows hnot_inj
      have hnot_ker : ∃ c : Fin n → F2, c ≠ 0 ∧ (Matrix.of rows).mulVec c = 0 := by
        by_contra hall
        push Not at hall
        apply hnot_inj
        intro a b hab
        by_contra hne
        have hdiff_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
        have hmul0 : (Matrix.of rows).mulVec (a - b) = 0 := by
          rw [Matrix.mulVec_sub, hab, sub_self]
        exact hall (a - b) hdiff_ne hmul0
      obtain ⟨c, hc_ne, hc0⟩ := hnot_ker
      refine ⟨c, Finset.mem_erase.mpr ⟨hc_ne, Finset.mem_univ c⟩, fun I => ?_⟩
      exact congrFun hc0 I
    have hprob_push :
        (FinDist.unifType (Fin n → RM D m)).prob
          (fun U => ¬ Function.Injective (topDegreeMatrix U).mulVec) =
        (FinDist.unifType (RowIdx → (Fin n → F2))).prob
          (fun rows => ¬ Function.Injective (Matrix.of rows).mulVec) := by
      rw [← hpush_top, FinDist.prob_map]; rfl
    rw [hprob_push]
    unfold FinDist.prob
    have hpt : ∀ rows : RowIdx → (Fin n → F2),
        (@ite ℝ (¬ Function.Injective (Matrix.of rows).mulVec) (Classical.propDecidable _) 1 0) ≤
        ∑ c ∈ (Finset.univ : Finset (Fin n → F2)).erase 0,
          @ite ℝ (∀ I : RowIdx, dot (rows I) c = 0) (Classical.propDecidable _) 1 0 := by
      intro rows
      by_cases hni : ¬ Function.Injective (Matrix.of rows).mulVec
      · rw [@if_pos _ _ hni]
        obtain ⟨c₀, hc₀_mem, hc₀⟩ := himp rows hni
        have h1 : (1 : ℝ) =
            @ite ℝ (∀ I : RowIdx, dot (rows I) c₀ = 0) (Classical.propDecidable _) 1 0 :=
          (@if_pos _ _ hc₀).symm
        refine le_trans (le_of_eq h1)
          (Finset.single_le_sum
            (f := fun c => @ite ℝ (∀ I : RowIdx, dot (rows I) c = 0)
              (Classical.propDecidable _) 1 0)
            (fun _ _ => by split_ifs <;> norm_num) hc₀_mem)
      · rw [@if_neg _ _ hni]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    refine (FinDist.expect_mono _ fun rows => hpt rows).trans ?_
    have hexp_sum :
        ∀ (S : Finset (Fin n → F2)),
          (FinDist.unifType (RowIdx → (Fin n → F2))).expect
            (fun rows => ∑ c ∈ S,
              @ite ℝ (∀ I : RowIdx, dot (rows I) c = 0) (Classical.propDecidable _) 1 0) =
          ∑ c ∈ S, (FinDist.unifType (RowIdx → (Fin n → F2))).prob
            (fun rows => ∀ I : RowIdx, dot (rows I) c = 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [FinDist.expect_const]
      | @insert c₀ S hnot ih =>
          simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]; rfl
    rw [hexp_sum]
    have hsingle : ∀ c ∈ (Finset.univ : Finset (Fin n → F2)).erase 0,
        (FinDist.unifType (RowIdx → (Fin n → F2))).prob
          (fun rows => ∀ I : RowIdx, dot (rows I) c = 0) =
        (((2 : ℝ) ^ (m.choose D))⁻¹) := by
      intro c hc
      have hc_ne : c ≠ 0 := Finset.ne_of_mem_erase hc
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
      have hi₀1 : c i₀ = 1 := by
        rcases f2_eq_zero_or_one (c i₀) with h0 | h1
        · exact (hi₀ h0).elim
        · exact h1
      let Lc : (RowIdx → (Fin n → F2)) →+ (RowIdx → F2) :=
        { toFun := fun rows I => dot (rows I) c
          map_zero' := by ext I; simp [dot]
          map_add' := fun a b => by
            ext I; unfold dot; simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib }
      have hLc_surj : Function.Surjective Lc := by
        intro y
        refine ⟨fun I i => if i = i₀ then y I else 0, ?_⟩
        ext I; dsimp [Lc]; unfold dot
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀1]
        · intro i _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      have hpush := FinDist.map_surjective_addHom_unifType Lc hLc_surj
      have hpmf0 : (FinDist.unifType (RowIdx → (Fin n → F2))).prob
          (fun rows => ∀ I : RowIdx, dot (rows I) c = 0) =
          (FinDist.unifType (RowIdx → F2)).pmf 0 := by
        rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
        unfold FinDist.prob
        exact FinDist.expect_congr _ fun rows _ =>
          ite_congr_iff_aa ⟨fun h => funext h, fun h I => congrFun h I⟩
      rw [hpmf0, FinDist.pmf_unifType, Fintype.card_fun, ZMod.card, hcard_row,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul]
    gcongr
    have hle := Finset.card_le_univ ((Finset.univ : Finset (Fin n → F2)).erase 0)
    have hcn : (Fintype.card (Fin n → F2) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [← hcn]; exact_mod_cast hle
  linarith

/-! ### Catalecticant / Partial-Derivative Matrices `M_t(f)` -/

/-- The `t`-th partial-derivative (catalecticant / flattening) matrix
`M_t(f) ∈ 𝔽₂^{choose(s, t) × choose(s, D - t)}` of `f ∈ Λ^D(𝔽₂^s)` (`t ≤ D`). -/
def catalecticant {D s_vars : ℕ} (t : ℕ) (ht : t ≤ D) (f : ExtForm D s_vars) :
    Matrix {A : Finset (Fin s_vars) // A.card = t}
           {B : Finset (Fin s_vars) // B.card = D - t} F2 :=
  fun A B =>
    if hdisj : Disjoint A.1 B.1 then
      f ⟨A.1 ∪ B.1, by rw [Finset.card_union_of_disjoint hdisj, A.2, B.2, Nat.add_sub_cancel' ht]⟩
    else 0

lemma catalecticant_add {D s_vars : ℕ} (t : ℕ) (ht : t ≤ D) (f g : ExtForm D s_vars) :
    catalecticant t ht (f + g) = catalecticant t ht f + catalecticant t ht g := by
  ext A B
  simp only [Matrix.add_apply, catalecticant]
  split_ifs <;> simp

lemma catalecticant_smul {D s_vars : ℕ} (t : ℕ) (ht : t ≤ D) (c : F2) (f : ExtForm D s_vars) :
    catalecticant t ht (c • f) = c • catalecticant t ht f := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · ext A B; simp only [Matrix.smul_apply, catalecticant]; split_ifs <;> simp
  · ext A B; simp

@[simp]
lemma catalecticant_zero {D s_vars : ℕ} (t : ℕ) (ht : t ≤ D) :
    catalecticant t ht (0 : ExtForm D s_vars) = 0 := by
  ext A B; unfold catalecticant; by_cases h : Disjoint A.1 B.1 <;> simp [h]

/-- Row-combination linear map `Φ_z(f) = zᵀ M_t(f)` from the proof of Theorem 5.3(2). -/
def catalecticantPhi {D s_vars : ℕ} (t : ℕ) (ht : t ≤ D)
    (z : {A : Finset (Fin s_vars) // A.card = t} → F2) :
    ExtForm D s_vars →ₗ[F2] ({B : Finset (Fin s_vars) // B.card = D - t} → F2) where
  toFun f := (catalecticant t ht f).vecMul z
  map_add' f g := by rw [catalecticant_add, Matrix.vecMul_add]
  map_smul' c f := by
    rcases f2_eq_zero_or_one c with rfl | rfl <;> simp [catalecticant_zero]

/-- Explicit right-inverse rank & point-hit lemma for `Φ_z`: for every nonzero `z ≠ 0`
(`t ≤ D`), `rk(Φ_z) ≥ choose(s - t, D - t)` and for uniform `f ← Unif(Λ^D(𝔽₂^s))`,
`Pr[Φ_z(f) = w] ≤ 2^{-choose(s - t, D - t)}` for every target vector `w`. -/
lemma catalecticantPhi_rank_and_hit
    {D s_vars : ℕ} (t : ℕ) (ht : t ≤ D)
    (z : {A : Finset (Fin s_vars) // A.card = t} → F2) (hz : z ≠ 0) :
    (s_vars - t).choose (D - t) ≤ Module.finrank F2 (LinearMap.range (catalecticantPhi t ht z)) ∧
    ∀ w : {B : Finset (Fin s_vars) // B.card = D - t} → F2,
      (FinDist.unifType (ExtForm D s_vars)).prob
        (fun f => catalecticantPhi t ht z f = w) ≤
      (((2 : ℝ) ^ ((s_vars - t).choose (D - t)))⁻¹) := by
  obtain ⟨A₀, hA₀_ne⟩ := Function.ne_iff.mp hz
  have hA₀_one : z A₀ = 1 := by
    rcases f2_eq_zero_or_one (z A₀) with h0 | h1
    · exact (hA₀_ne h0).elim
    · exact h1
  let CompIdx := {B : Finset (Fin s_vars) // B ⊆ Finset.univ \ A₀.1 ∧ B.card = D - t}
  have hComp_card : Fintype.card CompIdx = (s_vars - t).choose (D - t) := by
    have heq : CompIdx ≃ {B // B ∈ (Finset.univ \ A₀.1).powersetCard (D - t)} :=
      { toFun := fun B => ⟨B.1, Finset.mem_powersetCard.mpr B.2⟩
        invFun := fun B => ⟨B.1, Finset.mem_powersetCard.mp B.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_sdiff : ((Finset.univ : Finset (Fin s_vars)) \ A₀.1).card = s_vars - t := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, A₀.2]
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, hcard_sdiff]
  let projComp : ({B : Finset (Fin s_vars) // B.card = D - t} → F2) →ₗ[F2] (CompIdx → F2) :=
    { toFun := fun w B => w ⟨B.1, B.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L_comp : ExtForm D s_vars →ₗ[F2] (CompIdx → F2) :=
    projComp.comp (catalecticantPhi t ht z)
  -- Right inverse `embedSupA₀ : (CompIdx → F2) → ExtForm D s_vars` on `A₀ ∪ B₀`:
  have hbasis_apply : ∀ (B₀ B : CompIdx),
      have hdisj₀ : Disjoint A₀.1 B₀.1 :=
        Disjoint.mono_right B₀.2.1 disjoint_sdiff_self_right
      L_comp (extBasis ⟨A₀.1 ∪ B₀.1, by
        rw [Finset.card_union_of_disjoint hdisj₀, A₀.2, B₀.2.2, Nat.add_sub_cancel' ht]⟩) B =
      if B = B₀ then 1 else 0 := by
    intro B₀ B
    have hdisj₀ : Disjoint A₀.1 B₀.1 :=
      Disjoint.mono_right B₀.2.1 disjoint_sdiff_self_right
    have hdisjB : Disjoint A₀.1 B.1 :=
      Disjoint.mono_right B.2.1 disjoint_sdiff_self_right
    dsimp [L_comp, projComp, catalecticantPhi, Matrix.vecMul, dotProduct, catalecticant, extBasis]
    by_cases hEq : B = B₀
    · subst hEq
      rw [if_pos rfl, Finset.sum_eq_single A₀]
      · rw [dif_pos hdisjB, if_pos rfl, hA₀_one, mul_one]
      · intro A _ hneA
        by_cases hdA : Disjoint A.1 B.1
        · rw [dif_pos hdA]
          have hne_u : (⟨A.1 ∪ B.1, by
              rw [Finset.card_union_of_disjoint hdA, A.2, B.2.2, Nat.add_sub_cancel' ht]⟩ :
              {S : Finset (Fin s_vars) // S.card = D}) ≠
              ⟨A₀.1 ∪ B.1, by
              rw [Finset.card_union_of_disjoint hdisjB, A₀.2, B.2.2, Nat.add_sub_cancel' ht]⟩ := by
            intro h
            have hunion : A.1 ∪ B.1 = A₀.1 ∪ B.1 := congrArg Subtype.val h
            have hs1 : (A.1 ∪ B.1) \ B.1 = A.1 := Finset.union_sdiff_cancel_right hdA
            have hs2 : (A₀.1 ∪ B.1) \ B.1 = A₀.1 := Finset.union_sdiff_cancel_right hdisjB
            apply hneA; apply Subtype.ext
            exact hs1.symm.trans ((congrArg (· \ B.1) hunion).trans hs2)
          rw [if_neg hne_u, mul_zero]
        · rw [dif_neg hdA, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ A₀)).elim
    · rw [if_neg hEq]
      refine Finset.sum_eq_zero fun A _ => ?_
      by_cases hdA : Disjoint A.1 B.1
      · rw [dif_pos hdA]
        have hne_u : (⟨A.1 ∪ B.1, by
            rw [Finset.card_union_of_disjoint hdA, A.2, B.2.2, Nat.add_sub_cancel' ht]⟩ :
            {S : Finset (Fin s_vars) // S.card = D}) ≠
            ⟨A₀.1 ∪ B₀.1, by
            rw [Finset.card_union_of_disjoint hdisj₀, A₀.2, B₀.2.2, Nat.add_sub_cancel' ht]⟩ := by
          intro h
          have hunion : A.1 ∪ B.1 = A₀.1 ∪ B₀.1 := congrArg Subtype.val h
          -- Every `x ∈ A₀.1` lies in `A.1 ∪ B.1` and `x ∉ B.1` (`Disjoint A₀.1 B.1`), so `A₀.1 ⊆ A.1`,
          -- hence `A₀.1 = A.1`, forcing `B.1 = B₀.1`!
          have hA₀_sub : A₀.1 ⊆ A.1 := by
            intro x hxA₀
            have hxu : x ∈ A.1 ∪ B.1 := by rw [hunion]; exact Finset.mem_union_left _ hxA₀
            exact (Finset.mem_union.mp hxu).resolve_right
              (Finset.disjoint_left.mp hdisjB hxA₀)
          have hA_eq : A₀.1 = A.1 :=
            Finset.eq_of_subset_of_card_le hA₀_sub (by rw [A₀.2, A.2])
          rw [← hA_eq] at hunion
          have hs1 : (A₀.1 ∪ B.1) \ A₀.1 = B.1 := Finset.union_sdiff_cancel_left hdisjB
          have hs2 : (A₀.1 ∪ B₀.1) \ A₀.1 = B₀.1 := Finset.union_sdiff_cancel_left hdisj₀
          apply hEq; apply Subtype.ext
          rw [← hs1, ← hs2, hunion]
        rw [if_neg hne_u, mul_zero]
      · rw [dif_neg hdA, mul_zero]
  have hL_comp_surj : Function.Surjective L_comp := by
    let unionComp (B₀ : CompIdx) : {S : Finset (Fin s_vars) // S.card = D} :=
      ⟨A₀.1 ∪ B₀.1, by
        have hd₀ : Disjoint A₀.1 B₀.1 := Disjoint.mono_right B₀.2.1 disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hd₀, A₀.2, B₀.2.2, Nat.add_sub_cancel' ht]⟩
    intro y
    refine ⟨∑ B₀ : CompIdx, (y B₀) • extBasis (unionComp B₀), ?_⟩
    ext B
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ B₀ : CompIdx,
        L_comp ((y B₀) • extBasis (unionComp B₀)) B = if B = B₀ then y B₀ else 0 := by
      intro B₀
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hbasis_apply B₀ B]
      by_cases h : B = B₀ <;> simp [h]
    simp_rw [hterm]
    rw [Finset.sum_eq_single B]
    · simp
    · intro B₀ _ hne; exact if_neg hne.symm
    · intro hnot; exact (hnot (Finset.mem_univ B)).elim
  refine ⟨?_, ?_⟩
  · -- Rank lower bound: `projComp` maps `range (catalecticantPhi)` surjectively onto `CompIdx → F2`!
    let projRest : LinearMap.range (catalecticantPhi t ht z) →ₗ[F2] (CompIdx → F2) :=
      projComp.comp (LinearMap.range (catalecticantPhi t ht z)).subtype
    have hsurj_rest : Function.Surjective projRest := by
      intro y
      obtain ⟨f, hf⟩ := hL_comp_surj y
      exact ⟨⟨catalecticantPhi t ht z f, LinearMap.mem_range_self _ f⟩, hf⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker projRest
    have htop : LinearMap.range projRest = ⊤ := LinearMap.range_eq_top.mpr hsurj_rest
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hComp_card] at hrn
    omega
  · -- Point-hit probability bound `≤ 2^{-choose(s - t, D - t)}`
    intro w
    have himp :
        (FinDist.unifType (ExtForm D s_vars)).prob (fun f => catalecticantPhi t ht z f = w) ≤
        (FinDist.unifType (ExtForm D s_vars)).prob (fun f => L_comp f = projComp w) :=
      FinDist.prob_mono _ fun _ h => congrArg projComp h
    refine himp.trans ?_
    have hpush := FinDist.map_surjective_linear_unifType L_comp hL_comp_surj
    have hpmf : (FinDist.unifType (ExtForm D s_vars)).prob (fun f => L_comp f = projComp w) =
        (FinDist.unifType (CompIdx → F2)).pmf (projComp w) := by
      rw [← FinDist.prob_eq_pmf, ← hpush, FinDist.prob_map]
    rw [hpmf, FinDist.pmf_unifType, Fintype.card_fun, ZMod.card, hComp_card,
      Nat.cast_pow, Nat.cast_ofNat]

/-- Row-multiplication linear map `z ↦ M.vecMul z` over `𝔽₂`. -/
def matRowLin {Row Col : Type*} [Fintype Row] (M : Matrix Row Col F2) :
    (Row → F2) →ₗ[F2] (Col → F2) :=
  { toFun := fun z => M.vecMul z
    map_add' := fun a b => by
      ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
    map_smul' := fun c a => by
      rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }

/-- Row space `rowspace(M) ⊆ (Col → F2)` of an `𝔽₂`-matrix `M : Matrix Row Col F2`,
defined as the range of `z ↦ M.vecMul z`. -/
def matRowSpace {Row Col : Type*} [Fintype Row] (M : Matrix Row Col F2) :
    Submodule F2 (Col → F2) :=
  LinearMap.range (matRowLin M)

/-- Matrix rank `rk_{𝔽₂}(M) = finrank (rowspace(M))`. -/
def matRankF2 {Row Col : Type*} [Fintype Row] [Fintype Col] (M : Matrix Row Col F2) : ℕ :=
  Module.finrank F2 (matRowSpace M)

/-- Transpose-annihilator duality over `𝔽₂`: for finite index types `Idx₁, Idx₂` and a linear map
`A : (Idx₁ → F2) →ₗ[𝔽₂] (Idx₂ → F2)` with transpose `Aᵀ : (Idx₂ → F2) →ₗ[𝔽₂] (Idx₁ → F2)`
satisfying `∑_j (A x)_j z_j = ∑_i x_i (Aᵀ z)_i`, we have
`w ∈ range Aᵀ ↔ ∀ x ∈ ker A, ∑_i x_i w_i = 0`. -/
private lemma mem_range_transpose_iff_forall_ker
    {Idx₁ Idx₂ : Type*} [Fintype Idx₁] [Fintype Idx₂]
    (A : (Idx₁ → F2) →ₗ[F2] (Idx₂ → F2))
    (AT : (Idx₂ → F2) →ₗ[F2] (Idx₁ → F2))
    (hpair : ∀ (x : Idx₁ → F2) (z : Idx₂ → F2),
      (∑ j : Idx₂, A x j * z j) = ∑ i : Idx₁, x i * AT z i) :
    ∀ w : Idx₁ → F2,
      w ∈ LinearMap.range AT ↔ ∀ x ∈ LinearMap.ker A, (∑ i : Idx₁, x i * w i) = 0 := by
  classical
  -- Nondegenerate dual equivalences `(Idx → F2) ≃ₗ[𝔽₂] ((Idx → F2) →ₗ[𝔽₂] F2)`:
  let toDual₁ : (Idx₁ → F2) ≃ₗ[F2] ((Idx₁ → F2) →ₗ[F2] F2) :=
    { toFun := fun w =>
        { toFun := fun x => ∑ i : Idx₁, x i * w i
          map_add' := fun a b => by simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib
          map_smul' := fun c a => by
            rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
      invFun := fun φ i => φ (fun i' => if i' = i then 1 else 0)
      map_add' := fun a b => by
        apply LinearMap.ext; intro x
        simp_rw [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib
      map_smul' := fun c a => by
        rcases f2_eq_zero_or_one c with rfl | rfl <;> (apply LinearMap.ext; intro x; simp)
      left_inv := fun w => by
        ext i; dsimp
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      right_inv := fun φ => by
        apply LinearMap.ext; intro x; dsimp
        have hx : x = ∑ i : Idx₁, (x i) • (fun i' => if i' = i then (1 : F2) else 0) := by
          ext i'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i']
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro hnot; exact (hnot (Finset.mem_univ i')).elim
        conv_rhs => rw [hx, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul] }
  let toDual₂ : (Idx₂ → F2) ≃ₗ[F2] ((Idx₂ → F2) →ₗ[F2] F2) :=
    { toFun := fun z =>
        { toFun := fun y => ∑ j : Idx₂, y j * z j
          map_add' := fun a b => by simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib
          map_smul' := fun c a => by
            rcases f2_eq_zero_or_one c with rfl | rfl <;> simp }
      invFun := fun φ j => φ (fun j' => if j' = j then 1 else 0)
      map_add' := fun a b => by
        apply LinearMap.ext; intro y
        simp_rw [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib
      map_smul' := fun c a => by
        rcases f2_eq_zero_or_one c with rfl | rfl <;> (apply LinearMap.ext; intro y; simp)
      left_inv := fun z => by
        ext j; dsimp
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      right_inv := fun φ => by
        apply LinearMap.ext; intro y; dsimp
        have hy : y = ∑ j : Idx₂, (y j) • (fun j' => if j' = j then (1 : F2) else 0) := by
          ext j'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j']
          · simp
          · intro j _ hne; simp [hne.symm]
          · intro hnot; exact (hnot (Finset.mem_univ j')).elim
        conv_rhs => rw [hy, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul] }
  let kerOrth : Submodule F2 (Idx₁ → F2) :=
    Submodule.comap toDual₁.toLinearMap (Submodule.dualAnnihilator (LinearMap.ker A))
  have hle : LinearMap.range AT ≤ kerOrth := by
    rintro _ ⟨z, rfl⟩
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    intro x hx
    change (∑ i : Idx₁, x i * AT z i) = 0
    rw [← hpair x z, LinearMap.mem_ker.mp hx]
    simp
  -- Show `finrank (range AT) = finrank kerOrth` via `ker AT = comap toDual₂ (dualAnnihilator (range A))`!
  have hkerAT_eq : LinearMap.ker AT =
      Submodule.comap toDual₂.toLinearMap (Submodule.dualAnnihilator (LinearMap.range A)) := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    constructor
    · rintro hz _ ⟨x, rfl⟩
      change (∑ j : Idx₂, A x j * z j) = 0
      rw [hpair x z, hz]; simp
    · intro hall
      apply toDual₁.injective
      apply LinearMap.ext; intro x
      rw [map_zero]
      dsimp [toDual₁]
      rw [← hpair x z]
      exact hall (A x) ⟨x, rfl⟩
  have hdim_kerAT :
      Module.finrank F2 (LinearMap.ker AT) + Module.finrank F2 (LinearMap.range A) =
      Module.finrank F2 (Idx₂ → F2) := by
    rw [hkerAT_eq]
    have h1 : Module.finrank F2
        (Submodule.comap toDual₂.toLinearMap (Submodule.dualAnnihilator (LinearMap.range A))) =
        Module.finrank F2 (Submodule.dualAnnihilator (LinearMap.range A)) :=
      LinearEquiv.finrank_eq
        (toDual₂.ofSubmodules _ _
          (Submodule.map_comap_eq_of_surjective toDual₂.surjective _))
    rw [h1, add_comm]
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range A)
    exact h2
  have hrn_AT := LinearMap.finrank_range_add_finrank_ker AT
  have hrn_A := LinearMap.finrank_range_add_finrank_ker A
  have hdim_orth :
      Module.finrank F2 (LinearMap.ker A) + Module.finrank F2 kerOrth =
      Module.finrank F2 (Idx₁ → F2) := by
    have h1 : Module.finrank F2 kerOrth =
        Module.finrank F2 (Submodule.dualAnnihilator (LinearMap.ker A)) :=
      LinearEquiv.finrank_eq
        (toDual₁.ofSubmodules _ _
          (Submodule.map_comap_eq_of_surjective toDual₁.surjective _))
    rw [h1]
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker A)
  have heq_sub : LinearMap.range AT = kerOrth :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  intro w
  rw [heq_sub, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  rfl

/-- Public projected left-kernel submodule `ker_left(M_t(π_{D*}(Y)|_A) · K_right)` computed solely
from the public `(U, Y)` on variable subset `emb : Fin s_vars ↪ Fin m`. -/
def publicProjectedLeftKer {DStar m s_vars n : ℕ} (emb : Fin s_vars ↪ Fin m)
    (t : ℕ) (ht : t ≤ DStar) (U : Fin n → RM DStar m) (Y : RM DStar m) :
    Submodule F2 ({A : Finset (Fin s_vars) // A.card = t} → F2) where
  carrier :=
    {z | ∀ x : {B : Finset (Fin s_vars) // B.card = DStar - t} → F2,
      (∀ i : Fin n,
        (catalecticant t ht (homogPart DStar (restrictPoly emb (U i).1))).mulVec x = 0) →
      (∑ A : {A : Finset (Fin s_vars) // A.card = t},
        ((catalecticant t ht (homogPart DStar (restrictPoly emb Y.1))).mulVec x A) * z A) = 0}
  add_mem' := fun {z₁ z₂} hz₁ hz₂ x hx => by
    simp_rw [Pi.add_apply, mul_add]; rw [Finset.sum_add_distrib, hz₁ x hx, hz₂ x hx, add_zero]
  zero_mem' := fun _ _ => by simp
  smul_mem' := fun c {z} hz x hx => by
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp
    · simpa using hz x hx

/-- Canonical deterministic partial-derivative key-recovery algorithm from the proof of
Theorem 5.3(2): computes `publicProjectedLeftKer`, picks a canonical nonzero vector `λ_pub` from
that submodule, and solves the noiseless `n`-variable linear system
`∑_i s'_i Φ_{λ_pub}(π_{D*}(U_i)|_A) = Φ_{λ_pub}(π_{D*}(Y)|_A)`. -/
def flatteningRecover {DStar m s_vars n : ℕ} (emb : Fin s_vars ↪ Fin m)
    (t : ℕ) (ht : t ≤ DStar) (U : Fin n → RM DStar m) (Y : RM DStar m) : Fin n → F2 :=
  by
    classical
    let S_sub := publicProjectedLeftKer emb t ht U Y
    let lam : {A : Finset (Fin s_vars) // A.card = t} → F2 :=
      if h : ∃ z ∈ S_sub, z ≠ 0 then Classical.choose h else 0
    let lhsFn : (Fin n → F2) → ({B : Finset (Fin s_vars) // B.card = DStar - t} → F2) :=
      fun s' => ∑ i : Fin n,
        (s' i) • catalecticantPhi t ht lam (homogPart DStar (restrictPoly emb (U i).1))
    let rhs := catalecticantPhi t ht lam (homogPart DStar (restrictPoly emb Y.1))
    exact if hsol : ∃ s' : Fin n → F2, lhsFn s' = rhs then Classical.choose hsol else 0

/-- Right-kernel isolation and secret-recovery probability bound (Theorem 5.3, Item 2a):
for any fixed noise polynomial `E : RM DStar m` whose restricted catalecticant rank satisfies
`matRankF2 (catalecticant t ht (homogPart DStar (restrictPoly emb E.1))) ≤ R_A < choose(s_vars, t)`,
`flatteningRecover` recovers `s` over `U ← Unif(RM(D*, m)^n)` with failure probability at most
`(2^{n · choose(s_vars, t) + R_A} + 2^n) · 2^{-choose(s_vars - t, D* - t)}`. -/
theorem flattening_right_kernel_recovery
    {DStar m s_vars n : ℕ} (emb : Fin s_vars ↪ Fin m)
    (t : ℕ) (ht : t ≤ DStar) (R_A : ℕ) (hR_lt : R_A < s_vars.choose t)
    (s : Fin n → F2) (E : RM DStar m)
    (hrk : matRankF2 (catalecticant t ht (homogPart DStar (restrictPoly emb E.1))) ≤ R_A) :
    1 - (((2 : ℝ) ^ (n * s_vars.choose t + R_A)) + ((2 : ℝ) ^ n)) *
          (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) ≤
      (FinDist.unifType (Fin n → RM DStar m)).prob
        (fun U =>
          let Y : RM DStar m :=
            ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
             BoolPoly.isDegLe_add
               (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
          flatteningRecover emb t ht U Y = s) := by
  let RowIdx := {A : Finset (Fin s_vars) // A.card = t}
  let ColIdx := {B : Finset (Fin s_vars) // B.card = DStar - t}
  have hRow_card : Fintype.card RowIdx = s_vars.choose t := by
    have heq : RowIdx ≃ {A // A ∈ (Finset.univ : Finset (Fin s_vars)).powersetCard t} :=
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
        invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  let ω_E : ExtForm DStar s_vars := homogPart DStar (restrictPoly emb E.1)
  let M_E := catalecticant t ht ω_E
  let V_E : Submodule F2 (ColIdx → F2) := matRowSpace M_E
  -- True left kernel of `M_E`: depends solely on `E` (independent of `U`!)
  let kerLeftE : Submodule F2 (RowIdx → F2) := LinearMap.ker (matRowLin M_E)
  have hkerE_nontriv : ∃ z ∈ kerLeftE, z ≠ 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (matRowLin M_E)
    have hrange_le : Module.finrank F2 ↥(LinearMap.range (matRowLin M_E)) ≤ R_A := hrk
    rw [Module.finrank_fintype_fun_eq_card, hRow_card] at hrn
    have hpos : 0 < Module.finrank F2 ↥(LinearMap.ker (matRowLin M_E)) := by omega
    have hnt : Nontrivial kerLeftE := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨⟨z, hz⟩, hne⟩ := exists_ne (0 : kerLeftE)
    exact ⟨z, hz, fun h0 => hne (Subtype.ext h0)⟩
  classical
  let lam_E : RowIdx → F2 :=
    if h : ∃ z ∈ kerLeftE, z ≠ 0 then Classical.choose h else 0
  have hlamE_mem : lam_E ∈ kerLeftE := by
    dsimp [lam_E]; rw [dif_pos hkerE_nontriv]; exact (Classical.choose_spec hkerE_nontriv).1
  have hlamE_ne : lam_E ≠ 0 := by
    dsimp [lam_E]; rw [dif_pos hkerE_nontriv]; exact (Classical.choose_spec hkerE_nontriv).2
  have hlamE_ann : catalecticantPhi t ht lam_E ω_E = 0 := LinearMap.mem_ker.mp hlamE_mem
  -- Push `U ↦ (fun i => homogPart DStar (restrictPoly emb (U i).1))` to `Unif(Fin n → ExtForm DStar s_vars)`:
  let projTopRest : RM DStar m →+ ExtForm DStar s_vars :=
    (homogPartRMAddHom DStar s_vars).comp (restrictRMLin DStar emb).toAddMonoidHom
  have hproj_surj : Function.Surjective projTopRest :=
    (homogPartRMAddHom_surjective DStar s_vars).comp (restrictRMLin_surjective DStar emb)
  have hpush_ω :
      (FinDist.unifType (Fin n → RM DStar m)).map (fun U i => projTopRest (U i)) =
      FinDist.unifType (Fin n → ExtForm DStar s_vars) := by
    rw [← FinDist.piFintype_unifType (α := fun _ : Fin n => RM DStar m),
        ← FinDist.piFintype_unifType (α := fun _ : Fin n => ExtForm DStar s_vars),
        ← FinDist.map_surjective_addHom_unifType projTopRest hproj_surj]
    exact (piFintype_map (FinDist.unifType (RM DStar m)) projTopRest).symm
  -- Define the two bad events on `ω : Fin n → ExtForm DStar s_vars`:
  -- `Bad₁ ω`: `∃ w ∈ V_E, w ≠ 0 ∧ ∃ z : Fin n → (RowIdx → F2), (∑ i, catalecticantPhi t ht (z i) (ω i)) = w`
  -- `Bad₂ ω`: `∃ c : Fin n → F2, c ≠ 0 ∧ (∑ i, (c i) • catalecticantPhi t ht lam_E (ω i)) = 0`
  let Bad₁ : (Fin n → ExtForm DStar s_vars) → Prop := fun ω =>
    ∃ w : V_E, w.1 ≠ 0 ∧ ∃ z : Fin n → (RowIdx → F2),
      (∑ i : Fin n, catalecticantPhi t ht (z i) (ω i)) = w.1
  let Bad₂ : (Fin n → ExtForm DStar s_vars) → Prop := fun ω =>
    ∃ c : Fin n → F2, c ≠ 0 ∧
      (∑ i : Fin n, (c i) • catalecticantPhi t ht lam_E (ω i)) = 0
  -- Show that whenever `¬ Bad₁ (projTopRest ∘ U) ∧ ¬ Bad₂ (projTopRest ∘ U)`,
  -- `flatteningRecover emb t ht U Y = s`!
  have hgood_rec : ∀ U : Fin n → RM DStar m,
      let ω := fun i => projTopRest (U i)
      ¬ Bad₁ ω → ¬ Bad₂ ω →
      let Y : RM DStar m :=
        ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
         BoolPoly.isDegLe_add
           (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
      flatteningRecover emb t ht U Y = s := by
    intro U ω hnb1 hnb2 Y
    have hY_hom : homogPart DStar (restrictPoly emb Y.1) =
        (∑ i : Fin n, (s i) • ω i) + ω_E := by
      ext I
      change Y.1.coeff (I.1.map emb) = _
      dsimp [Y, ω, ω_E, projTopRest, homogPartRMAddHom, restrictRMLin, restrictPoly, homogPart]
      simp only [BoolPoly.sum_coeff, Finset.sum_apply]
      congr 1
    -- First show `publicProjectedLeftKer emb t ht U Y = kerLeftE`!
    have hsub_eq : publicProjectedLeftKer emb t ht U Y = kerLeftE := by
      let FlattenedRow := Fin n × RowIdx
      let A_map : (ColIdx → F2) →ₗ[F2] (FlattenedRow → F2) :=
        { toFun := fun x p => (catalecticant t ht (ω p.1)).mulVec x p.2
          map_add' := fun a b => by ext p; simp [Matrix.mulVec_add]
          map_smul' := fun c a => by
            rcases f2_eq_zero_or_one c with rfl | rfl <;> (ext p; simp) }
      let AT_map : (FlattenedRow → F2) →ₗ[F2] (ColIdx → F2) :=
        { toFun := fun z => ∑ i : Fin n, (catalecticant t ht (ω i)).vecMul (fun A => z (i, A))
          map_add' := fun a b => by
            ext B
            simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c a => by
            rcases f2_eq_zero_or_one c with rfl | rfl
            · ext B; simp [Matrix.vecMul, dotProduct]
            · simp }
      have hpair : ∀ (x : ColIdx → F2) (z : FlattenedRow → F2),
          (∑ p : FlattenedRow, A_map x p * z p) = ∑ B : ColIdx, x B * AT_map z B := by
        intro x z
        rw [Fintype.sum_prod_type]
        have hlhs :
            (∑ i : Fin n, ∑ A : RowIdx, A_map x (i, A) * z (i, A)) =
            ∑ i : Fin n, ∑ A : RowIdx, ∑ B : ColIdx,
              catalecticant t ht (ω i) A B * x B * z (i, A) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A _ => ?_
          change (∑ B : ColIdx, catalecticant t ht (ω i) A B * x B) * z (i, A) = _
          exact Finset.sum_mul _ _ _
        have hrhs :
            (∑ B : ColIdx, x B * AT_map z B) =
            ∑ B : ColIdx, ∑ i : Fin n, ∑ A : RowIdx,
              x B * (z (i, A) * catalecticant t ht (ω i) A B) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          have hAT : AT_map z B =
              ∑ i : Fin n, (catalecticant t ht (ω i)).vecMul (fun A => z (i, A)) B :=
            Finset.sum_apply B Finset.univ
              (fun i => (catalecticant t ht (ω i)).vecMul (fun A => z (i, A)))
          rw [hAT, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change x B * (∑ A : RowIdx, z (i, A) * catalecticant t ht (ω i) A B) = _
          exact Finset.mul_sum _ _ _
        rw [hlhs, hrhs]
        trans (∑ i : Fin n, ∑ B : ColIdx, ∑ A : RowIdx,
          catalecticant t ht (ω i) A B * x B * z (i, A))
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun A _ => by ring
      have hdual := mem_range_transpose_iff_forall_ker A_map AT_map hpair
      ext z
      change (∀ x : ColIdx → F2,
        (∀ i : Fin n, (catalecticant t ht (ω i)).mulVec x = 0) →
        (∑ A : RowIdx, (catalecticant t ht (homogPart DStar (restrictPoly emb Y.1))).mulVec x A *
          z A) = 0) ↔ M_E.vecMul z = 0
      -- For every `x` with `(catalecticant (ω i)).mulVec x = 0`, `M_Y.mulVec x = M_E.mulVec x`!
      have hY_on_ker : ∀ x : ColIdx → F2,
          (∀ i : Fin n, (catalecticant t ht (ω i)).mulVec x = 0) →
          (catalecticant t ht (homogPart DStar (restrictPoly emb Y.1))).mulVec x =
            M_E.mulVec x := by
        intro x hx
        rw [hY_hom, catalecticant_add, Matrix.add_mulVec]
        have hsum0 : (catalecticant t ht (∑ i : Fin n, (s i) • ω i)).mulVec x = 0 := by
          have hcat_sum : catalecticant t ht (∑ i : Fin n, (s i) • ω i) =
              ∑ i : Fin n, (s i) • catalecticant t ht (ω i) := by
            induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
            | empty => simp
            | @insert i S hi ih =>
                rw [Finset.sum_insert hi, Finset.sum_insert hi, catalecticant_add,
                  catalecticant_smul, ih]
          rw [hcat_sum]
          ext A
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
          have hi0 : (∑ B : ColIdx, catalecticant t ht (ω i) A B * x B) = 0 := congrFun (hx i) A
          rw [hi0, mul_zero]
        rw [hsum0, zero_add]
      -- And `∑_A (M_E.mulVec x A) * z A = ∑_B x B * (M_E.vecMul z B)`:
      have hME_pair : ∀ x : ColIdx → F2,
          (∑ A : RowIdx, M_E.mulVec x A * z A) = ∑ B : ColIdx, x B * M_E.vecMul z B := by
        intro x
        unfold Matrix.mulVec Matrix.vecMul dotProduct
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => by ring
      constructor
      · intro hz_pub
        by_contra hne0
        have hw_orth : ∀ x ∈ LinearMap.ker A_map, (∑ B : ColIdx, x B * M_E.vecMul z B) = 0 := by
          intro x hx_ker
          have hx_all : ∀ i : Fin n, (catalecticant t ht (ω i)).mulVec x = 0 := by
            intro i; ext A; exact congrFun (LinearMap.mem_ker.mp hx_ker) (i, A)
          rw [← hME_pair x, ← hY_on_ker x hx_all]
          exact hz_pub x hx_all
        have hw_range : M_E.vecMul z ∈ LinearMap.range AT_map := (hdual _).mpr hw_orth
        obtain ⟨z_flat, hz_flat⟩ := hw_range
        exact hnb1 ⟨⟨M_E.vecMul z, ⟨z, rfl⟩⟩, hne0,
          ⟨fun i A => z_flat (i, A), hz_flat⟩⟩
      · intro hz0 x hx_all
        rw [hY_on_ker x hx_all, hME_pair x, hz0]
        simp
    -- Now unfold `flatteningRecover`: its `S_sub` equals `kerLeftE`, so its `lam` equals `lam_E`!
    unfold flatteningRecover
    dsimp only
    rw [hsub_eq]
    change (if hsol : ∃ s' : Fin n → F2,
        (∑ i : Fin n, (s' i) • catalecticantPhi t ht lam_E (ω i)) =
          catalecticantPhi t ht lam_E (homogPart DStar (restrictPoly emb Y.1))
      then Classical.choose hsol else 0) = s
    have hrhs_eq : catalecticantPhi t ht lam_E (homogPart DStar (restrictPoly emb Y.1)) =
        ∑ i : Fin n, (s i) • catalecticantPhi t ht lam_E (ω i) := by
      rw [hY_hom, map_add, hlamE_ann, add_zero, map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have hex_sol : ∃ s' : Fin n → F2,
        (∑ i : Fin n, (s' i) • catalecticantPhi t ht lam_E (ω i)) =
        catalecticantPhi t ht lam_E (homogPart DStar (restrictPoly emb Y.1)) :=
      ⟨s, hrhs_eq.symm⟩
    rw [dif_pos hex_sol]
    let sHat := Classical.choose hex_sol
    have hsHat : (∑ i : Fin n, (sHat i) • catalecticantPhi t ht lam_E (ω i)) =
        ∑ i : Fin n, (s i) • catalecticantPhi t ht lam_E (ω i) :=
      (Classical.choose_spec hex_sol).trans hrhs_eq
    by_contra hne_s
    have hdiff_ne : sHat + s ≠ 0 := by
      intro h0; apply hne_s; ext i
      have hi := congrFun h0 i
      change sHat i + s i = 0 at hi
      have := congrArg (fun x => x + s i) hi
      simpa [add_assoc, f2_add_self] using this
    have hdiff_sum0 :
        (∑ i : Fin n, ((sHat + s) i) • catalecticantPhi t ht lam_E (ω i)) = 0 := by
      simp_rw [Pi.add_apply, add_smul]
      rw [Finset.sum_add_distrib, hsHat]
      ext B; simp [f2_add_self]
    exact hnb2 ⟨sHat + s, hdiff_ne, hdiff_sum0⟩
  -- Bound `Pr[Bad₁]` and `Pr[Bad₂]` under `ω ← Unif(Fin n → ExtForm DStar s_vars)`:
  have hprob_ge :
      1 - ((FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob Bad₁ +
           (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob Bad₂) ≤
      (FinDist.unifType (Fin n → RM DStar m)).prob
        (fun U =>
          let Y : RM DStar m :=
            ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
             BoolPoly.isDegLe_add
               (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
          flatteningRecover emb t ht U Y = s) := by
    have hmono :
        (FinDist.unifType (Fin n → RM DStar m)).prob
          (fun U => ¬ (Bad₁ (fun i => projTopRest (U i)) ∨
                       Bad₂ (fun i => projTopRest (U i)))) ≤
        (FinDist.unifType (Fin n → RM DStar m)).prob
          (fun U =>
            let Y : RM DStar m :=
              ⟨(∑ i : Fin n, (s i) • (U i).1) + E.1,
               BoolPoly.isDegLe_add
                 (BoolPoly.isDegLe_finset_sum _ _ fun i _ => BoolPoly.isDegLe_smul _ (U i).2) E.2⟩
            flatteningRecover emb t ht U Y = s) := by
      refine FinDist.prob_mono _ fun U hnot => ?_
      exact hgood_rec U (fun h1 => hnot (Or.inl h1)) (fun h2 => hnot (Or.inr h2))
    refine le_trans ?_ hmono
    have hc := FinDist.prob_compl (FinDist.unifType (Fin n → RM DStar m))
      (fun U => Bad₁ (fun i => projTopRest (U i)) ∨ Bad₂ (fun i => projTopRest (U i)))
    have hpush_or :
        (FinDist.unifType (Fin n → RM DStar m)).prob
          (fun U => Bad₁ (fun i => projTopRest (U i)) ∨ Bad₂ (fun i => projTopRest (U i))) =
        (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob (fun ω => Bad₁ ω ∨ Bad₂ ω) := by
      rw [← hpush_ω, FinDist.prob_map]
    have hor := FinDist.prob_or_le (FinDist.unifType (Fin n → ExtForm DStar s_vars)) Bad₁ Bad₂
    linarith
  -- Helper: for any `z : Fin n → (RowIdx → F2)` with `z ≠ 0` and target `w₀ : ColIdx → F2`,
  -- `Pr_ω[(∑ i, catalecticantPhi (z i) (ω i)) = w₀] ≤ 2^{-choose(s_vars - t, DStar - t)}`.
  have hsum_hit : ∀ (z : Fin n → (RowIdx → F2)), z ≠ 0 → ∀ (w₀ : ColIdx → F2),
      (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob
        (fun ω => (∑ i : Fin n, catalecticantPhi t ht (z i) (ω i)) = w₀) ≤
      (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) := by
    intro z hz_ne w₀
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hz_ne
    -- Split `ω` into `ω i₀` and `rest : {i // i ≠ i₀} → ExtForm DStar s_vars`:
    let Rest := {i : Fin n // i ≠ i₀} → ExtForm DStar s_vars
    let eSplit : (ExtForm DStar s_vars × Rest) ≃ (Fin n → ExtForm DStar s_vars) :=
      { toFun := fun ⟨x, rest⟩ i => if h : i = i₀ then x else rest ⟨i, h⟩
        invFun := fun ω => (ω i₀, fun i => ω i.1)
        left_inv := fun ⟨x, rest⟩ => by
          refine Prod.ext (dif_pos rfl) (funext fun i => dif_neg i.2)
        right_inv := fun ω => by
          funext i; by_cases hi : i = i₀
          · subst hi; exact dif_pos rfl
          · exact dif_neg hi }
    rw [← FinDist.map_bijective_unifType eSplit eSplit.bijective, FinDist.prob_map]
    have hunif2 :
        FinDist.unifType (ExtForm DStar s_vars × Rest) =
        (FinDist.unifType (ExtForm DStar s_vars)).prod (FinDist.unifType Rest) := by
      ext ⟨a, b⟩
      rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
        Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
    rw [hunif2]
    unfold FinDist.prob
    rw [expect_prod_swap]
    refine (FinDist.expect_mono _ fun rest => ?_).trans
      (FinDist.expect_const _ (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹)).le
    let w_rest : ColIdx → F2 :=
      w₀ + ∑ i ∈ Finset.univ.erase i₀,
        catalecticantPhi t ht (z i) (eSplit (0, rest) i)
    have hiff_x : ∀ x : ExtForm DStar s_vars,
        ((∑ i : Fin n, catalecticantPhi t ht (z i) (eSplit (x, rest) i)) = w₀) ↔
        (catalecticantPhi t ht (z i₀) x = w_rest) := by
      intro x
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => catalecticantPhi t ht (z i) (eSplit (x, rest) i)) (Finset.mem_univ i₀)]
      have h0 : eSplit (x, rest) i₀ = x := dif_pos rfl
      have hrest_eq : (∑ i ∈ Finset.univ.erase i₀,
          catalecticantPhi t ht (z i) (eSplit (x, rest) i)) =
          ∑ i ∈ Finset.univ.erase i₀,
          catalecticantPhi t ht (z i) (eSplit (0, rest) i) :=
        Finset.sum_congr rfl fun i hi => by
          have hne := Finset.ne_of_mem_erase hi
          simp [eSplit, hne]
      rw [h0, hrest_eq]
      set S_r := ∑ i ∈ Finset.univ.erase i₀, catalecticantPhi t ht (z i) (eSplit (0, rest) i)
      constructor
      · intro h
        have := congrArg (fun v => v + S_r) h
        dsimp [w_rest]
        ext B
        have hB := congrFun this B
        change (catalecticantPhi t ht (z i₀) x B + S_r B) + S_r B = w₀ B + S_r B at hB
        have hcancel : (catalecticantPhi t ht (z i₀) x B + S_r B) + S_r B =
            catalecticantPhi t ht (z i₀) x B := by
          rw [add_assoc, f2_add_self, add_zero]
        rwa [hcancel] at hB
      · intro h
        rw [h]
        dsimp [w_rest]
        ext B
        change (w₀ B + S_r B) + S_r B = w₀ B
        rw [add_assoc, f2_add_self, add_zero]
    have hprob_x :
        (FinDist.unifType (ExtForm DStar s_vars)).expect
          (fun x =>
            @ite ℝ ((∑ i : Fin n, catalecticantPhi t ht (z i) (eSplit (x, rest) i)) = w₀)
              (Classical.propDecidable _) 1 0) =
        (FinDist.unifType (ExtForm DStar s_vars)).prob
          (fun x => catalecticantPhi t ht (z i₀) x = w_rest) := by
      unfold FinDist.prob
      exact FinDist.expect_congr _ fun x _ => ite_congr_iff_aa (hiff_x x)
    rw [hprob_x]
    exact (catalecticantPhi_rank_and_hit t ht (z i₀) hi₀_ne).2 w_rest
  -- Union bound for `Bad₁`: sum over `Finset.univ` (no `Finset.erase`, zero `DecidableEq` diamond!)
  have hBad₁_le :
      (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob Bad₁ ≤
      ((2 : ℝ) ^ (n * s_vars.choose t + R_A)) *
        (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) := by
    have hex_VE : ∃ (rE : ℕ) (vecOf : (Fin rE → F2) → (ColIdx → F2)),
        rE ≤ R_A ∧ ∀ w : V_E, ∃ c : Fin rE → F2, vecOf c = w.1 := by
      refine ⟨Module.finrank F2 V_E,
        fun c => ((Module.finBasis F2 V_E).equivFun.symm c).1, hrk, fun w => ?_⟩
      exact ⟨(Module.finBasis F2 V_E).equivFun w,
        congrArg Subtype.val ((Module.finBasis F2 V_E).equivFun.symm_apply_apply w)⟩
    obtain ⟨rE, vecOf, hrE_le, hsurj_VE⟩ := hex_VE
    let indTerm (c : Fin rE → F2) (z : Fin n → (RowIdx → F2))
        (ω : Fin n → ExtForm DStar s_vars) : ℝ :=
      @ite ℝ (z ≠ 0 ∧ (∑ i : Fin n, catalecticantPhi t ht (z i) (ω i)) = vecOf c)
        (Classical.propDecidable _) 1 0
    unfold FinDist.prob
    have hpt : ∀ ω : Fin n → ExtForm DStar s_vars,
        (@ite ℝ (Bad₁ ω) (Classical.propDecidable _) 1 0) ≤
        ∑ c : Fin rE → F2, ∑ z : Fin n → (RowIdx → F2), indTerm c z ω := by
      intro ω
      by_cases hb : Bad₁ ω
      · rw [@if_pos _ _ hb]
        obtain ⟨w, hw_ne, z, hz_eq⟩ := hb
        have hz_ne : z ≠ 0 := by
          rintro rfl
          apply hw_ne
          rw [← hz_eq]
          ext B
          simp [catalecticantPhi]
        obtain ⟨c_w, hcw_eq⟩ := hsurj_VE w
        have hhit : z ≠ 0 ∧ (∑ i : Fin n, catalecticantPhi t ht (z i) (ω i)) = vecOf c_w :=
          ⟨hz_ne, hz_eq.trans hcw_eq.symm⟩
        have h1 : (1 : ℝ) = indTerm c_w z ω := (@if_pos _ _ hhit).symm
        have hle_z : indTerm c_w z ω ≤ ∑ z' : Fin n → (RowIdx → F2), indTerm c_w z' ω :=
          Finset.single_le_sum (f := fun z' => indTerm c_w z' ω)
            (fun _ _ => by dsimp [indTerm]; split_ifs <;> norm_num) (Finset.mem_univ z)
        have hle_c : (∑ z' : Fin n → (RowIdx → F2), indTerm c_w z' ω) ≤
            ∑ c : Fin rE → F2, ∑ z' : Fin n → (RowIdx → F2), indTerm c z' ω :=
          Finset.single_le_sum
            (f := fun c => ∑ z' : Fin n → (RowIdx → F2), indTerm c z' ω)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp [indTerm]; split_ifs <;> norm_num)
            (Finset.mem_univ c_w)
        exact (le_of_eq h1).trans (hle_z.trans hle_c)
      · rw [@if_neg _ _ hb]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          dsimp [indTerm]; split_ifs <;> norm_num
    refine (FinDist.expect_mono _ fun ω => hpt ω).trans ?_
    have hexp_sum₂ :
        ∀ (c : Fin rE → F2) (S : Finset (Fin n → (RowIdx → F2))),
          (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect
            (fun ω => ∑ z ∈ S, indTerm c z ω) =
          ∑ z ∈ S, (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm c z) := by
      intro c S
      induction S using Finset.induction_on with
      | empty => simp [FinDist.expect_const]
      | @insert z₀ S hnot ih =>
          simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]
    have hexp_sum₁ :
        ∀ (S : Finset (Fin rE → F2)),
          (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect
            (fun ω => ∑ c ∈ S, ∑ z : Fin n → (RowIdx → F2), indTerm c z ω) =
          ∑ c ∈ S, ∑ z : Fin n → (RowIdx → F2),
            (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm c z) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [FinDist.expect_const]
      | @insert c₀ S hnot ih =>
          simp_rw [Finset.sum_insert hnot]
          rw [FinDist.expect_add, hexp_sum₂ c₀ Finset.univ, ih]
    rw [hexp_sum₁ Finset.univ]
    have hterm : ∀ (c : Fin rE → F2) (z : Fin n → (RowIdx → F2)),
        (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm c z) ≤
        (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) := by
      intro c z
      by_cases hz : z = 0
      · have hzero : (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm c z) = 0 := by
          refine (FinDist.expect_congr _ fun ω _ => ?_).trans (FinDist.expect_const _ 0)
          dsimp [indTerm]
          exact if_neg (fun h => h.1 hz)
        rw [hzero]; positivity
      · have heq_p : (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm c z) =
            (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob
              (fun ω => (∑ i : Fin n, catalecticantPhi t ht (z i) (ω i)) = vecOf c) := by
          unfold FinDist.prob
          refine FinDist.expect_congr _ fun ω _ => ?_
          dsimp [indTerm]
          exact ite_congr_iff_aa ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
        rw [heq_p]
        exact hsum_hit z hz (vecOf c)
    have hsum_le :
        (∑ c : Fin rE → F2, ∑ z : Fin n → (RowIdx → F2),
          (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm c z)) ≤
        ∑ _c : Fin rE → F2, ∑ _z : Fin n → (RowIdx → F2),
          (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun z _ => hterm c z
    refine hsum_le.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    gcongr
    have hcard_VE : Fintype.card (Fin rE → F2) ≤ 2 ^ R_A := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hrE_le
    have hcard_Z : Fintype.card (Fin n → (RowIdx → F2)) = 2 ^ (n * s_vars.choose t) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, hRow_card,
        ← pow_mul, Nat.mul_comm]
    have hprod_le :
        Fintype.card (Fin rE → F2) * Fintype.card (Fin n → (RowIdx → F2)) ≤
        2 ^ (n * s_vars.choose t + R_A) := by
      rw [Nat.add_comm _ R_A, pow_add, hcard_Z]
      exact Nat.mul_le_mul_right _ hcard_VE
    exact_mod_cast hprod_le
  -- Union bound for `Bad₂`: sum over `Finset.univ` (no `Finset.erase`, zero `DecidableEq` diamond!)
  have hBad₂_le :
      (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob Bad₂ ≤
      ((2 : ℝ) ^ n) * (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) := by
    let indTerm₂ (c : Fin n → F2) (ω : Fin n → ExtForm DStar s_vars) : ℝ :=
      @ite ℝ (c ≠ 0 ∧ (∑ i : Fin n, catalecticantPhi t ht ((c i) • lam_E) (ω i)) = 0)
        (Classical.propDecidable _) 1 0
    unfold FinDist.prob
    have hpt : ∀ ω : Fin n → ExtForm DStar s_vars,
        (@ite ℝ (Bad₂ ω) (Classical.propDecidable _) 1 0) ≤
        ∑ c : Fin n → F2, indTerm₂ c ω := by
      intro ω
      by_cases hb : Bad₂ ω
      · rw [@if_pos _ _ hb]
        obtain ⟨c, hc_ne, hc0⟩ := hb
        have hc_eq : (∑ i : Fin n, catalecticantPhi t ht ((c i) • lam_E) (ω i)) = 0 := by
          rw [← hc0]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases f2_eq_zero_or_one (c i) with h0 | h1
          · simp [h0, catalecticantPhi]
          · simp [h1, catalecticantPhi]
        have hhit : c ≠ 0 ∧ (∑ i : Fin n, catalecticantPhi t ht ((c i) • lam_E) (ω i)) = 0 :=
          ⟨hc_ne, hc_eq⟩
        have h1 : (1 : ℝ) = indTerm₂ c ω := (@if_pos _ _ hhit).symm
        exact (le_of_eq h1).trans
          (Finset.single_le_sum (f := fun c' => indTerm₂ c' ω)
            (fun _ _ => by dsimp [indTerm₂]; split_ifs <;> norm_num) (Finset.mem_univ c))
      · rw [@if_neg _ _ hb]
        exact Finset.sum_nonneg fun _ _ => by dsimp [indTerm₂]; split_ifs <;> norm_num
    refine (FinDist.expect_mono _ fun ω => hpt ω).trans ?_
    have hexp_sum :
        ∀ (S : Finset (Fin n → F2)),
          (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect
            (fun ω => ∑ c ∈ S, indTerm₂ c ω) =
          ∑ c ∈ S, (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm₂ c) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [FinDist.expect_const]
      | @insert c₀ S hnot ih =>
          simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]
    rw [hexp_sum Finset.univ]
    have hterm : ∀ c ∈ (Finset.univ : Finset (Fin n → F2)),
        (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm₂ c) ≤
        (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) := by
      intro c _
      by_cases hc : c = 0
      · have hzero : (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm₂ c) = 0 := by
          refine (FinDist.expect_congr _ fun ω _ => ?_).trans (FinDist.expect_const _ 0)
          dsimp [indTerm₂]
          exact if_neg (fun h => h.1 hc)
        rw [hzero]; positivity
      · have hz_ne : (fun i => (c i) • lam_E) ≠ 0 := by
          intro h0
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
          have hi₀1 : c i₀ = 1 := by
            rcases f2_eq_zero_or_one (c i₀) with h | h
            · exact (hi₀ h).elim
            · exact h
          have := congrFun h0 i₀
          dsimp at this
          rw [hi₀1, one_smul] at this
          exact hlamE_ne this
        have heq_p : (FinDist.unifType (Fin n → ExtForm DStar s_vars)).expect (indTerm₂ c) =
            (FinDist.unifType (Fin n → ExtForm DStar s_vars)).prob
              (fun ω => (∑ i : Fin n, catalecticantPhi t ht ((c i) • lam_E) (ω i)) = 0) := by
          unfold FinDist.prob
          refine FinDist.expect_congr _ fun ω _ => ?_
          dsimp [indTerm₂]
          exact ite_congr_iff_aa ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
        rw [heq_p]
        exact hsum_hit (fun i => (c i) • lam_E) hz_ne 0
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcn : (Fintype.card (Fin n → F2) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcn]
  linarith

/-! ### Leibniz Rank Bound `rk(M_t(π_{D*}(E)|_A)) ≤ R_s(t)` and Odd-Degree Bound -/

/-- Leibniz rank bound `R_s(t)` from Theorem 5.3(2) (`cryptanalysis.tex`). -/
def flatteningRankBound (s_vars dStar h_mask L_sum t : ℕ) : ℕ :=
  L_sum *
    ∑ tv ∈ (Finset.univ : Finset (Fin h_mask → Fin (dStar + 1))).filter
        (fun tv => (∑ τ : Fin h_mask, (tv τ).1) = t),
      ∏ τ : Fin h_mask, min (s_vars.choose (tv τ).1) (s_vars.choose (dStar - (tv τ).1))

/-- Interior contraction `∂_A(f) ∈ Λ^{D - |A|}(𝔽₂^s)` for `|A| ≤ D`. -/
def intDeriv {D s_vars : ℕ} (A : Finset (Fin s_vars)) (hA : A.card ≤ D)
    (f : ExtForm D s_vars) : ExtForm (D - A.card) s_vars :=
  fun B =>
    if hdisj : Disjoint A B.1 then
      f ⟨A ∪ B.1, by rw [Finset.card_union_of_disjoint hdisj, B.2, Nat.add_sub_cancel' hA]⟩
    else 0

/-- Extensionality for dependent pairs of `Finset.attach`-style subtypes. -/
private lemma sigma_attach_ext {α β : Type*} {s : Finset α} {t : α → Finset β}
    (x y : Σ a : {a // a ∈ s}, {b // b ∈ t a.1})
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨⟨xa, hxa⟩, ⟨xb, hxb⟩⟩
  rcases y with ⟨⟨ya, hya⟩, ⟨yb, hyb⟩⟩
  dsimp at h1 h2
  subst h1; subst h2
  rfl

/-- Iterated Leibniz rule on `extWedge`: for `α ∈ Λ^{d₁}(𝔽₂^s)` and `β ∈ Λ^{d₂}(𝔽₂^s)`,
`∂_A(α ∧ β) = ∑_{A₁ ⊆ A, |A₁| ≤ d₁, |A \ A₁| ≤ d₂} ∂_{A₁}(α) ∧ ∂_{A \ A₁}(β)`. -/
private lemma intDeriv_extWedge {d₁ d₂ s_vars : ℕ}
    (A : Finset (Fin s_vars)) (hA : A.card ≤ d₁ + d₂)
    (α : ExtForm d₁ s_vars) (β : ExtForm d₂ s_vars) :
    intDeriv A hA (extWedge α β) =
      ∑ A₁ ∈ (A.powerset.filter (fun A₁ => A₁.card ≤ d₁ ∧ (A \ A₁).card ≤ d₂)).attach,
        extCast (by
          have hsub : A₁.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp A₁.2).1
          have hleA : A₁.1.card ≤ A.card := Finset.card_le_card hsub
          have hc1 := (Finset.mem_filter.mp A₁.2).2.1
          have hc2 := (Finset.mem_filter.mp A₁.2).2.2
          have hcs : (A \ A₁.1).card = A.card - A₁.1.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          omega)
          (extWedge
            (intDeriv A₁.1 (Finset.mem_filter.mp A₁.2).2.1 α)
            (intDeriv (A \ A₁.1) (Finset.mem_filter.mp A₁.2).2.2 β)) := by
  ext ⟨B, hB⟩
  rw [Finset.sum_apply]
  unfold intDeriv
  by_cases hdisj : Disjoint A B
  · rw [dif_pos hdisj]
    unfold extWedge
    dsimp only [extCast, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    -- Bijection between `S ∈ (A ∪ B).powersetCard d₁` and pairs `(A₁, B₁)` where
    -- `A₁ ⊆ A` (`|A₁| ≤ d₁`, `|A \ A₁| ≤ d₂`) and `B₁ ∈ B.powersetCard (d₁ - |A₁|)`:
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun S _ =>
        let A₁ := S.1 ∩ A
        let B₁ := S.1 ∩ B
        have hS_sub : S.1 ⊆ A ∪ B := (Finset.mem_powersetCard.mp S.2).1
        have hS_card : S.1.card = d₁ := (Finset.mem_powersetCard.mp S.2).2
        have hS_part : S.1 = A₁ ∪ B₁ := by
          dsimp [A₁, B₁]; rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS_sub]
        have hd_AB₁ : Disjoint A₁ B₁ :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
        have hcard_sum : A₁.card + B₁.card = d₁ := by
          rw [← Finset.card_union_of_disjoint hd_AB₁, ← hS_part, hS_card]
        have hA₁_le : A₁.card ≤ d₁ := by omega
        have hA₁_le_A : A₁.card ≤ A.card :=
          Finset.card_le_card (show A₁ ⊆ A from Finset.inter_subset_right)
        have hB₁_le_B : B₁.card ≤ B.card :=
          Finset.card_le_card (show B₁ ⊆ B from Finset.inter_subset_right)
        have hA₂_le : (A \ A₁).card ≤ d₂ := by
          have hcs : (A \ A₁).card = A.card - A₁.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (show A₁ ⊆ A from Finset.inter_subset_right)]
          rw [hcs]
          rw [hB] at hB₁_le_B
          omega
        have hB₁_card : B₁.card = d₁ - A₁.card := by omega
        ⟨⟨A₁, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hA₁_le, hA₂_le⟩⟩,
         ⟨B₁, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hB₁_card⟩⟩⟩)
      (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun S₁ _ S₂ _ hEq => by
        have hA_eq : S₁.1 ∩ A = S₂.1 ∩ A := congrArg (fun q => q.1.1) hEq
        have hB_eq : S₁.1 ∩ B = S₂.1 ∩ B := congrArg (fun q => q.2.1) hEq
        have h1 : S₁.1 ⊆ A ∪ B := (Finset.mem_powersetCard.mp S₁.2).1
        have h2 : S₂.1 ⊆ A ∪ B := (Finset.mem_powersetCard.mp S₂.2).1
        apply Subtype.ext
        rw [← Finset.inter_eq_left.mpr h1, ← Finset.inter_eq_left.mpr h2,
          Finset.inter_union_distrib_left, Finset.inter_union_distrib_left, hA_eq, hB_eq])
      (fun q _ => by
        rcases q with ⟨q1, q2⟩
        let A₁ := q1.1
        let B₁ := q2.1
        have hA₁_sub : A₁ ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp q1.2).1
        have hA₁_le : A₁.card ≤ d₁ := (Finset.mem_filter.mp q1.2).2.1
        have hB₁_sub : B₁ ⊆ B := (Finset.mem_powersetCard.mp q2.2).1
        have hB₁_card : B₁.card = d₁ - A₁.card := (Finset.mem_powersetCard.mp q2.2).2
        have hd_u : Disjoint A₁ B₁ := Disjoint.mono hA₁_sub hB₁_sub hdisj
        have hu_sub : A₁ ∪ B₁ ⊆ A ∪ B := Finset.union_subset_union hA₁_sub hB₁_sub
        have hu_card : (A₁ ∪ B₁).card = d₁ := by
          rw [Finset.card_union_of_disjoint hd_u, hB₁_card, Nat.add_sub_cancel' hA₁_le]
        refine ⟨⟨A₁ ∪ B₁, Finset.mem_powersetCard.mpr ⟨hu_sub, hu_card⟩⟩, Finset.mem_univ _, ?_⟩
        have hiA : (A₁ ∪ B₁) ∩ A = A₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ => hx.resolve_right
                   (fun hxB₁ => Finset.disjoint_left.mp hdisj hxA (hB₁_sub hxB₁)),
                 fun hx => ⟨Or.inl hx, hA₁_sub hx⟩⟩
        have hiB : (A₁ ∪ B₁) ∩ B = B₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxB⟩ => hx.resolve_left
                   (fun hxA₁ => Finset.disjoint_left.mp hdisj (hA₁_sub hxA₁) hxB),
                 fun hx => ⟨Or.inr hx, hB₁_sub hx⟩⟩
        dsimp only
        exact sigma_attach_ext
          (s := A.powerset.filter (fun A₁ => A₁.card ≤ d₁ ∧ (A \ A₁).card ≤ d₂))
          (t := fun A₁ => B.powersetCard (d₁ - A₁.card)) _ _ hiA hiB)
      (fun S _ => by
        dsimp only
        have hS_sub : S.1 ⊆ A ∪ B := (Finset.mem_powersetCard.mp S.2).1
        have hd1 : Disjoint (S.1 ∩ A) (S.1 ∩ B) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
        have hd2 : Disjoint (A \ (S.1 ∩ A)) (B \ (S.1 ∩ B)) :=
          Disjoint.mono sdiff_subset sdiff_subset hdisj
        rw [dif_pos hd1, dif_pos hd2]
        congr 1
        · congr 1; apply Subtype.ext; dsimp only
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS_sub]
        · congr 1; apply Subtype.ext; dsimp only
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro ⟨hxAB, hxnotS⟩
            rcases hxAB with hxA | hxB
            · exact Or.inl ⟨hxA, fun h => hxnotS h.1⟩
            · exact Or.inr ⟨hxB, fun h => hxnotS h.1⟩
          · rintro (⟨hxA, hnot⟩ | ⟨hxB, hnot⟩)
            · exact ⟨Or.inl hxA, fun hxS => hnot ⟨hxS, hxA⟩⟩
            · exact ⟨Or.inr hxB, fun hxS => hnot ⟨hxS, hxB⟩⟩)
  · rw [dif_neg hdisj]
    symm
    dsimp only [extCast, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    unfold extWedge
    dsimp only
    rw [Finset.sum_sigma']
    -- Move to an unattached pair sum over `P_good ⊆ A.powerset ×ˢ B.powerset` where both
    -- disjointness conditions hold (outside `P_good`, the `dite` summand is `0`):
    let P_good : Finset (Finset (Fin s_vars) × Finset (Fin s_vars)) :=
      (A.powerset ×ˢ B.powerset).filter fun p =>
        p.1.card ≤ d₁ ∧ (A \ p.1).card ≤ d₂ ∧ p.2.card = d₁ - p.1.card ∧
        Disjoint p.1 p.2 ∧ Disjoint (A \ p.1) (B \ p.2)
    let termPair : Finset (Fin s_vars) × Finset (Fin s_vars) → F2 := fun p =>
      (if h1 : (p.1 ∪ p.2).card = d₁ then α ⟨p.1 ∪ p.2, h1⟩ else 0) *
      (if h2 : ((A \ p.1) ∪ (B \ p.2)).card = d₂ then β ⟨(A \ p.1) ∪ (B \ p.2), h2⟩ else 0)
    have hto_good :
        (∑ q ∈ (A.powerset.filter (fun A₁ => A₁.card ≤ d₁ ∧ (A \ A₁).card ≤ d₂)).attach.sigma
            (fun A₁ => (B.powersetCard (d₁ - A₁.1.card)).attach),
          (if hdisj₁ : Disjoint q.1.1 q.2.1 then
            α ⟨q.1.1 ∪ q.2.1, by
              rw [Finset.card_union_of_disjoint hdisj₁, (Finset.mem_powersetCard.mp q.2.2).2,
                Nat.add_sub_cancel' (Finset.mem_filter.mp q.1.2).2.1]⟩
           else 0) *
          (if hdisj₂ : Disjoint (A \ q.1.1) (B \ q.2.1) then
            β ⟨(A \ q.1.1) ∪ (B \ q.2.1), by
              have hA₁_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp q.1.2).1
              have hA₁_le_A : q.1.1.card ≤ A.card := Finset.card_le_card hA₁_sub
              have hA₁_le_d₁ : q.1.1.card ≤ d₁ := (Finset.mem_filter.mp q.1.2).2.1
              have hB₁_sub := (Finset.mem_powersetCard.mp q.2.2).1
              have hB₁_card := (Finset.mem_powersetCard.mp q.2.2).2
              have hB_ge : d₁ - q.1.1.card ≤ B.card :=
                hB₁_card ▸ Finset.card_le_card hB₁_sub
              rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_sdiff,
                Finset.inter_eq_left.mpr hA₁_sub, Finset.card_sdiff,
                Finset.inter_eq_left.mpr hB₁_sub, hB₁_card]
              rw [hB] at hB_ge ⊢
              omega⟩
           else 0)) =
        ∑ p ∈ P_good, termPair p := by
      let S_filt :=
        ((A.powerset.filter (fun A₁ => A₁.card ≤ d₁ ∧ (A \ A₁).card ≤ d₂)).attach.sigma
          (fun A₁ => (B.powersetCard (d₁ - A₁.1.card)).attach)).filter
          (fun q => Disjoint q.1.1 q.2.1 ∧ Disjoint (A \ q.1.1) (B \ q.2.1))
      rw [← Finset.sum_subset (Finset.filter_subset _ _ : S_filt ⊆ _)]
      · refine Finset.sum_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_ ?_
        · intro q hq
          have hqf := Finset.mem_filter.mp hq
          have hA₁ := Finset.mem_filter.mp q.1.2
          have hB₁ := Finset.mem_powersetCard.mp q.2.2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hA₁.1, Finset.mem_powerset.mpr hB₁.1⟩,
             hA₁.2.1, hA₁.2.2, hB₁.2, hqf.2.1, hqf.2.2⟩
        · intro q₁ _ q₂ _ hEq
          rcases q₁ with ⟨a₁, b₁⟩
          rcases q₂ with ⟨a₂, b₂⟩
          have h1 : a₁ = a₂ := Subtype.ext (Prod.mk.inj hEq).1
          subst h1
          exact congrArg (Sigma.mk a₁) (Subtype.ext (Prod.mk.inj hEq).2)
        · intro p hp
          obtain ⟨hp_prod, hc1, hc2, hcb, hd1, hd2⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp_prod
          let A₁_sub : {x // x ∈ A.powerset.filter (fun A₁ => A₁.card ≤ d₁ ∧ (A \ A₁).card ≤ d₂)} :=
            ⟨p.1, Finset.mem_filter.mpr ⟨hpA, hc1, hc2⟩⟩
          let B₁_sub : {x // x ∈ B.powersetCard (d₁ - A₁_sub.1.card)} :=
            ⟨p.2, Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpB, hcb⟩⟩
          exact ⟨⟨A₁_sub, B₁_sub⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, hd1, hd2⟩,
            Prod.eta p⟩
        · intro q hq
          obtain ⟨_, hd1, hd2⟩ := Finset.mem_filter.mp hq
          dsimp only [termPair]
          have hcard1 : (q.1.1 ∪ q.2.1).card = d₁ := by
            rw [Finset.card_union_of_disjoint hd1, (Finset.mem_powersetCard.mp q.2.2).2,
              Nat.add_sub_cancel' (Finset.mem_filter.mp q.1.2).2.1]
          have hcard2 : ((A \ q.1.1) ∪ (B \ q.2.1)).card = d₂ := by
            have hA₁_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp q.1.2).1
            have hA₁_le_A : q.1.1.card ≤ A.card := Finset.card_le_card hA₁_sub
            have hA₁_le_d₁ : q.1.1.card ≤ d₁ := (Finset.mem_filter.mp q.1.2).2.1
            have hB₁_sub := (Finset.mem_powersetCard.mp q.2.2).1
            have hB₁_card := (Finset.mem_powersetCard.mp q.2.2).2
            have hB_ge : d₁ - q.1.1.card ≤ B.card :=
              hB₁_card ▸ Finset.card_le_card hB₁_sub
            rw [Finset.card_union_of_disjoint hd2, Finset.card_sdiff,
              Finset.inter_eq_left.mpr hA₁_sub, Finset.card_sdiff,
              Finset.inter_eq_left.mpr hB₁_sub, hB₁_card]
            rw [hB] at hB_ge ⊢
            omega
          rw [dif_pos hd1, dif_pos hd2, dif_pos hcard1, dif_pos hcard2]
      · intro q _ hnot
        have hnd : ¬ (Disjoint q.1.1 q.2.1 ∧ Disjoint (A \ q.1.1) (B \ q.2.1)) :=
          fun h => hnot (Finset.mem_filter.mpr ⟨by
            exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, h⟩)
        by_cases hd1 : Disjoint q.1.1 q.2.1
        · have hd2 : ¬ Disjoint (A \ q.1.1) (B \ q.2.1) := fun h => hnd ⟨hd1, h⟩
          rw [dif_neg hd2, mul_zero]
        · rw [dif_neg hd1, zero_mul]
    rw [hto_good]
    -- Pick `x₀ ∈ A ∩ B` and pair `x₀ ∈ p.1` with `x₀ ∉ p.1` via `(A₁, B₁) ↦ (A₁.erase x₀, insert x₀ B₁)`:
    obtain ⟨x₀, hxAB⟩ := Finset.not_disjoint_iff.mp hdisj
    have hxA : x₀ ∈ A := hxAB.1
    have hxB : x₀ ∈ B := hxAB.2
    rw [← Finset.sum_filter_add_sum_filter_not P_good (fun p => x₀ ∈ p.1)]
    have hpair_eq :
        (∑ p ∈ P_good.filter (fun p => x₀ ∈ p.1), termPair p) =
        ∑ p ∈ P_good.filter (fun p => x₀ ∉ p.1), termPair p := by
      refine Finset.sum_bij (fun p _ => (p.1.erase x₀, insert x₀ p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_good, hx1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_prod, hc1, hc2, hcb, hd1, hd2⟩ := Finset.mem_filter.mp hp_good
        have hpA : p.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hp_prod).1
        have hpB : p.2 ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hp_prod).2
        have hx_not2 : x₀ ∉ p.2 := Finset.disjoint_left.mp hd1 hx1
        have hpos1 : 1 ≤ p.1.card := Finset.card_pos.mpr ⟨x₀, hx1⟩
        have hB_ge : d₁ - p.1.card + 1 ≤ B.card := by
          have hmem_sdiff : x₀ ∈ B \ p.2 := Finset.mem_sdiff.mpr ⟨hxB, hx_not2⟩
          have hpos_sd : 1 ≤ (B \ p.2).card := Finset.card_pos.mpr ⟨x₀, hmem_sdiff⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpB, hcb] at hpos_sd
          omega
        have hsdiff_A : A \ (p.1.erase x₀) = insert x₀ (A \ p.1) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hy : y = x₀
          · subst hy; simp [hxA, hx1]
          · simp [hy]
        have hsdiff_B : B \ (insert x₀ p.2) = (B \ p.2).erase x₀ := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          Finset.notMem_erase x₀ p.1⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x₀ p.1).trans hpA),
             Finset.mem_powerset.mpr (Finset.insert_subset hxB hpB)⟩
        · exact (Finset.card_erase_le).trans hc1
        · rw [hsdiff_A, Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hx1),
            Finset.card_sdiff, Finset.inter_eq_left.mpr hpA]
          have hp_le_A : p.1.card ≤ A.card := Finset.card_le_card hpA
          rw [hB] at hB_ge
          omega
        · rw [Finset.card_insert_of_notMem hx_not2, Finset.card_erase_of_mem hx1, hcb]
          omega
        · rw [Finset.disjoint_left]
          intro y hy
          obtain ⟨hy_ne, hy1⟩ := Finset.mem_erase.mp hy
          rw [Finset.mem_insert]
          exact not_or.mpr ⟨hy_ne, Finset.disjoint_left.mp hd1 hy1⟩
        · rw [hsdiff_A, hsdiff_B, Finset.disjoint_left]
          intro y hy
          rcases Finset.mem_insert.mp hy with hEq_y | hyA'
          · rw [hEq_y]; exact Finset.notMem_erase x₀ _
          · intro hyB'
            exact Finset.disjoint_left.mp hd2 hyA' (Finset.mem_of_mem_erase hyB')
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hx1 : x₀ ∈ p₁.1 := (Finset.mem_filter.mp hp₁).2
        have hx2 : x₀ ∈ p₂.1 := (Finset.mem_filter.mp hp₂).2
        have hd1 : Disjoint p₁.1 p₁.2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2.2.2.1
        have hd2 : Disjoint p₂.1 p₂.2 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2.2.2.1
        have hnot1 : x₀ ∉ p₁.2 := Finset.disjoint_left.mp hd1 hx1
        have hnot2 : x₀ ∉ p₂.2 := Finset.disjoint_left.mp hd2 hx2
        refine Prod.ext ?_ ?_
        · rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, (Prod.mk.inj hEq).1]
        · rw [← Finset.erase_insert hnot1, ← Finset.erase_insert hnot2, (Prod.mk.inj hEq).2]
      · intro q hq
        obtain ⟨hq_good, hx_not1⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq_prod, hc1, hc2, hcb, hd1, hd2⟩ := Finset.mem_filter.mp hq_good
        have hqA : q.1 ⊆ A := Finset.mem_powerset.mp (Finset.mem_product.mp hq_prod).1
        have hqB : q.2 ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hq_prod).2
        have hx_in_sdiffA : x₀ ∈ A \ q.1 := Finset.mem_sdiff.mpr ⟨hxA, hx_not1⟩
        have hx_not_sdiffB : x₀ ∉ B \ q.2 := Finset.disjoint_left.mp hd2 hx_in_sdiffA
        have hx2 : x₀ ∈ q.2 := by
          by_contra hnot2
          exact hx_not_sdiffB (Finset.mem_sdiff.mpr ⟨hxB, hnot2⟩)
        have hpos2 : 1 ≤ q.2.card := Finset.card_pos.mpr ⟨x₀, hx2⟩
        have hsdiff_A : A \ (insert x₀ q.1) = (A \ q.1).erase x₀ := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hsdiff_B : B \ (q.2.erase x₀) = insert x₀ (B \ q.2) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hy : y = x₀
          · subst hy; simp [hxB, hx2]
          · simp [hy]
        refine ⟨(insert x₀ q.1, q.2.erase x₀),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
            Finset.mem_insert_self x₀ q.1⟩, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxA hqA),
             Finset.mem_powerset.mpr ((Finset.erase_subset x₀ q.2).trans hqB)⟩
        · rw [Finset.card_insert_of_notMem hx_not1]; omega
        · rw [hsdiff_A]; exact (Finset.card_erase_le).trans hc2
        · rw [Finset.card_erase_of_mem hx2, Finset.card_insert_of_notMem hx_not1]; omega
        · rw [Finset.disjoint_left]
          intro y hy
          rcases Finset.mem_insert.mp hy with hEq_y | hy1
          · rw [hEq_y]; exact Finset.notMem_erase x₀ q.2
          · intro hy2
            exact Finset.disjoint_left.mp hd1 hy1 (Finset.mem_of_mem_erase hy2)
        · rw [hsdiff_A, hsdiff_B, Finset.disjoint_left]
          intro y hy
          obtain ⟨hy_ne, hyA'⟩ := Finset.mem_erase.mp hy
          rw [Finset.mem_insert]
          exact not_or.mpr ⟨hy_ne, Finset.disjoint_left.mp hd2 hyA'⟩
        · exact Prod.ext (Finset.erase_insert hx_not1) (Finset.insert_erase hx2)
      · intro p hp
        obtain ⟨hp_good, hx1⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, _, _, _, hd1, _⟩ := Finset.mem_filter.mp hp_good
        have hx_not2 : x₀ ∉ p.2 := Finset.disjoint_left.mp hd1 hx1
        have hu1 : (p.1.erase x₀) ∪ (insert x₀ p.2) = p.1 ∪ p.2 := by
          ext y; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hy : y = x₀
          · subst hy; simp [hx1]
          · simp [hy]
        have hu2 : (A \ (p.1.erase x₀)) ∪ (B \ (insert x₀ p.2)) = (A \ p.1) ∪ (B \ p.2) := by
          ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hy : y = x₀
          · subst hy; simp [hxA, hxB, hx1, hx_not2]
          · simp [hy]
        dsimp only [termPair]
        rw [hu1, hu2]
    rw [hpair_eq]
    exact f2_add_self _

private lemma intDeriv_add {D s_vars : ℕ} (A : Finset (Fin s_vars)) (hA : A.card ≤ D)
    (f g : ExtForm D s_vars) :
    intDeriv A hA (f + g) = intDeriv A hA f + intDeriv A hA g := by
  ext B; unfold intDeriv; by_cases h : Disjoint A B.1 <;> simp [h]

private lemma intDeriv_smul {D s_vars : ℕ} (A : Finset (Fin s_vars)) (hA : A.card ≤ D)
    (c : F2) (f : ExtForm D s_vars) :
    intDeriv A hA (c • f) = c • intDeriv A hA f := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · ext B; unfold intDeriv; by_cases h : Disjoint A B.1 <;> simp [h]
  · ext B; simp

private lemma intDeriv_zero {D s_vars : ℕ} (A : Finset (Fin s_vars)) (hA : A.card ≤ D) :
    intDeriv A hA (0 : ExtForm D s_vars) = 0 := by
  ext B; unfold intDeriv; by_cases h : Disjoint A B.1 <;> simp [h]

private lemma intDeriv_sum {ι : Type*} (s : Finset ι) {D s_vars : ℕ}
    (A : Finset (Fin s_vars)) (hA : A.card ≤ D) (f : ι → ExtForm D s_vars) :
    intDeriv A hA (∑ i ∈ s, f i) = ∑ i ∈ s, intDeriv A hA (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact intDeriv_zero A hA
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, intDeriv_add, ih, Finset.sum_insert hi]

private lemma intDeriv_extCast {D₁ D₂ s_vars : ℕ} (h : D₁ = D₂)
    (A : Finset (Fin s_vars)) (hA₁ : A.card ≤ D₁) (hA₂ : A.card ≤ D₂)
    (f : ExtForm D₁ s_vars) :
    intDeriv A hA₂ (extCast h f) =
      extCast (by omega : D₁ - A.card = D₂ - A.card) (intDeriv A hA₁ f) := by
  subst h; rfl

/-- Span of `{extCast h (extWedge u₁ u₂) : u₁ ∈ U₁, u₂ ∈ U₂}` has dimension at most
`finrank U₁ * finrank U₂`. -/
private lemma finrank_span_extWedge_le
    {d₁ d₂ D s_vars : ℕ} (h : d₁ + d₂ = D)
    (U₁ : Submodule F2 (ExtForm d₁ s_vars))
    (U₂ : Submodule F2 (ExtForm d₂ s_vars)) :
    Module.finrank F2
      (Submodule.span F2
        {ω : ExtForm D s_vars | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ω = extCast h (extWedge u₁ u₂)}) ≤
      Module.finrank F2 U₁ * Module.finrank F2 U₂ := by
  let r₁ := Module.finrank F2 U₁
  let r₂ := Module.finrank F2 U₂
  let b₁ := Module.finBasis F2 U₁
  let b₂ := Module.finBasis F2 U₂
  let Ψ : ((Fin r₁ × Fin r₂) → F2) →ₗ[F2] ExtForm D s_vars :=
    { toFun := fun c =>
        ∑ p : Fin r₁ × Fin r₂,
          (c p) • extCast h (extWedge (b₁ p.1).1 (b₂ p.2).1)
      map_add' := fun c₁ c₂ => by
        simp_rw [Pi.add_apply, add_smul]; exact Finset.sum_add_distrib
      map_smul' := fun a c => by
        rcases f2_eq_zero_or_one a with rfl | rfl <;> simp }
  have hsub :
      Submodule.span F2
        {ω : ExtForm D s_vars | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, ω = extCast h (extWedge u₁ u₂)} ≤
      LinearMap.range Ψ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    let c₁ : Fin r₁ → F2 := b₁.equivFun ⟨u₁, hu₁⟩
    let c₂ : Fin r₂ → F2 := b₂.equivFun ⟨u₂, hu₂⟩
    have hu₁_eq : u₁ = ∑ i : Fin r₁, (c₁ i) • (b₁ i).1 := by
      have hrep : u₁ = (∑ i : Fin r₁, (c₁ i) • b₁ i).1 :=
        congrArg Subtype.val (b₁.sum_equivFun ⟨u₁, hu₁⟩).symm
      rw [hrep]
      induction (Finset.univ : Finset (Fin r₁)) using Finset.induction_on with
      | empty => rfl
      | @insert i S hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact congrArg (fun z => ((c₁ i) • (b₁ i).1) + z) ih
    have hu₂_eq : u₂ = ∑ j : Fin r₂, (c₂ j) • (b₂ j).1 := by
      have hrep : u₂ = (∑ j : Fin r₂, (c₂ j) • b₂ j).1 :=
        congrArg Subtype.val (b₂.sum_equivFun ⟨u₂, hu₂⟩).symm
      rw [hrep]
      induction (Finset.univ : Finset (Fin r₂)) using Finset.induction_on with
      | empty => rfl
      | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          exact congrArg (fun z => ((c₂ j) • (b₂ j).1) + z) ih
    refine ⟨fun p => c₁ p.1 * c₂ p.2, ?_⟩
    dsimp [Ψ]
    rw [hu₁_eq, hu₂_eq, extWedge_sum_left]
    simp_rw [extWedge_sum_right, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [extWedge_smul_left, extWedge_smul_right, map_smul, map_smul, smul_smul]
  refine (Submodule.finrank_mono hsub).trans ?_
  have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrn
  dsimp only [r₁, r₂] at hrn
  omega

/-- Single-summand Leibniz bound `B(h, t)` without the outer `L_sum` factor. -/
private def singleProdRankBound (s_vars dStar h t : ℕ) : ℕ :=
  ∑ tv ∈ (Finset.univ : Finset (Fin h → Fin (dStar + 1))).filter
      (fun tv => (∑ τ : Fin h, (tv τ).1) = t),
    ∏ τ : Fin h, min (s_vars.choose (tv τ).1) (s_vars.choose (dStar - (tv τ).1))

/-- Inductive Leibniz submodule bound for a single `h`-fold product `extProd h α`:
there exists a submodule `W ≤ ExtForm (h * dStar - t) s_vars` containing
`intDeriv A.1 (A.2.le.trans ht) (extProd h α)` for all `|A| = t` with
`finrank W ≤ singleProdRankBound s_vars dStar h t`. -/
private lemma exists_submodule_intDeriv_extProd_le {s_vars dStar : ℕ} :
    ∀ (h : ℕ) (α : Fin h → ExtForm dStar s_vars) (t : ℕ) (ht : t ≤ h * dStar),
      ∃ W : Submodule F2 (ExtForm (h * dStar - t) s_vars),
        (∀ A : {S : Finset (Fin s_vars) // S.card = t},
          extCast (by rw [A.2]) (intDeriv A.1 (A.2.le.trans ht) (extProd h α)) ∈ W) ∧
        Module.finrank F2 W ≤ singleProdRankBound s_vars dStar h t
  | 0, α, t, ht => by
      have ht0 : t = 0 := by omega
      subst ht0
      refine ⟨⊤, fun _ => trivial, ?_⟩
      have hdim : Module.finrank F2 (⊤ : Submodule F2 (ExtForm (0 * dStar - 0) s_vars)) = 1 := by
        rw [finrank_top, Module.finrank_fintype_fun_eq_card]
        have hc : Fintype.card {S : Finset (Fin s_vars) // S.card = 0 * dStar - 0} = 1 := by
          have heq : {S : Finset (Fin s_vars) // S.card = 0 * dStar - 0} ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => ⟨∅, by simp⟩
              left_inv := fun ⟨S, hS⟩ => Subtype.ext (Finset.card_eq_zero.mp (by simpa using hS)).symm
              right_inv := fun _ => rfl }
          rw [Fintype.card_congr heq, Fintype.card_unit]
        rw [hc]
      rw [hdim]
      unfold singleProdRankBound
      have hmem0 : (Fin.elim0 : Fin 0 → Fin (dStar + 1)) ∈
          (Finset.univ : Finset (Fin 0 → Fin (dStar + 1))).filter
            (fun tv => (∑ τ : Fin 0, (tv τ).1) = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      have h1 : 1 = ∏ τ : Fin 0,
          min (s_vars.choose ((Fin.elim0 : Fin 0 → Fin (dStar + 1)) τ).1)
            (s_vars.choose (dStar - ((Fin.elim0 : Fin 0 → Fin (dStar + 1)) τ).1)) := by simp
      refine le_trans (le_of_eq h1)
        (Finset.single_le_sum
          (f := fun tv : Fin 0 → Fin (dStar + 1) =>
            ∏ τ : Fin 0, min (s_vars.choose (tv τ).1) (s_vars.choose (dStar - (tv τ).1)))
          (fun _ _ => Nat.zero_le _) hmem0)
  | h + 1, α, t, ht => by
      let α_init : Fin h → ExtForm dStar s_vars := fun i => α i.castSucc
      let γ : ExtForm dStar s_vars := α (Fin.last h)
      -- Valid last-factor degree choices `k : Fin (dStar + 1)` with `k.1 ≤ t` and `t - k.1 ≤ h * dStar`:
      let ValidK : Finset (Fin (dStar + 1)) :=
        Finset.univ.filter (fun k : Fin (dStar + 1) => k.1 ≤ t ∧ t - k.1 ≤ h * dStar)
      -- For each `k ∈ ValidK`, pick `W₁(k)` from the IH and `W₂(k)` for `γ`:
      have hIH_k : ∀ (k : Fin (dStar + 1)) (hk : k ∈ ValidK),
          ∃ W_k : Submodule F2 (ExtForm ((h + 1) * dStar - t) s_vars),
            (∀ (A₁ : Finset (Fin s_vars)) (hA₁_card : A₁.card = t - k.1)
               (A₂ : Finset (Fin s_vars)) (hA₂_card : A₂.card = k.1),
               have h1 : A₁.card ≤ h * dStar := by
                 rw [hA₁_card]; exact (Finset.mem_filter.mp hk).2.2
               have h2 : A₂.card ≤ dStar := by rw [hA₂_card]; omega
               extCast (by
                 have hk' := (Finset.mem_filter.mp hk).2
                 rw [hA₁_card, hA₂_card]; simp only [Nat.add_mul]; omega)
                 (extWedge (intDeriv A₁ h1 (extProd h α_init)) (intDeriv A₂ h2 γ)) ∈ W_k) ∧
            Module.finrank F2 W_k ≤
              singleProdRankBound s_vars dStar h (t - k.1) *
                min (s_vars.choose k.1) (s_vars.choose (dStar - k.1)) := by
        intro k hk
        obtain ⟨hk_le_t, htk_le⟩ := (Finset.mem_filter.mp hk).2
        obtain ⟨W₁, hW₁_mem, hW₁_rk⟩ :=
          exists_submodule_intDeriv_extProd_le h α_init (t - k.1) htk_le
        let Ψ₂ : ({S : Finset (Fin s_vars) // S.card = k.1} → F2) →ₗ[F2]
            ExtForm (dStar - k.1) s_vars :=
          { toFun := fun c =>
              ∑ C : {S : Finset (Fin s_vars) // S.card = k.1},
                (c C) • extCast (by rw [C.2]) (intDeriv C.1 (by rw [C.2]; omega) γ)
            map_add' := fun c₁ c₂ => by
              simp_rw [Pi.add_apply, add_smul]; exact Finset.sum_add_distrib
            map_smul' := fun a c => by
              rcases f2_eq_zero_or_one a with rfl | rfl <;> simp }
        let W₂ : Submodule F2 (ExtForm (dStar - k.1) s_vars) := LinearMap.range Ψ₂
        have hW₂_rk : Module.finrank F2 W₂ ≤
            min (s_vars.choose k.1) (s_vars.choose (dStar - k.1)) := by
          refine le_min ?_ ?_
          · have hcardC : Fintype.card {S : Finset (Fin s_vars) // S.card = k.1} =
                s_vars.choose k.1 := by
              have heq : {S : Finset (Fin s_vars) // S.card = k.1} ≃
                  {S // S ∈ (Finset.univ : Finset (Fin s_vars)).powersetCard k.1} :=
                { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
                  invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin]
            have hrn₂ := LinearMap.finrank_range_add_finrank_ker Ψ₂
            rw [Module.finrank_fintype_fun_eq_card, hcardC] at hrn₂
            dsimp only [W₂]
            omega
          · have hle := Submodule.finrank_le W₂
            have hcardD : Fintype.card {S : Finset (Fin s_vars) // S.card = dStar - k.1} =
                s_vars.choose (dStar - k.1) := by
              have heq : {S : Finset (Fin s_vars) // S.card = dStar - k.1} ≃
                  {S // S ∈ (Finset.univ : Finset (Fin s_vars)).powersetCard (dStar - k.1)} :=
                { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
                  invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin]
            rwa [Module.finrank_fintype_fun_eq_card, hcardD] at hle
        have hdeg_sum : (h * dStar - (t - k.1)) + (dStar - k.1) = (h + 1) * dStar - t := by
          have : k.1 ≤ dStar := by omega
          simp only [Nat.add_mul]; omega
        let W_k : Submodule F2 (ExtForm ((h + 1) * dStar - t) s_vars) :=
          Submodule.span F2
            {ω | ∃ u₁ ∈ W₁, ∃ u₂ ∈ W₂, ω = extCast hdeg_sum (extWedge u₁ u₂)}
        refine ⟨W_k, ?_, ?_⟩
        · intro A₁ hA₁_card A₂ hA₂_card h1 h2
          have hu₁ : extCast (by rw [hA₁_card]) (intDeriv A₁ h1 (extProd h α_init)) ∈ W₁ :=
            hW₁_mem ⟨A₁, hA₁_card⟩
          have hu₂ : extCast (by rw [hA₂_card]) (intDeriv A₂ h2 γ) ∈ W₂ := by
            refine ⟨fun C => if C = ⟨A₂, hA₂_card⟩ then 1 else 0, ?_⟩
            dsimp [Ψ₂]
            rw [Finset.sum_eq_single ⟨A₂, hA₂_card⟩]
            · simp
            · intro C _ hne; simp [hne]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          refine Submodule.subset_span ⟨_, hu₁, _, hu₂, ?_⟩
          rw [extWedge_extCast_left, extWedge_extCast_right, extCast_trans, extCast_trans]
        · exact (finrank_span_extWedge_le hdeg_sum W₁ W₂).trans
            (Nat.mul_le_mul hW₁_rk hW₂_rk)
      classical
      let WkOf : ∀ k : Fin (dStar + 1), Submodule F2 (ExtForm ((h + 1) * dStar - t) s_vars) :=
        fun k => if hk : k ∈ ValidK then Classical.choose (hIH_k k hk) else ⊥
      let W_tot : Submodule F2 (ExtForm ((h + 1) * dStar - t) s_vars) :=
        ValidK.sup WkOf
      refine ⟨W_tot, ?_, ?_⟩
      · intro A
        have hexp_prod : extProd (h + 1) α =
            extCast (by ring : h * dStar + dStar = (h + 1) * dStar)
              (extWedge (extProd h α_init) γ) := by
          conv_lhs => unfold extProd
        have hderiv :
            intDeriv A.1 (A.2.le.trans ht) (extProd (h + 1) α) =
            extCast (by simp only [Nat.add_mul]; omega)
              (intDeriv A.1 (by rw [A.2]; simp only [Nat.add_mul] at ht; omega)
                (extWedge (extProd h α_init) γ)) := by
          rw [hexp_prod]
          exact intDeriv_extCast _ A.1 _ _ _
        rw [hderiv, extCast_trans, intDeriv_extWedge, map_sum]
        refine Submodule.sum_mem W_tot fun A₁ _ => ?_
        rw [extCast_trans]
        have hA₁_sub : A₁.1 ⊆ A.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp A₁.2).1
        have hc1 : A₁.1.card ≤ h * dStar := (Finset.mem_filter.mp A₁.2).2.1
        have hc2 : (A.1 \ A₁.1).card ≤ dStar := (Finset.mem_filter.mp A₁.2).2.2
        have hcard_sdiff : (A.1 \ A₁.1).card = t - A₁.1.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA₁_sub, A.2]
        let k : Fin (dStar + 1) := ⟨(A.1 \ A₁.1).card, by omega⟩
        have hA₁_le_t : A₁.1.card ≤ t :=
          (Finset.card_le_card hA₁_sub).trans A.2.le
        have hk_mem : k ∈ ValidK := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, ?_⟩
          · dsimp [k]; rw [hcard_sdiff]; omega
          · dsimp [k]
            have hA₁_eq : t - (t - A₁.1.card) = A₁.1.card := by omega
            rw [hcard_sdiff, hA₁_eq]; exact hc1
        have hle_W : WkOf k ≤ W_tot :=
          Finset.le_sup (f := WkOf) hk_mem
        apply hle_W
        dsimp only [WkOf]
        rw [dif_pos hk_mem]
        have hspec := (Classical.choose_spec (hIH_k k hk_mem)).1
        have hA₁_card : A₁.1.card = t - k.1 := by
          dsimp [k]; rw [hcard_sdiff]; omega
        exact hspec A₁.1 hA₁_card (A.1 \ A₁.1) rfl
      · -- Subadditivity of `finrank` over `ValidK.sup WkOf`:
        have hfinrank_sup :
            ∀ S : Finset (Fin (dStar + 1)),
              Module.finrank F2 ↥(S.sup WkOf) ≤
              ∑ k ∈ S, Module.finrank F2 ↥(WkOf k) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert k₀ S hnot ih =>
              rw [Finset.sup_insert, Finset.sum_insert hnot]
              have hsup := Submodule.finrank_sup_add_finrank_inf_eq (WkOf k₀) (S.sup WkOf)
              have : Module.finrank F2 ↥(WkOf k₀ ⊔ S.sup WkOf) ≤
                  Module.finrank F2 ↥(WkOf k₀) + Module.finrank F2 ↥(S.sup WkOf) := by omega
              exact this.trans (Nat.add_le_add_left ih _)
        refine (hfinrank_sup ValidK).trans ?_
        have hterm_le : ∀ k ∈ ValidK,
            Module.finrank F2 ↥(WkOf k) ≤
              singleProdRankBound s_vars dStar h (t - k.1) *
                min (s_vars.choose k.1) (s_vars.choose (dStar - k.1)) := by
          intro k hk
          have hWk : WkOf k = Classical.choose (hIH_k k hk) := dif_pos hk
          rw [hWk]
          exact (Classical.choose_spec (hIH_k k hk)).2
        refine (Finset.sum_le_sum hterm_le).trans ?_
        -- Bijection between `(k ∈ ValidK, tv₀)` and `tv ∈ Fin (h + 1) → Fin (dStar + 1)` with `∑ tv = t`:
        unfold singleProdRankBound
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma']
        refine le_of_eq (Finset.sum_bij
          (fun p _ => Fin.snoc p.2 p.1)
          (fun p hp => by
            obtain ⟨hk, htv₀⟩ := Finset.mem_sigma.mp hp
            obtain ⟨_, hk_le_t, _⟩ := Finset.mem_filter.mp hk
            have hsum₀ := (Finset.mem_filter.mp htv₀).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega)
          (fun p₁ _ p₂ _ hEq => by
            rcases p₁ with ⟨k₁, tv₁⟩
            rcases p₂ with ⟨k₂, tv₂⟩
            have hk_eq : k₁ = k₂ := by
              have := congrFun hEq (Fin.last h)
              simpa using this
            have htv_eq : tv₁ = tv₂ := by
              funext i
              have := congrFun hEq i.castSucc
              simpa using this
            subst hk_eq; subst htv_eq; rfl)
          (fun tv htv => by
            have hsum := (Finset.mem_filter.mp htv).2
            let k := tv (Fin.last h)
            let tv₀ : Fin h → Fin (dStar + 1) := Fin.init tv
            have hsum_split : (∑ i : Fin h, (tv₀ i).1) + k.1 = t := by
              simp only [tv₀, k, Fin.init]
              exact (Fin.sum_univ_castSucc (fun i : Fin (h + 1) => (tv i).1)).symm.trans hsum
            have htv₀_le : (∑ i : Fin h, (tv₀ i).1) ≤ h * dStar := by
              calc
                (∑ i : Fin h, (tv₀ i).1) ≤ ∑ _i : Fin h, dStar :=
                  Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (tv₀ i).2
                _ = h * dStar := by simp
            have hk_mem : k ∈ ValidK :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, by omega⟩
            have htv₀_mem : tv₀ ∈ (Finset.univ : Finset (Fin h → Fin (dStar + 1))).filter
                (fun u => (∑ τ : Fin h, (u τ).1) = t - k.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ tv₀, by omega⟩
            exact ⟨⟨k, tv₀⟩, Finset.mem_sigma.mpr ⟨hk_mem, htv₀_mem⟩,
              Fin.snoc_init_self tv⟩)
          (fun p _ => by
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]))

/-- Deterministic Leibniz rank bound for `E = ermPolyFromFactors Q`:
`matRankF2 (catalecticant t ht (homogPart (h_mask * dStar) (restrictPoly emb E.1))) ≤ R_s(t)`. -/
theorem catalecticant_erm_rank_le
    {s_vars m dStar h_mask L_sum : ℕ} (emb : Fin s_vars ↪ Fin m)
    (t : ℕ) (ht : t ≤ h_mask * dStar)
    (Q : Fin L_sum × Fin h_mask → RM dStar m) :
    matRankF2
      (catalecticant t ht
        (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1))) ≤
      flatteningRankBound s_vars dStar h_mask L_sum t := by
  classical
  -- Restricting `ermPolyFromFactors Q` along `emb` equals `ermPolyFromFactors (restrictRMLin ∘ Q)`:
  let Q_rest : Fin L_sum → Fin h_mask → RM dStar s_vars :=
    fun ν τ => restrictRMLin dStar emb (Q (ν, τ))
  have hmul_rest : ∀ (A B : BoolPoly m),
      restrictPoly emb (A * B) = restrictPoly emb A * restrictPoly emb B := by
    intro A B
    ext J
    simp only [restrictPoly, BoolPoly.mul_coeff]
    let liftPair : (Finset (Fin s_vars) × Finset (Fin s_vars)) ↪
        (Finset (Fin m) × Finset (Fin m)) :=
      ⟨fun p => (p.1.map emb, p.2.map emb),
       fun p₁ p₂ h => Prod.ext
         (Finset.map_injective emb (Prod.mk.inj h).1)
         (Finset.map_injective emb (Prod.mk.inj h).2)⟩
    have himg_eq :
        ((Finset.univ.filter fun p : Finset (Fin s_vars) × Finset (Fin s_vars) =>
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
        let invSet : Finset (Fin m) → Finset (Fin s_vars) :=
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
  have hprod_rest : ∀ (S : Finset (Fin h_mask)) (f : Fin h_mask → BoolPoly m),
      restrictPoly emb (∏ τ ∈ S, f τ) = ∏ τ ∈ S, restrictPoly emb (f τ) := by
    intro S f
    induction S using Finset.induction_on with
    | empty =>
        ext J
        simp only [restrictPoly, Finset.prod_empty, BoolPoly.one_coeff]
        exact ite_congr_iff_aa ⟨Finset.map_eq_empty.mp, fun h => by rw [h]; exact Finset.map_empty emb⟩
    | @insert τ S hnot ih =>
        rw [Finset.prod_insert hnot, hmul_rest, ih, Finset.prod_insert hnot]
  have hhom_eq :
      homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1) =
      ∑ ν : Fin L_sum, extProd h_mask (fun τ => homogPart dStar (Q_rest ν τ).1) := by
    ext I
    simp only [ermPolyFromFactors, restrictPoly, homogPart, BoolPoly.sum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hp := congrArg (fun P => P.coeff I.1) (hprod_rest Finset.univ (fun τ => (Q (ν, τ)).1))
    dsimp only [restrictPoly] at hp
    rw [hp]
    exact congrFun (homogPart_prod_RM h_mask (fun τ => Q_rest ν τ)) I
  -- Pick a submodule `W_ν` of dimension `≤ singleProdRankBound` for each `ν : Fin L_sum`:
  have hW_ν : ∀ ν : Fin L_sum,
      ∃ W : Submodule F2 (ExtForm (h_mask * dStar - t) s_vars),
        (∀ A : {S : Finset (Fin s_vars) // S.card = t},
          extCast (by rw [A.2])
            (intDeriv A.1 (A.2.le.trans ht)
              (extProd h_mask (fun τ => homogPart dStar (Q_rest ν τ).1))) ∈ W) ∧
        Module.finrank F2 W ≤ singleProdRankBound s_vars dStar h_mask t :=
    fun ν => exists_submodule_intDeriv_extProd_le h_mask
      (fun τ => homogPart dStar (Q_rest ν τ).1) t ht
  let WOf : Fin L_sum → Submodule F2 (ExtForm (h_mask * dStar - t) s_vars) :=
    fun ν => Classical.choose (hW_ν ν)
  let W_all : Submodule F2 (ExtForm (h_mask * dStar - t) s_vars) :=
    (Finset.univ : Finset (Fin L_sum)).sup WOf
  -- Show `matRowSpace (catalecticant t ht ...) ≤ W_all`:
  have hrow_le :
      matRowSpace
        (catalecticant t ht
          (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1))) ≤
      W_all := by
    intro x hx
    rw [matRowSpace, LinearMap.mem_range] at hx
    rcases hx with ⟨z, rfl⟩
    change (catalecticant t ht
      (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1))).vecMul z ∈ W_all
    have hvec_eq :
        (catalecticant t ht
          (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1))).vecMul z =
        ∑ A : {S : Finset (Fin s_vars) // S.card = t},
          (z A) • (fun B =>
            catalecticant t ht
              (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1)) A B) := by
      ext B
      simp [Matrix.vecMul, dotProduct]
    rw [hvec_eq]
    refine Submodule.sum_mem W_all fun A _ => Submodule.smul_mem W_all (z A) ?_
    have hrow_int :
        (fun B : {S : Finset (Fin s_vars) // S.card = h_mask * dStar - t} =>
          catalecticant t ht
            (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1)) A B) =
        extCast (by rw [A.2])
          (intDeriv A.1 (A.2.le.trans ht)
            (homogPart (h_mask * dStar) (restrictPoly emb (ermPolyFromFactors Q).1))) := by
      ext B
      unfold catalecticant intDeriv extCast
      dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hrow_int, hhom_eq, intDeriv_sum, map_sum]
    refine Submodule.sum_mem W_all fun ν _ => ?_
    have hle_ν : WOf ν ≤ W_all := Finset.le_sup (f := WOf) (Finset.mem_univ ν)
    exact hle_ν ((Classical.choose_spec (hW_ν ν)).1 A)
  unfold matRankF2
  refine (Submodule.finrank_mono hrow_le).trans ?_
  have hfinrank_sup :
      ∀ S : Finset (Fin L_sum),
        Module.finrank F2 ↥(S.sup WOf) ≤ ∑ ν ∈ S, Module.finrank F2 ↥(WOf ν) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert ν₀ S hnot ih =>
        rw [Finset.sup_insert, Finset.sum_insert hnot]
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq (WOf ν₀) (S.sup WOf)
        have : Module.finrank F2 ↥(WOf ν₀ ⊔ S.sup WOf) ≤
            Module.finrank F2 ↥(WOf ν₀) + Module.finrank F2 ↥(S.sup WOf) := by omega
        exact this.trans (Nat.add_le_add_left ih _)
  refine (hfinrank_sup Finset.univ).trans ?_
  calc
    (∑ ν : Fin L_sum, Module.finrank F2 (WOf ν))
      ≤ ∑ _ν : Fin L_sum, singleProdRankBound s_vars dStar h_mask t :=
        Finset.sum_le_sum fun ν _ => (Classical.choose_spec (hW_ν ν)).2
    _ = flatteningRankBound s_vars dStar h_mask L_sum t := by
        simp [flatteningRankBound, singleProdRankBound]

/-- Absorption identity `(k + 1) * s.choose (k + 1) = (s - k) * s.choose k`. -/
private lemma choose_absorption :
    ∀ (s k : ℕ), (k + 1) * s.choose (k + 1) = (s - k) * s.choose k
  | 0, k => by simp
  | s + 1, 0 => by simp
  | s + 1, k + 1 => by
      by_cases hlt : s < k + 1
      · have h1 : (s + 1).choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : (s + 1) - (k + 1) = 0 := by omega
        rw [h1, h2, mul_zero, zero_mul]
      · push Not at hlt
        have hsub : (s + 1) - (k + 1) = s - k := by omega
        rw [hsub, Nat.choose_succ_succ s (k + 1), Nat.choose_succ_succ s k,
          mul_add, mul_add, choose_absorption s (k + 1), ← choose_absorption s k]
        have hadd1 : (k + 2) + (s - (k + 1)) = s + 1 := by omega
        have hadd2 : (k + 1) + (s - k) = s + 1 := by omega
        calc
          (k + 2) * s.choose (k + 1) + (s - (k + 1)) * s.choose (k + 1)
            = ((k + 2) + (s - (k + 1))) * s.choose (k + 1) := (add_mul _ _ _).symm
          _ = (s + 1) * s.choose (k + 1) := by rw [hadd1]
          _ = ((k + 1) + (s - k)) * s.choose (k + 1) := by rw [hadd2]
          _ = (k + 1) * s.choose (k + 1) + (s - k) * s.choose (k + 1) := add_mul _ _ _

/-- Monotonicity of `k ↦ s.choose k` on the lower half `2 * b ≤ s`. -/
private lemma choose_mono_left_half {s a b : ℕ} (hab : a ≤ b) (hbs : 2 * b ≤ s) :
    s.choose a ≤ s.choose b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
      have ih_le := ih (by omega) (by omega)
      refine ih_le.trans ?_
      have hle_sk : a + d + 1 ≤ s - (a + d) := by omega
      have hmul : (a + d + 1) * s.choose (a + d) ≤ (a + d + 1) * s.choose (a + d + 1) := by
        rw [choose_absorption s (a + d)]
        exact Nat.mul_le_mul_right _ hle_sk
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos _)

/-- Odd-degree upper bound on `flatteningRankBound`: when `d* = 2 r₀ + 1` and `2 r₀ ≤ s_vars`,
`flatteningRankBound s_vars (2 r₀ + 1) h_mask L_sum t ≤ L_sum * (d* + 1)^{h_mask} * choose(s_vars, r₀)^{h_mask}`. -/
lemma flatteningRankBound_odd_le
    {s_vars r₀ h_mask L_sum t : ℕ} (hs : 2 * r₀ ≤ s_vars) :
    flatteningRankBound s_vars (2 * r₀ + 1) h_mask L_sum t ≤
      L_sum * ((2 * r₀ + 1 + 1) ^ h_mask) * ((s_vars.choose r₀) ^ h_mask) := by
  unfold flatteningRankBound
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left L_sum ?_
  have hterm : ∀ tv ∈ (Finset.univ : Finset (Fin h_mask → Fin (2 * r₀ + 1 + 1))).filter
      (fun tv => (∑ τ : Fin h_mask, (tv τ).1) = t),
      (∏ τ : Fin h_mask,
        min (s_vars.choose (tv τ).1) (s_vars.choose (2 * r₀ + 1 - (tv τ).1))) ≤
      (s_vars.choose r₀) ^ h_mask := by
    intro tv _
    calc
      (∏ τ : Fin h_mask,
          min (s_vars.choose (tv τ).1) (s_vars.choose (2 * r₀ + 1 - (tv τ).1)))
        ≤ ∏ _τ : Fin h_mask, s_vars.choose r₀ := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun τ _ => ?_
          by_cases hle : (tv τ).1 ≤ r₀
          · exact (min_le_left _ _).trans (choose_mono_left_half hle hs)
          · have hcomp : 2 * r₀ + 1 - (tv τ).1 ≤ r₀ := by omega
            exact (min_le_right _ _).trans (choose_mono_left_half hcomp hs)
      _ = (s_vars.choose r₀) ^ h_mask := by simp
  calc
    (∑ tv ∈ (Finset.univ : Finset (Fin h_mask → Fin (2 * r₀ + 1 + 1))).filter
        (fun tv => (∑ τ : Fin h_mask, (tv τ).1) = t),
        ∏ τ : Fin h_mask,
          min (s_vars.choose (tv τ).1) (s_vars.choose (2 * r₀ + 1 - (tv τ).1)))
      ≤ ∑ _tv ∈ (Finset.univ : Finset (Fin h_mask → Fin (2 * r₀ + 1 + 1))).filter
          (fun tv => (∑ τ : Fin h_mask, (tv τ).1) = t),
          (s_vars.choose r₀) ^ h_mask := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter
          (fun tv : Fin h_mask → Fin (2 * r₀ + 1 + 1) =>
            (∑ τ : Fin h_mask, (tv τ).1) = t)).card) * ((s_vars.choose r₀) ^ h_mask) := by simp
    _ ≤ ((2 * r₀ + 1 + 1) ^ h_mask) * ((s_vars.choose r₀) ^ h_mask) := by
          refine Nat.mul_le_mul_right _ ?_
          calc
            (Finset.univ.filter
              (fun tv : Fin h_mask → Fin (2 * r₀ + 1 + 1) =>
                (∑ τ : Fin h_mask, (tv τ).1) = t)).card
              ≤ Fintype.card (Fin h_mask → Fin (2 * r₀ + 1 + 1)) := Finset.card_le_univ _
            _ = (2 * r₀ + 1 + 1) ^ h_mask := by simp

/-- **Theorem 5.3** (`thm:flattening`, Low-Degree Noise and Odd-Degree Partial-Derivative Attack):
1. *Low-degree noise (`deg(E) < D`):* `π_D(Y) = π_D(U)ᵀ s` forms a noiseless linear system
   that uniquely recovers any secret `s ∈ 𝔽₂^n` over `U ← Unif(RM(D, m)^n)` with probability
   `≥ 1 - 2^n · 2^{-choose(m, D)}`.
2. *Partial-derivative / catalecticant attack & Leibniz rank bound:*
   - For every nonzero `z ≠ 0` (`t ≤ D*`), `rk(Φ_z) ≥ choose(s_vars - t, D* - t)` and uniform
     `f ← Unif(Λ^{D*}(𝔽₂^{s_vars}))` hits any fixed vector with probability
     `≤ 2^{-choose(s_vars - t, D* - t)}`;
   - Every `E` in the support of `ERM(d*, m, h_mask, L_sum)` satisfies
     `rk(M_t(π_{D*}(E)|_A)) ≤ R_{s_vars}(t)`;
   - Whenever `R_{s_vars}(t) < choose(s_vars, t)`, projecting `M_t(π_{D*}(Y)|_A)` onto the common
     right kernel of `{M_t(π_{D*}(U_i)|_A)}_{i=1}^n` via `flatteningRecover` recovers `s` over
     `(U, E) ← Unif(RM(D*, m)^n) × ERM(d*, m, h_mask, L_sum)` with probability at least
     `1 - (2^{n choose(s_vars, t) + R_{s_vars}(t)} + 2^n) · 2^{-choose(s_vars - t, D* - t)}`;
   - For odd `d* = 2 r₀ + 1` (`2 r₀ ≤ s_vars`),
     `R_{s_vars}(t) ≤ L_sum (d* + 1)^{h_mask} choose(s_vars, r₀)^{h_mask}`. -/
theorem thm_flattening (n : ℕ) :
    -- Item 1: Low-degree noise (`deg(E) < D ≤ m`)
    (∀ {d D m : ℕ}, d < D → D ≤ m → ∀ (s : Fin n → F2)
       {E : BoolPoly m}, BoolPoly.IsDegLe d E →
      (∀ U : Fin n → RM D m,
        homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E) =
          (topDegreeMatrix U).mulVec s) ∧
      1 - ((2 : ℝ) ^ n) * (((2 : ℝ) ^ (m.choose D))⁻¹) ≤
        (FinDist.unifType (Fin n → RM D m)).prob
          (fun U =>
            let y_top := homogPart D ((∑ i : Fin n, (s i) • (U i).1) + E)
            Function.Injective (topDegreeMatrix U).mulVec ∧
            recoverFromTopSystem (topDegreeMatrix U) y_top = s)) ∧
    -- Item 2: Partial-derivative / catalecticant attack, Leibniz rank bound, & odd-degree bound
    (∀ {dStar m h_mask L_sum s_vars t : ℕ} (emb : Fin s_vars ↪ Fin m)
       (ht : t ≤ h_mask * dStar),
      let DStar := h_mask * dStar
      let R_s := flatteningRankBound s_vars dStar h_mask L_sum t
      (∀ (z : {A : Finset (Fin s_vars) // A.card = t} → F2), z ≠ 0 →
        (s_vars - t).choose (DStar - t) ≤
          Module.finrank F2 (LinearMap.range (catalecticantPhi t ht z)) ∧
        ∀ w, (FinDist.unifType (ExtForm DStar s_vars)).prob
          (fun f => catalecticantPhi t ht z f = w) ≤
          (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹)) ∧
      (∀ Q : Fin L_sum × Fin h_mask → RM dStar m,
        matRankF2
          (catalecticant t ht
            (homogPart DStar (restrictPoly emb (ermPolyFromFactors Q).1))) ≤ R_s) ∧
      (R_s < s_vars.choose t →
        ∀ s : Fin n → F2,
          1 - (((2 : ℝ) ^ (n * s_vars.choose t + R_s)) + ((2 : ℝ) ^ n)) *
                (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) ≤
            ((FinDist.unifType (Fin n → RM DStar m)).prod
              (ERM dStar m h_mask L_sum)).prob
              (fun UE =>
                let Y : RM DStar m :=
                  ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                   BoolPoly.isDegLe_add
                     (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                       BoolPoly.isDegLe_smul _ (UE.1 i).2)
                     UE.2.2⟩
                flatteningRecover emb t ht UE.1 Y = s))) ∧
    (∀ {s_vars r₀ h_mask L_sum t : ℕ}, 2 * r₀ ≤ s_vars →
      flatteningRankBound s_vars (2 * r₀ + 1) h_mask L_sum t ≤
        L_sum * ((2 * r₀ + 1 + 1) ^ h_mask) * ((s_vars.choose r₀) ^ h_mask)) := by
  refine ⟨by intro d D m hd hDm s E hE; exact flattening_item1_low_deg hd hDm s hE, ?_,
    by intro s_vars r₀ h_mask L_sum t hs; exact flatteningRankBound_odd_le hs⟩
  intro dStar m h_mask L_sum s_vars t emb ht
  refine ⟨fun z hz => catalecticantPhi_rank_and_hit t ht z hz,
    fun Q => catalecticant_erm_rank_le emb t ht Q, ?_⟩
  intro hR_lt s
  unfold ERM FinDist.prob
  rw [expect_prod_swap, FinDist.expect_map]
  refine le_trans
    (le_of_eq (FinDist.expect_const
      (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)) _).symm) ?_
  refine FinDist.expect_mono _ fun Q => ?_
  exact flattening_right_kernel_recovery emb t ht
    (flatteningRankBound s_vars dStar h_mask L_sum t) hR_lt s
    (ermPolyFromFactors Q) (catalecticant_erm_rank_le emb t ht Q)

/-! ## Section 5.3: Theorem 5.4 (Divided-Power Annihilation and Exact Degree Optimality) -/

/-- Unordered partitions `Π_D(K)` of `K ⊆ [m]` into `q` pairwise disjoint `D`-subsets
(`cryptanalysis.tex` Equation `(eq:div-power)`). -/
def divPartitions {m : ℕ} (D q : ℕ) (K : Finset (Fin m)) :
    Finset (Finset (Finset (Fin m))) :=
  ((K.powersetCard D).powersetCard q).filter fun P =>
    (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ P.biUnion id = K

/-- Characteristic-two `q`-th exterior divided-power operator `γ_q : Λ^D(𝔽₂^m) → Λ^{q D}(𝔽₂^m)`
(`cryptanalysis.tex` Equation `(eq:div-power)`). -/
def gammaDiv {D m : ℕ} (q : ℕ) (ω : ExtForm D m) : ExtForm (q * D) m :=
  fun K =>
    ∑ P ∈ divPartitions D q K.1,
      ∏ I ∈ P, if hI : I.card = D then ω ⟨I, hI⟩ else 0

lemma gammaDiv_zero_deg {D m : ℕ} (ω : ExtForm D m) :
    gammaDiv 0 ω = extBasis ⟨∅, by simp⟩ := by
  ext ⟨K, hK⟩
  have hK0 : K = ∅ := Finset.card_eq_zero.mp (by simpa using hK)
  subst hK0
  unfold gammaDiv divPartitions extBasis
  have hEq0 :
      (((∅ : Finset (Fin m)).powersetCard D).powersetCard 0).filter
        (fun P => (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ P.biUnion id = ∅) =
      {∅} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hP⟩, _⟩; exact hP
    · rintro rfl; simp
  rw [hEq0, Finset.sum_singleton, Finset.prod_empty, if_pos rfl]

lemma gammaDiv_one {D m : ℕ} (ω : ExtForm D m) :
    gammaDiv 1 ω = extCast (Nat.one_mul D).symm ω := by
  ext ⟨K, hK⟩
  have hKD : K.card = D := by simpa using hK
  unfold gammaDiv divPartitions extCast
  dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hEq1 :
      ((K.powersetCard D).powersetCard 1).filter
        (fun P => (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ P.biUnion id = K) =
      {{K}} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hsub, hcard1⟩, _, _⟩
      obtain ⟨I, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hImem : I ∈ K.powersetCard D := hsub (Finset.mem_singleton_self I)
      obtain ⟨hIK, hID⟩ := Finset.mem_powersetCard.mp hImem
      have hIK_eq : I = K := Finset.eq_of_subset_of_card_le hIK (by rw [hK, Nat.one_mul, hID])
      rw [hIK_eq]
    · rintro rfl
      refine ⟨⟨?_, Finset.card_singleton K⟩, ?_, by simp⟩
      · intro I hI
        rw [Finset.mem_singleton.mp hI]
        exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl K, hKD⟩
      · intro I hI J hJ hne
        rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hJ] at hne
        exact (hne rfl).elim
  rw [hEq1, Finset.sum_singleton, Finset.prod_singleton, dif_pos hKD]

lemma gammaDiv_map_zero {D m : ℕ} {q : ℕ} (hq : 1 ≤ q) :
    gammaDiv q (0 : ExtForm D m) = 0 := by
  ext K
  unfold gammaDiv
  change (∑ P ∈ divPartitions D q K.1,
    ∏ I ∈ P, if hI : I.card = D then (0 : F2) else 0) = 0
  refine Finset.sum_eq_zero fun P hP => ?_
  have hcardP : P.card = q :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
  obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  refine Finset.prod_eq_zero hI₀ ?_
  split_ifs <;> rfl

/-- Subset-expansion of `∏ x ∈ s, (f x + g x)` in any `CommSemiring`. -/
private lemma finset_prod_add_expand {α R : Type*} [DecidableEq α] [CommSemiring R]
    (s : Finset α) (f g : α → R) :
    (∏ x ∈ s, (f x + g x)) =
      ∑ t ∈ s.powerset, (∏ x ∈ t, f x) * (∏ x ∈ s \ t, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, add_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.powerset_insert, Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht2
          exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u)))]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        have hsdiff : insert a s \ t = insert a (s \ t) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hx : x = a
          · subst hx; simp [hat]
          · simp [hx]
        have ha_not_sd : a ∉ s \ t := fun h => ha (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert ha_not_sd]
        ring
      · rw [Finset.sum_image (fun u₁ hu₁ u₂ hu₂ hEq => by
          have ha1 : a ∉ u₁ := fun h => ha (Finset.mem_powerset.mp hu₁ h)
          have ha2 : a ∉ u₂ := fun h => ha (Finset.mem_powerset.mp hu₂ h)
          rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, hEq])]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        have hsdiff : insert a s \ insert a t = s \ t := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hx : x = a
          · subst hx; simp [ha, hat]
          · simp [hx]
        rw [Finset.prod_insert hat, hsdiff, mul_assoc]

/-- Cardinality of a disjoint union of `D`-subsets. -/
private lemma card_biUnion_of_pairwise_disjoint {m : ℕ}
    (P : Finset (Finset (Fin m))) (D : ℕ)
    (hcard : ∀ I ∈ P, I.card = D)
    (hdisj : ∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) :
    (P.biUnion id).card = P.card * D := by
  have hcb : (P.biUnion id).card = ∑ I ∈ P, I.card :=
    Finset.card_biUnion (t := id) (fun I hI J hJ hne => hdisj I hI J hJ hne)
  rw [hcb]
  calc
    (∑ I ∈ P, I.card) = ∑ _I ∈ P, D := Finset.sum_congr rfl fun I hI => hcard I hI
    _ = P.card * D := by simp

/-- Cartan's divided-power additivity in characteristic two (`cryptanalysis.tex`):
for `D ≥ 1`, `γ_u(η₁ + η₂) = ∑_{v=0}^u γ_v(η₁) ∧ γ_{u - v}(η₂)`. -/
theorem gammaDiv_add {D m : ℕ} (hD : 1 ≤ D) (u : ℕ) (η₁ η₂ : ExtForm D m) :
    gammaDiv u (η₁ + η₂) =
      ∑ v : Fin (u + 1),
        extCast (by rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ v.2)])
          (extWedge (gammaDiv v.1 η₁) (gammaDiv (u - v.1) η₂)) := by
  classical
  ext ⟨K, hK⟩
  let f₁ (I : Finset (Fin m)) : F2 := if hI : I.card = D then η₁ ⟨I, hI⟩ else 0
  let f₂ (I : Finset (Fin m)) : F2 := if hI : I.card = D then η₂ ⟨I, hI⟩ else 0
  let GoodPairs : Finset (Finset (Finset (Fin m)) × Finset (Finset (Fin m))) :=
    ((K.powersetCard D).powerset ×ˢ (K.powersetCard D).powerset).filter fun p =>
      (∀ I ∈ p.1, ∀ I' ∈ p.1, I ≠ I' → Disjoint I I') ∧
      (∀ J ∈ p.2, ∀ J' ∈ p.2, J ≠ J' → Disjoint J J') ∧
      (∀ I ∈ p.1, ∀ J ∈ p.2, Disjoint I J) ∧
      p.1.card + p.2.card = u ∧
      (p.1.biUnion id) ∪ (p.2.biUnion id) = K
  -- Step 1: Rewrite LHS as sum over `GoodPairs`
  have hlhs :
      gammaDiv u (η₁ + η₂) ⟨K, hK⟩ =
        ∑ p ∈ GoodPairs, (∏ I ∈ p.1, f₁ I) * (∏ J ∈ p.2, f₂ J) := by
    unfold gammaDiv
    have hpt : ∀ P ∈ divPartitions D u K,
        (∏ I ∈ P, if hI : I.card = D then (η₁ + η₂) ⟨I, hI⟩ else 0) =
        ∑ P₁ ∈ P.powerset, (∏ I ∈ P₁, f₁ I) * (∏ J ∈ P \ P₁, f₂ J) := by
      intro P _
      have hsum_f : ∀ I ∈ P,
          (if hI : I.card = D then (η₁ + η₂) ⟨I, hI⟩ else 0) = f₁ I + f₂ I := by
        intro I _
        dsimp [f₁, f₂]
        by_cases hI : I.card = D <;> simp [hI]
      rw [Finset.prod_congr rfl hsum_f]
      exact finset_prod_add_expand P f₁ f₂
    rw [Finset.sum_congr rfl hpt]
    have himg : ∀ P ∈ divPartitions D u K,
        (∑ P₁ ∈ P.powerset, (∏ I ∈ P₁, f₁ I) * (∏ J ∈ P \ P₁, f₂ J)) =
        ∑ p ∈ P.powerset.image (fun P₁ => (P₁, P \ P₁)),
          (∏ I ∈ p.1, f₁ I) * (∏ J ∈ p.2, f₂ J) := by
      intro P _
      rw [Finset.sum_image (fun A _ B _ hEq => (Prod.mk.inj hEq).1)]
    rw [Finset.sum_congr rfl himg, ← Finset.sum_biUnion (by
      intro P hP P' hP' hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hp2
      have h1 : A ∪ (P \ A) = P := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hA)
      have h2 : B ∪ (P' \ B) = P' := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hB)
      apply hne
      rw [← h1, ← h2, (Prod.mk.inj hEq).2, (Prod.mk.inj hEq).1])]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨P₁, P₂⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, GoodPairs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨P, hP, A, hAP, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      obtain ⟨hP_pow, hP_disj, hP_union⟩ := Finset.mem_filter.mp hP
      obtain ⟨hP_sub, hP_card⟩ := Finset.mem_powersetCard.mp hP_pow
      refine ⟨⟨hAP.trans hP_sub, sdiff_subset.trans hP_sub⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro I hI I' hI' hne; exact hP_disj I (hAP hI) I' (hAP hI') hne
      · intro J hJ J' hJ' hne
        exact hP_disj J (sdiff_subset hJ) J' (sdiff_subset hJ') hne
      · intro I hI J hJ
        have hne : I ≠ J := fun h => (Finset.mem_sdiff.mp hJ).2 (h ▸ hI)
        exact hP_disj I (hAP hI) J (sdiff_subset hJ) hne
      · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAP]
        have hle := Finset.card_le_card hAP
        omega
      · rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hAP, hP_union]
    · rintro ⟨⟨h1_sub, h2_sub⟩, hd1, hd2, hd12, hcard_u, hunion_K⟩
      have hdisj_P : Disjoint P₁ P₂ := by
        rw [Finset.disjoint_left]
        intro I hI1 hI2
        have hdI : Disjoint I I := hd12 I hI1 I hI2
        have hcardI : I.card = D := (Finset.mem_powersetCard.mp (h1_sub hI1)).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
        exact Finset.disjoint_left.mp hdI hx hx
      refine ⟨P₁ ∪ P₂, ?_, P₁, Finset.subset_union_left,
        Prod.ext rfl (Finset.union_sdiff_cancel_left hdisj_P)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset h1_sub h2_sub, by
          rw [Finset.card_union_of_disjoint hdisj_P, hcard_u]⟩, ?_, ?_⟩
      · intro I hI J hJ hne
        rcases Finset.mem_union.mp hI with hI1 | hI2 <;>
          rcases Finset.mem_union.mp hJ with hJ1 | hJ2
        · exact hd1 I hI1 J hJ1 hne
        · exact hd12 I hI1 J hJ2
        · exact (hd12 J hJ1 I hI2).symm
        · exact hd2 I hI2 J hJ2 hne
      · rw [Finset.union_biUnion, hunion_K]
  -- Step 2: Rewrite RHS as sum over `GoodPairs`
  have hrhs :
      (∑ v : Fin (u + 1),
        extCast (by rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ v.2)])
          (extWedge (gammaDiv v.1 η₁) (gammaDiv (u - v.1) η₂))) ⟨K, hK⟩ =
      ∑ p ∈ GoodPairs, (∏ I ∈ p.1, f₁ I) * (∏ J ∈ p.2, f₂ J) := by
    rw [Finset.sum_apply]
    let sliceV (v : Fin (u + 1)) :
        Finset (Finset (Finset (Fin m)) × Finset (Finset (Fin m))) :=
      (K.powersetCard (v.1 * D)).biUnion fun A =>
        (divPartitions D v.1 A) ×ˢ (divPartitions D (u - v.1) (K \ A))
    have hterm_v : ∀ v : Fin (u + 1),
        (extCast (by rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ v.2)])
          (extWedge (gammaDiv v.1 η₁) (gammaDiv (u - v.1) η₂))) ⟨K, hK⟩ =
        ∑ p ∈ sliceV v, (∏ I ∈ p.1, f₁ I) * (∏ J ∈ p.2, f₂ J) := by
      intro v
      dsimp only [extCast, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      unfold extWedge gammaDiv
      dsimp only
      rw [Finset.sum_attach (K.powersetCard (v.1 * D))
        (fun A => (∑ P₁ ∈ divPartitions D v.1 A, ∏ I ∈ P₁, f₁ I) *
                  (∑ P₂ ∈ divPartitions D (u - v.1) (K \ A), ∏ J ∈ P₂, f₂ J))]
      have hprod_sum : ∀ A ∈ K.powersetCard (v.1 * D),
          (∑ P₁ ∈ divPartitions D v.1 A, ∏ I ∈ P₁, f₁ I) *
          (∑ P₂ ∈ divPartitions D (u - v.1) (K \ A), ∏ J ∈ P₂, f₂ J) =
          ∑ p ∈ (divPartitions D v.1 A) ×ˢ (divPartitions D (u - v.1) (K \ A)),
            (∏ I ∈ p.1, f₁ I) * (∏ J ∈ p.2, f₂ J) := by
        intro A _
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      rw [Finset.sum_congr rfl hprod_sum, ← Finset.sum_biUnion (by
        intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 : p.1.biUnion id = A₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.2
        have h2 : p.1.biUnion id = A₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2.2
        exact hne (h1.symm.trans h2))]
    simp_rw [hterm_v]
    rw [← Finset.sum_biUnion (by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨A₁, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨A₂, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
      have hc1 : p.1.card = v₁.1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp1').1).1).2
      have hc2 : p.1.card = v₂.1 :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp2').1).1).2
      exact hne (Fin.ext (hc1.symm.trans hc2)))]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ⟨P₁, P₂⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sliceV, Finset.mem_product,
      GoodPairs, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨v, A, hA, hP₁, hP₂⟩
      obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hP₁_pow, hd1, hu1⟩ := Finset.mem_filter.mp hP₁
      obtain ⟨hP₁_sub, hP₁_card⟩ := Finset.mem_powersetCard.mp hP₁_pow
      obtain ⟨hP₂_pow, hd2, hu2⟩ := Finset.mem_filter.mp hP₂
      obtain ⟨hP₂_sub, hP₂_card⟩ := Finset.mem_powersetCard.mp hP₂_pow
      have hv_le : v.1 ≤ u := Nat.le_of_lt_succ v.2
      refine ⟨⟨?_, ?_⟩, hd1, hd2, ?_, by omega, ?_⟩
      · intro I hI
        obtain ⟨hIA, hID⟩ := Finset.mem_powersetCard.mp (hP₁_sub hI)
        exact Finset.mem_powersetCard.mpr ⟨hIA.trans hA_sub, hID⟩
      · intro J hJ
        obtain ⟨hJB, hJD⟩ := Finset.mem_powersetCard.mp (hP₂_sub hJ)
        exact Finset.mem_powersetCard.mpr ⟨hJB.trans sdiff_subset, hJD⟩
      · intro I hI J hJ
        have hIA : I ⊆ A := (Finset.mem_powersetCard.mp (hP₁_sub hI)).1
        have hJB : J ⊆ K \ A := (Finset.mem_powersetCard.mp (hP₂_sub hJ)).1
        exact Disjoint.mono hIA hJB disjoint_sdiff_self_right
      · rw [hu1, hu2, Finset.union_sdiff_of_subset hA_sub]
    · rintro ⟨⟨h1_sub, h2_sub⟩, hd1, hd2, hd12, hcard_u, hunion_K⟩
      let v : Fin (u + 1) := ⟨P₁.card, by omega⟩
      let A := P₁.biUnion id
      have hcard1 : ∀ I ∈ P₁, I.card = D :=
        fun I hI => (Finset.mem_powersetCard.mp (h1_sub hI)).2
      have hcard2 : ∀ J ∈ P₂, J.card = D :=
        fun J hJ => (Finset.mem_powersetCard.mp (h2_sub hJ)).2
      have hA_card : A.card = v.1 * D :=
        card_biUnion_of_pairwise_disjoint P₁ D hcard1 hd1
      have hA_sub : A ⊆ K := by rw [← hunion_K]; exact Finset.subset_union_left
      have hdisj_AB : Disjoint A (P₂.biUnion id) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        obtain ⟨I, hI, hxI⟩ := Finset.mem_biUnion.mp hxA
        obtain ⟨J, hJ, hxJ⟩ := Finset.mem_biUnion.mp hxB
        exact Finset.disjoint_left.mp (hd12 I hI J hJ) hxI hxJ
      have hB_eq : P₂.biUnion id = K \ A := by
        rw [← hunion_K]
        exact (Finset.union_sdiff_cancel_left hdisj_AB).symm
      refine ⟨v, A, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, rfl⟩, hd1, rfl⟩
        intro I hI
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_biUnion_of_mem id hI, hcard1 I hI⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, by dsimp [v]; omega⟩,
          hd2, hB_eq⟩
        intro J hJ
        rw [← hB_eq]
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_biUnion_of_mem id hJ, hcard2 J hJ⟩
  rw [hlhs, hrhs]

/-- On a monomial factor `c • (e_A ∧ β)` with `|A| = d₁ ≥ 1`, `γ_u(c • (e_A ∧ β)) = 0`
for every `u ≥ 2`, because nonempty `A` cannot lie inside two disjoint blocks (`cryptanalysis.tex`). -/
private lemma gammaDiv_smul_basis_wedge_eq_zero {d₁ d₂ m : ℕ}
    (hd₁ : 1 ≤ d₁) {u : ℕ} (hu : 2 ≤ u)
    (c : F2) (A : {S : Finset (Fin m) // S.card = d₁}) (β : ExtForm d₂ m) :
    gammaDiv u (c • extWedge (extBasis A) β) = 0 := by
  ext K
  unfold gammaDiv
  change (∑ P ∈ divPartitions (d₁ + d₂) u K.1,
    ∏ I ∈ P, if hI : I.card = d₁ + d₂ then (c • extWedge (extBasis A) β) ⟨I, hI⟩ else 0) = 0
  refine Finset.sum_eq_zero fun P hP => ?_
  obtain ⟨hP_pow, hP_disj, _⟩ := Finset.mem_filter.mp hP
  have hP_card : P.card = u := (Finset.mem_powersetCard.mp hP_pow).2
  obtain ⟨I₁, hI₁, I₂, hI₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [A.2]; omega : 0 < A.1.card)
  -- `a₀` cannot lie in both `I₁` and `I₂` because `Disjoint I₁ I₂`:
  have hex_not_sub : ∃ I ∈ P, ¬ (A.1 ⊆ I) := by
    by_cases ha1 : a₀ ∈ I₁
    · refine ⟨I₂, hI₂, fun hsub => ?_⟩
      exact Finset.disjoint_left.mp (hP_disj I₁ hI₁ I₂ hI₂ hne12) ha1 (hsub ha₀)
    · exact ⟨I₁, hI₁, fun hsub => ha1 (hsub ha₀)⟩
  obtain ⟨I₀, hI₀_mem, hnot_sub⟩ := hex_not_sub
  refine Finset.prod_eq_zero hI₀_mem ?_
  by_cases hI₀ : I₀.card = d₁ + d₂
  · rw [dif_pos hI₀]
    change c * (extWedge (extBasis A) β ⟨I₀, hI₀⟩) = 0
    have hw0 : extWedge (extBasis A) β ⟨I₀, hI₀⟩ = 0 := by
      unfold extWedge extBasis
      dsimp only
      refine Finset.sum_eq_zero fun S _ => ?_
      have hS_sub : S.1 ⊆ I₀ := (Finset.mem_powersetCard.mp S.2).1
      have hneA : (⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩ :
          {X : Finset (Fin m) // X.card = d₁}) ≠ A := by
        intro hEq
        have hval : S.1 = A.1 := congrArg Subtype.val hEq
        exact hnot_sub (hval ▸ hS_sub)
      rw [if_neg hneA, zero_mul]
    rw [hw0, mul_zero]
  · exact dif_neg hI₀

/-- In characteristic two, `(α₁ ∧ β) ∧ (α₂ ∧ β) = 0` whenever `d₂ ≥ 1`, because `β ∧ β = 0`. -/
private lemma extWedge_shared_right_eq_zero {d₁ d₂ m : ℕ} (hd₂ : 1 ≤ d₂)
    (α₁ α₂ : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge (extWedge α₁ β) (extWedge α₂ β) = 0 := by
  -- Use `(α₁ ∧ β) ∧ (α₂ ∧ β) = α₁ ∧ (β ∧ (α₂ ∧ β)) = α₁ ∧ ((α₂ ∧ β) ∧ β) = α₁ ∧ (α₂ ∧ (β ∧ β)) = 0`!
  apply (extCast (Nat.add_assoc d₁ d₂ (d₁ + d₂))).injective
  rw [map_zero, extWedge_assoc]
  have hmid : extWedge β (extWedge α₂ β) =
      extCast (by omega : d₁ + (d₂ + d₂) = d₂ + (d₁ + d₂))
        (extWedge α₂ (extWedge β β)) := by
    have h1 : extWedge β (extWedge α₂ β) =
        extCast (Nat.add_comm (d₁ + d₂) d₂) (extWedge (extWedge α₂ β) β) :=
      (extWedge_comm (extWedge α₂ β) β).symm
    have h2 : extWedge (extWedge α₂ β) β =
        extCast (Nat.add_assoc d₁ d₂ d₂).symm (extWedge α₂ (extWedge β β)) := by
      rw [← extWedge_assoc α₂ β β, extCast_trans, extCast_rfl]
    rw [h1, h2, extCast_trans]
  rw [hmid, extWedge_self hd₂ β, extWedge_zero_right, map_zero, extWedge_zero_right]

/-- **Theorem 5.4(1a) (Divided-Power Annihilation of Decomposable Forms):**
For any `α ∈ Λ^{d₁}(𝔽₂^m)` and `β ∈ Λ^{d₂}(𝔽₂^m)` with `d₁, d₂ ≥ 1`,
`γ_u(α ∧ β) = 0` for all `u ≥ 2`. -/
theorem gammaDiv_extWedge_eq_zero {d₁ d₂ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (α : ExtForm d₁ m) (β : ExtForm d₂ m) {u : ℕ} (hu : 2 ≤ u) :
    gammaDiv u (extWedge α β) = 0 := by
  have hD : 1 ≤ d₁ + d₂ := by omega
  have hind :
      ∀ (S : Finset {X : Finset (Fin m) // X.card = d₁}),
        ∀ {u' : ℕ}, 2 ≤ u' →
          gammaDiv u' (extWedge (∑ A ∈ S, (α A) • extBasis A) β) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro u' hu'
        rw [Finset.sum_empty, extWedge_zero_left]
        exact gammaDiv_map_zero (by omega)
    | @insert A₀ S hnot ih =>
        intro u' hu'
        rw [Finset.sum_insert hnot, extWedge_add_left, extWedge_smul_left,
          gammaDiv_add hD u']
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv2 : 2 ≤ v.1
        · rw [gammaDiv_smul_basis_wedge_eq_zero hd₁ hv2 (α A₀) A₀ β,
            extWedge_zero_left, map_zero]
        · by_cases huv2 : 2 ≤ u' - v.1
          · rw [ih huv2, extWedge_zero_right, map_zero]
          · -- The only remaining case with `u' ≥ 2`, `v < 2`, `u' - v < 2` is `u' = 2` and `v = 1`!
            have hv_le : v.1 ≤ u' := Nat.le_of_lt_succ v.2
            have hv1 : v.1 = 1 := by omega
            have huv1 : u' - v.1 = 1 := by omega
            have h1 : gammaDiv v.1 ((α A₀) • extWedge (extBasis A₀) β) =
                extCast (by rw [hv1, Nat.one_mul]) ((α A₀) • extWedge (extBasis A₀) β) := by
              rcases v with ⟨vv, hvv⟩
              dsimp at hv1
              subst hv1
              exact gammaDiv_one _
            have h2 : gammaDiv (u' - v.1) (extWedge (∑ A ∈ S, (α A) • extBasis A) β) =
                extCast (by rw [huv1, Nat.one_mul])
                  (extWedge (∑ A ∈ S, (α A) • extBasis A) β) := by
              generalize hw : u' - v.1 = w at huv1 ⊢
              subst huv1
              exact gammaDiv_one _
            rw [h1, h2, extWedge_extCast_left, extWedge_extCast_right, extCast_trans,
              extCast_trans, ← extWedge_smul_left,
              extWedge_shared_right_eq_zero hd₂ ((α A₀) • extBasis A₀)
                (∑ A ∈ S, (α A) • extBasis A) β,
              map_zero]
  rw [extForm_eq_sum_basis α]
  exact hind Finset.univ hu

/-- Sum of `L_sum` forms annihilated by `γ_u` (`u ≥ 2`) is annihilated by `γ_{L_sum + 1}`. -/
theorem gammaDiv_sum_eq_zero {D m : ℕ} (hD : 1 ≤ D) {L_sum : ℕ}
    (ω : Fin L_sum → ExtForm D m)
    (hann : ∀ (ν : Fin L_sum) {u : ℕ}, 2 ≤ u → gammaDiv u (ω ν) = 0) :
    gammaDiv (L_sum + 1) (∑ ν : Fin L_sum, ω ν) = 0 := by
  have hind :
      ∀ (S : Finset (Fin L_sum)) {u : ℕ}, S.card < u →
        gammaDiv u (∑ ν ∈ S, ω ν) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro u hu
        rw [Finset.card_empty] at hu
        rw [Finset.sum_empty]
        exact gammaDiv_map_zero (by omega)
    | @insert ν₀ S hnot ih =>
        intro u hu
        rw [Finset.card_insert_of_notMem hnot] at hu
        rw [Finset.sum_insert hnot, gammaDiv_add hD u]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv2 : 2 ≤ v.1
        · rw [hann ν₀ hv2, extWedge_zero_left, map_zero]
        · have hv_le : v.1 ≤ u := Nat.le_of_lt_succ v.2
          have hgt : S.card < u - v.1 := by omega
          rw [ih hgt, extWedge_zero_right, map_zero]
  have hlt : (Finset.univ : Finset (Fin L_sum)).card < L_sum + 1 := by simp
  exact hind Finset.univ hlt

lemma gammaDiv_extCast {D₁ D₂ m : ℕ} (h : D₁ = D₂) (q : ℕ) (ω : ExtForm D₁ m) :
    gammaDiv q (extCast h ω) = extCast (by rw [h]) (gammaDiv q ω) := by
  subst h; rfl

/-- Every `E` in the support of `ERM(d*, m, h_mask, L_sum)` (`d* ≥ 1`, `h_mask ≥ 2`) satisfies
`γ_{L_sum + 1}(π_{D*}(E)) = 0`. -/
theorem gammaDiv_homogPart_erm_eq_zero {dStar m h_mask L_sum : ℕ}
    (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask)
    (Q : Fin L_sum × Fin h_mask → RM dStar m) :
    gammaDiv (L_sum + 1) (homogPart (h_mask * dStar) (ermPolyFromFactors Q).1) = 0 := by
  have hDStar : 1 ≤ h_mask * dStar := Nat.mul_pos (by omega) hd
  have hhom_sum :
      homogPart (h_mask * dStar) (ermPolyFromFactors Q).1 =
      ∑ ν : Fin L_sum, extProd h_mask (fun τ => homogPart dStar (Q (ν, τ)).1) := by
    ext I
    simp only [ermPolyFromFactors, homogPart, BoolPoly.sum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact congrFun (homogPart_prod_RM h_mask (fun τ => Q (ν, τ))) I
  rw [hhom_sum]
  refine gammaDiv_sum_eq_zero hDStar _ fun ν {u} hu => ?_
  obtain ⟨h', hh'⟩ : ∃ h', h_mask = h' + 1 ∧ 1 ≤ h' := ⟨h_mask - 1, by omega, by omega⟩
  rcases hh' with ⟨rfl, hh'1⟩
  unfold extProd
  rw [gammaDiv_extCast]
  have hd1 : 1 ≤ h' * dStar := Nat.mul_pos hh'1 hd
  rw [gammaDiv_extWedge_eq_zero hd1 hd _ _ hu, map_zero]

/-! ### Secret-Monomial Linearization and Single-Column `DPRMLPN` Distinguisher -/

/-- Nonempty secret monomials `1 ≤ |T| ≤ min(q, n)` (`N_mon = ∑_{k=1}^{min(q, n)} choose(n, k)`). -/
abbrev SecretMonom (n q : ℕ) :=
  {T : Finset (Fin n) // 1 ≤ T.card ∧ T.card ≤ min q n}

lemma card_secretMonom (n q : ℕ) :
    Fintype.card (SecretMonom n q) = ∑ k ∈ Finset.Icc 1 (min q n), n.choose k := by
  let S_all : Finset (Finset (Fin n)) :=
    (Finset.Icc 1 (min q n)).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k
  have heq : SecretMonom n q ≃ {T // T ∈ S_all} :=
    { toFun := fun T => ⟨T.1, Finset.mem_biUnion.mpr
        ⟨T.1.card, Finset.mem_Icc.mpr T.2,
         Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩
      invFun := fun T => ⟨T.1, by
        obtain ⟨k, hk, hpow⟩ := Finset.mem_biUnion.mp T.2
        have hcard := (Finset.mem_powersetCard.mp hpow).2
        rw [hcard]; exact Finset.mem_Icc.mp hk⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe]
  dsimp only [S_all]
  rw [Finset.card_biUnion (by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Linear polynomial `(Y_top)_I + ∑_{i=1}^n (U_top_i)_I · s_i ∈ 𝔹_n`. -/
def divLinearForm {DStar m n : ℕ}
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m)
    (I : {S : Finset (Fin m) // S.card = DStar}) : BoolPoly n :=
  (Y_top I) • (1 : BoolPoly n) +
    ∑ i : Fin n, (U_top i I) • BoolPoly.var i

lemma eval_divLinearForm {DStar m n : ℕ}
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m)
    (I : {S : Finset (Fin m) // S.card = DStar}) (s : Fin n → F2) :
    (divLinearForm Y_top U_top I).eval s =
      (Y_top + ∑ i : Fin n, (s i) • U_top i) I := by
  simp [divLinearForm, Finset.sum_apply, mul_comm]

lemma isDegLe_var_one {n : ℕ} (i : Fin n) : BoolPoly.IsDegLe 1 (BoolPoly.var i) := by
  intro I hI
  unfold BoolPoly.var BoolPoly.monom
  dsimp only
  have hne : I ≠ {i} := by
    rintro rfl
    simp at hI
  exact if_neg hne

lemma isDegLe_divLinearForm {DStar m n : ℕ}
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m)
    (I : {S : Finset (Fin m) // S.card = DStar}) :
    BoolPoly.IsDegLe 1 (divLinearForm Y_top U_top I) := by
  refine BoolPoly.isDegLe_add
    (BoolPoly.isDegLe_smul _ (BoolPoly.isDegLe_one 1))
    (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
      BoolPoly.isDegLe_smul _ (isDegLe_var_one i))

/-- Degree-`q` secret polynomial `s ↦ γ_{q, K}(Y_top + ∑_i s_i U_top_i)` in `𝔹_n`. -/
def divSecretPoly {DStar m n : ℕ} (q : ℕ)
    (K : {S : Finset (Fin m) // S.card = q * DStar})
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m) : BoolPoly n :=
  ∑ P ∈ divPartitions DStar q K.1,
    ∏ I ∈ P, if hI : I.card = DStar then divLinearForm Y_top U_top ⟨I, hI⟩ else 0

/-- Linearized monomial coefficient `C_{T, K}(Y_top, U_top)` from `cryptanalysis.tex` Equation `(128)`. -/
def divLinCoeff {DStar m n : ℕ} (q : ℕ)
    (T : SecretMonom n q) (K : {S : Finset (Fin m) // S.card = q * DStar})
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m) : F2 :=
  (divSecretPoly q K Y_top U_top).coeff T.1

lemma isDegLe_divSecretPoly {DStar m n : ℕ} (q : ℕ)
    (K : {S : Finset (Fin m) // S.card = q * DStar})
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m) :
    BoolPoly.IsDegLe q (divSecretPoly q K Y_top U_top) := by
  refine BoolPoly.isDegLe_finset_sum _ _ fun P hP => ?_
  have hP_card : P.card = q :=
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
  have hprod := BoolPoly.isDegLe_finset_prod P (fun _ => 1)
    (fun I => if hI : I.card = DStar then divLinearForm Y_top U_top ⟨I, hI⟩ else 0)
    (fun I _ => by
      by_cases hI : I.card = DStar
      · rw [dif_pos hI]; exact isDegLe_divLinearForm Y_top U_top ⟨I, hI⟩
      · rw [dif_neg hI]; exact fun _ _ => rfl)
  simpa [hP_card] using hprod

/-- Exact degree-`q` secret expansion (`cryptanalysis.tex` Equation `(128)`):
`γ_{q, K}(Y_top + ∑_i s_i U_top_i) = γ_{q, K}(Y_top) + ∑_{1 ≤ |T| ≤ min(q, n)} (∏_{i ∈ T} s_i) C_{T, K}(Y_top, U_top)`. -/
theorem gammaDiv_secret_expansion {DStar m n : ℕ} (q : ℕ)
    (K : {S : Finset (Fin m) // S.card = q * DStar})
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m)
    (s : Fin n → F2) :
    gammaDiv q (Y_top + ∑ i : Fin n, (s i) • U_top i) K =
      gammaDiv q Y_top K +
        ∑ T : SecretMonom n q, (∏ i ∈ T.1, s i) * divLinCoeff q T K Y_top U_top := by
  have heval :
      (divSecretPoly q K Y_top U_top).eval s =
        gammaDiv q (Y_top + ∑ i : Fin n, (s i) • U_top i) K := by
    unfold divSecretPoly gammaDiv
    rw [BoolPoly.eval_finset_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [BoolPoly.eval_finset_prod]
    refine Finset.prod_congr rfl fun I _ => ?_
    by_cases hI : I.card = DStar
    · rw [dif_pos hI, dif_pos hI, eval_divLinearForm]
    · rw [dif_neg hI, dif_neg hI, BoolPoly.eval_zero]
  have heval0 : (divSecretPoly q K Y_top U_top).coeff ∅ = gammaDiv q Y_top K := by
    have h0 := heval
    have h0' : (divSecretPoly q K Y_top U_top).eval 0 = gammaDiv q Y_top K := by
      unfold divSecretPoly gammaDiv
      rw [BoolPoly.eval_finset_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [BoolPoly.eval_finset_prod]
      refine Finset.prod_congr rfl fun I _ => ?_
      by_cases hI : I.card = DStar
      · rw [dif_pos hI, dif_pos hI, eval_divLinearForm]
        have h0_sum : (∑ i : Fin n, ((0 : Fin n → F2) i) • U_top i) = 0 := by simp
        rw [h0_sum, add_zero]
      · rw [dif_neg hI, dif_neg hI, BoolPoly.eval_zero]
    rw [← h0']
    unfold BoolPoly.eval
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro T _ hne
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_of_ne_empty hne
      rw [Finset.prod_eq_zero hi₀ rfl, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ ∅)).elim
  rw [← heval, ← heval0]
  unfold BoolPoly.eval divLinCoeff
  let F := divSecretPoly q K Y_top U_top
  have hdeg : BoolPoly.IsDegLe q F := isDegLe_divSecretPoly q K Y_top U_top
  rw [← Finset.add_sum_erase Finset.univ
    (fun T : Finset (Fin n) => F.coeff T * ∏ i ∈ T, s i) (Finset.mem_univ ∅)]
  simp only [Finset.prod_empty, mul_one]
  congr 1
  let emb : SecretMonom n q ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.map emb ⊆ Finset.univ.erase ∅ := by
    intro T hT
    obtain ⟨T', _, rfl⟩ := Finset.mem_map.mp hT
    have hne : T'.1 ≠ ∅ := (Finset.card_pos.mp T'.2.1).ne_empty
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun T _ => mul_comm _ _
  · intro T hT hnot
    have hne0 : T ≠ ∅ := (Finset.mem_erase.mp hT).1
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hne0)
    have hle_n : T.card ≤ n := by
      calc
        T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
        _ = n := by simp
    by_cases hle_q : T.card ≤ q
    · exfalso; apply hnot
      rw [Finset.mem_map]
      exact ⟨⟨T, hpos, le_min hle_q hle_n⟩, Finset.mem_univ _, rfl⟩
    · rw [hdeg T (Nat.lt_of_not_le hle_q), zero_mul]

/-- Pascal step lower bound: `m.choose D ≤ (m - t).choose D + t * m.choose (D - 1)` for `1 ≤ D`. -/
private lemma choose_le_sub_add_mul {D : ℕ} (hD : 1 ≤ D) (m : ℕ) :
    ∀ t : ℕ, m.choose D ≤ (m - t).choose D + t * m.choose (D - 1)
  | 0 => by simp
  | t + 1 => by
      have ih := choose_le_sub_add_mul hD m t
      by_cases hle : m ≤ t
      · have h0 : m - t = 0 := Nat.sub_eq_zero_of_le hle
        have h0' : m - (t + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0] at ih
        rw [h0', Nat.add_mul, one_mul, ← add_assoc]
        exact ih.trans (Nat.le_add_right _ _)
      · push Not at hle
        obtain ⟨k, hk⟩ : ∃ k, m - t = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hk' : m - (t + 1) = k := by omega
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hstep : (k + 1).choose (D' + 1) ≤ k.choose (D' + 1) + m.choose D' := by
          rw [Nat.choose_succ_succ k D', add_comm (k.choose D')]
          exact Nat.add_le_add_left (Nat.choose_le_choose D' (by omega : k ≤ m)) _
        rw [hk] at ih
        rw [hk']
        simp only [Nat.add_sub_cancel] at ih ⊢
        calc
          m.choose (D' + 1) ≤ (k + 1).choose (D' + 1) + t * m.choose D' := ih
          _ ≤ (k.choose (D' + 1) + m.choose D') + t * m.choose D' :=
            Nat.add_le_add_right hstep _
          _ = k.choose (D' + 1) + (t + 1) * m.choose D' := by ring

/-- Single-step greedy block picker: given a forbidden set `Forb` of `D`-subsets of `[m]`
with `Forb.card + q * D * m.choose (D - 1) < m.choose D` (`1 ≤ D`, `q * D ≤ m`), there exist
`q` pairwise disjoint `D`-subsets `blk : Fin q → {I : Finset (Fin m) // I.card = D}` such that
`blk u ∉ Forb` for every `u : Fin q`. -/
private lemma exists_disjoint_blocks_avoiding
    {D m : ℕ} (hD : 1 ≤ D) (Forb : Finset (Finset (Fin m))) :
    ∀ (q : ℕ), q * D ≤ m →
      Forb.card + q * D * m.choose (D - 1) < m.choose D →
      ∃ blk : Fin q → {I : Finset (Fin m) // I.card = D},
        (∀ u₁ u₂ : Fin q, u₁ ≠ u₂ → Disjoint (blk u₁).1 (blk u₂).1) ∧
        (∀ u : Fin q, (blk u).1 ∉ Forb)
  | 0, _, _ => ⟨Fin.elim0, fun u => u.elim0, fun u => u.elim0⟩
  | u + 1, hqm, hlt => by
      have hum : u * D ≤ m := by nlinarith
      have hlt_u : Forb.card + u * D * m.choose (D - 1) < m.choose D := by
        have hle : u * D * m.choose (D - 1) ≤ (u + 1) * D * m.choose (D - 1) := by nlinarith
        omega
      obtain ⟨blk₀, hdisj₀, havoid₀⟩ := exists_disjoint_blocks_avoiding hD Forb u hum hlt_u
      let Used : Finset (Fin m) := Finset.univ.biUnion (fun i : Fin u => (blk₀ i).1)
      have hUsed_card : Used.card = u * D := by
        dsimp only [Used]
        rw [Finset.card_biUnion (fun i _ j _ hne => hdisj₀ i j hne)]
        calc
          (∑ i : Fin u, (blk₀ i).1.card) = ∑ _i : Fin u, D :=
            Finset.sum_congr rfl fun i _ => (blk₀ i).2
          _ = u * D := by simp
      let Avail := (Finset.univ \ Used).powersetCard D
      have hAvail_card : Avail.card = (m - u * D).choose D := by
        dsimp [Avail]
        rw [Finset.card_powersetCard, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hUsed_card]
      have hgt_forb : Forb.card < Avail.card := by
        have hpas := choose_le_sub_add_mul hD m (u * D)
        have hle_ud : u * D * m.choose (D - 1) ≤ (u + 1) * D * m.choose (D - 1) := by nlinarith
        omega
      have hne_sdiff : (Avail \ Forb).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_inter Avail Forb
        have hinter_le : (Avail ∩ Forb).card ≤ Forb.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨I_last, hI_last⟩ := hne_sdiff
      obtain ⟨hI_avail, hI_not_forb⟩ := Finset.mem_sdiff.mp hI_last
      obtain ⟨hI_sub_comp, hI_card⟩ := Finset.mem_powersetCard.mp hI_avail
      have hI_disj_used : Disjoint Used I_last :=
        Disjoint.mono_right hI_sub_comp disjoint_sdiff_self_right
      let blk : Fin (u + 1) → {I : Finset (Fin m) // I.card = D} :=
        Fin.snoc blk₀ ⟨I_last, hI_card⟩
      refine ⟨blk, ?_, ?_⟩
      · intro i₁ i₂
        refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
        · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
          · intro hne; exact (hne rfl).elim
          · intro _
            dsimp [blk]; rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact (Disjoint.mono_left (Finset.subset_biUnion_of_mem
              (fun i : Fin u => (blk₀ i).1) (Finset.mem_univ j₂)) hI_disj_used).symm
        · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
          · intro _
            dsimp [blk]; rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact Disjoint.mono_left (Finset.subset_biUnion_of_mem
              (fun i : Fin u => (blk₀ i).1) (Finset.mem_univ j₁)) hI_disj_used
          · intro hne
            dsimp [blk]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hdisj₀ j₁ j₂ (fun h => hne (congrArg Fin.castSucc h))
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · dsimp [blk]; rw [Fin.snoc_last]; exact hI_not_forb
        · dsimp [blk]; rw [Fin.snoc_castSucc]; exact havoid₀ j

/-- Union `(q D)`-subset `K_blk = ⊔_{u : Fin q} (blk u)` formed from `q` pairwise disjoint `D`-subsets. -/
def unionOfBlocks {D m q : ℕ}
    (blk : Fin q → {I : Finset (Fin m) // I.card = D})
    (hdisj : ∀ u₁ u₂ : Fin q, u₁ ≠ u₂ → Disjoint (blk u₁).1 (blk u₂).1) :
    {S : Finset (Fin m) // S.card = q * D} :=
  ⟨Finset.univ.biUnion (fun u : Fin q => (blk u).1), by
    rw [Finset.card_biUnion (fun u₁ _ u₂ _ hne => hdisj u₁ u₂ hne)]
    calc
      (∑ u : Fin q, (blk u).1.card) = ∑ _u : Fin q, D :=
        Finset.sum_congr rfl fun u _ => (blk u).2
      _ = q * D := by simp⟩

/-- Greedy construction of `S₀` tuples of `q` pairwise disjoint `D*`-subsets (`cryptanalysis.tex`)
whose leading blocks at step `r` avoid `⋃_{r' < r} choose(K_{r'}, D*)` whenever
`2 * S₀ * (q * D*).choose D* + q * D* * m.choose (D* - 1) ≤ m.choose D*`. -/
lemma exists_greedy_div_blocks
    {DStar m q S₀ : ℕ} (hD : 1 ≤ DStar) (hq : 1 ≤ q) (hqm : q * DStar ≤ m)
    (hcap : 2 * S₀ * (q * DStar).choose DStar + q * DStar * m.choose (DStar - 1) ≤
              m.choose DStar) :
    ∃ (blocks : Fin S₀ → Fin q → {I : Finset (Fin m) // I.card = DStar})
      (hdisj : ∀ (r : Fin S₀) (u₁ u₂ : Fin q),
        u₁ ≠ u₂ → Disjoint (blocks r u₁).1 (blocks r u₂).1),
      ∀ (r r' : Fin S₀), r'.1 < r.1 →
        ∀ u : Fin q,
          (blocks r u).1 ∉ ((unionOfBlocks (blocks r') (hdisj r')).1.powersetCard DStar) := by
  have hind :
      ∀ (len : ℕ), len ≤ S₀ →
        ∃ (blocks : Fin len → Fin q → {I : Finset (Fin m) // I.card = DStar})
          (hdisj : ∀ (r : Fin len) (u₁ u₂ : Fin q),
            u₁ ≠ u₂ → Disjoint (blocks r u₁).1 (blocks r u₂).1),
          ∀ (r r' : Fin len), r'.1 < r.1 →
            ∀ u : Fin q,
              (blocks r u).1 ∉ ((unionOfBlocks (blocks r') (hdisj r')).1.powersetCard DStar) := by
    intro len
    induction len with
    | zero =>
        intro _
        exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0⟩
    | succ len ih =>
        intro hle
        obtain ⟨blk₀, hdisj₀, havoid₀⟩ := ih (by omega)
        let Forb : Finset (Finset (Fin m)) :=
          Finset.univ.biUnion fun r : Fin len =>
            (unionOfBlocks (blk₀ r) (hdisj₀ r)).1.powersetCard DStar
        have hForb_le : Forb.card ≤ len * (q * DStar).choose DStar := by
          refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
          calc
            (∑ r : Fin len, ((unionOfBlocks (blk₀ r) (hdisj₀ r)).1.powersetCard DStar).card)
              = ∑ _r : Fin len, (q * DStar).choose DStar := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.card_powersetCard, (unionOfBlocks (blk₀ r) (hdisj₀ r)).2]
            _ = len * (q * DStar).choose DStar := by simp
        have hchoose_pos : 0 < (q * DStar).choose DStar :=
          Nat.choose_pos (by nlinarith : DStar ≤ q * DStar)
        have hlt_cap : Forb.card + q * DStar * m.choose (DStar - 1) < m.choose DStar := by
          have hstrict : len * (q * DStar).choose DStar < 2 * S₀ * (q * DStar).choose DStar := by
            have : len < 2 * S₀ := by omega
            exact Nat.mul_lt_mul_of_pos_right this hchoose_pos
          omega
        obtain ⟨blk_new, hdisj_new, havoid_new⟩ :=
          exists_disjoint_blocks_avoiding hD Forb q hqm hlt_cap
        let blk : Fin (len + 1) → Fin q → {I : Finset (Fin m) // I.card = DStar} :=
          Fin.snoc blk₀ blk_new
        have hdisj : ∀ (r : Fin (len + 1)) (u₁ u₂ : Fin q),
            u₁ ≠ u₂ → Disjoint (blk r u₁).1 (blk r u₂).1 := by
          intro r
          refine Fin.lastCases ?_ (fun j => ?_) r
          · dsimp [blk]; rw [Fin.snoc_last]; exact hdisj_new
          · dsimp [blk]; rw [Fin.snoc_castSucc]; exact hdisj₀ j
        refine ⟨blk, hdisj, ?_⟩
        intro r r'
        refine Fin.lastCases ?_ (fun j => ?_) r
        · refine Fin.lastCases ?_ (fun j' => ?_) r'
          · intro hlt_r; exact (Nat.lt_irrefl _ hlt_r).elim
          · intro _ u
            have hnot_forb := havoid_new u
            intro hmem
            apply hnot_forb
            rw [Finset.mem_biUnion]
            refine ⟨j', Finset.mem_univ j', ?_⟩
            have hblk_last : blk (Fin.last len) u = blk_new u := by
              dsimp [blk]; rw [Fin.snoc_last]
            have hK_eq :
                (unionOfBlocks (blk j'.castSucc) (hdisj j'.castSucc)).1 =
                (unionOfBlocks (blk₀ j') (hdisj₀ j')).1 := by
              dsimp [unionOfBlocks, blk]
              simp only [Fin.snoc_castSucc]
            rw [← hblk_last, ← hK_eq]
            exact hmem
        · refine Fin.lastCases ?_ (fun j' => ?_) r'
          · intro hlt_r
            exfalso
            have hj_lt : j.1 < len := j.2
            change len < j.1 at hlt_r
            omega
          · intro hlt_r u
            have hK_eq :
                (unionOfBlocks (blk j'.castSucc) (hdisj j'.castSucc)).1 =
                (unionOfBlocks (blk₀ j') (hdisj₀ j')).1 := by
              dsimp [unionOfBlocks, blk]
              simp only [Fin.snoc_castSucc]
            rw [hK_eq]
            have hblk_eq : blk j.castSucc u = blk₀ j u := by
              dsimp [blk]; rw [Fin.snoc_castSucc]
            rw [hblk_eq]
            exact havoid₀ j j' hlt_r u
  exact hind S₀ le_rfl

/-- Override an exterior form `R_base : ExtForm DStar m` on `q` pairwise disjoint blocks
`blk : Fin q → {I // I.card = DStar}` with bit values `z : Fin q → F2`. -/
private def overrideOnBlocks {DStar m q : ℕ}
    (blk : Fin q → {I : Finset (Fin m) // I.card = DStar})
    (R_base : ExtForm DStar m) (z : Fin q → F2) : ExtForm DStar m :=
  by
    classical
    exact fun I => if h : ∃ u : Fin q, blk u = I then z (Classical.choose h) else R_base I

private lemma blk_injective_of_disjoint {DStar m q : ℕ} (hD : 1 ≤ DStar)
    (blk : Fin q → {I : Finset (Fin m) // I.card = DStar})
    (hdisj : ∀ u₁ u₂ : Fin q, u₁ ≠ u₂ → Disjoint (blk u₁).1 (blk u₂).1) :
    Function.Injective blk := by
  intro u₁ u₂ hEq
  by_contra hne
  have hd := hdisj u₁ u₂ hne
  rw [hEq] at hd
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(blk u₂).2]; omega : 0 < (blk u₂).1.card)
  exact Finset.disjoint_left.mp hd hx hx

private lemma overrideOnBlocks_apply_blk {DStar m q : ℕ} (hD : 1 ≤ DStar)
    (blk : Fin q → {I : Finset (Fin m) // I.card = DStar})
    (hdisj : ∀ u₁ u₂ : Fin q, u₁ ≠ u₂ → Disjoint (blk u₁).1 (blk u₂).1)
    (R_base : ExtForm DStar m) (z : Fin q → F2) (u : Fin q) :
    overrideOnBlocks blk R_base z (blk u) = z u := by
  classical
  unfold overrideOnBlocks
  have hex : ∃ u' : Fin q, blk u' = blk u := ⟨u, rfl⟩
  rw [dif_pos hex]
  have hinj := blk_injective_of_disjoint hD blk hdisj
  rw [hinj (Classical.choose_spec hex)]

private lemma overrideOnBlocks_apply_other {DStar m q : ℕ}
    (blk : Fin q → {I : Finset (Fin m) // I.card = DStar})
    (R_base : ExtForm DStar m) (z : Fin q → F2)
    {I : {S : Finset (Fin m) // S.card = DStar}} (hnot : ∀ u : Fin q, blk u ≠ I) :
    overrideOnBlocks blk R_base z I = R_base I := by
  classical
  unfold overrideOnBlocks
  have hne : ¬ ∃ u : Fin q, blk u = I := fun ⟨u, hu⟩ => hnot u hu
  exact dif_neg hne

/-- Fixed-point-free coordinate-flip involution over `z : Fin q → F2`: any function `f`
invariant under flipping `z u₀ ↦ z u₀ + 1` sums to `0` over `Fin q → F2`. -/
private lemma sum_hypercube_invariant_flip_eq_zero {q : ℕ} (u₀ : Fin q)
    (f : (Fin q → F2) → F2)
    (hinv : ∀ z : Fin q → F2, f (Function.update z u₀ (z u₀ + 1)) = f z) :
    (∑ z : Fin q → F2, f z) = 0 := by
  refine Finset.sum_involution
    (fun z _ => Function.update z u₀ (z u₀ + 1)) ?_ ?_ ?_ ?_
  · intro z _
    rw [hinv z, f2_add_self]
  · intro z _ _ hEq
    have := congrFun hEq u₀
    rw [Function.update_self] at this
    have h10 : (1 : F2) = 0 := by
      have hsub := congrArg (fun x => x + z u₀) this
      rw [add_right_comm, f2_add_self, zero_add] at hsub
      exact hsub
    exact f2_one_ne_zero h10
  · intro z _; exact Finset.mem_univ _
  · intro z _
    ext u
    by_cases hu : u = u₀
    · subst hu
      simp only [Function.update_self, add_assoc, f2_add_self, add_zero]
    · simp [Function.update_of_ne hu]

/-- Single-equation linearized residual `Φ_{w, K}(Y_top, U_top)` from `cryptanalysis.tex`. -/
def divEquationResidual {DStar m n : ℕ} (q : ℕ)
    (w : SecretMonom n q → F2)
    (K : {S : Finset (Fin m) // S.card = q * DStar})
    (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m) : F2 :=
  gammaDiv q Y_top K +
    ∑ T : SecretMonom n q, w T * divLinCoeff q T K Y_top U_top

/-- Key leading-monomial hypercube identity: fixing `U_top`, any candidate `w`, and any background
`R_base`, summing `divEquationResidual q w K_blk (overrideOnBlocks blk R_base z) U_top` over all
`z : Fin q → F2` yields `1` (the coefficient of `∏_{u=1}^q z_u`), hence `divEquationResidual` vanishes
on `z ← Unif(Fin q → F2)` with probability at most `1 - 2^{-q}` (`cryptanalysis.tex`). -/
private lemma prob_divEquationResidual_override_le
    {DStar m n q : ℕ} (hD : 1 ≤ DStar)
    (blk : Fin q → {I : Finset (Fin m) // I.card = DStar})
    (hdisj : ∀ u₁ u₂ : Fin q, u₁ ≠ u₂ → Disjoint (blk u₁).1 (blk u₂).1)
    (w : SecretMonom n q → F2)
    (U_top : Fin n → ExtForm DStar m)
    (R_base : ExtForm DStar m) :
    (FinDist.unifType (Fin q → F2)).prob
      (fun z =>
        divEquationResidual q w (unionOfBlocks blk hdisj)
          (overrideOnBlocks blk R_base z) U_top = 0) ≤
    1 - (((2 : ℝ) ^ q)⁻¹) := by
  classical
  let K_blk := unionOfBlocks blk hdisj
  let hinj_blk := blk_injective_of_disjoint hD blk hdisj
  let P_blk : Finset (Finset (Fin m)) := Finset.univ.image (fun u : Fin q => (blk u).1)
  have hblk_val_inj : Function.Injective (fun u : Fin q => (blk u).1) :=
    fun u₁ u₂ h => hinj_blk (Subtype.ext h)
  have hP_blk_card : P_blk.card = q := by
    dsimp [P_blk]
    rw [Finset.card_image_of_injective _ hblk_val_inj, Finset.card_univ, Fintype.card_fin]
  have hP_blk_mem : P_blk ∈ divPartitions DStar q K_blk.1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hP_blk_card⟩, ?_, ?_⟩
    · intro I hI
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hI
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_biUnion_of_mem (fun u' : Fin q => (blk u').1) (Finset.mem_univ u),
         (blk u).2⟩
    · intro I hI J hJ hne
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hJ
      exact hdisj u₁ u₂ (fun h => hne (congrArg (fun u => (blk u).1) h))
    · ext x
      simp [P_blk, K_blk, unionOfBlocks]
  let gVal (I : Finset (Fin m)) (z : Fin q → F2) : F2 :=
    if hI : I.card = DStar then overrideOnBlocks blk R_base z ⟨I, hI⟩ else 0
  -- Any subset `Q` not containing `P_blk` misses `(blk u₀).1` for some `u₀`, so `∏_{I ∈ Q} gVal I z`
  -- sums to `0` over `z : Fin q → F2`:
  have hsum_omit_zero :
      ∀ (Q : Finset (Finset (Fin m))), ¬ (P_blk ⊆ Q) →
        (∑ z : Fin q → F2, ∏ I ∈ Q, gVal I z) = 0 := by
    intro Q hnot_sub
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨I₀, hI₀_P, hI₀_notQ⟩ := hnot_sub
    obtain ⟨u₀, _, hEq_u₀⟩ := Finset.mem_image.mp hI₀_P
    refine sum_hypercube_invariant_flip_eq_zero u₀ (fun z => ∏ I ∈ Q, gVal I z) (fun z => ?_)
    refine Finset.prod_congr rfl fun I hIQ => ?_
    dsimp [gVal]
    by_cases hI : I.card = DStar
    · rw [dif_pos hI, dif_pos hI]
      by_cases hex : ∃ u : Fin q, blk u = ⟨I, hI⟩
      · obtain ⟨u, hu⟩ := hex
        have hne_u : u ≠ u₀ := by
          intro h_u_eq
          rw [h_u_eq] at hu
          have hEqI : (blk u₀).1 = I := congrArg Subtype.val hu
          rw [hEq_u₀] at hEqI
          exact hI₀_notQ (hEqI ▸ hIQ)
        rw [← hu, overrideOnBlocks_apply_blk hD blk hdisj,
          overrideOnBlocks_apply_blk hD blk hdisj, Function.update_of_ne hne_u]
      · push Not at hex
        rw [overrideOnBlocks_apply_other blk R_base _ hex,
          overrideOnBlocks_apply_other blk R_base _ hex]
    · rw [dif_neg hI, dif_neg hI]
  -- Part 1: `∑ z, gammaDiv q (overrideOnBlocks blk R_base z) K_blk = 1`
  have hsum_gamma :
      (∑ z : Fin q → F2, gammaDiv q (overrideOnBlocks blk R_base z) K_blk) = 1 := by
    unfold gammaDiv
    change (∑ z : Fin q → F2, ∑ P ∈ divPartitions DStar q K_blk.1, ∏ I ∈ P, gVal I z) = 1
    rw [Finset.sum_comm, Finset.sum_eq_single P_blk]
    · -- At `P = P_blk`, `∏_{I ∈ P_blk} gVal I z = ∏_{u : Fin q} z u`, which equals `1` iff `z = onesVec q`!
      have hprod_z : ∀ z : Fin q → F2, (∏ I ∈ P_blk, gVal I z) = ∏ u : Fin q, z u := by
        intro z
        dsimp [P_blk]
        rw [Finset.prod_image (fun _ _ _ _ h => hblk_val_inj h)]
        refine Finset.prod_congr rfl fun u _ => ?_
        dsimp [gVal]
        rw [dif_pos (blk u).2, overrideOnBlocks_apply_blk hD blk hdisj]
      simp_rw [hprod_z]
      rw [Finset.sum_eq_single (onesVec q)]
      · exact Finset.prod_const_one
      · intro z _ hne
        have hex0 : ∃ u : Fin q, z u = 0 := by
          by_contra hall
          apply hne; ext u
          rcases f2_eq_zero_or_one (z u) with h0 | h1
          · exact (hall ⟨u, h0⟩).elim
          · exact h1
        obtain ⟨u₀, hu₀⟩ := hex0
        exact Finset.prod_eq_zero (Finset.mem_univ u₀) hu₀
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro P hP hne
      have hP_card : P.card = q :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
      have hnot_sub : ¬ (P_blk ⊆ P) := fun hsub =>
        hne (Finset.eq_of_subset_of_card_le hsub (by rw [hP_card, hP_blk_card])).symm
      exact hsum_omit_zero P hnot_sub
    · intro hnot; exact (hnot hP_blk_mem).elim
  -- Part 2: For every `T : SecretMonom n q`, `∑ z, divLinCoeff q T K_blk (overrideOnBlocks ...) U_top = 0`
  have hsum_coeff :
      ∀ T : SecretMonom n q,
        (∑ z : Fin q → F2,
          divLinCoeff q T K_blk (overrideOnBlocks blk R_base z) U_top) = 0 := by
    intro T
    have hT_ne_empty : T.1 ≠ ∅ := (Finset.card_pos.mp T.2.1).ne_empty
    unfold divLinCoeff divSecretPoly
    simp_rw [BoolPoly.sum_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun P hP => ?_
    have hP_card : P.card = q :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
    let LU (I : Finset (Fin m)) : BoolPoly n :=
      if hI : I.card = DStar then
        ∑ i : Fin n, (U_top i ⟨I, hI⟩) • BoolPoly.var i
      else 0
    have hsplit_lin : ∀ (z : Fin q → F2) (I : Finset (Fin m)),
        (if hI : I.card = DStar then
          divLinearForm (overrideOnBlocks blk R_base z) U_top ⟨I, hI⟩
         else 0) =
        (gVal I z) • (1 : BoolPoly n) + LU I := by
      intro z I
      dsimp [gVal, LU, divLinearForm]
      by_cases hI : I.card = DStar
      · rw [dif_pos hI, dif_pos hI, dif_pos hI]
      · rw [dif_neg hI, dif_neg hI, dif_neg hI, zero_smul, zero_add]
    have hexp_P : ∀ z : Fin q → F2,
        (∏ I ∈ P, if hI : I.card = DStar then
          divLinearForm (overrideOnBlocks blk R_base z) U_top ⟨I, hI⟩
         else 0).coeff T.1 =
        ∑ Q ∈ P.powerset, (∏ I ∈ Q, gVal I z) * (∏ I ∈ P \ Q, LU I).coeff T.1 := by
      intro z
      simp_rw [hsplit_lin z]
      rw [finset_prod_add_expand, BoolPoly.sum_coeff]
      have hconst_prod' : ∀ Q' : Finset (Finset (Fin m)),
          (∏ I ∈ Q', (gVal I z) • (1 : BoolPoly n)) =
          (∏ I ∈ Q', gVal I z) • (1 : BoolPoly n) := by
        intro Q'
        induction Q' using Finset.induction_on with
        | empty => simp
        | @insert I₀ Q₀ hnotQ ih =>
            rw [Finset.prod_insert hnotQ, ih, Finset.prod_insert hnotQ]
            apply BoolPoly.eval_injective
            ext x; simp
      have hsmul_mul : ∀ (c : F2) (B : BoolPoly n), ((c • (1 : BoolPoly n)) * B) = c • B := by
        intro c B
        apply BoolPoly.eval_injective; ext x; simp
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [hconst_prod' Q, hsmul_mul]
      rfl
    simp_rw [hexp_P]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    rw [← Finset.sum_mul]
    by_cases hsub : P_blk ⊆ Q
    · have hQP : Q = P := by
        have hQ_sub : Q ⊆ P := Finset.mem_powerset.mp hQ
        have hle1 : q ≤ Q.card := by rw [← hP_blk_card]; exact Finset.card_le_card hsub
        have hle2 : Q.card ≤ q := by rw [← hP_card]; exact Finset.card_le_card hQ_sub
        exact Finset.eq_of_subset_of_card_le hQ_sub (by omega)
      subst hQP
      rw [Finset.sdiff_self, Finset.prod_empty]
      have h10 : (1 : BoolPoly n).coeff T.1 = 0 := if_neg hT_ne_empty
      rw [h10, mul_zero]
    · rw [hsum_omit_zero Q hsub, zero_mul]
  -- Combine Parts 1 & 2: `∑ z, divEquationResidual ... = 1 ≠ 0`, so `∃ z₀, divEquationResidual ... ≠ 0`!
  have hsum_res :
      (∑ z : Fin q → F2,
        divEquationResidual q w K_blk (overrideOnBlocks blk R_base z) U_top) = 1 := by
    unfold divEquationResidual
    rw [Finset.sum_add_distrib, hsum_gamma]
    have h2 : (∑ z : Fin q → F2, ∑ T : SecretMonom n q,
        w T * divLinCoeff q T K_blk (overrideOnBlocks blk R_base z) U_top) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun T _ => ?_
      rw [← Finset.mul_sum, hsum_coeff T, mul_zero]
    rw [h2, add_zero]
  have hex_nz : ∃ z₀ : Fin q → F2,
      divEquationResidual q w K_blk (overrideOnBlocks blk R_base z₀) U_top ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ z : Fin q → F2,
        divEquationResidual q w K_blk (overrideOnBlocks blk R_base z) U_top) = 0 :=
      Finset.sum_eq_zero fun z _ => hall z
    rw [hsum_res] at h0
    exact f2_one_ne_zero h0
  obtain ⟨z₀, hz₀⟩ := hex_nz
  have hcompl := FinDist.prob_compl (FinDist.unifType (Fin q → F2))
    (fun z => divEquationResidual q w K_blk (overrideOnBlocks blk R_base z) U_top = 0)
  have hge_nz :
      (((2 : ℝ) ^ q)⁻¹) ≤
        (FinDist.unifType (Fin q → F2)).prob
          (fun z => ¬ divEquationResidual q w K_blk (overrideOnBlocks blk R_base z) U_top = 0) := by
    unfold FinDist.prob
    rw [FinDist.expect_fintype]
    have hcard_q : (Fintype.card (Fin q → F2) : ℝ) = (2 : ℝ) ^ q := by
      simp [Fintype.card_pi, ZMod.card]
    have h1 : (((2 : ℝ) ^ q)⁻¹) =
        (FinDist.unifType (Fin q → F2)).pmf z₀ *
          @ite ℝ (¬ divEquationResidual q w K_blk (overrideOnBlocks blk R_base z₀) U_top = 0)
            (Classical.propDecidable _) 1 0 := by
      rw [@if_pos _ _ hz₀, mul_one, FinDist.pmf_unifType, hcard_q]
    rw [h1]
    exact Finset.single_le_sum
      (f := fun z => (FinDist.unifType (Fin q → F2)).pmf z *
        @ite ℝ (¬ divEquationResidual q w K_blk (overrideOnBlocks blk R_base z) U_top = 0)
          (Classical.propDecidable _) 1 0)
      (fun z _ => by
        refine mul_nonneg ((FinDist.unifType _).nonneg z) ?_
        split_ifs <;> norm_num)
      (Finset.mem_univ z₀)
  linarith

/-- Note that `divEquationResidual q w K R_top U_top` depends on `R_top` ONLY through subsets
`I ∈ K.1.powersetCard DStar`. -/
private lemma divEquationResidual_congr_on_K
    {DStar m n q : ℕ}
    (w : SecretMonom n q → F2)
    (K : {S : Finset (Fin m) // S.card = q * DStar})
    (R₁ R₂ : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m)
    (hEq : ∀ I : {S : Finset (Fin m) // S.card = DStar},
      I.1 ∈ K.1.powersetCard DStar → R₁ I = R₂ I) :
    divEquationResidual q w K R₁ U_top = divEquationResidual q w K R₂ U_top := by
  have hpoly_eq : divSecretPoly q K R₁ U_top = divSecretPoly q K R₂ U_top := by
    unfold divSecretPoly
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP_sub : P ⊆ K.1.powersetCard DStar :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).1
    refine Finset.prod_congr rfl fun I hI => ?_
    by_cases hcard : I.card = DStar
    · rw [dif_pos hcard, dif_pos hcard]
      unfold divLinearForm
      rw [hEq ⟨I, hcard⟩ (hP_sub hI)]
    · rw [dif_neg hcard, dif_neg hcard]
  have hgamma_eq : gammaDiv q R₁ K = gammaDiv q R₂ K := by
    unfold gammaDiv
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP_sub : P ⊆ K.1.powersetCard DStar :=
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).1
    refine Finset.prod_congr rfl fun I hI => ?_
    by_cases hcard : I.card = DStar
    · rw [dif_pos hcard, dif_pos hcard, hEq ⟨I, hcard⟩ (hP_sub hI)]
    · rw [dif_neg hcard, dif_neg hcard]
  unfold divEquationResidual divLinCoeff
  rw [hgamma_eq, hpoly_eq]

/-- Multi-step conditional probability bound across `S₀` greedy equations:
for any fixed `U_top` and fixed candidate `w : SecretMonom n q → F2`, uniform `R_top ← Unif(Λ^{D*}(𝔽₂^m))`
satisfies all `S₀` equations with probability at most `(1 - 2^{-q})^{S₀}`. -/
private lemma prob_all_greedy_equations_le
    {DStar m n q S₀ : ℕ} (hD : 1 ≤ DStar)
    (blocks : Fin S₀ → Fin q → {I : Finset (Fin m) // I.card = DStar})
    (hdisj : ∀ (r : Fin S₀) (u₁ u₂ : Fin q),
      u₁ ≠ u₂ → Disjoint (blocks r u₁).1 (blocks r u₂).1)
    (havoid : ∀ (r r' : Fin S₀), r'.1 < r.1 →
      ∀ u : Fin q,
        (blocks r u).1 ∉ ((unionOfBlocks (blocks r') (hdisj r')).1.powersetCard DStar))
    (U_top : Fin n → ExtForm DStar m)
    (w : SecretMonom n q → F2) :
    (FinDist.unifType (ExtForm DStar m)).prob
      (fun R_top =>
        ∀ r : Fin S₀,
          divEquationResidual q w (unionOfBlocks (blocks r) (hdisj r)) R_top U_top = 0) ≤
    (1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀ := by
  classical
  have hind :
      ∀ (step : ℕ), step ≤ S₀ →
        (FinDist.unifType (ExtForm DStar m)).prob
          (fun R_top =>
            ∀ r : Fin S₀, r.1 < step →
              divEquationResidual q w (unionOfBlocks (blocks r) (hdisj r)) R_top U_top = 0) ≤
        (1 - (((2 : ℝ) ^ q)⁻¹)) ^ step := by
    intro step
    induction step with
    | zero =>
        intro _
        simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, pow_zero]
        unfold FinDist.prob
        simp [FinDist.expect_const]
    | succ step ih =>
        intro hle
        have ih_le := ih (by omega)
        let r₀ : Fin S₀ := ⟨step, hle⟩
        let blk₀ := blocks r₀
        let hd₀ := hdisj r₀
        let hinj₀ := blk_injective_of_disjoint hD blk₀ hd₀
        -- Split `ExtForm DStar m ≃ (Fin q → F2) × Rest` separating `(blk₀ u)_{u : Fin q}`:
        let Rest := {I : {S : Finset (Fin m) // S.card = DStar} // ∀ u : Fin q, blk₀ u ≠ I} → F2
        let baseOf (rest : Rest) : ExtForm DStar m :=
          fun I => if h : ∀ u : Fin q, blk₀ u ≠ I then rest ⟨I, h⟩ else 0
        let eSplit : ((Fin q → F2) × Rest) ≃ ExtForm DStar m :=
          { toFun := fun p => overrideOnBlocks blk₀ (baseOf p.2) p.1
            invFun := fun R => (fun u => R (blk₀ u), fun I => R I.1)
            left_inv := fun ⟨z, rest⟩ => by
              refine Prod.ext ?_ ?_
              · ext u; exact overrideOnBlocks_apply_blk hD blk₀ hd₀ (baseOf rest) z u
              · ext I
                dsimp only
                rw [overrideOnBlocks_apply_other blk₀ (baseOf rest) z I.2]
                dsimp [baseOf]
                exact dif_pos I.2
            right_inv := fun R => by
              ext I
              dsimp only
              by_cases hex : ∃ u : Fin q, blk₀ u = I
              · obtain ⟨u, rfl⟩ := hex
                exact overrideOnBlocks_apply_blk hD blk₀ hd₀ _ _ u
              · push Not at hex
                rw [overrideOnBlocks_apply_other blk₀ _ _ hex]
                dsimp [baseOf]
                exact dif_pos hex }
        have hunif_split :
            FinDist.map eSplit
              ((FinDist.unifType (Fin q → F2)).prod (FinDist.unifType Rest)) =
            FinDist.unifType (ExtForm DStar m) := by
          have hunif_pr :
              FinDist.unifType ((Fin q → F2) × Rest) =
              (FinDist.unifType (Fin q → F2)).prod (FinDist.unifType Rest) := by
            ext ⟨a, b⟩
            rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
              Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
          rw [← hunif_pr]
          exact FinDist.map_bijective_unifType eSplit eSplit.bijective
        -- Note that for `r.1 < step`, `divEquationResidual` on `eSplit (z, rest)` equals that on `baseOf rest`!
        let prevEvent (R : ExtForm DStar m) : Prop :=
          ∀ r : Fin S₀, r.1 < step →
            divEquationResidual q w (unionOfBlocks (blocks r) (hdisj r)) R U_top = 0
        have hprev_indep : ∀ (z : Fin q → F2) (rest : Rest),
            prevEvent (eSplit (z, rest)) ↔ prevEvent (baseOf rest) := by
          intro z rest
          refine forall_congr' fun r => imp_congr_right fun hlt => ?_
          have hcongr := divEquationResidual_congr_on_K w
            (unionOfBlocks (blocks r) (hdisj r))
            (eSplit (z, rest)) (baseOf rest) U_top
            (fun I hI_mem => by
              have hnot : ∀ u : Fin q, blk₀ u ≠ I := by
                intro u hEq
                have hmem' : (blocks r₀ u).1 ∈
                    (unionOfBlocks (blocks r) (hdisj r)).1.powersetCard DStar := by
                  have hval : (blk₀ u).1 = I.1 := congrArg Subtype.val hEq
                  rwa [hval]
                exact havoid r₀ r hlt u hmem'
              exact overrideOnBlocks_apply_other blk₀ (baseOf rest) z hnot)
          rw [hcongr]
        have hprev_prob :
            (FinDist.unifType Rest).prob (fun rest => prevEvent (baseOf rest)) =
            (FinDist.unifType (ExtForm DStar m)).prob prevEvent := by
          rw [← hunif_split, FinDist.prob_map]
          unfold FinDist.prob
          rw [expect_prod_swap]
          refine FinDist.expect_congr _ fun rest _ => ?_
          have hconst : ∀ z : Fin q → F2,
              (@ite ℝ (prevEvent (eSplit (z, rest))) (Classical.propDecidable _) 1 0) =
              (@ite ℝ (prevEvent (baseOf rest)) (Classical.propDecidable _) 1 0) :=
            fun z => ite_congr_iff_aa (hprev_indep z rest)
          exact ((FinDist.expect_congr _ fun z _ => hconst z).trans
            (FinDist.expect_const _ _)).symm
        -- Now evaluate `prob (step + 1)`:
        have hstep_eq :
            (FinDist.unifType (ExtForm DStar m)).prob
              (fun R_top =>
                ∀ r : Fin S₀, r.1 < step + 1 →
                  divEquationResidual q w (unionOfBlocks (blocks r) (hdisj r)) R_top U_top = 0) =
            (FinDist.unifType Rest).expect (fun rest =>
              (@ite ℝ (prevEvent (baseOf rest)) (Classical.propDecidable _) 1 0) *
              (FinDist.unifType (Fin q → F2)).prob
                (fun z =>
                  divEquationResidual q w (unionOfBlocks blk₀ hd₀)
                    (overrideOnBlocks blk₀ (baseOf rest) z) U_top = 0)) := by
          rw [← hunif_split, FinDist.prob_map]
          unfold FinDist.prob
          rw [expect_prod_swap]
          refine FinDist.expect_congr _ fun rest _ => ?_
          have hsplit_cond : ∀ z : Fin q → F2,
              (∀ r : Fin S₀, r.1 < step + 1 →
                divEquationResidual q w (unionOfBlocks (blocks r) (hdisj r))
                  (eSplit (z, rest)) U_top = 0) ↔
              (prevEvent (baseOf rest) ∧
               divEquationResidual q w (unionOfBlocks blk₀ hd₀)
                 (overrideOnBlocks blk₀ (baseOf rest) z) U_top = 0) := by
            intro z
            constructor
            · intro hall
              refine ⟨(hprev_indep z rest).mp (fun r hlt => hall r (by omega)), ?_⟩
              exact hall r₀ (Nat.lt_succ_self step)
            · rintro ⟨hprev, hlast⟩ r hlt
              by_cases hr : r.1 < step
              · exact (hprev_indep z rest).mpr hprev r hr
              · have hr₀_val : r₀.1 = step := rfl
                have hEq_r : r = r₀ := Fin.ext (by omega)
                subst hEq_r
                exact hlast
          by_cases hp : prevEvent (baseOf rest)
          · rw [@if_pos _ _ hp, one_mul]
            refine FinDist.expect_congr _ fun z _ => ?_
            exact ite_congr_iff_aa ((hsplit_cond z).trans ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩)
          · rw [@if_neg _ _ hp, zero_mul]
            refine (FinDist.expect_congr _ fun z _ => ?_).trans (FinDist.expect_const _ 0)
            exact if_neg (fun h => hp ((hsplit_cond z).mp h).1)
        rw [hstep_eq]
        have hbound_rest : ∀ rest : Rest,
            (@ite ℝ (prevEvent (baseOf rest)) (Classical.propDecidable _) 1 0) *
              (FinDist.unifType (Fin q → F2)).prob
                (fun z =>
                  divEquationResidual q w (unionOfBlocks blk₀ hd₀)
                    (overrideOnBlocks blk₀ (baseOf rest) z) U_top = 0) ≤
            (1 - (((2 : ℝ) ^ q)⁻¹)) *
              (@ite ℝ (prevEvent (baseOf rest)) (Classical.propDecidable _) 1 0) := by
          intro rest
          by_cases hp : prevEvent (baseOf rest)
          · rw [@if_pos _ _ hp, one_mul, mul_one]
            exact prob_divEquationResidual_override_le hD blk₀ hd₀ w U_top (baseOf rest)
          · rw [@if_neg _ _ hp, zero_mul, mul_zero]
        have h1mp_nonneg : 0 ≤ 1 - (((2 : ℝ) ^ q)⁻¹) := by
          have : (((2 : ℝ) ^ q)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          linarith
        calc
          (FinDist.unifType Rest).expect (fun rest =>
              (@ite ℝ (prevEvent (baseOf rest)) (Classical.propDecidable _) 1 0) *
              (FinDist.unifType (Fin q → F2)).prob
                (fun z =>
                  divEquationResidual q w (unionOfBlocks blk₀ hd₀)
                    (overrideOnBlocks blk₀ (baseOf rest) z) U_top = 0))
            ≤ (FinDist.unifType Rest).expect (fun rest =>
                (1 - (((2 : ℝ) ^ q)⁻¹)) *
                  (@ite ℝ (prevEvent (baseOf rest)) (Classical.propDecidable _) 1 0)) :=
              FinDist.expect_mono _ hbound_rest
          _ = (1 - (((2 : ℝ) ^ q)⁻¹)) *
                (FinDist.unifType Rest).prob (fun rest => prevEvent (baseOf rest)) :=
              FinDist.expect_smul _ _ _
          _ = (1 - (((2 : ℝ) ^ q)⁻¹)) *
                (FinDist.unifType (ExtForm DStar m)).prob prevEvent := by
              rw [hprev_prob]
          _ ≤ (1 - (((2 : ℝ) ^ q)⁻¹)) * ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ step) :=
              mul_le_mul_of_nonneg_left ih_le h1mp_nonneg
          _ = (1 - (((2 : ℝ) ^ q)⁻¹)) ^ (step + 1) := by rw [pow_succ']
  have hS₀ := hind S₀ le_rfl
  refine le_trans (le_of_eq ?_) hS₀
  unfold FinDist.prob
  exact FinDist.expect_congr _ fun R_top _ =>
    ite_congr_iff_aa ⟨fun h r _ => h r, fun h r => h r r.2⟩

/-- Explicit single-column `DPRMLPN` divided-power linearization distinguisher (`cryptanalysis.tex`). -/
def divPowerDistinguisher {dStar m h_mask L_sum S₀ : ℕ} (n : ℕ)
    (K : Fin S₀ → {S : Finset (Fin m) // S.card = (L_sum + 1) * (h_mask * dStar)}) :
    FinDist.Distinguisher
      (∀ ι : Fin 1,
        CoeffMat (h_mask * dStar) ((fun _ : Fin 1 => m) ι) n ×
        CoeffMat (h_mask * dStar) ((fun _ : Fin 1 => m) ι) 1) where
  time := S₀
  acc := fun sample =>
    let MU := (sample 0).1
    let MY := (sample 0).2
    let U_top : Fin n → ExtForm (h_mask * dStar) m :=
      fun i I => MU ⟨I.1, I.2.le⟩ i
    let Y_top : ExtForm (h_mask * dStar) m :=
      fun I => MY ⟨I.1, I.2.le⟩ 0
    @ite ℝ (∃ w : SecretMonom n (L_sum + 1) → F2,
        ∀ r : Fin S₀, divEquationResidual (L_sum + 1) w (K r) Y_top U_top = 0)
      (Classical.propDecidable _) 1 0
  acc_nonneg := fun _ => by dsimp; split_ifs <;> norm_num
  acc_le_one := fun _ => by dsimp; split_ifs <;> norm_num

/-- Advantage lower bound for `divPowerDistinguisher` on single-column `DPRMLPN`:
whenever `d* ≥ 1`, `h_mask ≥ 2`, `q = L_sum + 1`, `(L_sum + 1) * D* ≤ m`, and
`2 * S₀ * (q * D*).choose D* + q * D* * m.choose (D* - 1) ≤ m.choose D*`, there exists an
explicit `S₀`-equation divided-power distinguisher achieving single-column `DPRMLPN` advantage
at least `1 - 2^{N_mon} · (1 - 2^{-q})^{S₀}` (`cryptanalysis.tex`). -/
theorem pfaffian_distinguisher_adv
    {dStar m h_mask L_sum n S₀ : ℕ}
    (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask)
    (hqm : (L_sum + 1) * (h_mask * dStar) ≤ m)
    (hcap : 2 * S₀ * ((L_sum + 1) * (h_mask * dStar)).choose (h_mask * dStar) +
            (L_sum + 1) * (h_mask * dStar) * m.choose (h_mask * dStar - 1) ≤
            m.choose (h_mask * dStar)) :
    let q := L_sum + 1
    let N_mon := ∑ k ∈ Finset.Icc 1 (min q n), n.choose k
    ∃ K : Fin S₀ → {S : Finset (Fin m) // S.card = q * (h_mask * dStar)},
      1 - ((2 : ℝ) ^ N_mon) * ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀) ≤
        FinDist.adv
          (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum)
          (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask)
          (divPowerDistinguisher (L_sum := L_sum) n K).acc := by
  classical
  let DStar := h_mask * dStar
  let q := L_sum + 1
  have hD : 1 ≤ DStar := Nat.mul_pos (by omega) hd
  have hq : 1 ≤ q := Nat.succ_pos L_sum
  obtain ⟨blocks, hdisj, havoid⟩ := exists_greedy_div_blocks hD hq hqm hcap
  let K : Fin S₀ → {S : Finset (Fin m) // S.card = q * DStar} :=
    fun r => unionOfBlocks (blocks r) (hdisj r)
  refine ⟨K, ?_⟩
  let D_dist := divPowerDistinguisher (L_sum := L_sum) n K
  let N_mon := ∑ k ∈ Finset.Icc 1 (min q n), n.choose k
  -- Step 1: Under `DPRMLPNReal`, `D_dist.acc` has expectation `1`!
  have hreal_one :
      (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum).expect D_dist.acc = 1 := by
    unfold DPRMLPNReal
    rw [FinDist.expect_bind]
    refine (FinDist.expect_congr _ fun U _ => ?_).trans (FinDist.expect_const _ 1)
    rw [FinDist.expect_map]
    refine (FinDist.expect_congr _ fun cols hcols => ?_).trans (FinDist.expect_const _ 1)
    have hpmf_ne :
        ((FinDist.piFintype fun _ : Fin 1 =>
          (FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun _ : Fin 1 => ERM dStar m h_mask L_sum))).pmf cols ≠ 0 :=
      Finsupp.mem_support_iff.mp hcols
    rw [FinDist.pmf_piFintype, Fin.prod_univ_one, pmf_prod_eq'] at hpmf_ne
    have hpi_ne : (FinDist.piFintype fun _ : Fin 1 => ERM dStar m h_mask L_sum).pmf (cols 0).2 ≠ 0 :=
      right_ne_zero_of_mul hpmf_ne
    rw [FinDist.pmf_piFintype, Fin.prod_univ_one] at hpi_ne
    have hex_Q : ∃ Q : Fin L_sum × Fin h_mask → RM dStar m,
        ermPolyFromFactors Q = (cols 0).2 0 := by
      unfold ERM at hpi_ne
      rw [FinDist.pmf_map_fintype] at hpi_ne
      by_contra hno
      push Not at hno
      apply hpi_ne
      refine Finset.sum_eq_zero fun Q hQ => ?_
      exact (hno Q (Finset.mem_filter.mp hQ).2).elim
    obtain ⟨Q, hQ_eq⟩ := hex_Q
    dsimp only [D_dist, divPowerDistinguisher, Function.comp_apply]
    have hex_w :
        ∃ w : SecretMonom n q → F2,
          ∀ r : Fin S₀,
            divEquationResidual q w (K r)
              (fun I => (coeffMatrix (U 0)).mulVec (cols 0).1 ⟨I.1, I.2.le⟩ +
                ((cols 0).2 0).1.coeff I.1)
              (fun i I => coeffMatrix (U 0) ⟨I.1, I.2.le⟩ i) = 0 := by
      let s' := (cols 0).1
      refine ⟨fun T => ∏ i ∈ T.1, s' i, fun r => ?_⟩
      let U_top : Fin n → ExtForm DStar m :=
        fun i I => coeffMatrix (U 0) ⟨I.1, I.2.le⟩ i
      let Y_top : ExtForm DStar m :=
        fun I => (coeffMatrix (U 0)).mulVec s' ⟨I.1, I.2.le⟩ + ((cols 0).2 0).1.coeff I.1
      change divEquationResidual q (fun T => ∏ i ∈ T.1, s' i) (K r) Y_top U_top = 0
      unfold divEquationResidual
      rw [← gammaDiv_secret_expansion q (K r) Y_top U_top s']
      have hsum_cancel :
          Y_top + (∑ i : Fin n, (s' i) • U_top i) =
          homogPart DStar (ermPolyFromFactors Q).1 := by
        ext I
        rw [hQ_eq]
        dsimp [Y_top, U_top, coeffMatrix, homogPart, Matrix.mulVec, dotProduct]
        rw [Finset.sum_apply]
        have hlin :
            (∑ i : Fin n, (U 0 i).1.coeff I.1 * s' i) =
            ∑ i : Fin n, (s' i) • (U 0 i).1.coeff I.1 :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hlin]
        set A := ∑ i : Fin n, (s' i) • (U 0 i).1.coeff I.1
        set B := ((cols 0).2 0).1.coeff I.1
        change (A + B) + A = B
        rw [add_comm A B, add_assoc, f2_add_self, add_zero]
      rw [hsum_cancel, gammaDiv_homogPart_erm_eq_zero hd hh Q]
      rfl
    exact @if_pos _ _ hex_w ℝ 1 0
  -- Step 2: Under `DPRMLPNUnif`, `D_dist.acc` has expectation `≤ 2^{N_mon} (1 - 2^{-q})^{S₀}`!
  have hunif_le :
      (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask).expect D_dist.acc ≤
      ((2 : ℝ) ^ N_mon) * ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀) := by
    let SampleType := ∀ ι : Fin 1, CoeffMat DStar m n × CoeffMat DStar m 1
    let TopPair := (Fin n → ExtForm DStar m) × ExtForm DStar m
    let projTopPair : SampleType →+ TopPair :=
      { toFun := fun sample =>
          (fun i I => (sample 0).1 ⟨I.1, I.2.le⟩ i,
           fun I => (sample 0).2 ⟨I.1, I.2.le⟩ 0)
        map_zero' := by refine Prod.ext ?_ ?_ <;> rfl
        map_add' := fun _ _ => by refine Prod.ext ?_ ?_ <;> rfl }
    have hproj_surj : Function.Surjective projTopPair := by
      rintro ⟨U_top, Y_top⟩
      refine ⟨fun _ =>
        (fun I i => if h : I.1.card = DStar then U_top i ⟨I.1, h⟩ else 0,
         fun I _ => if h : I.1.card = DStar then Y_top ⟨I.1, h⟩ else 0), ?_⟩
      dsimp [projTopPair]
      refine Prod.ext ?_ ?_
      · ext i I; exact dif_pos I.2
      · ext I; exact dif_pos I.2
    have hpush_top :
        (FinDist.unifType SampleType).map projTopPair =
          (FinDist.unifType (Fin n → ExtForm DStar m)).prod
            (FinDist.unifType (ExtForm DStar m)) := by
      rw [FinDist.map_surjective_addHom_unifType projTopPair hproj_surj]
      ext ⟨a, b⟩
      rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
        Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]
    have hprob_top :
        (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask).expect D_dist.acc =
        ((FinDist.unifType (Fin n → ExtForm DStar m)).prod
          (FinDist.unifType (ExtForm DStar m))).prob
          (fun p => ∃ w : SecretMonom n q → F2,
            ∀ r : Fin S₀, divEquationResidual q w (K r) p.2 p.1 = 0) := by
      unfold DPRMLPNUnif FinDist.prob
      change (FinDist.unifType SampleType).expect D_dist.acc = _
      rw [← hpush_top, FinDist.expect_map]
      rfl
    rw [hprob_top]
    unfold FinDist.prob
    rw [FinDist.expect_prod]
    -- Bound inner expectation over `R_top ← Unif(ExtForm DStar m)` for each fixed `U_top`:
    have hinner_le : ∀ U_top : Fin n → ExtForm DStar m,
        (FinDist.unifType (ExtForm DStar m)).expect
          (fun R_top =>
            @ite ℝ (∃ w : SecretMonom n q → F2,
                ∀ r : Fin S₀, divEquationResidual q w (K r) R_top U_top = 0)
              (Classical.propDecidable _) 1 0) ≤
        ((2 : ℝ) ^ N_mon) * ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀) := by
      intro U_top
      let indW (w : SecretMonom n q → F2) (R_top : ExtForm DStar m) : ℝ :=
        @ite ℝ (∀ r : Fin S₀, divEquationResidual q w (K r) R_top U_top = 0)
          (Classical.propDecidable _) 1 0
      have hpt : ∀ R_top : ExtForm DStar m,
          (@ite ℝ (∃ w : SecretMonom n q → F2,
              ∀ r : Fin S₀, divEquationResidual q w (K r) R_top U_top = 0)
            (Classical.propDecidable _) 1 0) ≤
          ∑ w : SecretMonom n q → F2, indW w R_top := by
        intro R_top
        by_cases hex : ∃ w : SecretMonom n q → F2,
            ∀ r : Fin S₀, divEquationResidual q w (K r) R_top U_top = 0
        · rw [@if_pos _ _ hex]
          obtain ⟨w₀, hw₀⟩ := hex
          have h1 : (1 : ℝ) = indW w₀ R_top := (@if_pos _ _ hw₀).symm
          exact (le_of_eq h1).trans
            (Finset.single_le_sum (f := fun w => indW w R_top)
              (fun _ _ => by dsimp [indW]; split_ifs <;> norm_num) (Finset.mem_univ w₀))
        · rw [@if_neg _ _ hex]
          exact Finset.sum_nonneg fun _ _ => by dsimp [indW]; split_ifs <;> norm_num
      refine (FinDist.expect_mono _ hpt).trans ?_
      have hexp_sum :
          ∀ S : Finset (SecretMonom n q → F2),
            (FinDist.unifType (ExtForm DStar m)).expect
              (fun R_top => ∑ w ∈ S, indW w R_top) =
            ∑ w ∈ S, (FinDist.unifType (ExtForm DStar m)).expect (indW w) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [FinDist.expect_const]
        | @insert w₀ S hnot ih =>
            simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]
      rw [hexp_sum Finset.univ]
      have hterm : ∀ w ∈ (Finset.univ : Finset (SecretMonom n q → F2)),
          (FinDist.unifType (ExtForm DStar m)).expect (indW w) ≤
          (1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀ := by
        intro w _
        exact prob_all_greedy_equations_le hD blocks hdisj havoid U_top w
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_w : (Fintype.card (SecretMonom n q → F2) : ℝ) = (2 : ℝ) ^ N_mon := by
        rw [Fintype.card_fun, ZMod.card, card_secretMonom n q]
        push_cast; rfl
      rw [hcard_w]
    refine (FinDist.expect_mono _ hinner_le).trans ?_
    rw [FinDist.expect_const]
  unfold FinDist.adv
  rw [hreal_one]
  exact (le_sub_left_of_add_le (by linarith)).trans (le_abs_self _)

/-! ### Item 2: Radius-`L_sum` Support Coverage and Exact Algebraic Degree Optimality -/

/-- Any subset `A ⊆ [m]` of cardinality `≤ h_mask * d*` can be written as the union of `h_mask`
subsets `B : Fin h_mask → Finset (Fin m)` each of cardinality `≤ d*`. -/
private lemma exists_block_cover_le {m : ℕ} :
    ∀ (h_mask dStar : ℕ) (A : Finset (Fin m)),
      A.card ≤ h_mask * dStar →
      ∃ B : Fin h_mask → Finset (Fin m),
        (∀ τ : Fin h_mask, (B τ).card ≤ dStar) ∧
        Finset.univ.biUnion B = A
  | 0, _, A, hA => by
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (by simpa using hA)
      subst hA0
      exact ⟨Fin.elim0, fun τ => τ.elim0, by simp⟩
  | h + 1, dStar, A, hA => by
      by_cases hle : A.card ≤ dStar
      · let B : Fin (h + 1) → Finset (Fin m) :=
          Fin.cons A (fun _ : Fin h => ∅)
        refine ⟨B, ?_, ?_⟩
        · intro τ
          refine Fin.cases ?_ (fun i => ?_) τ
          · dsimp [B]; exact hle
          · dsimp [B]; simp
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨τ, hx⟩
            refine Fin.cases (fun h0 => h0) (fun i hi => (Finset.notMem_empty x hi).elim) τ hx
          · intro hx; exact ⟨0, hx⟩
      · push Not at hle
        obtain ⟨A₀, hA₀_sub, hA₀_card⟩ :=
          Finset.exists_subset_card_eq (Nat.le_of_lt hle)
        have hrem_le : (A \ A₀).card ≤ h * dStar := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA₀_sub, hA₀_card]
          have : (h + 1) * dStar = h * dStar + dStar := by ring
          omega
        obtain ⟨B', hB'_card, hB'_union⟩ :=
          exists_block_cover_le h dStar (A \ A₀) hrem_le
        let B : Fin (h + 1) → Finset (Fin m) := Fin.cons A₀ B'
        refine ⟨B, ?_, ?_⟩
        · intro τ
          refine Fin.cases ?_ (fun i => ?_) τ
          · dsimp [B]; exact hA₀_card.le
          · dsimp [B]; exact hB'_card i
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨τ, hx⟩
            refine Fin.cases (fun h0 => hA₀_sub h0)
              (fun i hi => by
                have hmem : x ∈ A \ A₀ := by
                  rw [← hB'_union, Finset.mem_biUnion]
                  exact ⟨i, Finset.mem_univ i, hi⟩
                exact (Finset.mem_sdiff.mp hmem).1) τ hx
          · intro hx
            by_cases hx0 : x ∈ A₀
            · exact ⟨0, hx0⟩
            · have hmem : x ∈ Finset.univ.biUnion B' := by
                rw [hB'_union]; exact Finset.mem_sdiff.mpr ⟨hx, hx0⟩
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
              exact ⟨i.succ, hi⟩

private lemma monom_isDegLe {m d : ℕ} {J : Finset (Fin m)} (hJ : J.card ≤ d) :
    BoolPoly.IsDegLe d (BoolPoly.monom J) := by
  intro I hI
  unfold BoolPoly.monom
  dsimp only
  have hne : I ≠ J := fun h => by subst h; omega
  exact if_neg hne

private lemma prod_monom_eq_monom_biUnion {m : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset (Fin m)) :
    (∏ τ ∈ s, BoolPoly.monom (B τ)) = BoolPoly.monom (s.biUnion B) := by
  induction s using Finset.induction_on with
  | empty =>
      apply BoolPoly.eval_injective
      ext x; simp
  | @insert τ₀ s hnot ih =>
      rw [Finset.prod_insert hnot, ih, Finset.biUnion_insert]
      apply BoolPoly.eval_injective
      ext x
      simp [BoolPoly.prod_union_f2]

/-- **Theorem 5.4(2a) (Radius-`L_sum` Hamming Ball Contained in Noise Support):**
For `h_mask ≥ 1`, every coefficient vector `v : {I : Finset (Fin m) // I.card ≤ h_mask * d*} → F2`
of Hamming weight at most `L_sum` lies in the support of `(ERM d* m h_mask L_sum).map (rmCoeffEquiv D* m)`. -/
theorem erm_support_contains_hamming_ball
    {dStar m h_mask L_sum : ℕ} (hh : 1 ≤ h_mask)
    (v : {I : Finset (Fin m) // I.card ≤ h_mask * dStar} → F2)
    (hwt : (Finset.univ.filter
      (fun I : {I : Finset (Fin m) // I.card ≤ h_mask * dStar} => v I ≠ 0)).card ≤ L_sum) :
    0 < ((ERM dStar m h_mask L_sum).map (rmCoeffEquiv (h_mask * dStar) m)).pmf v := by
  classical
  let DStar := h_mask * dStar
  let Idx := {I : Finset (Fin m) // I.card ≤ DStar}
  let Supp : Finset Idx := Finset.univ.filter (fun I : Idx => v I ≠ 0)
  have hSupp_le : Supp.card ≤ L_sum := hwt
  let eSupp : Fin Supp.card ≃ ↥Supp := (Finset.equivFin Supp).symm
  -- For each `i : Fin Supp.card`, decompose `(eSupp i).1.1` into `h_mask` subsets of size `≤ dStar`:
  have hcov : ∀ i : Fin Supp.card,
      ∃ B : Fin h_mask → Finset (Fin m),
        (∀ τ : Fin h_mask, (B τ).card ≤ dStar) ∧
        Finset.univ.biUnion B = (eSupp i).1.1 :=
    fun i => exists_block_cover_le h_mask dStar (eSupp i).1.1 (eSupp i).1.2
  let BOf (i : Fin Supp.card) : Fin h_mask → Finset (Fin m) := Classical.choose (hcov i)
  let Q : Fin L_sum × Fin h_mask → RM dStar m := fun p =>
    if hp : p.1.1 < Supp.card then
      ⟨BoolPoly.monom (BOf ⟨p.1.1, hp⟩ p.2),
       monom_isDegLe ((Classical.choose_spec (hcov ⟨p.1.1, hp⟩)).1 p.2)⟩
    else 0
  have hQ_coeff : rmCoeffEquiv DStar m (ermPolyFromFactors Q) = v := by
    ext J
    change (ermPolyFromFactors Q).1.coeff J.1 = v J
    unfold ermPolyFromFactors
    rw [BoolPoly.sum_coeff]
    have hterm_ν : ∀ ν : Fin L_sum,
        (∏ τ : Fin h_mask, (Q (ν, τ)).1) =
        if hν : ν.1 < Supp.card then BoolPoly.monom (eSupp ⟨ν.1, hν⟩).1.1 else 0 := by
      intro ν
      by_cases hν : ν.1 < Supp.card
      · rw [dif_pos hν]
        have hQ_eq : ∀ τ : Fin h_mask, (Q (ν, τ)).1 = BoolPoly.monom (BOf ⟨ν.1, hν⟩ τ) := by
          intro τ; dsimp [Q]; rw [dif_pos hν]
        simp_rw [hQ_eq]
        rw [prod_monom_eq_monom_biUnion, (Classical.choose_spec (hcov ⟨ν.1, hν⟩)).2]
      · rw [dif_neg hν]
        have hQ0 : ∀ τ : Fin h_mask, (Q (ν, τ)).1 = 0 := by
          intro τ; dsimp [Q]; rw [dif_neg hν]; rfl
        simp_rw [hQ0]
        obtain ⟨τ₀⟩ : Nonempty (Fin h_mask) := ⟨⟨0, by omega⟩⟩
        exact Finset.prod_eq_zero (Finset.mem_univ τ₀) rfl
    simp_rw [hterm_ν]
    -- Restrict sum over `ν : Fin L_sum` to `i : Fin Supp.card`:
    let liftIdx (i : Fin Supp.card) : Fin L_sum := ⟨i.1, i.2.trans_le hSupp_le⟩
    have hlift_inj : Function.Injective liftIdx := fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)
    rw [← Finset.sum_subset (s₁ := Finset.univ.image liftIdx) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
      have hsimp_i : ∀ i : Fin Supp.card,
          (if hν : (liftIdx i).1 < Supp.card then
            BoolPoly.monom (eSupp ⟨(liftIdx i).1, hν⟩).1.1
           else 0).coeff J.1 =
          if (eSupp i).1 = J then 1 else 0 := by
        intro i
        have hlt_i : (liftIdx i).1 < Supp.card := i.2
        rw [dif_pos hlt_i]
        have hi_eq : (⟨(liftIdx i).1, hlt_i⟩ : Fin Supp.card) = i := Fin.ext rfl
        rw [hi_eq]
        unfold BoolPoly.monom
        dsimp only
        exact ite_congr_iff_aa ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
      simp_rw [hsimp_i]
      by_cases hJ : J ∈ Supp
      · let i₀ : Fin Supp.card := eSupp.symm ⟨J, hJ⟩
        have hv1 : v J = 1 := by
          have hne : v J ≠ 0 := (Finset.mem_filter.mp hJ).2
          rcases f2_eq_zero_or_one (v J) with h0 | h1
          · exact (hne h0).elim
          · exact h1
        rw [hv1, Finset.sum_eq_single i₀]
        · have heq₀ : (eSupp i₀).1 = J := by
            dsimp [i₀]; rw [Equiv.apply_symm_apply]
          exact if_pos heq₀
        · intro i _ hne
          have hneJ : (eSupp i).1 ≠ J := by
            intro hEq
            apply hne
            apply eSupp.injective
            apply Subtype.ext
            rw [hEq]
            dsimp [i₀]; rw [Equiv.apply_symm_apply]
          exact if_neg hneJ
        · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      · have hv0 : v J = 0 := by
          by_contra hne
          exact hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hne⟩)
        rw [hv0]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hneJ : (eSupp i).1 ≠ J := fun hEq => hJ (hEq ▸ (eSupp i).2)
        exact if_neg hneJ
    · intro ν _ hnot
      by_cases hν : ν.1 < Supp.card
      · exfalso; apply hnot
        rw [Finset.mem_image]
        exact ⟨⟨ν.1, hν⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rw [dif_neg hν]; rfl
  -- Since `Q` has positive uniform probability `(card)⁻¹ > 0`, `pmf v > 0`!
  rw [← FinDist.prob_eq_pmf, FinDist.prob_map]
  unfold ERM
  rw [FinDist.prob_map]
  unfold FinDist.prob
  rw [FinDist.expect_fintype]
  have hpos_Q :
      0 < (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).pmf Q *
        @ite ℝ ((rmCoeffEquiv DStar m ∘ ermPolyFromFactors) Q = v)
          (Classical.propDecidable _) 1 0 := by
    dsimp only [Function.comp_apply]
    rw [@if_pos _ _ hQ_coeff, mul_one, FinDist.pmf_unifType]
    have hcard_pos : 0 < Fintype.card (Fin L_sum × Fin h_mask → RM dStar m) := Fintype.card_pos
    have hcast_pos : (0 : ℝ) < (Fintype.card (Fin L_sum × Fin h_mask → RM dStar m) : ℝ) := by
      exact_mod_cast hcard_pos
    exact inv_pos.mpr hcast_pos
  refine lt_of_lt_of_le hpos_Q ?_
  exact Finset.single_le_sum
    (f := fun x =>
      (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).pmf x *
        @ite ℝ ((rmCoeffEquiv DStar m ∘ ermPolyFromFactors) x = v)
          (Classical.propDecidable _) 1 0)
    (fun x _ => by
      refine mul_nonneg ((FinDist.unifType _).nonneg x) ?_
      split_ifs <;> norm_num)
    (Finset.mem_univ Q)

/-- **Theorem 5.4(2b) (Exact Algebraic Degree Optimality):**
For `h_mask ≥ 1` and `L_sum ≤ M(D*, m)` (`D* = h_mask * d*`), no nonzero multilinear polynomial
`P ∈ RM(L_sum, M(D*, m))` in all `M(D*, m)` ANF coefficients vanishes identically on
`supp(Coeff(ERM))`. -/
theorem erm_degree_optimality
    {dStar m h_mask L_sum : ℕ} (hh : 1 ≤ h_mask)
    (_hLM : L_sum ≤ rmDim (h_mask * dStar) m)
    (eIdx : {I : Finset (Fin m) // I.card ≤ h_mask * dStar} ≃
            Fin (rmDim (h_mask * dStar) m))
    (P : BoolPoly (rmDim (h_mask * dStar) m))
    (hdeg : BoolPoly.IsDegLe L_sum P)
    (hvan : ∀ v : {I : Finset (Fin m) // I.card ≤ h_mask * dStar} → F2,
      0 < ((ERM dStar m h_mask L_sum).map (rmCoeffEquiv (h_mask * dStar) m)).pmf v →
      P.eval (v ∘ eIdx.symm) = 0) :
    P = 0 := by
  classical
  let DStar := h_mask * dStar
  let M := rmDim DStar m
  let LowIdx := {S : Finset (Fin M) // S.card ≤ L_sum}
  -- Step 1: `P.eval (indVec J.1) = 0` for every `J : LowIdx`!
  have heval_ind : ∀ J : LowIdx, P.eval (indVec J.1) = 0 := by
    intro J
    let vJ : {I : Finset (Fin m) // I.card ≤ DStar} → F2 :=
      fun I => indVec J.1 (eIdx I)
    have hwt_le :
        (Finset.univ.filter
          (fun I : {I : Finset (Fin m) // I.card ≤ DStar} => vJ I ≠ 0)).card ≤ L_sum := by
      have himg_sub :
          (Finset.univ.filter
            (fun I : {I : Finset (Fin m) // I.card ≤ DStar} => vJ I ≠ 0)).image eIdx ⊆ J.1 := by
        intro j hj
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hj
        have hne : indVec J.1 (eIdx I) ≠ 0 := (Finset.mem_filter.mp hI).2
        unfold indVec at hne
        by_contra hnot
        exact hne (if_neg hnot)
      calc
        (Finset.univ.filter
            (fun I : {I : Finset (Fin m) // I.card ≤ DStar} => vJ I ≠ 0)).card
          = ((Finset.univ.filter
              (fun I : {I : Finset (Fin m) // I.card ≤ DStar} => vJ I ≠ 0)).image eIdx).card :=
            (Finset.card_image_of_injective _ eIdx.injective).symm
        _ ≤ J.1.card := Finset.card_le_card himg_sub
        _ ≤ L_sum := J.2
    have hpos := erm_support_contains_hamming_ball hh vJ hwt_le
    have hcomp : (vJ ∘ eIdx.symm) = indVec J.1 := by
      ext j; dsimp [vJ]; rw [Equiv.apply_symm_apply]
    rw [← hcomp]
    exact hvan vJ hpos
  -- Step 2: `pVec ᵥ* hammingBallMat L_sum M = 0`, so `pVec = 0` via `hammingBallMat_mul_self`!
  let pVec : LowIdx → F2 := fun I => P.coeff I.1
  have hvec_zero : (hammingBallMat L_sum M).vecMul pVec = 0 := by
    ext J
    change (∑ I : LowIdx, P.coeff I.1 * hammingBallMat L_sum M I J) = 0
    rw [← heval_ind J]
    unfold BoolPoly.eval hammingBallMat
    let liftLow : LowIdx ↪ Finset (Fin M) := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map liftLow) (Finset.subset_univ _)]
    · rw [Finset.sum_map]; rfl
    · intro I _ hnot
      by_cases hI : I.card ≤ L_sum
      · exfalso; apply hnot
        rw [Finset.mem_map]
        exact ⟨⟨I, hI⟩, Finset.mem_univ _, rfl⟩
      · rw [hdeg I (Nat.lt_of_not_le hI), zero_mul]
  have hpVec_zero : pVec = 0 := by
    calc
      pVec = (1 : Matrix LowIdx LowIdx F2).vecMul pVec := (Matrix.vecMul_one pVec).symm
      _ = (hammingBallMat L_sum M * hammingBallMat L_sum M).vecMul pVec := by
          rw [hammingBallMat_mul_self L_sum M]
      _ = (hammingBallMat L_sum M).vecMul ((hammingBallMat L_sum M).vecMul pVec) :=
          (Matrix.vecMul_vecMul pVec _ _).symm
      _ = (hammingBallMat L_sum M).vecMul 0 := by rw [hvec_zero]
      _ = 0 := Matrix.zero_vecMul _
  ext I
  by_cases hI : I.card ≤ L_sum
  · exact congrFun hpVec_zero ⟨I, hI⟩
  · exact hdeg I (Nat.lt_of_not_le hI)

/-- **Theorem 5.4** (`thm:pfaffian-lpn`, Divided-Power Annihilation and Exact Degree Optimality):
Let `d* ≥ 1`, `h_mask ≥ 2`, `L_sum ≥ 1`, and `D* = h_mask * d* ≤ m`.
1. *Divided-power annihilation and distinguishing:*
   - For any homogeneous forms `α_ν ∈ Λ^{d_{1,ν}}(𝔽₂^m)` and `β_ν ∈ Λ^{d_{2,ν}}(𝔽₂^m)` with
     `d_{1,ν}, d_{2,ν} ≥ 1` and `d_{1,ν} + d_{2,ν} = D*`, `γ_u(α_ν ∧ β_ν) = 0` for all `u ≥ 2` and
     `γ_{L_sum + 1}(∑_{ν=1}^{L_sum} α_ν ∧ β_ν) = 0`;
   - For every `E` in the support of `ERM(d*, m, h_mask, L_sum)` and `q = L_sum + 1`,
     `γ_q(π_{D*}(E)) = 0`, giving noiseless degree-`q` equations over
     `N_mon = ∑_{k=1}^{min(q, n)} choose(n, k)` secret monomials (`card_secretMonom`);
   - Whenever `q * D* ≤ m` and `2 * S₀ * choose(q * D*, D*) + q * D* * choose(m, D* - 1) ≤ choose(m, D*)`,
     there exist `S₀` subsets `K_1, ..., K_{S₀}` of size `q * D*` such that `divPowerDistinguisher K`
     distinguishes single-column `DPRMLPN_{n, 1}` with advantage `≥ 1 - 2^{N_mon} · (1 - 2^{-q})^{S₀}`.
2. *Exact algebraic degree optimality:*
   - Every vector in `𝔽₂^{M(D*, m)}` of Hamming weight `≤ L_sum` lies in `supp(Coeff(ERM))`;
   - If `L_sum ≤ M(D*, m)`, no nonzero multilinear polynomial of degree `≤ L_sum` in all
     `M(D*, m)` ANF coefficients vanishes identically on `supp(Coeff(ERM))`. -/
theorem thm_pfaffian_lpn
    {dStar m h_mask L_sum : ℕ}
    (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask) (_hL : 1 ≤ L_sum)
    (_hDm : h_mask * dStar ≤ m) :
    let DStar := h_mask * dStar
    let q := L_sum + 1
    -- Item 1(a): `γ_u(α ∧ β) = 0` for all `u ≥ 2` (`d₁, d₂ ≥ 1`)
    (∀ {d₁ d₂ : ℕ}, 1 ≤ d₁ → 1 ≤ d₂ →
      ∀ (α : ExtForm d₁ m) (β : ExtForm d₂ m) {u : ℕ}, 2 ≤ u →
        gammaDiv u (extWedge α β) = 0) ∧
    -- Item 1(b): `γ_{L_sum + 1}(∑_{ν=1}^{L_sum} α_ν ∧ β_ν) = 0`
    (∀ (d₁ d₂ : Fin L_sum → ℕ)
       (_hd₁ : ∀ ν, 1 ≤ d₁ ν) (_hd₂ : ∀ ν, 1 ≤ d₂ ν)
       (hsumD : ∀ ν, d₁ ν + d₂ ν = DStar)
       (α : ∀ ν, ExtForm (d₁ ν) m) (β : ∀ ν, ExtForm (d₂ ν) m),
      gammaDiv q
        (∑ ν : Fin L_sum, extCast (hsumD ν) (extWedge (α ν) (β ν))) = 0) ∧
    -- Item 1(c): `γ_q(π_{D*}(E)) = 0` on `ERM`, secret-monomial expansion over `N_mon`, & `DPRMLPN_{n, 1}` distinguisher
    (∀ Q : Fin L_sum × Fin h_mask → RM dStar m,
      gammaDiv q (homogPart DStar (ermPolyFromFactors Q).1) = 0) ∧
    (∀ n : ℕ,
      Fintype.card (SecretMonom n q) = ∑ k ∈ Finset.Icc 1 (min q n), n.choose k ∧
      (∀ (K : {S : Finset (Fin m) // S.card = q * DStar})
         (Y_top : ExtForm DStar m) (U_top : Fin n → ExtForm DStar m) (s : Fin n → F2),
        gammaDiv q (Y_top + ∑ i : Fin n, (s i) • U_top i) K =
          gammaDiv q Y_top K +
            ∑ T : SecretMonom n q, (∏ i ∈ T.1, s i) * divLinCoeff q T K Y_top U_top) ∧
      (∀ S₀ : ℕ, q * DStar ≤ m →
        2 * S₀ * (q * DStar).choose DStar + q * DStar * m.choose (DStar - 1) ≤ m.choose DStar →
        ∃ K : Fin S₀ → {S : Finset (Fin m) // S.card = q * DStar},
          1 - ((2 : ℝ) ^ (∑ k ∈ Finset.Icc 1 (min q n), n.choose k)) *
                ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀) ≤
            FinDist.adv
              (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum)
              (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask)
              (divPowerDistinguisher (L_sum := L_sum) n K).acc)) ∧
    -- Item 2: Radius-`L_sum` support coverage & exact degree-`L_sum` optimality
    (∀ v : {I : Finset (Fin m) // I.card ≤ DStar} → F2,
      (Finset.univ.filter
        (fun I : {I : Finset (Fin m) // I.card ≤ DStar} => v I ≠ 0)).card ≤ L_sum →
      0 < ((ERM dStar m h_mask L_sum).map (rmCoeffEquiv DStar m)).pmf v) ∧
    (L_sum ≤ rmDim DStar m →
      ∀ (eIdx : {I : Finset (Fin m) // I.card ≤ DStar} ≃ Fin (rmDim DStar m))
        (P : BoolPoly (rmDim DStar m)),
        BoolPoly.IsDegLe L_sum P →
        (∀ v : {I : Finset (Fin m) // I.card ≤ DStar} → F2,
          0 < ((ERM dStar m h_mask L_sum).map (rmCoeffEquiv DStar m)).pmf v →
          P.eval (v ∘ eIdx.symm) = 0) →
        P = 0) := by
  have hDStar : 1 ≤ h_mask * dStar := Nat.mul_pos (by omega) hd
  refine ⟨by intro d₁ d₂ hd₁ hd₂ α β u hu; exact gammaDiv_extWedge_eq_zero hd₁ hd₂ α β hu, ?_,
    fun Q => gammaDiv_homogPart_erm_eq_zero hd hh Q, ?_,
    fun v hwt => erm_support_contains_hamming_ball (by omega) v hwt,
    fun hLM eIdx P hdeg hvan => erm_degree_optimality (by omega) hLM eIdx P hdeg hvan⟩
  · intro d₁ d₂ hd₁ hd₂ hsumD α β
    refine gammaDiv_sum_eq_zero hDStar _ fun ν {u} hu => ?_
    rw [gammaDiv_extCast, gammaDiv_extWedge_eq_zero (hd₁ ν) (hd₂ ν) (α ν) (β ν) hu, map_zero]
  · intro n
    refine ⟨card_secretMonom n (L_sum + 1),
      fun K Y_top U_top s => gammaDiv_secret_expansion (L_sum + 1) K Y_top U_top s,
      fun S₀ hqm hcap => pfaffian_distinguisher_adv hd hh hqm hcap⟩





/-! ### 2. Section 5.2: Odd-Degree Partial-Derivative Attack Regimes (`cryptanalysis.tex:81`, `intro.tex:47`) -/

private lemma flattening_recovery_of_gap
    {n dStar m h_mask L_sum s_vars t : ℕ} {c_err : ℝ}
    (hs_m : s_vars ≤ m) (ht_D : t ≤ h_mask * dStar)
    (hR_lt : flatteningRankBound s_vars dStar h_mask L_sum t < s_vars.choose t)
    (hgap : ((n * s_vars.choose t + flatteningRankBound s_vars dStar h_mask L_sum t : ℕ) : ℝ) +
      c_err * (n : ℝ) + 1 ≤ (((s_vars - t).choose (h_mask * dStar - t) : ℕ) : ℝ)) :
    flatteningRankBound s_vars dStar h_mask L_sum t < s_vars.choose t ∧
    s_vars.choose (h_mask * dStar - t) ≤ rmDim (h_mask * dStar) m ∧
    ∀ s : Fin n → F2,
      1 - (2 : ℝ) ^ (-c_err * (n : ℝ)) ≤
        ((FinDist.unifType (Fin n → RM (h_mask * dStar) m)).prod
          (ERM dStar m h_mask L_sum)).prob
          (fun UE =>
            let Y : RM (h_mask * dStar) m :=
              ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
               BoolPoly.isDegLe_add
                 (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                   BoolPoly.isDegLe_smul _ (UE.1 i).2)
                 UE.2.2⟩
            flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s) := by
  refine ⟨hR_lt, choose_le_rmDim hs_m (Nat.sub_le _ _), fun s => ?_⟩
  have h53 := ((thm_flattening n).2.1 (dStar := dStar) (m := m) (h_mask := h_mask)
    (L_sum := L_sum) (Fin.castLEEmb hs_m) ht_D).2.2 hR_lt s
  refine le_trans ?_ h53
  let R_s := flatteningRankBound s_vars dStar h_mask L_sum t
  let C_col := (s_vars - t).choose (h_mask * dStar - t)
  have hchoose_pos : 1 ≤ s_vars.choose t := by omega
  have hn_le : n ≤ n * s_vars.choose t + R_s := by
    calc
      n = n * 1 := (mul_one n).symm
      _ ≤ n * s_vars.choose t := Nat.mul_le_mul_left n hchoose_pos
      _ ≤ n * s_vars.choose t + R_s := Nat.le_add_right _ _
  have h2n_le : ((2 : ℝ) ^ n) ≤ (2 : ℝ) ^ (n * s_vars.choose t + R_s) :=
    pow_le_pow_right₀ (by norm_num) hn_le
  suffices hub : (((2 : ℝ) ^ (n * s_vars.choose t + R_s)) + ((2 : ℝ) ^ n)) *
      (((2 : ℝ) ^ C_col)⁻¹) ≤ (2 : ℝ) ^ (-c_err * (n : ℝ)) by
    linarith
  calc
    (((2 : ℝ) ^ (n * s_vars.choose t + R_s)) + ((2 : ℝ) ^ n)) * (((2 : ℝ) ^ C_col)⁻¹)
      ≤ (2 * ((2 : ℝ) ^ (n * s_vars.choose t + R_s))) * (((2 : ℝ) ^ C_col)⁻¹) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2 : ℝ) ^ ((1 : ℝ) + ((n * s_vars.choose t + R_s : ℕ) : ℝ) - (C_col : ℝ)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (n * s_vars.choose t + R_s) =
              (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((n * s_vars.choose t + R_s : ℕ) : ℝ)) by
              rw [Real.rpow_one, Real.rpow_natCast],
            ← Real.rpow_add (by norm_num),
            show (((2 : ℝ) ^ C_col)⁻¹) = (2 : ℝ) ^ (-(C_col : ℝ)) by
              rw [Real.rpow_neg (by norm_num), Real.rpow_natCast],
            ← Real.rpow_add (by norm_num), sub_eq_add_neg]
    _ ≤ (2 : ℝ) ^ (-c_err * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [R_s, C_col] at hgap ⊢; linarith)

/-- Helper: whenever `t + 2 ≤ DStar - t`, `DStar + t + 2 ≤ s_vars`, `1 ≤ t`, `c_s * n ≤ s_vars` (`c_s > 0`),
`R_s < s_vars.choose t`, and `((s_vars - 2 * t - 1 : ℕ) : ℝ) ^ 2 ≥ 4 * (t + 2 : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2)`
and `4 * (t : ℝ) ^ 2 ≤ (s_vars : ℝ)`, we have `n * s_vars.choose t + R_s + n + 1 ≤ (s_vars - t).choose (DStar - t)`. -/
private lemma gap_of_deg_diff_two
    {n s_vars t DStar R_s : ℕ} {c_s : ℝ} (hc_s : 0 < c_s)
    (ht1 : 1 ≤ t) (ht2 : t + 2 ≤ DStar - t) (hs_big : DStar + t + 2 ≤ s_vars)
    (hs_lb : c_s * (n : ℝ) ≤ (s_vars : ℝ))
    (hR_lt : R_s < s_vars.choose t)
    (h4t : 4 * (t : ℝ) ^ 2 ≤ (s_vars : ℝ))
    (hquad : 4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2) ≤
      ((s_vars - 2 * t - 1 : ℕ) : ℝ) ^ 2) :
    ((n * s_vars.choose t + R_s : ℕ) : ℝ) + 1 * (n : ℝ) + 1 ≤
      (((s_vars - t).choose (DStar - t) : ℕ) : ℝ) := by
  have hunim : (s_vars - t).choose (t + 2) ≤ (s_vars - t).choose (DStar - t) :=
    choose_unimodal_interval ht2 (by omega)
  have hstep1 := Nat.choose_succ_right_eq (s_vars - t) t
  have hstep2 := Nat.choose_succ_right_eq (s_vars - t) (t + 1)
  have hprod_nat : (s_vars - t).choose (t + 2) * ((t + 2) * (t + 1)) =
      (s_vars - t).choose t * ((s_vars - 2 * t) * (s_vars - 2 * t - 1)) := by
    have hs1 : s_vars - t - t = s_vars - 2 * t := by omega
    have hs2 : s_vars - t - (t + 1) = s_vars - 2 * t - 1 := by omega
    rw [hs1] at hstep1
    rw [hs2] at hstep2
    calc
      (s_vars - t).choose (t + 2) * ((t + 2) * (t + 1))
        = ((s_vars - t).choose (t + 1 + 1) * (t + 1 + 1)) * (t + 1) := by ring
      _ = ((s_vars - t).choose (t + 1) * (s_vars - 2 * t - 1)) * (t + 1) := by rw [← hstep2]
      _ = ((s_vars - t).choose (t + 1) * (t + 1)) * (s_vars - 2 * t - 1) := by ring
      _ = ((s_vars - t).choose t * (s_vars - 2 * t)) * (s_vars - 2 * t - 1) := by rw [← hstep1]
      _ = (s_vars - t).choose t * ((s_vars - 2 * t) * (s_vars - 2 * t - 1)) := by ring
  -- Also `2 * (s_vars - t).choose t ≥ s_vars.choose t`:
  have hhalf_choose : (1 / 2 : ℝ) * (s_vars.choose t : ℝ) ≤ ((s_vars - t).choose t : ℝ) := by
    have hs_pos : (0 : ℝ) < (s_vars : ℝ) := by
      have : 1 ≤ s_vars := by omega
      exact_mod_cast this
    have hnat_cmp := sub_two_pow_mul_choose_le (s := s_vars) (t := t) (by omega)
    have hr_cmp : (((s_vars - 2 * t : ℕ) : ℝ) / (s_vars : ℝ)) ^ t * (s_vars.choose t : ℝ) ≤
        ((s_vars - t).choose t : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (s_vars : ℝ) ^ t)]
      have : (((s_vars - 2 * t) ^ t * s_vars.choose t : ℕ) : ℝ) ≤
          ((s_vars ^ t * (s_vars - t).choose t : ℕ) : ℝ) := by exact_mod_cast hnat_cmp
      push_cast at this
      linarith
    have h1_sub : (1 / 2 : ℝ) ≤ (((s_vars - 2 * t : ℕ) : ℝ) / (s_vars : ℝ)) ^ t := by
      have hcast_sub : ((s_vars - 2 * t : ℕ) : ℝ) = (s_vars : ℝ) - 2 * (t : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast_sub, show ((s_vars : ℝ) - 2 * (t : ℝ)) / (s_vars : ℝ) =
            1 - (2 * (t : ℝ)) / (s_vars : ℝ) by field_simp [hs_pos.ne']]
      have hx0 : 0 ≤ (2 * (t : ℝ)) / (s_vars : ℝ) := by positivity
      have hx1 : (2 * (t : ℝ)) / (s_vars : ℝ) ≤ 1 := by
        rw [div_le_one hs_pos]
        have : 2 * t ≤ s_vars := by omega
        exact_mod_cast this
      have hbern := one_sub_mul_le_pow_one_sub' hx0 hx1 t
      have ht2_div : (t : ℝ) * ((2 * (t : ℝ)) / (s_vars : ℝ)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hs_pos]
        linarith
      linarith
    exact (mul_le_mul_of_nonneg_right h1_sub (Nat.cast_nonneg _)).trans hr_cmp
  have hstep_ge : (2 * (n : ℝ) + 2 / c_s + 2) * (s_vars.choose t : ℝ) ≤
      (((s_vars - t).choose (t + 2) : ℕ) : ℝ) := by
    have hprod_r : (((s_vars - t).choose (t + 2) : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) =
        (((s_vars - t).choose t : ℕ) : ℝ) *
          (((s_vars - 2 * t : ℕ) : ℝ) * ((s_vars - 2 * t - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hprod_nat
    have hden_le : ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) ^ 2 := by
      have : ((t + 1 : ℕ) : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (t + 1)
      nlinarith
    have hnum_ge : ((s_vars - 2 * t - 1 : ℕ) : ℝ) ^ 2 ≤
        ((s_vars - 2 * t : ℕ) : ℝ) * ((s_vars - 2 * t - 1 : ℕ) : ℝ) := by
      have : ((s_vars - 2 * t - 1 : ℕ) : ℝ) ≤ ((s_vars - 2 * t : ℕ) : ℝ) :=
        by exact_mod_cast (Nat.sub_le (s_vars - 2 * t) 1)
      nlinarith
    have h1 : (((s_vars - t).choose (t + 2) : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) ^ 2 ≥
        ((1 / 2 : ℝ) * (s_vars.choose t : ℝ)) * ((s_vars - 2 * t - 1 : ℕ) : ℝ) ^ 2 := by
      calc
        (((s_vars - t).choose (t + 2) : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) ^ 2
          ≥ (((s_vars - t).choose (t + 2) : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
        _ = (((s_vars - t).choose t : ℕ) : ℝ) *
              (((s_vars - 2 * t : ℕ) : ℝ) * ((s_vars - 2 * t - 1 : ℕ) : ℝ)) := hprod_r
        _ ≥ ((1 / 2 : ℝ) * (s_vars.choose t : ℝ)) * ((s_vars - 2 * t - 1 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul hhalf_choose hnum_ge (by positivity) (Nat.cast_nonneg _)
    have h2 : ((1 / 2 : ℝ) * (s_vars.choose t : ℝ)) *
        (4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2)) ≤
        (((s_vars - t).choose (t + 2) : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hquad (by positivity)).trans h1
    have hpos_t2 : (0 : ℝ) < ((t + 2 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hchoose_ge_s : (s_vars : ℝ) ≤ (s_vars.choose t : ℝ) :=
    by exact_mod_cast (choose_ge_self ht1 (by omega))
  have hchoose_ge1 : (1 : ℝ) ≤ (s_vars.choose t : ℝ) := by
    have : 1 ≤ s_vars.choose t := by omega
    exact_mod_cast this
  have hcs_mul : (2 / c_s) * (s_vars.choose t : ℝ) ≥ 2 * (n : ℝ) := by
    calc
      (2 / c_s) * (s_vars.choose t : ℝ) ≥ (2 / c_s) * (s_vars : ℝ) :=
        mul_le_mul_of_nonneg_left hchoose_ge_s (by positivity)
      _ ≥ (2 / c_s) * (c_s * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_lb (by positivity)
      _ = 2 * (n : ℝ) := by field_simp [hc_s.ne']
  have hR_le : (R_s : ℝ) ≤ (s_vars.choose t : ℝ) := by exact_mod_cast hR_lt.le
  have hunim_r : (((s_vars - t).choose (t + 2) : ℕ) : ℝ) ≤
      (((s_vars - t).choose (DStar - t) : ℕ) : ℝ) := by exact_mod_cast hunim
  push_cast
  nlinarith

private lemma thm_flattening_regime_a1 :
    ∀ (r₀ h_mask : ℕ) (_hh : 4 ≤ h_mask)
       (L_sum s_vars m : ℕ → ℕ) {c_s : ℝ} (_hc_s : 0 < c_s),
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, (L_sum n : ℝ) ≤ (n : ℝ) ^ ε) →
       (∀ n : ℕ, c_s * (n : ℝ) ≤ (s_vars n : ℝ) ∧ s_vars n ≤ m n) →
       let dStar := 2 * r₀ + 1
       let DStar := h_mask * dStar
       let t := DStar / 2 - 1
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(1 : ℝ) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) h_mask (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s) := by
    intro r₀ h_mask hh L_sum s_vars m c_s hc_s hL_o hs_m_all
    let dStar := 2 * r₀ + 1
    let DStar := h_mask * dStar
    let t := DStar / 2 - 1
    have ht_ge_rh : r₀ * h_mask + 1 ≤ t := by
      dsimp [t, DStar, dStar]
      have : h_mask * (2 * r₀ + 1) = 2 * (r₀ * h_mask) + h_mask := by ring
      omega
    have ht1 : 1 ≤ t := by omega
    have ht2 : t + 2 ≤ DStar - t := by dsimp [t]; omega
    have ht_D : t ≤ DStar := by omega
    obtain ⟨n_L, hn_L⟩ := hL_o (1 / 2 : ℝ) (by norm_num)
    obtain ⟨C_R, hC_R_def, hC_R_nn⟩ :
        ∃ C_R : ℝ, C_R = (((dStar + 1) ^ h_mask : ℕ) : ℝ) * ((2 ^ t * t.factorial : ℕ) : ℝ) ∧ 0 ≤ C_R :=
      ⟨_, rfl, by positivity⟩
    obtain ⟨N₁, hN₁_ge⟩ : ∃ N₁ : ℕ, (((2 * C_R + 4) / c_s) ^ 2) ≤ (N₁ : ℝ) :=
      ⟨Nat.ceil _, Nat.le_ceil _⟩
    obtain ⟨N₂, hN₂_ge⟩ : ∃ N₂ : ℕ, ((4 * (t : ℝ) ^ 2 + ((DStar : ℝ) + (t : ℝ) + 4)) / c_s) ≤ (N₂ : ℝ) :=
      ⟨Nat.ceil _, Nat.le_ceil _⟩
    obtain ⟨N₃, hN₃_ge⟩ : ∃ N₃ : ℕ, ((64 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 + 2 / c_s + 2)) / (c_s ^ 2)) ≤ (N₃ : ℝ) :=
      ⟨Nat.ceil _, Nat.le_ceil _⟩
    refine ⟨max (max 4 n_L) (max N₁ (max N₂ N₃)), fun n hn => ?_⟩
    have hn4 : 4 ≤ n := (le_max_left 4 n_L).trans ((le_max_left _ _).trans hn)
    have hL_half : (L_sum n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hn_L n ((le_max_right 4 n_L).trans ((le_max_left _ _).trans hn))
    have hN₁ : N₁ ≤ n := (le_max_left N₁ _).trans ((le_max_right _ _).trans hn)
    have hN₂ : N₂ ≤ n := (le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans ((le_max_right _ _).trans hn))
    have hN₃ : N₃ ≤ n := (le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans ((le_max_right _ _).trans hn))
    obtain ⟨hs_lb, hs_m⟩ := hs_m_all n
    refine ⟨hs_m, ht_D, ?_⟩
    have hs_ge_N₂ : 4 * (t : ℝ) ^ 2 + ((DStar : ℝ) + (t : ℝ) + 4) ≤ (s_vars n : ℝ) := by
      have h1 : (4 * (t : ℝ) ^ 2 + ((DStar : ℝ) + (t : ℝ) + 4)) / c_s ≤ (n : ℝ) :=
        hN₂_ge.trans (Nat.cast_le.mpr hN₂)
      have h2 := mul_le_mul_of_nonneg_left h1 hc_s.le
      rw [mul_div_cancel₀ _ hc_s.ne'] at h2
      exact h2.trans hs_lb
    have hs_big : DStar + t + 2 ≤ s_vars n := by
      have : ((DStar + t + 2 : ℕ) : ℝ) ≤ (s_vars n : ℝ) := by
        push_cast; linarith [hs_ge_N₂, sq_nonneg (t : ℝ)]
      exact_mod_cast this
    have h2r_le_s : 2 * r₀ ≤ s_vars n := by
      have : 2 * r₀ ≤ DStar := by
        dsimp [DStar, dStar]
        calc 2 * r₀ ≤ 1 * (2 * r₀ + 1) := by omega
          _ ≤ h_mask * (2 * r₀ + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hR_lt : flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t < (s_vars n).choose t := by
      have hodd := (thm_flattening n).2.2 (h_mask := h_mask) (L_sum := L_sum n) (t := t) h2r_le_s
      have hcr : ((s_vars n).choose r₀) ^ h_mask ≤ (s_vars n) ^ (t - 1) := by
        calc
          ((s_vars n).choose r₀) ^ h_mask ≤ ((s_vars n) ^ r₀) ^ h_mask :=
            Nat.pow_le_pow_left (choose_le_pow r₀ (s_vars n)) h_mask
          _ = (s_vars n) ^ (r₀ * h_mask) := (pow_mul _ _ _).symm
          _ ≤ (s_vars n) ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hR_ub_nat : flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t ≤
          L_sum n * ((dStar + 1) ^ h_mask) * (s_vars n) ^ (t - 1) :=
        hodd.trans (Nat.mul_le_mul_left _ hcr)
      have hchoose_lb_nat := sub_pow_le_choose_mul_fact t (s_vars n) (by omega)
      have hsub_half : (s_vars n : ℝ) / 2 ≤ ((s_vars n - t : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        nlinarith [hs_ge_N₂]
      have hchoose_lb_r : (s_vars n : ℝ) ^ t ≤
          ((2 ^ t * t.factorial : ℕ) : ℝ) * ((s_vars n).choose t : ℝ) := by
        have h1 : ((s_vars n : ℝ) / 2) ^ t ≤ ((s_vars n - t : ℕ) : ℝ) ^ t :=
          pow_le_pow_left₀ (by positivity) hsub_half t
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)] at h1
        have h2 : (((s_vars n - t) ^ t : ℕ) : ℝ) ≤ (((s_vars n).choose t * t.factorial : ℕ) : ℝ) :=
          by exact_mod_cast hchoose_lb_nat
        push_cast at h2 ⊢
        exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans_eq (by ring)
      have hsqrt_n : (2 * C_R + 4) / c_s ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (((2 * C_R + 4) / c_s) ^ 2) ≤ (n : ℝ) :=
          hN₁_ge.trans (Nat.cast_le.mpr hN₁)
        have hnr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [← hnr] at h1
        have hpos_lhs : 0 ≤ (2 * C_R + 4) / c_s := by positivity
        nlinarith [h1, hpos_lhs, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (1 / 2 : ℝ)]
      have hs_gt : (2 * C_R + 4) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (s_vars n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_n
          (by positivity : (0 : ℝ) ≤ c_s * (n : ℝ) ^ (1 / 2 : ℝ))
        have hsimpl : ((2 * C_R + 4) / c_s) * (c_s * (n : ℝ) ^ (1 / 2 : ℝ)) =
            (2 * C_R + 4) * (n : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hc_s.ne']
        have hnn : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hrhs : (n : ℝ) ^ (1 / 2 : ℝ) * (c_s * (n : ℝ) ^ (1 / 2 : ℝ)) = c_s * (n : ℝ) := by
          calc
            (n : ℝ) ^ (1 / 2 : ℝ) * (c_s * (n : ℝ) ^ (1 / 2 : ℝ))
              = c_s * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = c_s * (n : ℝ) := by rw [hnn]
        linarith [hmul, hsimpl, hrhs, hs_lb]
      have hR_r : (flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t : ℝ) + 1 ≤
          ((s_vars n).choose t : ℝ) := by
        have hR_ub_r : (flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t : ℝ) ≤
            (L_sum n : ℝ) * (((dStar + 1) ^ h_mask : ℕ) : ℝ) * (s_vars n : ℝ) ^ (t - 1) :=
          by exact_mod_cast hR_ub_nat
        have hst : (s_vars n : ℝ) ^ t = (s_vars n : ℝ) * (s_vars n : ℝ) ^ (t - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
        have hs_pow_ge1 : (1 : ℝ) ≤ (s_vars n : ℝ) ^ (t - 1) :=
          one_le_pow₀ (by
            have : (1 : ℝ) ≤ ((DStar + t + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ DStar + t + 2 by omega)
            exact this.trans (by exact_mod_cast hs_big))
        have hden_pos : (0 : ℝ) < ((2 ^ t * t.factorial : ℕ) : ℝ) := by
          have : 0 < 2 ^ t * t.factorial := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos t)
          exact_mod_cast this
        have hmul_den : (((flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t : ℝ) + 1)) *
            ((2 ^ t * t.factorial : ℕ) : ℝ) ≤ (s_vars n : ℝ) ^ t := by
          have hden_le_CR : ((2 ^ t * t.factorial : ℕ) : ℝ) ≤ C_R := by
            rw [hC_R_def]
            have : (1 : ℝ) ≤ (((dStar + 1) ^ h_mask : ℕ) : ℝ) :=
              by exact_mod_cast (Nat.one_le_pow h_mask (dStar + 1) (by omega))
            exact le_mul_of_one_le_left hden_pos.le this
          have h1 : (flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t : ℝ) *
              ((2 ^ t * t.factorial : ℕ) : ℝ) ≤
              (n : ℝ) ^ (1 / 2 : ℝ) * C_R * (s_vars n : ℝ) ^ (t - 1) := by
            rw [hC_R_def]
            calc
              (flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t : ℝ) *
                  ((2 ^ t * t.factorial : ℕ) : ℝ)
                ≤ ((L_sum n : ℝ) * (((dStar + 1) ^ h_mask : ℕ) : ℝ) * (s_vars n : ℝ) ^ (t - 1)) *
                    ((2 ^ t * t.factorial : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hR_ub_r hden_pos.le
              _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) * (((dStar + 1) ^ h_mask : ℕ) : ℝ) *
                    (s_vars n : ℝ) ^ (t - 1)) * ((2 ^ t * t.factorial : ℕ) : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ hden_pos.le
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hL_half (by positivity)) (by positivity)
              _ = (n : ℝ) ^ (1 / 2 : ℝ) *
                  ((((dStar + 1) ^ h_mask : ℕ) : ℝ) * ((2 ^ t * t.factorial : ℕ) : ℝ)) *
                  (s_vars n : ℝ) ^ (t - 1) := by ring
          have hn12_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          rw [hst]
          have hCR_le : C_R ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (C_R + 4) * (s_vars n : ℝ) ^ (t - 1) := by
            calc
              C_R = 1 * C_R * 1 := by ring
              _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (C_R + 4) * (s_vars n : ℝ) ^ (t - 1) :=
                mul_le_mul (mul_le_mul hn12_ge1 (by linarith) hC_R_nn (by positivity))
                  hs_pow_ge1 (by norm_num) (by positivity)
          calc
            ((flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t : ℝ) + 1) *
                ((2 ^ t * t.factorial : ℕ) : ℝ)
              ≤ (n : ℝ) ^ (1 / 2 : ℝ) * C_R * (s_vars n : ℝ) ^ (t - 1) + C_R := by linarith
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * C_R * (s_vars n : ℝ) ^ (t - 1) +
                (n : ℝ) ^ (1 / 2 : ℝ) * (C_R + 4) * (s_vars n : ℝ) ^ (t - 1) := by linarith
            _ = ((2 * C_R + 4) * (n : ℝ) ^ (1 / 2 : ℝ)) * (s_vars n : ℝ) ^ (t - 1) := by ring
            _ ≤ (s_vars n : ℝ) * (s_vars n : ℝ) ^ (t - 1) :=
                mul_le_mul_of_nonneg_right hs_gt (by positivity)
        have hcomb := hmul_den.trans hchoose_lb_r
        have hrew : ((2 ^ t * t.factorial : ℕ) : ℝ) * ((s_vars n).choose t : ℝ) =
            ((s_vars n).choose t : ℝ) * ((2 ^ t * t.factorial : ℕ) : ℝ) := mul_comm _ _
        rw [hrew] at hcomb
        exact le_of_mul_le_mul_right hcomb hden_pos
      exact_mod_cast hR_r
    have hquad : 4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2) ≤
        ((s_vars n - 2 * t - 1 : ℕ) : ℝ) ^ 2 := by
      have hs_sub : (s_vars n : ℝ) / 2 ≤ ((s_vars n - 2 * t - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (m := 1) (by omega), Nat.cast_sub (m := 2 * t) (by omega)]
        push_cast
        have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        have ht_le_t2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right ht_ge1 (Nat.cast_nonneg t)
          linarith only [this, show (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 2 by ring]
        have hD_nn : (0 : ℝ) ≤ (DStar : ℝ) := Nat.cast_nonneg DStar
        linarith only [hs_ge_N₂, ht_le_t2, hD_nn]
      have hsq_ge : (c_s * (n : ℝ) / 2) ^ 2 ≤ ((s_vars n - 2 * t - 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hs_lb, hs_sub]) 2
      refine le_trans ?_ hsq_ge
      have hN₃_r : (64 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 + 2 / c_s + 2)) / (c_s ^ 2) ≤ (n : ℝ) :=
        hN₃_ge.trans (Nat.cast_le.mpr hN₃)
      have hmul := mul_le_mul_of_nonneg_left hN₃_r (by positivity : (0 : ℝ) ≤ (c_s ^ 2 / 4) * (n : ℝ))
      have hsimpl : (c_s ^ 2 / 4) * (n : ℝ) *
          ((64 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 + 2 / c_s + 2)) / (c_s ^ 2)) =
          16 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 + 2 / c_s + 2) * (n : ℝ) := by
        field_simp [hc_s.ne']; ring
      rw [hsimpl] at hmul
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlin : 2 * (n : ℝ) + 2 / c_s + 2 ≤ (2 + 2 / c_s + 2) * (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ 2 / c_s + 2 by positivity)
        linarith only [h1]
      have h4 : 4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2) ≤
          16 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 + 2 / c_s + 2) * (n : ℝ) := by
        calc
          4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2)
            ≤ (16 * ((t + 2 : ℕ) : ℝ) ^ 2) * ((2 + 2 / c_s + 2) * (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hlin
                (by positivity) (by positivity)
          _ = 16 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 + 2 / c_s + 2) * (n : ℝ) := by ring
      have hrhs : (c_s ^ 2 / 4) * (n : ℝ) * (n : ℝ) = (c_s * (n : ℝ) / 2) ^ 2 := by ring
      exact h4.trans (hmul.trans_eq hrhs)
    have h4t : 4 * (t : ℝ) ^ 2 ≤ (s_vars n : ℝ) := by
      have hD_nn : 0 ≤ (DStar : ℝ) + (t : ℝ) + 4 := by positivity
      linarith only [hs_ge_N₂, hD_nn]
    have hgap := gap_of_deg_diff_two hc_s ht1 ht2 hs_big hs_lb hR_lt h4t hquad
    exact flattening_recovery_of_gap hs_m ht_D hR_lt hgap

private lemma regime_a2_quad
    {n s_val t : ℕ} {w w₃ C_D c_s : ℝ}
    (hc_s : 0 < c_s) (_hC_D : 0 < C_D)
    (hn16 : 16 ≤ n) (hw_ge16 : 16 ≤ w)
    (hw_eq : (2 : ℝ) ^ w = (n : ℝ))
    (hw_w3 : w₃ ≤ w / 2)
    (hw₃ : ∀ x ≥ w₃, ((64 * (C_D + 2) ^ 2 * (2 + 2 / c_s + 2)) / (c_s ^ 2)) * x ^ 2 ≤ (2 : ℝ) ^ x)
    (h2w2_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (w / 2))
    (hs_lb : c_s * (n : ℝ) ≤ (s_val : ℝ))
    (hs_big2 : 2 * t + 1 ≤ s_val)
    (ht_le_CDw : (t : ℝ) ≤ C_D * w)
    (hs_ge_poly : 4 * (C_D * w) ^ 2 + 4 * C_D * w + 16 ≤ (s_val : ℝ)) :
    4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2) ≤
      ((s_val - 2 * t - 1 : ℕ) : ℝ) ^ 2 := by
  have hCDw_nn : 0 ≤ C_D * w := by linarith only [Nat.cast_nonneg (α := ℝ) t, ht_le_CDw]
  have hCDw_sq_nn : 0 ≤ (C_D * w) ^ 2 := sq_nonneg (C_D * w)
  have hs_sub : (s_val : ℝ) / 2 ≤ ((s_val - 2 * t - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (m := 1) (by omega), Nat.cast_sub (m := 2 * t) (by omega)]
    push_cast
    linarith only [hs_ge_poly, ht_le_CDw, hCDw_nn, hCDw_sq_nn]
  have hsq_ge : (c_s * (n : ℝ) / 2) ^ 2 ≤ ((s_val - 2 * t - 1 : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hs_lb, hs_sub]) 2
  refine le_trans ?_ hsq_ge
  have h1 := hw₃ (w / 2) hw_w3
  have h2 : (n : ℝ) = (2 : ℝ) ^ (w / 2) * (2 : ℝ) ^ (w / 2) := by
    rw [← Real.rpow_add (by norm_num), show w / 2 + w / 2 = w by ring, hw_eq]
  have hmul := mul_le_mul_of_nonneg_right h1
    (by positivity : (0 : ℝ) ≤ (c_s ^ 2 / 4) * (2 : ℝ) ^ (w / 2) * (n : ℝ))
  have hsimpl : (((64 * (C_D + 2) ^ 2 * (2 + 2 / c_s + 2)) / (c_s ^ 2)) * (w / 2) ^ 2) *
      ((c_s ^ 2 / 4) * (2 : ℝ) ^ (w / 2) * (n : ℝ)) =
      4 * ((C_D + 2) * w) ^ 2 * (2 + 2 / c_s + 2) * (2 : ℝ) ^ (w / 2) * (n : ℝ) := by
    field_simp [hc_s.ne']; ring
  have hrhs : (2 : ℝ) ^ (w / 2) * ((c_s ^ 2 / 4) * (2 : ℝ) ^ (w / 2) * (n : ℝ)) =
      (c_s * (n : ℝ) / 2) ^ 2 := by
    calc
      (2 : ℝ) ^ (w / 2) * ((c_s ^ 2 / 4) * (2 : ℝ) ^ (w / 2) * (n : ℝ))
        = (c_s ^ 2 / 4) * ((2 : ℝ) ^ (w / 2) * (2 : ℝ) ^ (w / 2)) * (n : ℝ) := by ring
      _ = (c_s * (n : ℝ) / 2) ^ 2 := by rw [← h2]; ring
  rw [hsimpl, hrhs] at hmul
  have ht2_le : ((t + 2 : ℕ) : ℝ) ≤ (C_D + 2) * w := by
    push_cast; linarith only [ht_le_CDw, hw_ge16]
  have ht2_sq : ((t + 2 : ℕ) : ℝ) ^ 2 ≤ ((C_D + 2) * w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ht2_le 2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlin : 2 * (n : ℝ) + 2 / c_s + 2 ≤ (2 + 2 / c_s + 2) * (n : ℝ) := by
    have h1' := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ 2 / c_s + 2 by positivity)
    linarith only [h1']
  have h2w_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w / 2) := by linarith only [h2w2_ge16]
  calc
    4 * ((t + 2 : ℕ) : ℝ) ^ 2 * (2 * (n : ℝ) + 2 / c_s + 2)
      ≤ 4 * ((C_D + 2) * w) ^ 2 * ((2 + 2 / c_s + 2) * (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht2_sq (by norm_num)) hlin
          (by positivity) (by positivity)
    _ = (4 * ((C_D + 2) * w) ^ 2 * (2 + 2 / c_s + 2) * (n : ℝ)) := by ring
    _ ≤ (4 * ((C_D + 2) * w) ^ 2 * (2 + 2 / c_s + 2) * (n : ℝ)) * (2 : ℝ) ^ (w / 2) :=
        le_mul_of_one_le_right (by positivity) h2w_ge1
    _ = 4 * ((C_D + 2) * w) ^ 2 * (2 + 2 / c_s + 2) * (2 : ℝ) ^ (w / 2) * (n : ℝ) := by ring
    _ ≤ (c_s * (n : ℝ) / 2) ^ 2 := hmul

private lemma thm_flattening_regime_a2 :
    ∀ (r₀ h_mask L_sum s_vars m : ℕ → ℕ)
       {c_h1 c_h2 C_D C_L c_s : ℝ}
       (_hc_h1 : 0 < c_h1) (_hc_h12 : c_h1 ≤ c_h2) (_hC_D : 0 < C_D)
       (_hC_L : 0 ≤ C_L) (_hc_s : 0 < c_s),
       (∃ n_init : ℕ, ∀ n ≥ n_init,
         c_h1 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (h_mask n : ℝ) ∧
         (h_mask n : ℝ) ≤ c_h2 * Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
         ((h_mask n * (2 * r₀ n + 1) : ℕ) : ℝ) ≤ C_D * Real.logb 2 (n : ℝ) ∧
         (L_sum n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ C_L ∧
         c_s * (n : ℝ) ≤ (s_vars n : ℝ) ∧ s_vars n ≤ m n) →
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         let dStar := 2 * r₀ n + 1
         let DStar := h_mask n * dStar
         let t := DStar / 2 - 1
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(1 : ℝ) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) (h_mask n) (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s) := by
    intro r₀ h_mask L_sum s_vars m c_h1 c_h2 C_D C_L c_s hc_h1 _hc_h12 hC_D hC_L hc_s
      ⟨n_init, hreg⟩
    have hc_h2 : 0 < c_h2 := lt_of_lt_of_le hc_h1 _hc_h12
    -- Thresholds in `u = log₂(log₂ n)` and `w = log₂ n = 2^u`:
    obtain ⟨u₁, _, hu₁⟩ := linear_le_two_rpow (c_h2 * ((16 * C_D) / c_h1))
    obtain ⟨u₂, _, hu₂⟩ := quad_le_two_rpow ((16 / c_h1) * (2 + C_L + 2 * c_h2))
    obtain ⟨w₁, _, hw₁⟩ := quad_le_two_rpow ((4 * (C_D ^ 2 + 4 * C_D + 8)) / c_s)
    obtain ⟨w₃, _, hw₃⟩ := quad_le_two_rpow
      ((64 * (C_D + 2) ^ 2 * (2 + 2 / c_s + 2)) / (c_s ^ 2))
    obtain ⟨u_min, hu_min4, hu_min_u1, hu_min_u2, hu_min_8⟩ :
        ∃ u_min : ℝ, 4 ≤ u_min ∧ (16 * C_D / c_h1) * u₁ ≤ u_min ∧
          u₂ ≤ u_min ∧ 8 / c_h1 + 2 ≤ u_min :=
      ⟨max (max 4 ((16 * C_D / c_h1) * u₁)) (max u₂ (8 / c_h1 + 2)),
       (le_max_left 4 _).trans (le_max_left _ _),
       (le_max_right 4 _).trans (le_max_left _ _),
       (le_max_left _ _).trans (le_max_right _ _),
       (le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨w_min, hw_min_u, hw_min_w1, hw_min_CD, hw_min_w3⟩ :
        ∃ w_min : ℝ, (2 : ℝ) ^ u_min ≤ w_min ∧ 2 * w₁ ≤ w_min ∧
          C_D + 2 ≤ w_min ∧ 2 * w₃ ≤ w_min :=
      ⟨max ((2 : ℝ) ^ u_min) (max (2 * w₁) (max (C_D + 2) (2 * w₃))),
       le_max_left _ _,
       (le_max_left _ _).trans (le_max_right _ _),
       (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
       (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    obtain ⟨n₀, hn₀_16, hn₀_init, hn₀_w⟩ :
        ∃ n₀ : ℕ, 16 ≤ n₀ ∧ n_init ≤ n₀ ∧ (2 : ℝ) ^ w_min ≤ (n₀ : ℝ) :=
      ⟨max (max 16 n_init) (Nat.ceil ((2 : ℝ) ^ w_min)),
       (le_max_left 16 n_init).trans (le_max_left _ _),
       (le_max_right 16 n_init).trans (le_max_left _ _),
       (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))⟩
    refine ⟨n₀, fun n hn => ?_⟩
    have hn16 : 16 ≤ n := hn₀_16.trans hn
    have hn_init : n_init ≤ n := hn₀_init.trans hn
    have hn_wmin : (2 : ℝ) ^ w_min ≤ (n : ℝ) := hn₀_w.trans (Nat.cast_le.mpr hn)
    obtain ⟨hh_lb0, hh_ub0, hD_ub0, hL_ub0, hs_lb, hs_m⟩ := hreg n hn_init
    obtain ⟨w, hw_def⟩ : ∃ w : ℝ, Real.logb 2 (n : ℝ) = w := ⟨_, rfl⟩
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, Real.logb 2 w = u := ⟨_, rfl⟩
    have hw_ge_wmin : w_min ≤ w := by
      rw [← hw_def]
      calc
        w_min = Real.logb 2 ((2 : ℝ) ^ w_min) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_wmin
    have hw_ge_2umin : (2 : ℝ) ^ u_min ≤ w := hw_min_u.trans hw_ge_wmin
    have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw_ge_2umin
    have hu_ge_umin : u_min ≤ u := by
      rw [← hu_def]
      calc
        u_min = Real.logb 2 ((2 : ℝ) ^ u_min) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ ≤ Real.logb 2 w := Real.logb_le_logb_of_le (by norm_num) (by positivity) hw_ge_2umin
    have hu_ge4 : 4 ≤ u := hu_min4.trans hu_ge_umin
    have hw_eq : (2 : ℝ) ^ w = (n : ℝ) := by
      rw [← hw_def]
      exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hu_eq : (2 : ℝ) ^ u = w := by
      rw [← hu_def]
      exact Real.rpow_logb (by norm_num) (by norm_num) hw_pos
    have hw_ge16 : 16 ≤ w := by
      rw [← hu_eq]
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_ge4
    have hh_lb : c_h1 * u ≤ (h_mask n : ℝ) := by rwa [← hu_def, ← hw_def]
    have hh_ub : (h_mask n : ℝ) ≤ c_h2 * u := by rwa [← hu_def, ← hw_def]
    have hD_ub : ((h_mask n * (2 * r₀ n + 1) : ℕ) : ℝ) ≤ C_D * w := by rwa [← hw_def]
    have hL_ub : (L_sum n : ℝ) ≤ w ^ C_L := by rwa [← hw_def]
    clear hh_lb0 hh_ub0 hD_ub0 hL_ub0 hw_def hu_def hn_wmin hreg
    have hu_pos : 0 < u := by linarith only [hu_ge4]
    have hh_ge8 : 8 ≤ h_mask n := by
      have hu82 : 8 / c_h1 + 2 ≤ u := hu_min_8.trans hu_ge_umin
      have hmul := mul_le_mul_of_nonneg_left hu82 hc_h1.le
      have h1 : 8 ≤ c_h1 * u := by
        have hcanc : c_h1 * (8 / c_h1) = 8 := mul_div_cancel₀ 8 hc_h1.ne'
        linarith [hmul, hcanc, hc_h1]
      have h2 : (8 : ℝ) ≤ (h_mask n : ℝ) := h1.trans hh_lb
      exact_mod_cast h2
    let dStar := 2 * r₀ n + 1
    let DStar := h_mask n * dStar
    let t := DStar / 2 - 1
    let δ := h_mask n / 2 - 1
    have ht_eq_rh_delta : r₀ n * h_mask n + δ = t := by
      dsimp [t, δ, DStar, dStar]
      have : h_mask n * (2 * r₀ n + 1) = 2 * (r₀ n * h_mask n) + h_mask n := by ring
      omega
    have hδ_ge1 : 1 ≤ δ := by dsimp [δ]; omega
    have hδ_lb : (c_h1 / 4) * u ≤ (δ : ℝ) := by
      have hu_8 : 8 / c_h1 ≤ u := by linarith [hu_min_8, hu_ge_umin]
      have hcu_ge8 : 8 ≤ c_h1 * u := by
        have := mul_le_mul_of_nonneg_left hu_8 hc_h1.le
        rw [mul_div_cancel₀ 8 hc_h1.ne'] at this
        exact this
      have hδ_nat : h_mask n ≤ 2 * δ + 3 := by dsimp [δ]; omega
      have hδ_r : (h_mask n : ℝ) ≤ 2 * (δ : ℝ) + 3 := by exact_mod_cast hδ_nat
      linarith [hh_lb, hcu_ge8, hδ_r]
    have ht1 : 1 ≤ t := by omega
    have ht2 : t + 2 ≤ DStar - t := by dsimp [t]; omega
    have ht_D : t ≤ DStar := by omega
    refine ⟨hs_m, ht_D, ?_⟩
    have hw_w1 : w₁ ≤ w / 2 := by
      have : 2 * w₁ ≤ w := hw_min_w1.trans hw_ge_wmin
      linarith
    have hs_ge_main : (C_D ^ 2 + 4 * C_D + 8) * w ^ 2 * (2 : ℝ) ^ (w / 2) ≤ (s_vars n : ℝ) := by
      have h1 := hw₁ (w / 2) hw_w1
      have h2 : (n : ℝ) = (2 : ℝ) ^ (w / 2) * (2 : ℝ) ^ (w / 2) := by
        rw [← Real.rpow_add (by norm_num), show w / 2 + w / 2 = w by ring, hw_eq]
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ c_s * (2 : ℝ) ^ (w / 2))
      have hsimpl : ((4 * (C_D ^ 2 + 4 * C_D + 8)) / c_s * (w / 2) ^ 2) * (c_s * (2 : ℝ) ^ (w / 2)) =
          (C_D ^ 2 + 4 * C_D + 8) * w ^ 2 * (2 : ℝ) ^ (w / 2) := by field_simp [hc_s.ne']; ring
      calc
        (C_D ^ 2 + 4 * C_D + 8) * w ^ 2 * (2 : ℝ) ^ (w / 2)
          ≤ (2 : ℝ) ^ (w / 2) * (c_s * (2 : ℝ) ^ (w / 2)) := by rwa [hsimpl] at hmul
        _ = c_s * (n : ℝ) := by rw [h2]; ring
        _ ≤ (s_vars n : ℝ) := hs_lb
    have h2w2_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (w / 2) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (w / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hD_le_CDw : (DStar : ℝ) ≤ C_D * w := hD_ub
    have ht_le_CDw : (t : ℝ) ≤ C_D * w :=
      (by exact_mod_cast ht_D : (t : ℝ) ≤ (DStar : ℝ)).trans hD_le_CDw
    have hCDw_nn : 0 ≤ C_D * w := by positivity
    have hCDw_sq_nn : 0 ≤ (C_D * w) ^ 2 := sq_nonneg (C_D * w)
    have hs_ge_poly : 4 * (C_D * w) ^ 2 + 4 * C_D * w + 16 ≤ (s_vars n : ℝ) := by
      have h1 : 4 * (C_D * w) ^ 2 + 4 * C_D * w + 16 ≤ (C_D ^ 2 + 4 * C_D + 8) * w ^ 2 * 16 := by
        have hw_le_w2 : w ≤ w ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ w by linarith [hw_ge16]) hw_pos.le
          linarith [show w * w = w ^ 2 by ring]
        have hCDw_le : 4 * C_D * w ≤ 4 * C_D * w ^ 2 := by
          have := mul_le_mul_of_nonneg_left hw_le_w2 (show 0 ≤ 4 * C_D by positivity)
          linarith
        have h16_le : (16 : ℝ) ≤ 128 * w ^ 2 := by
          have : (1 : ℝ) ≤ w ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hw_ge16 2
            linarith
          linarith
        linarith [hCDw_le, h16_le, show (C_D * w) ^ 2 = C_D ^ 2 * w ^ 2 by ring,
          sq_nonneg (C_D * w), show 0 ≤ C_D * w ^ 2 by positivity]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2w2_ge16 (by positivity)).trans hs_ge_main)
    have hs_big : DStar + t + 2 ≤ s_vars n := by
      have : ((DStar + t + 2 : ℕ) : ℝ) ≤ (s_vars n : ℝ) := by
        push_cast; linarith [hs_ge_poly, hD_le_CDw, ht_le_CDw, hCDw_nn, hCDw_sq_nn]
      exact_mod_cast this
    have h4t : 4 * (t : ℝ) ^ 2 ≤ (s_vars n : ℝ) := by
      have ht_sq : (t : ℝ) ^ 2 ≤ (C_D * w) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le_CDw 2
      linarith [hs_ge_poly, ht_sq, hCDw_nn]
    have h2r_le_s : 2 * r₀ n ≤ s_vars n := by
      have : 2 * r₀ n ≤ DStar := by
        dsimp [DStar, dStar]
        calc 2 * r₀ n ≤ 1 * (2 * r₀ n + 1) := by omega
          _ ≤ h_mask n * (2 * r₀ n + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    -- Step A: `flatteningRankBound < (s_vars n).choose t`:
    have hR_lt : flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t <
        (s_vars n).choose t := by
      let rh := r₀ n * h_mask n
      have hrh_le_D : (rh : ℝ) ≤ C_D * w := by
        have : rh ≤ DStar := by omega
        exact (by exact_mod_cast this : (rh : ℝ) ≤ (DStar : ℝ)).trans hD_le_CDw
      have hodd := (thm_flattening n).2.2 (h_mask := h_mask n) (L_sum := L_sum n) (t := t) h2r_le_s
      -- Combine `(choose s r₀)^h * (r₀!)^h ≤ s^(r₀*h)` with `(s - rh)^rh ≤ choose s rh * (rh)!`
      -- and `(rh)! ≤ h^rh * (r₀!)^h`:
      have hcr_fact : ((s_vars n).choose (r₀ n)) ^ (h_mask n) * ((r₀ n).factorial) ^ (h_mask n) ≤
          (s_vars n) ^ rh := by
        rw [← mul_pow, show (s_vars n) ^ rh = ((s_vars n) ^ (r₀ n)) ^ (h_mask n) from pow_mul _ _ _]
        exact Nat.pow_le_pow_left (choose_mul_fact_le_pow (r₀ n) (s_vars n)) (h_mask n)
      have hrh_choose : (s_vars n - rh) ^ rh ≤
          (s_vars n).choose rh * (h_mask n) ^ rh * ((r₀ n).factorial) ^ (h_mask n) := by
        calc
          (s_vars n - rh) ^ rh ≤ (s_vars n).choose rh * rh.factorial :=
            sub_pow_le_choose_mul_fact rh (s_vars n) (by omega)
          _ ≤ (s_vars n).choose rh * ((h_mask n) ^ rh * ((r₀ n).factorial) ^ (h_mask n)) :=
            Nat.mul_le_mul_left _ (fact_mul_le_pow_mul_fact_pow (r₀ n) (h_mask n))
          _ = (s_vars n).choose rh * (h_mask n) ^ rh * ((r₀ n).factorial) ^ (h_mask n) := by ring
      -- Cancel `((r₀ n).factorial) ^ (h_mask n) > 0`:
      have hcr_vs_rh : (s_vars n - rh) ^ rh * ((s_vars n).choose (r₀ n)) ^ (h_mask n) ≤
          (s_vars n) ^ rh * ((s_vars n).choose rh * (h_mask n) ^ rh) := by
        have hmul := Nat.mul_le_mul hrh_choose hcr_fact
        have hrew1 : ((s_vars n - rh) ^ rh *
            (((s_vars n).choose (r₀ n)) ^ (h_mask n) * ((r₀ n).factorial) ^ (h_mask n))) =
            ((s_vars n - rh) ^ rh * ((s_vars n).choose (r₀ n)) ^ (h_mask n)) *
              ((r₀ n).factorial) ^ (h_mask n) := by ring
        have hrew2 : ((s_vars n).choose rh * (h_mask n) ^ rh * ((r₀ n).factorial) ^ (h_mask n)) *
            (s_vars n) ^ rh =
            ((s_vars n) ^ rh * ((s_vars n).choose rh * (h_mask n) ^ rh)) *
              ((r₀ n).factorial) ^ (h_mask n) := by ring
        rw [hrew1, hrew2] at hmul
        exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.factorial_pos (r₀ n)))
      -- Also `(s_vars n - t) ^ δ * (s_vars n).choose rh ≤ t ^ δ * (s_vars n).choose t`:
      have hstep_δ : (s_vars n - t) ^ δ * (s_vars n).choose rh ≤ t ^ δ * (s_vars n).choose t := by
        have h := choose_step_pow (s_vars n) rh δ (by omega)
        rwa [ht_eq_rh_delta] at h
      -- Cast to `ℝ`: first show `(1 / 2 : ℝ) * (s_vars n : ℝ) ^ rh ≤ ((s_vars n - rh : ℕ) : ℝ) ^ rh`:
      have hs_pos : (0 : ℝ) < (s_vars n : ℝ) := lt_of_lt_of_le (by positivity) hs_lb
      have hrh_half : (1 / 2 : ℝ) * (s_vars n : ℝ) ^ rh ≤ ((s_vars n - rh : ℕ) : ℝ) ^ rh := by
        have h1 : (1 / 2 : ℝ) ≤ (((s_vars n - rh : ℕ) : ℝ) / (s_vars n : ℝ)) ^ rh := by
          have hcast_sub : ((s_vars n - rh : ℕ) : ℝ) = (s_vars n : ℝ) - (rh : ℝ) :=
            Nat.cast_sub (by omega)
          rw [hcast_sub, show ((s_vars n : ℝ) - (rh : ℝ)) / (s_vars n : ℝ) =
                1 - (rh : ℝ) / (s_vars n : ℝ) by field_simp [hs_pos.ne']]
          have hx0 : 0 ≤ (rh : ℝ) / (s_vars n : ℝ) := by positivity
          have hx1 : (rh : ℝ) / (s_vars n : ℝ) ≤ 1 :=
            (div_le_one hs_pos).mpr (by exact_mod_cast (show rh ≤ s_vars n by omega))
          have hbern := one_sub_mul_le_pow_one_sub' hx0 hx1 rh
          have hrh2 : (rh : ℝ) * ((rh : ℝ) / (s_vars n : ℝ)) ≤ 1 / 2 := by
            rw [mul_div_assoc', div_le_iff₀ hs_pos]
            have hrh_sq : (rh : ℝ) * (rh : ℝ) ≤ (C_D * w) ^ 2 := by
              have hp := pow_le_pow_left₀ (Nat.cast_nonneg rh) hrh_le_D 2
              linarith [hp, show (rh : ℝ) ^ 2 = (rh : ℝ) * (rh : ℝ) by ring]
            linarith [hs_ge_poly, hCDw_nn, hrh_sq]
          linarith [hbern, hrh2]
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (s_vars n : ℝ) ^ rh)] at h1
        exact h1
      -- Hence `(((s_vars n).choose (r₀ n)) ^ (h_mask n) : ℝ) ≤ 2 * (h_mask n : ℝ) ^ rh * ((s_vars n).choose rh : ℝ)`:
      have hcr_le_rh_r : ((((s_vars n).choose (r₀ n)) ^ (h_mask n) : ℕ) : ℝ) ≤
          2 * ((h_mask n : ℝ) ^ rh) * (((s_vars n).choose rh : ℕ) : ℝ) := by
        have hr : ((s_vars n - rh : ℕ) : ℝ) ^ rh * ((((s_vars n).choose (r₀ n)) ^ (h_mask n) : ℕ) : ℝ) ≤
            (s_vars n : ℝ) ^ rh * ((((s_vars n).choose rh : ℕ) : ℝ) * ((h_mask n : ℝ) ^ rh)) := by
          exact_mod_cast hcr_vs_rh
        have h1 := (mul_le_mul_of_nonneg_right hrh_half (Nat.cast_nonneg _)).trans hr
        have hs_pow_pos : (0 : ℝ) < (s_vars n : ℝ) ^ rh := by positivity
        have h2 : (1 / 2 : ℝ) * ((((s_vars n).choose (r₀ n)) ^ (h_mask n) : ℕ) : ℝ) ≤
            (((s_vars n).choose rh : ℕ) : ℝ) * ((h_mask n : ℝ) ^ rh) := by
          have hrew : (s_vars n : ℝ) ^ rh * ((1 / 2 : ℝ) * ((((s_vars n).choose (r₀ n)) ^ (h_mask n) : ℕ) : ℝ)) ≤
              (s_vars n : ℝ) ^ rh * ((((s_vars n).choose rh : ℕ) : ℝ) * ((h_mask n : ℝ) ^ rh)) := by
            linarith [h1]
          exact le_of_mul_le_mul_left hrew hs_pow_pos
        linarith [h2]
      -- Also `((s_vars n - t : ℕ) : ℝ) ≥ (t : ℝ) * (2 : ℝ) ^ (w / 2)`:
      have hst_ratio : (t : ℝ) * (2 : ℝ) ^ (w / 2) ≤ ((s_vars n - t : ℕ) : ℝ) := by
        have hsum : (t : ℝ) * (2 : ℝ) ^ (w / 2) + (t : ℝ) ≤ (s_vars n : ℝ) := by
          have hw_le_w2 : w ≤ w ^ 2 := by
            have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ w by linarith only [hw_ge16]) hw_pos.le
            linarith only [this, show w * w = w ^ 2 by ring]
          have hCDw_le : C_D * w ≤ C_D * w ^ 2 :=
            mul_le_mul_of_nonneg_left hw_le_w2 hC_D.le
          have h2w_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (w / 2) := by linarith only [h2w2_ge16]
          calc
            (t : ℝ) * (2 : ℝ) ^ (w / 2) + (t : ℝ)
              ≤ (C_D * w) * (2 : ℝ) ^ (w / 2) + (C_D * w) * 1 := by
                have p1 := mul_le_mul_of_nonneg_right ht_le_CDw (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (w / 2))
                linarith only [p1, ht_le_CDw]
            _ ≤ (C_D * w ^ 2) * (2 : ℝ) ^ (w / 2) + (C_D * w ^ 2) * (2 : ℝ) ^ (w / 2) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right hCDw_le (by positivity))
                  (mul_le_mul hCDw_le h2w_ge1 (by positivity) (by positivity))
            _ = (2 * C_D) * (w ^ 2 * (2 : ℝ) ^ (w / 2)) := by ring
            _ ≤ (C_D ^ 2 + 4 * C_D + 8) * (w ^ 2 * (2 : ℝ) ^ (w / 2)) :=
                mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg C_D, hC_D]) (by positivity)
            _ = (C_D ^ 2 + 4 * C_D + 8) * w ^ 2 * (2 : ℝ) ^ (w / 2) := by ring
            _ ≤ (s_vars n : ℝ) := hs_ge_main
        have hcast_st : ((s_vars n - t : ℕ) : ℝ) = (s_vars n : ℝ) - (t : ℝ) :=
          Nat.cast_sub (m := t) (n := s_vars n) (by omega)
        linarith only [hsum, hcast_st]
      have hstep_δ_r : ((2 : ℝ) ^ ((w / 2) * (δ : ℝ))) * (((s_vars n).choose rh : ℕ) : ℝ) ≤
          (((s_vars n).choose t : ℕ) : ℝ) := by
        have ht_pos : (0 : ℝ) < (t : ℝ) ^ δ := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          positivity
        have hpow_δ : (t : ℝ) ^ δ * ((2 : ℝ) ^ (w / 2)) ^ δ ≤ ((s_vars n - t : ℕ) : ℝ) ^ δ := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hst_ratio δ
        have hr_step : ((s_vars n - t : ℕ) : ℝ) ^ δ * (((s_vars n).choose rh : ℕ) : ℝ) ≤
            (t : ℝ) ^ δ * (((s_vars n).choose t : ℕ) : ℝ) := by
          exact_mod_cast hstep_δ
        have hcomb := (mul_le_mul_of_nonneg_right hpow_δ (Nat.cast_nonneg _)).trans hr_step
        have hrpow_eq : ((2 : ℝ) ^ (w / 2)) ^ δ = (2 : ℝ) ^ ((w / 2) * (δ : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [hrpow_eq] at hcomb
        have hrew : (t : ℝ) ^ δ * ((2 : ℝ) ^ ((w / 2) * (δ : ℝ)) * (((s_vars n).choose rh : ℕ) : ℝ)) ≤
            (t : ℝ) ^ δ * (((s_vars n).choose t : ℕ) : ℝ) := by
          calc
            (t : ℝ) ^ δ * ((2 : ℝ) ^ ((w / 2) * (δ : ℝ)) * (((s_vars n).choose rh : ℕ) : ℝ))
              = ((t : ℝ) ^ δ * (2 : ℝ) ^ ((w / 2) * (δ : ℝ))) * (((s_vars n).choose rh : ℕ) : ℝ) := by ring
            _ ≤ (t : ℝ) ^ δ * (((s_vars n).choose t : ℕ) : ℝ) := hcomb
        exact le_of_mul_le_mul_left hrew ht_pos
      have h2_wu_lb : (2 : ℝ) ^ ((c_h1 / 8) * w * u) ≤ (2 : ℝ) ^ ((w / 2) * (δ : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        calc
          (c_h1 / 8) * w * u = (w / 2) * ((c_h1 / 4) * u) := by ring
          _ ≤ (w / 2) * (δ : ℝ) := mul_le_mul_of_nonneg_left hδ_lb (by positivity)
      -- Now bound each upper-bound factor of `R_s + 1` in powers of `2`:
      -- (i) `(L_sum n : ℝ) ≤ w ^ C_L = (2 : ℝ) ^ (C_L * u)`:
      have hL_2 : (L_sum n : ℝ) ≤ (2 : ℝ) ^ (C_L * u) := by
        calc
          (L_sum n : ℝ) ≤ w ^ C_L := hL_ub
          _ = ((2 : ℝ) ^ u) ^ C_L := by rw [hu_eq]
          _ = (2 : ℝ) ^ (C_L * u) := by rw [← Real.rpow_mul (by norm_num), mul_comm]
      -- (ii) `((dStar + 1 : ℕ) : ℝ) ^ (h_mask n) ≤ (2 : ℝ) ^ (2 * c_h2 * u ^ 2)`:
      have hd1_2 : (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * c_h2 * u ^ 2) := by
        have hCD_le_w : C_D + 2 ≤ w := hw_min_CD.trans hw_ge_wmin
        have hd_le_D : dStar ≤ DStar := by
          dsimp [DStar]; exact Nat.le_mul_of_pos_left _ (by omega)
        have hd1_le_w2 : ((dStar + 1 : ℕ) : ℝ) ≤ w ^ 2 := by
          have hd_r : (dStar : ℝ) ≤ C_D * w :=
            (by exact_mod_cast hd_le_D : (dStar : ℝ) ≤ (DStar : ℝ)).trans hD_le_CDw
          have hCDw_le_w2 : C_D * w + 1 ≤ w * w := by
            have := mul_le_mul_of_nonneg_right (show C_D + 1 ≤ w by linarith [hCD_le_w]) hw_pos.le
            linarith [this, hw_ge16]
          push_cast
          linarith [hd_r, hCDw_le_w2, show w * w = w ^ 2 by ring]
        calc
          (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) = ((dStar + 1 : ℕ) : ℝ) ^ (h_mask n) := by
            push_cast; rfl
          _ ≤ (w ^ 2) ^ (h_mask n) := pow_le_pow_left₀ (by positivity) hd1_le_w2 (h_mask n)
          _ = (((2 : ℝ) ^ u) ^ (2 : ℕ)) ^ (h_mask n) := by rw [hu_eq]
          _ = (2 : ℝ) ^ (2 * (h_mask n : ℝ) * u) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ u) 2, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
          _ ≤ (2 : ℝ) ^ (2 * c_h2 * u ^ 2) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            calc
              2 * (h_mask n : ℝ) * u ≤ 2 * (c_h2 * u) * u :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_ub (by norm_num))
                  (by linarith [hu_ge4])
              _ = 2 * c_h2 * u ^ 2 := by ring
      -- (iii) `(h_mask n : ℝ) ^ rh ≤ (2 : ℝ) ^ ((c_h1 / 16) * w * u)`:
      have hhrh_2 : ((h_mask n : ℝ) ^ rh) ≤ (2 : ℝ) ^ ((c_h1 / 16) * w * u) := by
        have hu_u1 : u₁ ≤ (c_h1 / (16 * C_D)) * u := by
          have h1 : (16 * C_D / c_h1) * u₁ ≤ u := hu_min_u1.trans hu_ge_umin
          have hpos_f : 0 < c_h1 / (16 * C_D) := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hpos_f.le
          have hsimpl : (c_h1 / (16 * C_D)) * ((16 * C_D / c_h1) * u₁) = u₁ := by
            field_simp [hc_h1.ne', hC_D.ne']
          rwa [hsimpl] at hmul
        have hh_le_2 : (h_mask n : ℝ) ≤ (2 : ℝ) ^ ((c_h1 / (16 * C_D)) * u) := by
          have h1 := hu₁ ((c_h1 / (16 * C_D)) * u) hu_u1
          have hsimpl : (c_h2 * ((16 * C_D) / c_h1)) * ((c_h1 / (16 * C_D)) * u) = c_h2 * u := by
            field_simp [hc_h1.ne', hC_D.ne']
          rw [hsimpl] at h1
          exact hh_ub.trans h1
        calc
          ((h_mask n : ℝ) ^ rh) ≤ ((2 : ℝ) ^ ((c_h1 / (16 * C_D)) * u)) ^ rh :=
            pow_le_pow_left₀ (by positivity) hh_le_2 rh
          _ = (2 : ℝ) ^ (((c_h1 / (16 * C_D)) * u) * (rh : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          _ ≤ (2 : ℝ) ^ ((c_h1 / 16) * w * u) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hmul := mul_le_mul_of_nonneg_left hrh_le_D
              (by positivity : 0 ≤ (c_h1 / (16 * C_D)) * u)
            have hsimpl : ((c_h1 / (16 * C_D)) * u) * (C_D * w) = (c_h1 / 16) * w * u := by
              field_simp [hC_D.ne']
            rwa [hsimpl] at hmul
      -- Combine (i), (ii), (iii) using `hu₂`: `(16 / c_h1) * (2 + C_L + 2 * c_h2) * u^2 ≤ 2^u = w`!
      have hexp_sum_lt : (2 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u ≤
          (c_h1 / 8) * w * u := by
        have hu_u2 : u₂ ≤ u := hu_min_u2.trans hu_ge_umin
        have h1 := hu₂ u hu_u2
        rw [hu_eq] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_h1 / 16)
        have hsimpl : (c_h1 / 16) * (((16 / c_h1) * (2 + C_L + 2 * c_h2)) * u ^ 2) =
            (2 + C_L + 2 * c_h2) * u ^ 2 := by field_simp [hc_h1.ne']
        rw [hsimpl] at hmul
        have hu_le_u2 : u ≤ u ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ u by linarith [hu_ge4]) (show 0 ≤ u by linarith [hu_ge4])
          linarith [show u * u = u ^ 2 by ring]
        have h1_le_u2 : (1 : ℝ) ≤ u ^ 2 := by linarith [hu_ge4, hu_le_u2]
        have hpoly : 2 + C_L * u + 2 * c_h2 * u ^ 2 ≤ (2 + C_L + 2 * c_h2) * u ^ 2 := by
          have hCL : C_L * u ≤ C_L * u ^ 2 := mul_le_mul_of_nonneg_left hu_le_u2 hC_L
          linarith [hCL, h1_le_u2]
        have hw_u : (c_h1 / 16) * w ≤ (c_h1 / 16) * w * u := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ u by linarith [hu_ge4])
            (show 0 ≤ (c_h1 / 16) * w by positivity)
          linarith
        linarith [hpoly, hmul, hw_u]
      have hcrh_ge1 : (1 : ℝ) ≤ (((s_vars n).choose rh : ℕ) : ℝ) := by
        have : 1 ≤ (s_vars n).choose rh := Nat.choose_pos (by omega)
        exact_mod_cast this
      have hR_ub_r : (flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t : ℝ) + 1 ≤
          (((s_vars n).choose t : ℕ) : ℝ) := by
        have hodd_r : (flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t : ℝ) ≤
            (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
              ((((s_vars n).choose (r₀ n)) ^ (h_mask n) : ℕ) : ℝ) :=
          by exact_mod_cast hodd
        have hR_prod : (flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t : ℝ) ≤
            2 * (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
              ((h_mask n : ℝ) ^ rh) * (((s_vars n).choose rh : ℕ) : ℝ) := by
          calc
            (flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t : ℝ)
              ≤ (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
                  (2 * ((h_mask n : ℝ) ^ rh) * (((s_vars n).choose rh : ℕ) : ℝ)) :=
                hodd_r.trans (mul_le_mul_of_nonneg_left hcr_le_rh_r (by positivity))
            _ = 2 * (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
                  ((h_mask n : ℝ) ^ rh) * (((s_vars n).choose rh : ℕ) : ℝ) := by ring
        have hcoeff_le : 2 * (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
            ((h_mask n : ℝ) ^ rh) + 1 ≤
            (2 : ℝ) ^ ((2 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) := by
          have hprod2 : 2 * (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
              ((h_mask n : ℝ) ^ rh) ≤
              (2 : ℝ) ^ ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) := by
            calc
              2 * (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) * ((h_mask n : ℝ) ^ rh)
                ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (C_L * u) * (2 : ℝ) ^ (2 * c_h2 * u ^ 2) *
                    (2 : ℝ) ^ ((c_h1 / 16) * w * u) := by
                  rw [Real.rpow_one]
                  have p1 := mul_le_mul_of_nonneg_left hL_2 (by norm_num : (0 : ℝ) ≤ 2)
                  have p2 := mul_le_mul p1 hd1_2 (by positivity) (by positivity)
                  exact mul_le_mul p2 hhrh_2 (by positivity) (by positivity)
              _ = (2 : ℝ) ^ ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) := by
                  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                      ← Real.rpow_add (by norm_num)]
          have hge1 : (1 : ℝ) ≤
              (2 : ℝ) ^ ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hdouble :
              2 * (2 : ℝ) ^ ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) =
              (2 : ℝ) ^ ((2 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) := by
            calc
              (2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u)
                = (2 : ℝ) ^ (1 : ℝ) *
                    (2 : ℝ) ^ ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) := by
                    rw [Real.rpow_one]
              _ = (2 : ℝ) ^ ((1 : ℝ) + ((1 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u)) :=
                    (Real.rpow_add (by norm_num) _ _).symm
              _ = (2 : ℝ) ^ ((2 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) := by
                    congr 1; ring
          linarith only [hprod2, hge1, hdouble]
        calc
          (flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t : ℝ) + 1
            ≤ (2 * (L_sum n : ℝ) * (((dStar + 1) ^ (h_mask n) : ℕ) : ℝ) *
                ((h_mask n : ℝ) ^ rh) + 1) * (((s_vars n).choose rh : ℕ) : ℝ) := by
              linarith only [hR_prod, hcrh_ge1]
          _ ≤ (2 : ℝ) ^ ((2 : ℝ) + C_L * u + 2 * c_h2 * u ^ 2 + (c_h1 / 16) * w * u) *
                (((s_vars n).choose rh : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)
          _ ≤ (2 : ℝ) ^ ((c_h1 / 8) * w * u) * (((s_vars n).choose rh : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_sum_lt) (Nat.cast_nonneg _)
          _ ≤ (2 : ℝ) ^ ((w / 2) * (δ : ℝ)) * (((s_vars n).choose rh : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h2_wu_lb (Nat.cast_nonneg _)
          _ ≤ (((s_vars n).choose t : ℕ) : ℝ) := hstep_δ_r
      exact_mod_cast hR_ub_r
    -- Step B: `gap_of_deg_diff_two` via `regime_a2_quad`:
    have hw_w3 : w₃ ≤ w / 2 := by
      have h2w3 : 2 * w₃ ≤ w := hw_min_w3.trans hw_ge_wmin
      linarith only [h2w3]
    have hquad := regime_a2_quad hc_s hC_D hn16 hw_ge16 hw_eq hw_w3 hw₃ h2w2_ge16
      hs_lb (by omega) ht_le_CDw hs_ge_poly
    have hgap := gap_of_deg_diff_two hc_s ht1 ht2 hs_big hs_lb hR_lt h4t hquad
    exact flattening_recovery_of_gap hs_m ht_D hR_lt hgap

private lemma regime_b_gap
    {n s_val t R_val : ℕ} {ε_s : ℝ}
    (hε_s : 0 < ε_s) (hn4 : 4 ≤ n) (ht1 : 1 ≤ t)
    (hs_lb : (((t + 1 : ℕ) : ℝ) + ε_s) * (n : ℝ) ≤ (s_val : ℝ))
    (hs_ge_t : 2 * t + 2 ≤ s_val)
    (hε_n : 16 * ((t + 1 : ℕ) : ℝ) ^ 2 + 8 * ((t + 1 : ℕ) : ℝ) ≤ ε_s * (n : ℝ))
    (hR_lt : R_val < s_val.choose t) :
    ((n * s_val.choose t + R_val : ℕ) : ℝ) + (ε_s / 4) * (n : ℝ) + 1 ≤
      (((s_val - t).choose (t + 1) : ℕ) : ℝ) := by
  have hstep1 := Nat.choose_succ_right_eq (s_val - t) t
  have hsub2t : s_val - t - t = s_val - 2 * t := by omega
  rw [hsub2t] at hstep1
  have hstep_r : (((s_val - t).choose (t + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) =
      (((s_val - t).choose t : ℕ) : ℝ) * ((s_val - 2 * t : ℕ) : ℝ) := by
    exact_mod_cast hstep1
  have hs_pos : (0 : ℝ) < (s_val : ℝ) := lt_of_lt_of_le (by positivity) hs_lb
  have hnat_cmp := sub_two_pow_mul_choose_le (s := s_val) (t := t) (by omega)
  have hr_cmp : (((s_val - 2 * t : ℕ) : ℝ) / (s_val : ℝ)) ^ t * (s_val.choose t : ℝ) ≤
      (((s_val - t).choose t : ℕ) : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (s_val : ℝ) ^ t)]
    have h1 : (((s_val - 2 * t) ^ t * s_val.choose t : ℕ) : ℝ) ≤
        (((s_val) ^ t * (s_val - t).choose t : ℕ) : ℝ) := by exact_mod_cast hnat_cmp
    push_cast at h1; linarith only [h1]
  have hbern : 1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ) ≤
      (((s_val - 2 * t : ℕ) : ℝ) / (s_val : ℝ)) ^ t := by
    have hcast_sub : ((s_val - 2 * t : ℕ) : ℝ) = (s_val : ℝ) - 2 * (t : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast_sub, show ((s_val : ℝ) - 2 * (t : ℝ)) / (s_val : ℝ) =
          1 - (2 * (t : ℝ)) / (s_val : ℝ) by field_simp [hs_pos.ne']]
    have hx0 : 0 ≤ (2 * (t : ℝ)) / (s_val : ℝ) := by positivity
    have hx1 : (2 * (t : ℝ)) / (s_val : ℝ) ≤ 1 :=
      (div_le_one hs_pos).mpr (by exact_mod_cast (show 2 * t ≤ s_val by omega))
    have hb := one_sub_mul_le_pow_one_sub' hx0 hx1 t
    have heq : (t : ℝ) * ((2 * (t : ℝ)) / (s_val : ℝ)) = (2 * (t : ℝ) ^ 2) / (s_val : ℝ) := by
      ring
    linarith only [hb, heq]
  have hprod_lb : ((s_val : ℝ) - 4 * (t : ℝ) ^ 2) * (s_val.choose t : ℝ) ≤
      (((s_val - t).choose (t + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    rw [hstep_r]
    have hcast_sub : ((s_val - 2 * t : ℕ) : ℝ) = (s_val : ℝ) - 2 * (t : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * (s_val.choose t : ℝ) ≤
        (((s_val - t).choose t : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right hbern (Nat.cast_nonneg _)).trans hr_cmp
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (s_val - 2 * t))
    have halg : (s_val : ℝ) - 4 * (t : ℝ) ^ 2 ≤
        (1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * ((s_val : ℝ) - 2 * (t : ℝ)) := by
      apply le_of_mul_le_mul_right _ hs_pos
      have hrhs_mul :
          ((1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * ((s_val : ℝ) - 2 * (t : ℝ))) *
            (s_val : ℝ) =
          ((s_val : ℝ) - 2 * (t : ℝ) ^ 2) * ((s_val : ℝ) - 2 * (t : ℝ)) := by
        calc
          ((1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * ((s_val : ℝ) - 2 * (t : ℝ))) *
              (s_val : ℝ)
            = ((1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * (s_val : ℝ)) *
                ((s_val : ℝ) - 2 * (t : ℝ)) := by ring
          _ = ((s_val : ℝ) - 2 * (t : ℝ) ^ 2) * ((s_val : ℝ) - 2 * (t : ℝ)) := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ hs_pos.ne']
      rw [hrhs_mul]
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have hdiff_nn : (0 : ℝ) ≤
          2 * (t : ℝ) * (s_val : ℝ) * ((t : ℝ) - 1) + 4 * (t : ℝ) ^ 3 :=
        add_nonneg
          (mul_nonneg (by positivity) (by linarith only [ht_ge1]))
          (by positivity)
      have hid :
          ((s_val : ℝ) - 2 * (t : ℝ) ^ 2) * ((s_val : ℝ) - 2 * (t : ℝ)) -
            ((s_val : ℝ) - 4 * (t : ℝ) ^ 2) * (s_val : ℝ) =
          2 * (t : ℝ) * (s_val : ℝ) * ((t : ℝ) - 1) + 4 * (t : ℝ) ^ 3 := by ring
      linarith only [hdiff_nn, hid]
    calc
      ((s_val : ℝ) - 4 * (t : ℝ) ^ 2) * (s_val.choose t : ℝ)
        ≤ ((1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * ((s_val : ℝ) - 2 * (t : ℝ))) *
            (s_val.choose t : ℝ) :=
          mul_le_mul_of_nonneg_right halg (Nat.cast_nonneg _)
      _ = ((1 - (2 * (t : ℝ) ^ 2) / (s_val : ℝ)) * (s_val.choose t : ℝ)) *
            ((s_val - 2 * t : ℕ) : ℝ) := by rw [hcast_sub]; ring
      _ ≤ (((s_val - t).choose t : ℕ) : ℝ) * ((s_val - 2 * t : ℕ) : ℝ) := h2
  have hs_minus : (((t + 1 : ℕ) : ℝ) + ε_s / 2) * (n : ℝ) ≤ (s_val : ℝ) - 4 * (t : ℝ) ^ 2 := by
    have ht_lt : (t : ℝ) ^ 2 ≤ ((t + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast Nat.le_succ t) 2
    have h4t_le : 4 * (t : ℝ) ^ 2 ≤ (ε_s / 2) * (n : ℝ) := by
      have h1 : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      linarith only [ht_lt, hε_n, h1, h2]
    linarith only [h4t_le, hs_lb]
  have hchoose_ge_s : (s_val : ℝ) ≤ (s_val.choose t : ℝ) :=
    by exact_mod_cast (choose_ge_self ht1 (by omega))
  have hchoose_ge_tn : ((t + 1 : ℕ) : ℝ) * (n : ℝ) ≤ (s_val.choose t : ℝ) := by
    have hεn_nn : 0 ≤ ε_s * (n : ℝ) := by positivity
    linarith only [hs_lb, hεn_nn, hchoose_ge_s]
  have hR_le : (R_val : ℝ) ≤ (s_val.choose t : ℝ) := by exact_mod_cast hR_lt.le
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  suffices hmul_t1 :
      (((n * s_val.choose t + R_val : ℕ) : ℝ) + (ε_s / 4) * (n : ℝ) + 1) * ((t + 1 : ℕ) : ℝ) ≤
      (((s_val - t).choose (t + 1) : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) by
    exact le_of_mul_le_mul_right hmul_t1 ht1_pos
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs_minus (Nat.cast_nonneg _)).trans hprod_lb)
  have ht1_ge1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ t + 1 by omega)
  have ht1_le_ε4 : ((t + 1 : ℕ) : ℝ) ≤ (ε_s / 4) * (n : ℝ) := by
    have h2 : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
    linarith only [hε_n, h2]
  have hpart1 : (R_val : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
      (ε_s / 4) * (n : ℝ) * (s_val.choose t : ℝ) := by
    calc
      (R_val : ℝ) * ((t + 1 : ℕ) : ℝ)
        ≤ (s_val.choose t : ℝ) * ((ε_s / 4) * (n : ℝ)) :=
          mul_le_mul hR_le ht1_le_ε4 (by positivity) (Nat.cast_nonneg _)
      _ = (ε_s / 4) * (n : ℝ) * (s_val.choose t : ℝ) := by ring
  have hpart2 : ((ε_s / 4) * (n : ℝ) + 1) * ((t + 1 : ℕ) : ℝ) ≤
      (ε_s / 4) * (n : ℝ) * (s_val.choose t : ℝ) := by
    have h1_le_ε4 : (1 : ℝ) ≤ (ε_s / 4) * (n : ℝ) := ht1_ge1.trans ht1_le_ε4
    have h2t_le_choose : 2 * ((t + 1 : ℕ) : ℝ) ≤ (s_val.choose t : ℝ) := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hmul2 := mul_le_mul_of_nonneg_left hn_ge2 (Nat.cast_nonneg (t + 1))
      linarith only [hmul2, hchoose_ge_tn]
    calc
      ((ε_s / 4) * (n : ℝ) + 1) * ((t + 1 : ℕ) : ℝ)
        ≤ (2 * ((ε_s / 4) * (n : ℝ))) * ((t + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [h1_le_ε4]) (Nat.cast_nonneg _)
      _ = ((ε_s / 4) * (n : ℝ)) * (2 * ((t + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (ε_s / 4) * (n : ℝ) * (s_val.choose t : ℝ) :=
          mul_le_mul_of_nonneg_left h2t_le_choose (by positivity)
  push_cast at hpart1 hpart2 ⊢
  linarith only [hpart1, hpart2]

private lemma thm_flattening_regime_b :
    ∀ (r₀ : ℕ) (L_sum s_vars m : ℕ → ℕ) {ε_s : ℝ} (_hε_s : 0 < ε_s),
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, (L_sum n : ℝ) ≤ (n : ℝ) ^ ε) →
       (∀ n : ℕ, ((3 * ((2 * r₀ + 1 : ℕ) : ℝ) + 1) / 2 + ε_s) * (n : ℝ) ≤ (s_vars n : ℝ) ∧
         s_vars n ≤ m n) →
       let dStar := 2 * r₀ + 1
       let DStar := 3 * dStar
       let t := DStar / 2
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar 3 (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(ε_s / 4) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) 3 (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s) := by
    intro r₀ L_sum s_vars m ε_s hε_s hL_o hs_m_all
    let dStar := 2 * r₀ + 1
    let DStar := 3 * dStar
    let t := DStar / 2
    have ht_eq : t = 3 * r₀ + 1 := by dsimp [t, DStar, dStar]; omega
    have hDt_eq : DStar - t = t + 1 := by dsimp [t, DStar, dStar]; omega
    have ht1 : 1 ≤ t := by omega
    have ht_D : t ≤ DStar := by omega
    have hc_base : (3 * ((2 * r₀ + 1 : ℕ) : ℝ) + 1) / 2 = ((t + 1 : ℕ) : ℝ) := by
      rw [ht_eq]; push_cast; ring
    obtain ⟨c_s, hc_s_def, hc_s⟩ : ∃ c_s : ℝ, c_s = ((t + 1 : ℕ) : ℝ) + ε_s ∧ 0 < c_s :=
      ⟨_, rfl, by positivity⟩
    obtain ⟨n_L, hn_L⟩ := hL_o (1 / 2 : ℝ) (by norm_num)
    obtain ⟨C_R, hC_R_def, hC_R_nn⟩ :
        ∃ C_R : ℝ, C_R = (((dStar + 1) ^ 3 : ℕ) : ℝ) * ((2 ^ t * t.factorial : ℕ) : ℝ) ∧ 0 ≤ C_R :=
      ⟨_, rfl, by positivity⟩
    obtain ⟨N₁, hN₁_ge⟩ : ∃ N₁ : ℕ, (((2 * C_R + 4) / c_s) ^ 2) ≤ (N₁ : ℝ) :=
      ⟨Nat.ceil _, Nat.le_ceil _⟩
    obtain ⟨N₂, hN₂_ge⟩ : ∃ N₂ : ℕ, (4 * (t : ℝ) ^ 2 + ((DStar : ℝ) + (t : ℝ) + 4)) ≤ (N₂ : ℝ) :=
      ⟨Nat.ceil _, Nat.le_ceil _⟩
    obtain ⟨N₃, hN₃_ge⟩ : ∃ N₃ : ℕ, ((16 * ((t + 1 : ℕ) : ℝ) ^ 2 + 8 * ((t + 1 : ℕ) : ℝ)) / ε_s) ≤ (N₃ : ℝ) :=
      ⟨Nat.ceil _, Nat.le_ceil _⟩
    refine ⟨max (max 4 n_L) (max N₁ (max N₂ N₃)), fun n hn => ?_⟩
    have hn4 : 4 ≤ n := (le_max_left 4 n_L).trans ((le_max_left _ _).trans hn)
    have hL_half : (L_sum n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      hn_L n ((le_max_right 4 n_L).trans ((le_max_left _ _).trans hn))
    have hN₁ : N₁ ≤ n := (le_max_left N₁ _).trans ((le_max_right _ _).trans hn)
    have hN₂ : N₂ ≤ n := (le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans ((le_max_right _ _).trans hn))
    have hN₃ : N₃ ≤ n := (le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans ((le_max_right _ _).trans hn))
    obtain ⟨hs_lb0, hs_m⟩ := hs_m_all n
    have hs_lb : c_s * (n : ℝ) ≤ (s_vars n : ℝ) := by
      rw [hc_s_def, ← hc_base]; exact hs_lb0
    have hc_s_ge2 : 2 ≤ c_s := by
      rw [hc_s_def]
      have : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ t + 1 by omega)
      linarith [this, hε_s]
    have hs_ge_n : (n : ℝ) ≤ (s_vars n : ℝ) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ c_s by linarith [hc_s_ge2]) (Nat.cast_nonneg n)
      linarith [this, hs_lb]
    refine ⟨hs_m, ht_D, ?_⟩
    have hs_ge_N₂ : 4 * (t : ℝ) ^ 2 + ((DStar : ℝ) + (t : ℝ) + 4) ≤ (s_vars n : ℝ) :=
      (hN₂_ge.trans (Nat.cast_le.mpr hN₂)).trans hs_ge_n
    have h2r_le_s : 2 * r₀ ≤ s_vars n := by
      have : (DStar : ℝ) ≤ (s_vars n : ℝ) := by linarith [hs_ge_N₂, sq_nonneg (t : ℝ)]
      have hDs : DStar ≤ s_vars n := by exact_mod_cast this
      dsimp [DStar, dStar] at hDs; omega
    have hR_lt : flatteningRankBound (s_vars n) dStar 3 (L_sum n) t < (s_vars n).choose t := by
      have hodd := (thm_flattening n).2.2 (h_mask := 3) (L_sum := L_sum n) (t := t) h2r_le_s
      have hcr : ((s_vars n).choose r₀) ^ 3 ≤ (s_vars n) ^ (t - 1) := by
        calc
          ((s_vars n).choose r₀) ^ 3 ≤ ((s_vars n) ^ r₀) ^ 3 :=
            Nat.pow_le_pow_left (choose_le_pow r₀ (s_vars n)) 3
          _ = (s_vars n) ^ (r₀ * 3) := (pow_mul _ _ _).symm
          _ = (s_vars n) ^ (t - 1) := by congr 1; omega
      have hR_ub_nat : flatteningRankBound (s_vars n) dStar 3 (L_sum n) t ≤
          L_sum n * ((dStar + 1) ^ 3) * (s_vars n) ^ (t - 1) :=
        hodd.trans (Nat.mul_le_mul_left _ hcr)
      have hts_le : t ≤ s_vars n := by
        have : (t : ℝ) ≤ (s_vars n : ℝ) := by linarith [hs_ge_N₂, sq_nonneg (t : ℝ)]
        exact_mod_cast this
      have hchoose_lb_nat := sub_pow_le_choose_mul_fact t (s_vars n) hts_le
      have hsub_half : (s_vars n : ℝ) / 2 ≤ ((s_vars n - t : ℕ) : ℝ) := by
        rw [Nat.cast_sub hts_le]
        have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        nlinarith [hs_ge_N₂]
      have hchoose_lb_r : (s_vars n : ℝ) ^ t ≤
          ((2 ^ t * t.factorial : ℕ) : ℝ) * ((s_vars n).choose t : ℝ) := by
        have h1 : ((s_vars n : ℝ) / 2) ^ t ≤ ((s_vars n - t : ℕ) : ℝ) ^ t :=
          pow_le_pow_left₀ (by positivity) hsub_half t
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)] at h1
        have h2 : (((s_vars n - t) ^ t : ℕ) : ℝ) ≤ (((s_vars n).choose t * t.factorial : ℕ) : ℝ) :=
          by exact_mod_cast hchoose_lb_nat
        push_cast at h2 ⊢
        exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans_eq (by ring)
      have hsqrt_n : (2 * C_R + 4) / c_s ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (((2 * C_R + 4) / c_s) ^ 2) ≤ (n : ℝ) :=
          hN₁_ge.trans (Nat.cast_le.mpr hN₁)
        have hnr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [← hnr] at h1
        have hpos_lhs : 0 ≤ (2 * C_R + 4) / c_s := by positivity
        nlinarith [h1, hpos_lhs, Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (1 / 2 : ℝ)]
      have hs_gt : (2 * C_R + 4) * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (s_vars n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_n
          (by positivity : (0 : ℝ) ≤ c_s * (n : ℝ) ^ (1 / 2 : ℝ))
        have hsimpl : ((2 * C_R + 4) / c_s) * (c_s * (n : ℝ) ^ (1 / 2 : ℝ)) =
            (2 * C_R + 4) * (n : ℝ) ^ (1 / 2 : ℝ) := by field_simp [hc_s.ne']
        have hnn : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hrhs : (n : ℝ) ^ (1 / 2 : ℝ) * (c_s * (n : ℝ) ^ (1 / 2 : ℝ)) = c_s * (n : ℝ) := by
          calc
            (n : ℝ) ^ (1 / 2 : ℝ) * (c_s * (n : ℝ) ^ (1 / 2 : ℝ))
              = c_s * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = c_s * (n : ℝ) := by rw [hnn]
        linarith [hmul, hsimpl, hrhs, hs_lb]
      have hR_r : (flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℝ) + 1 ≤
          ((s_vars n).choose t : ℝ) := by
        have hR_ub_r : (flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℝ) ≤
            (L_sum n : ℝ) * (((dStar + 1) ^ 3 : ℕ) : ℝ) * (s_vars n : ℝ) ^ (t - 1) :=
          by exact_mod_cast hR_ub_nat
        have hst : (s_vars n : ℝ) ^ t = (s_vars n : ℝ) * (s_vars n : ℝ) ^ (t - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
        have hs_pow_ge1 : (1 : ℝ) ≤ (s_vars n : ℝ) ^ (t - 1) :=
          one_le_pow₀ (by linarith [hs_ge_n, show (4 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn4])
        have hden_pos : (0 : ℝ) < ((2 ^ t * t.factorial : ℕ) : ℝ) := by
          have : 0 < 2 ^ t * t.factorial := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos t)
          exact_mod_cast this
        have hmul_den : (((flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℝ) + 1)) *
            ((2 ^ t * t.factorial : ℕ) : ℝ) ≤ (s_vars n : ℝ) ^ t := by
          have hden_le_CR : ((2 ^ t * t.factorial : ℕ) : ℝ) ≤ C_R := by
            rw [hC_R_def]
            have : (1 : ℝ) ≤ (((dStar + 1) ^ 3 : ℕ) : ℝ) :=
              by exact_mod_cast (Nat.one_le_pow 3 (dStar + 1) (by omega))
            exact le_mul_of_one_le_left hden_pos.le this
          have h1 : (flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℝ) *
              ((2 ^ t * t.factorial : ℕ) : ℝ) ≤
              (n : ℝ) ^ (1 / 2 : ℝ) * C_R * (s_vars n : ℝ) ^ (t - 1) := by
            rw [hC_R_def]
            calc
              (flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℝ) *
                  ((2 ^ t * t.factorial : ℕ) : ℝ)
                ≤ ((L_sum n : ℝ) * (((dStar + 1) ^ 3 : ℕ) : ℝ) * (s_vars n : ℝ) ^ (t - 1)) *
                    ((2 ^ t * t.factorial : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hR_ub_r hden_pos.le
              _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) * (((dStar + 1) ^ 3 : ℕ) : ℝ) *
                    (s_vars n : ℝ) ^ (t - 1)) * ((2 ^ t * t.factorial : ℕ) : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ hden_pos.le
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hL_half (by positivity)) (by positivity)
              _ = (n : ℝ) ^ (1 / 2 : ℝ) *
                  ((((dStar + 1) ^ 3 : ℕ) : ℝ) * ((2 ^ t * t.factorial : ℕ) : ℝ)) *
                  (s_vars n : ℝ) ^ (t - 1) := by ring
          have hn12_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
          rw [hst]
          have hCR_le : C_R ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (C_R + 4) * (s_vars n : ℝ) ^ (t - 1) := by
            calc
              C_R = 1 * C_R * 1 := by ring
              _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (C_R + 4) * (s_vars n : ℝ) ^ (t - 1) :=
                mul_le_mul (mul_le_mul hn12_ge1 (by linarith) hC_R_nn (by positivity))
                  hs_pow_ge1 (by norm_num) (by positivity)
          calc
            ((flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℝ) + 1) *
                ((2 ^ t * t.factorial : ℕ) : ℝ)
              ≤ (n : ℝ) ^ (1 / 2 : ℝ) * C_R * (s_vars n : ℝ) ^ (t - 1) + C_R := by linarith
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * C_R * (s_vars n : ℝ) ^ (t - 1) +
                (n : ℝ) ^ (1 / 2 : ℝ) * (C_R + 4) * (s_vars n : ℝ) ^ (t - 1) := by linarith
            _ = ((2 * C_R + 4) * (n : ℝ) ^ (1 / 2 : ℝ)) * (s_vars n : ℝ) ^ (t - 1) := by ring
            _ ≤ (s_vars n : ℝ) * (s_vars n : ℝ) ^ (t - 1) :=
                mul_le_mul_of_nonneg_right hs_gt (by positivity)
        have hcomb := hmul_den.trans hchoose_lb_r
        have hrew : ((2 ^ t * t.factorial : ℕ) : ℝ) * ((s_vars n).choose t : ℝ) =
            ((s_vars n).choose t : ℝ) * ((2 ^ t * t.factorial : ℕ) : ℝ) := mul_comm _ _
        rw [hrew] at hcomb
        exact le_of_mul_le_mul_right hcomb hden_pos
      exact_mod_cast hR_r
    -- Gap `(s_vars n - t).choose (t + 1) ≥ n * (s_vars n).choose t + R_s + (ε_s / 4) * n + 1`:
    have hgap : ((n * (s_vars n).choose t + flatteningRankBound (s_vars n) dStar 3 (L_sum n) t : ℕ) : ℝ) +
        (ε_s / 4) * (n : ℝ) + 1 ≤ (((s_vars n - t).choose (DStar - t) : ℕ) : ℝ) := by
      rw [hDt_eq]
      have h2t_le : 2 * t + 2 ≤ s_vars n := by
        have hr : ((2 * t + 2 : ℕ) : ℝ) ≤ (s_vars n : ℝ) := by
          push_cast
          have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have ht_le_t2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_right ht_ge1 (Nat.cast_nonneg t)
            linarith only [this, show (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 2 by ring]
          have hD_nn : (0 : ℝ) ≤ (DStar : ℝ) := Nat.cast_nonneg DStar
          linarith only [hs_ge_N₂, ht_le_t2, hD_nn]
        exact_mod_cast hr
      have hN₃_r : (16 * ((t + 1 : ℕ) : ℝ) ^ 2 + 8 * ((t + 1 : ℕ) : ℝ)) / ε_s ≤ (n : ℝ) :=
        hN₃_ge.trans (Nat.cast_le.mpr hN₃)
      have hε_n : 16 * ((t + 1 : ℕ) : ℝ) ^ 2 + 8 * ((t + 1 : ℕ) : ℝ) ≤ ε_s * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN₃_r hε_s.le
        rwa [mul_div_cancel₀ _ hε_s.ne'] at this
      have hs_lb_t : (((t + 1 : ℕ) : ℝ) + ε_s) * (n : ℝ) ≤ (s_vars n : ℝ) := by
        rwa [← hc_s_def]
      exact regime_b_gap hε_s hn4 ht1 hs_lb_t h2t_le hε_n hR_lt
    exact flattening_recovery_of_gap hs_m ht_D hR_lt hgap

/-- **Theorem 5.3(2) Asymptotic Key-Recovery Parameter Regimes** (`cryptanalysis.tex:81`,
`intro.tex:47` / Informal Theorem 2(iii)):
Formalizes all three odd-`d*` (`d* = 2 r₀ + 1`) parameter regimes in which partial-derivative
right-kernel projection (`flatteningRecover`) satisfies `R_s(t) < choose(s, t)`, runs in
dimension `choose(s, D* - t) ≤ M(D*, m)`, and recovers *every* secret `s ∈ 𝔽₂^n` with probability
`≥ 1 - 2^{-Ω(n)}` for all sufficiently large `n`. -/
theorem thm_flattening_regimes :
    (∀ (r₀ h_mask : ℕ), 4 ≤ h_mask →
       ∀ (L_sum s_vars m : ℕ → ℕ) {c_s : ℝ}, 0 < c_s →
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, (L_sum n : ℝ) ≤ (n : ℝ) ^ ε) →
       (∀ n : ℕ, c_s * (n : ℝ) ≤ (s_vars n : ℝ) ∧ s_vars n ≤ m n) →
       let dStar := 2 * r₀ + 1
       let DStar := h_mask * dStar
       let t := DStar / 2 - 1
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(1 : ℝ) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) h_mask (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s)) ∧
    (∀ (r₀ h_mask L_sum s_vars m : ℕ → ℕ)
       {c_h1 c_h2 C_D C_L c_s : ℝ},
       0 < c_h1 → c_h1 ≤ c_h2 → 0 < C_D → 0 ≤ C_L → 0 < c_s →
       (∃ n_init : ℕ, ∀ n ≥ n_init,
         c_h1 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (h_mask n : ℝ) ∧
         (h_mask n : ℝ) ≤ c_h2 * Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
         ((h_mask n * (2 * r₀ n + 1) : ℕ) : ℝ) ≤ C_D * Real.logb 2 (n : ℝ) ∧
         (L_sum n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ C_L ∧
         c_s * (n : ℝ) ≤ (s_vars n : ℝ) ∧ s_vars n ≤ m n) →
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         let dStar := 2 * r₀ n + 1
         let DStar := h_mask n * dStar
         let t := DStar / 2 - 1
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(1 : ℝ) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) (h_mask n) (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s)) ∧
    (∀ (r₀ : ℕ) (L_sum s_vars m : ℕ → ℕ) {ε_s : ℝ}, 0 < ε_s →
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, (L_sum n : ℝ) ≤ (n : ℝ) ^ ε) →
       (∀ n : ℕ, ((3 * ((2 * r₀ + 1 : ℕ) : ℝ) + 1) / 2 + ε_s) * (n : ℝ) ≤ (s_vars n : ℝ) ∧
         s_vars n ≤ m n) →
       let dStar := 2 * r₀ + 1
       let DStar := 3 * dStar
       let t := DStar / 2
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar 3 (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(ε_s / 4) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) 3 (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s)) :=
  ⟨fun r₀ h_mask hh L_sum s_vars m {_} hc_s => thm_flattening_regime_a1 r₀ h_mask hh L_sum s_vars m hc_s,
   fun r₀ h_mask L_sum s_vars m {_ _ _ _ _} => thm_flattening_regime_a2 r₀ h_mask L_sum s_vars m,
   fun r₀ L_sum s_vars m {_} hε_s => thm_flattening_regime_b r₀ L_sum s_vars m hε_s⟩

/-! ### 3. Section 5.3: Divided-Power Attack Parameter Regime (`cryptanalysis.tex:122, 136`, `intro.tex:47`) -/

private lemma two_pow_mul_one_sub_inv_pow_le (q N_mon n : ℕ) :
    ((2 : ℝ) ^ N_mon) * ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ (2 ^ q * (N_mon + n))) ≤
      (2 : ℝ) ^ (-(n : ℝ)) := by
  have h1_sub_exp : (1 - (((2 : ℝ) ^ q)⁻¹)) ^ (2 ^ q * (N_mon + n)) ≤
      (2 : ℝ) ^ (-(N_mon + n : ℝ)) := by
    have hx_le : 1 - (((2 : ℝ) ^ q)⁻¹) ≤ Real.exp (-(((2 : ℝ) ^ q)⁻¹)) := by
      linarith [Real.add_one_le_exp (-(((2 : ℝ) ^ q)⁻¹))]
    have hnn : 0 ≤ 1 - (((2 : ℝ) ^ q)⁻¹) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have h2 : (((2 : ℝ) ^ q)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith [h2]
    have hexp_S0 : (Real.exp (-(((2 : ℝ) ^ q)⁻¹))) ^ (2 ^ q * (N_mon + n)) =
        Real.exp (-(N_mon + n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      have h2q_ne : (2 : ℝ) ^ q ≠ 0 := by positivity
      field_simp [h2q_ne]
    have hexp_le_2 : Real.exp (-(N_mon + n : ℝ)) ≤ (2 : ℝ) ^ (-(N_mon + n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        have hle := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [h])
        rwa [Real.log_exp] at hle
      have hsum_nn : 0 ≤ (N_mon : ℝ) + (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlog2_le1 hsum_nn
      linarith [hmul]
    exact ((pow_le_pow_left₀ hnn hx_le _).trans (le_of_eq hexp_S0)).trans hexp_le_2
  calc
    ((2 : ℝ) ^ N_mon) * ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ (2 ^ q * (N_mon + n)))
      ≤ ((2 : ℝ) ^ (N_mon : ℝ)) * (2 : ℝ) ^ (-(N_mon + n : ℝ)) := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left h1_sub_exp (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- **Theorem 5.4(1) Asymptotic Divided-Power Attack Regime** (`cryptanalysis.tex:122, 136`,
`intro.tex:47` / Informal Theorem 2(iii)):
Whenever `1 ≤ dStar n`, `2 ≤ h_mask n`, `1 ≤ L_sum n`,
`L_sum n ≤ min(DStar n / 3, c₀ log₂(m n / DStar n))` (`c₀ > 0`, `DStar n = h_mask n * dStar n`),
`m n ≥ c_m n` (`c_m > 0`), and `DStar n = n^{o(1)}`, for all sufficiently large `n` at
`q n = L_sum n + 1`, `N_mon n = ∑_{k=1}^{min(q n, n)} choose(n, k)`, and
`S₀ n = 2^{q n} (N_mon n + n)`:
1. `(q n) * (DStar n) ≤ m n` and the greedy subset-selection capacity bound
   `2 S₀ choose(q D*, D*) + q D* choose(m, D* - 1) ≤ choose(m, D*)` holds;
2. `divPowerDistinguisher` achieves single-column `DPRMLPN_{n, 1}` distinguishing advantage
   `≥ 1 - 2^{-n}`;
3. Both `N_mon n ≤ M(DStar n, m n)` and `2^{q n * DStar n} ≤ M(DStar n, m n)^{⌈c₀⌉ + 2}`,
   certifying `poly(M(D*, m))` equation count, monomial dimension, and per-equation size. -/
theorem thm_pfaffian_regime
    (dStar h_mask L_sum m : ℕ → ℕ)
    {c₀ c_m : ℝ} (_hc₀ : 0 < c₀) (hc_m : 0 < c_m)
    (hparams : ∀ n, 1 ≤ dStar n ∧ 2 ≤ h_mask n ∧ 1 ≤ L_sum n ∧
      L_sum n ≤ (h_mask n * dStar n) / 3 ∧
      (L_sum n : ℝ) ≤ c₀ * Real.logb 2 ((m n : ℝ) / ((h_mask n * dStar n : ℕ) : ℝ)) ∧
      c_m * (n : ℝ) ≤ (m n : ℝ))
    (hD_o : ∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀,
      ((h_mask n * dStar n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let DStar := h_mask n * dStar n
      let q := L_sum n + 1
      let N_mon := ∑ k ∈ Finset.Icc 1 (min q n), n.choose k
      let S₀ := 2 ^ q * (N_mon + n)
      q * DStar ≤ m n ∧
      2 * S₀ * (q * DStar).choose DStar + q * DStar * (m n).choose (DStar - 1) ≤
        (m n).choose DStar ∧
      N_mon ≤ rmDim DStar (m n) ∧
      2 ^ (q * DStar) ≤ (rmDim DStar (m n)) ^ (Nat.ceil c₀ + 2) ∧
      ∃ K : Fin S₀ → {S : Finset (Fin (m n)) // S.card = q * DStar},
        1 - (2 : ℝ) ^ (-(n : ℝ)) ≤
          FinDist.adv
            (DPRMLPNReal n 1 (fun _ : Fin 1 => m n) (dStar n) (h_mask n) (L_sum n))
            (DPRMLPNUnif n 1 (fun _ : Fin 1 => m n) (dStar n) (h_mask n))
            (divPowerDistinguisher (L_sum := L_sum n) n K).acc := by
  obtain ⟨n_D, hn_D⟩ := hD_o (1 / 12 : ℝ) (by norm_num)
  obtain ⟨N₁, hN₁_ge⟩ : ∃ N₁ : ℕ, ((16 / c_m) ^ (18 : ℕ)) ≤ (N₁ : ℝ) :=
    ⟨Nat.ceil _, Nat.le_ceil _⟩
  obtain ⟨N₂, hN₂_ge⟩ : ∃ N₂ : ℕ, ((8 / c_m) ^ (2 : ℕ)) ≤ (N₂ : ℝ) :=
    ⟨Nat.ceil _, Nat.le_ceil _⟩
  refine ⟨max (max 16 n_D) (max N₁ N₂), fun n hn => ?_⟩
  have hn16 : 16 ≤ n := (le_max_left 16 n_D).trans ((le_max_left _ _).trans hn)
  have hD_12 : ((h_mask n * dStar n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) :=
    hn_D n ((le_max_right 16 n_D).trans ((le_max_left _ _).trans hn))
  have hN₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn)
  have hN₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn)
  obtain ⟨hd, hh, hL1, hL_div3, hL_log, hm_lb⟩ := hparams n
  let DStar := h_mask n * dStar n
  let q := L_sum n + 1
  have hNmon_le_raw : (∑ k ∈ Finset.Icc 1 (min q n), n.choose k) ≤ q * n ^ q := by
    calc
      (∑ k ∈ Finset.Icc 1 (min q n), n.choose k)
        ≤ ∑ _k ∈ Finset.Icc 1 (min q n), n ^ q := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le_q : k ≤ q := (Finset.mem_Icc.mp hk).2.trans (Nat.min_le_left q n)
          exact (choose_le_pow k n).trans (Nat.pow_le_pow_right (by omega) hk_le_q)
      _ = (Finset.Icc 1 (min q n)).card * n ^ q := by simp
      _ ≤ q * n ^ q := by
          rw [Nat.card_Icc]
          exact Nat.mul_le_mul_right _ (by omega)
  dsimp only []
  generalize hN_def : (∑ k ∈ Finset.Icc 1 (min q n), n.choose k) = N_mon at hNmon_le_raw ⊢
  let S₀ := 2 ^ q * (N_mon + n)
  have hNmon_le : N_mon ≤ q * n ^ q := hNmon_le_raw
  have hD_ge3 : 3 ≤ DStar := by dsimp [DStar]; omega
  have hq_le_23D : (q : ℝ) ≤ (2 / 3 : ℝ) * (DStar : ℝ) := by
    have hq_nat : 3 * q ≤ 2 * DStar := by dsimp [q, DStar]; omega
    have hr : (3 : ℝ) * (q : ℝ) ≤ 2 * (DStar : ℝ) := by exact_mod_cast hq_nat
    linarith
  have hq_le_D : q ≤ DStar := by dsimp [q, DStar]; omega
  -- First show `4 * q * DStar ^ 2 + DStar ≤ m n`, hence `q * DStar ≤ m n` and `DStar ≤ m n`:
  have h4qD2_le_m : 4 * q * DStar ^ 2 + DStar ≤ m n := by
    have hD3_le : ((DStar : ℝ) ^ (3 : ℕ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        ((DStar : ℝ) ^ (3 : ℕ)) ≤ ((n : ℝ) ^ (1 / 12 : ℝ)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hD_12 3
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hn_half_ge : 8 / c_m ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (8 / c_m) ^ (2 : ℕ) ≤ (n : ℝ) := hN₂_ge.trans (Nat.cast_le.mpr hN₂)
      have hnr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← hnr] at h1
      nlinarith [h1, show 0 ≤ 8 / c_m by positivity,
        Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (1 / 2 : ℝ)]
    have hn14_le_n12 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    have hpoly_r : ((4 * q * DStar ^ 2 + DStar : ℕ) : ℝ) ≤ (m n : ℝ) := by
      have h1 : ((4 * q * DStar ^ 2 + DStar : ℕ) : ℝ) ≤ 8 * ((DStar : ℝ) ^ (3 : ℕ)) := by
        have hqr : (q : ℝ) ≤ (DStar : ℝ) := by exact_mod_cast hq_le_D
        have hDr : (3 : ℝ) ≤ (DStar : ℝ) := by exact_mod_cast hD_ge3
        push_cast; nlinarith
      calc
        ((4 * q * DStar ^ 2 + DStar : ℕ) : ℝ) ≤ 8 * ((DStar : ℝ) ^ (3 : ℕ)) := h1
        _ ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hD3_le (by norm_num)
        _ ≤ 8 * (n : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hn14_le_n12 (by norm_num)
        _ ≤ (c_m * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have := mul_le_mul_of_nonneg_right hn_half_ge
              (by positivity : (0 : ℝ) ≤ c_m * (n : ℝ) ^ (1 / 2 : ℝ))
            have hs : (8 / c_m) * (c_m * (n : ℝ) ^ (1 / 2 : ℝ)) = 8 * (n : ℝ) ^ (1 / 2 : ℝ) := by
              field_simp [hc_m.ne']
            linarith
        _ = c_m * (n : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
        _ ≤ (m n : ℝ) := hm_lb
    exact_mod_cast hpoly_r
  have hqD_le_m : q * DStar ≤ m n := by
    have h1 : 1 * (q * DStar) ≤ (4 * DStar) * (q * DStar) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (4 * DStar) * (q * DStar) = 4 * q * DStar ^ 2 := by ring
    omega
  have hD_le_m : DStar ≤ m n := by
    have : 1 * DStar ≤ q * DStar := Nat.mul_le_mul_right _ (by dsimp [q]; omega)
    omega
  -- Second term of capacity bound: `2 * (q * DStar * (m n).choose (DStar - 1)) ≤ (m n).choose DStar`:
  have hcap_second : 2 * (q * DStar * (m n).choose (DStar - 1)) ≤ (m n).choose DStar := by
    have hsucc := Nat.choose_succ_right_eq (m n) (DStar - 1)
    have hsub1 : DStar - 1 + 1 = DStar := by omega
    rw [hsub1] at hsucc
    -- `(m n).choose DStar * DStar = (m n).choose (DStar - 1) * (m n - (DStar - 1))`:
    have hmul : 2 * (q * DStar * (m n).choose (DStar - 1)) * DStar ≤
        (m n).choose DStar * DStar := by
      rw [hsucc]
      have : 2 * q * DStar ^ 2 ≤ m n - (DStar - 1) := by
        have h24 : 2 * q * DStar ^ 2 ≤ 4 * q * DStar ^ 2 := by nlinarith
        omega
      calc
        2 * (q * DStar * (m n).choose (DStar - 1)) * DStar
          = (m n).choose (DStar - 1) * (2 * q * DStar ^ 2) := by ring
        _ ≤ (m n).choose (DStar - 1) * (m n - (DStar - 1)) := Nat.mul_le_mul_left _ this
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- First term of capacity bound: `4 * S₀ * (q * DStar).choose DStar ≤ (m n).choose DStar`:
  have hcap_first : 4 * S₀ * (q * DStar).choose DStar ≤ (m n).choose DStar := by
    suffices hr : ((4 * S₀ * (q * DStar).choose DStar : ℕ) : ℝ) ≤ (((m n).choose DStar : ℕ) : ℝ) by
      exact_mod_cast hr
    refine le_trans ?_ (div_pow_le_choose (by omega) hD_le_m)
    -- Bound LHS by `((8 : ℝ) ^ DStar) * (n : ℝ) ^ ((31 / 36 : ℝ) * (DStar : ℝ))` and RHS by `(c_m * (n : ℝ) ^ (11 / 12 : ℝ)) ^ DStar`:
    have hS0_le : (S₀ : ℝ) ≤ 2 * (2 : ℝ) ^ DStar * (DStar : ℝ) * (n : ℝ) ^ (q : ℝ) := by
      have hn_le_nq : n ≤ q * n ^ q := by
        calc
          n = 1 * n ^ 1 := by simp
          _ ≤ q * n ^ q := Nat.mul_le_mul (by dsimp [q]; omega)
              (Nat.pow_le_pow_right (by omega) (by dsimp [q]; omega))
      have hS0_nat : S₀ ≤ 2 * 2 ^ DStar * DStar * n ^ q := by
        dsimp [S₀]
        have h1 : N_mon + n ≤ 2 * DStar * n ^ q := by
          have hqD : q * n ^ q ≤ DStar * n ^ q := Nat.mul_le_mul_right _ hq_le_D
          nlinarith
        calc
          2 ^ q * (N_mon + n) ≤ 2 ^ DStar * (2 * DStar * n ^ q) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hq_le_D) h1
          _ = 2 * 2 ^ DStar * DStar * n ^ q := by ring
      rw [Real.rpow_natCast]
      exact_mod_cast hS0_nat
    have hchoose_qD : (((q * DStar).choose DStar : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ)) := by
      have hnat : (q * DStar).choose DStar ≤ (DStar ^ 2) ^ DStar := by
        calc
          (q * DStar).choose DStar ≤ (q * DStar) ^ DStar := choose_le_pow DStar (q * DStar)
          _ ≤ (DStar * DStar) ^ DStar :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hq_le_D) DStar
          _ = (DStar ^ 2) ^ DStar := by rw [sq]
      calc
        (((q * DStar).choose DStar : ℕ) : ℝ) ≤ (((DStar ^ 2) ^ DStar : ℕ) : ℝ) :=
          by exact_mod_cast hnat
        _ = ((DStar : ℝ) ^ (2 : ℕ)) ^ (DStar : ℕ) := by push_cast; rfl
        _ ≤ (((n : ℝ) ^ (1 / 12 : ℝ)) ^ (2 : ℕ)) ^ (DStar : ℕ) :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_12 2) DStar
        _ = (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 12 : ℝ)) 2, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
    have hlhs_r : ((4 * S₀ * (q * DStar).choose DStar : ℕ) : ℝ) ≤
        ((8 : ℝ) * (n : ℝ) ^ (31 / 36 : ℝ)) ^ DStar := by
      have h8_le : (8 : ℝ) * (2 : ℝ) ^ DStar ≤ (8 : ℝ) ^ DStar := by
        have h3 : 3 ≤ DStar := hD_ge3
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
        rw [hk]
        calc
          (8 : ℝ) * (2 : ℝ) ^ (3 + k) = 64 * (2 : ℝ) ^ k := by rw [pow_add]; ring
          _ ≤ 512 * (8 : ℝ) ^ k :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
              (by positivity) (by positivity)
          _ = (8 : ℝ) ^ (3 + k) := by rw [pow_add]; norm_num
      have hexp_n : (DStar : ℝ) * (n : ℝ) ^ (q : ℝ) * (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ)) ≤
          (n : ℝ) ^ ((31 / 36 : ℝ) * (DStar : ℝ)) := by
        calc
          (DStar : ℝ) * (n : ℝ) ^ (q : ℝ) * (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ))
            ≤ (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ ((2 / 3 : ℝ) * (DStar : ℝ)) *
                (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ)) := by
              have hnq : (n : ℝ) ^ (q : ℝ) ≤ (n : ℝ) ^ ((2 / 3 : ℝ) * (DStar : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hq_le_23D
              have p1 := mul_le_mul hD_12 hnq (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right p1 (by positivity)
          _ = (n : ℝ) ^ ((1 / 12 : ℝ) + (2 / 3 : ℝ) * (DStar : ℝ) + (1 / 6 : ℝ) * (DStar : ℝ)) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          _ ≤ (n : ℝ) ^ ((31 / 36 : ℝ) * (DStar : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
              have : (3 : ℝ) ≤ (DStar : ℝ) := by exact_mod_cast hD_ge3
              linarith
      calc
        ((4 * S₀ * (q * DStar).choose DStar : ℕ) : ℝ)
          = 4 * (S₀ : ℝ) * (((q * DStar).choose DStar : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 4 * (2 * (2 : ℝ) ^ DStar * (DStar : ℝ) * (n : ℝ) ^ (q : ℝ)) *
              (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ)) := by
            have p1 := mul_le_mul_of_nonneg_left hS0_le (by norm_num : (0 : ℝ) ≤ 4)
            exact mul_le_mul p1 hchoose_qD (Nat.cast_nonneg _) (by positivity)
        _ = (8 * (2 : ℝ) ^ DStar) *
              ((DStar : ℝ) * (n : ℝ) ^ (q : ℝ) * (n : ℝ) ^ ((1 / 6 : ℝ) * (DStar : ℝ))) := by ring
        _ ≤ ((8 : ℝ) ^ DStar) * ((n : ℝ) ^ ((31 / 36 : ℝ) * (DStar : ℝ))) :=
            mul_le_mul h8_le hexp_n (by positivity) (by positivity)
        _ = ((8 : ℝ) * (n : ℝ) ^ (31 / 36 : ℝ)) ^ DStar := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (31 / 36 : ℝ)) DStar,
                ← Real.rpow_mul (by positivity)]
    refine hlhs_r.trans ?_
    apply pow_le_pow_left₀ (by positivity)
    -- Show `8 * (n : ℝ) ^ (31 / 36) ≤ (m n : ℝ) / (DStar : ℝ)`:
    have hD_pos : (0 : ℝ) < (DStar : ℝ) := by positivity
    rw [le_div_iff₀ hD_pos]
    have hn18 : 16 / c_m ≤ (n : ℝ) ^ (1 / 18 : ℝ) := by
      have h1 : (16 / c_m) ^ (18 : ℕ) ≤ (n : ℝ) := hN₁_ge.trans (Nat.cast_le.mpr hN₁)
      have hnr : ((n : ℝ) ^ (1 / 18 : ℝ)) ^ (18 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← hnr] at h1
      by_contra hlt
      push Not at hlt
      have hp := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) _) (by decide : 18 ≠ 0)
      linarith
    calc
      8 * (n : ℝ) ^ (31 / 36 : ℝ) * (DStar : ℝ)
        ≤ 8 * (n : ℝ) ^ (31 / 36 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_left hD_12 (by positivity)
      _ = 8 * (n : ℝ) ^ (17 / 18 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
      _ ≤ (c_m * (n : ℝ) ^ (1 / 18 : ℝ)) * (n : ℝ) ^ (17 / 18 : ℝ) := by
          have := mul_le_mul_of_nonneg_right hn18
            (by positivity : (0 : ℝ) ≤ c_m * (n : ℝ) ^ (17 / 18 : ℝ))
          have hs : (16 / c_m) * (c_m * (n : ℝ) ^ (17 / 18 : ℝ)) = 16 * (n : ℝ) ^ (17 / 18 : ℝ) := by
            field_simp [hc_m.ne']
          have hpos17 : (0 : ℝ) ≤ (n : ℝ) ^ (17 / 18 : ℝ) := by positivity
          linarith
      _ = c_m * (n : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
      _ ≤ (m n : ℝ) := hm_lb
  have hcap_tot : 2 * S₀ * (q * DStar).choose DStar + q * DStar * (m n).choose (DStar - 1) ≤
      (m n).choose DStar := by
    have h2mul : 2 * (2 * S₀ * (q * DStar).choose DStar + q * DStar * (m n).choose (DStar - 1)) ≤
        2 * (m n).choose DStar := by
      calc
        2 * (2 * S₀ * (q * DStar).choose DStar + q * DStar * (m n).choose (DStar - 1))
          = 4 * S₀ * (q * DStar).choose DStar + 2 * (q * DStar * (m n).choose (DStar - 1)) := by ring
        _ ≤ (m n).choose DStar + (m n).choose DStar := Nat.add_le_add hcap_first hcap_second
        _ = 2 * (m n).choose DStar := by ring
    exact Nat.le_of_mul_le_mul_left h2mul (by decide)
  have hchoose_le_M : (m n).choose DStar ≤ rmDim DStar (m n) :=
    choose_le_rmDim le_rfl le_rfl
  have hNmon_le_M : N_mon ≤ rmDim DStar (m n) := by
    have h1 : N_mon ≤ S₀ := by
      dsimp [S₀]
      calc N_mon ≤ N_mon + n := Nat.le_add_right _ _
        _ = 1 * (N_mon + n) := (one_mul _).symm
        _ ≤ 2 ^ q * (N_mon + n) := Nat.mul_le_mul_right _ (Nat.one_le_pow q 2 (by decide))
    have h2 : 1 ≤ (q * DStar).choose DStar :=
      Nat.choose_pos (Nat.le_mul_of_pos_left _ (by dsimp [q]; omega))
    have h3 : S₀ ≤ 4 * S₀ * (q * DStar).choose DStar := by
      calc S₀ = S₀ * 1 := (mul_one _).symm
        _ ≤ (4 * S₀) * (q * DStar).choose DStar := Nat.mul_le_mul (by omega) h2
    exact (h1.trans (h3.trans hcap_first)).trans hchoose_le_M
  have h2qD_le_M : 2 ^ (q * DStar) ≤ (rmDim DStar (m n)) ^ (Nat.ceil c₀ + 2) := by
    -- From `q = L_sum n + 1 ≤ c₀ * log₂(m / D*) + 1` and `m / D* ≥ 4` (since `4 * q * D*^2 + D* ≤ m`):
    have hm_div_D_ge2 : (2 : ℝ) ≤ (m n : ℝ) / (DStar : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (DStar : ℝ))]
      have h2D : 2 * DStar ≤ m n := by
        have : 2 * DStar ≤ 4 * (1 * DStar) * DStar := by
          have : 1 ≤ DStar := by omega
          nlinarith [this]
        have : 1 * DStar ≤ q * DStar := Nat.mul_le_mul_right _ (by dsimp [q]; omega)
        have hq2 : 2 * DStar ≤ 4 * q * DStar ^ 2 := by
          calc 2 * DStar = 2 * 1 * 1 * DStar := by ring
            _ ≤ 4 * q * DStar * DStar :=
                Nat.mul_le_mul_right DStar
                  (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (by dsimp [q]; omega)) (by omega))
            _ = 4 * q * DStar ^ 2 := by ring
        omega
      exact_mod_cast h2D
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((m n : ℝ) / (DStar : ℝ)) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 ((m n : ℝ) / (DStar : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm_div_D_ge2
    have hq_log : (q : ℝ) ≤ ((Nat.ceil c₀ + 2 : ℕ) : ℝ) * Real.logb 2 ((m n : ℝ) / (DStar : ℝ)) := by
      have hc_ceil : c₀ ≤ (Nat.ceil c₀ : ℝ) := Nat.le_ceil c₀
      have h1 : (L_sum n : ℝ) ≤ (Nat.ceil c₀ : ℝ) * Real.logb 2 ((m n : ℝ) / (DStar : ℝ)) :=
        hL_log.trans (mul_le_mul_of_nonneg_right hc_ceil (by linarith [hlog_ge1]))
      dsimp [q]; push_cast
      linarith [h1, hlog_ge1]
    have h2qD_r : ((2 ^ (q * DStar) : ℕ) : ℝ) ≤ (((rmDim DStar (m n)) ^ (Nat.ceil c₀ + 2) : ℕ) : ℝ) := by
      calc
        ((2 ^ (q * DStar) : ℕ) : ℝ) = (2 : ℝ) ^ ((q : ℝ) * (DStar : ℝ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul]
        _ ≤ (2 : ℝ) ^ ((((Nat.ceil c₀ + 2 : ℕ) : ℝ) * Real.logb 2 ((m n : ℝ) / (DStar : ℝ))) * (DStar : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hq_log (Nat.cast_nonneg _))
        _ = ((((2 : ℝ) ^ Real.logb 2 ((m n : ℝ) / (DStar : ℝ))) ^ DStar)) ^ (Nat.ceil c₀ + 2) := by
          rw [← Real.rpow_natCast _ DStar, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast _ (Nat.ceil c₀ + 2), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        _ = (((m n : ℝ) / (DStar : ℝ)) ^ DStar) ^ (Nat.ceil c₀ + 2) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith [hm_div_D_ge2])]
        _ ≤ ((rmDim DStar (m n) : ℝ)) ^ (Nat.ceil c₀ + 2) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          exact (div_pow_le_choose (by omega) hD_le_m).trans (by exact_mod_cast hchoose_le_M)
        _ = (((rmDim DStar (m n)) ^ (Nat.ceil c₀ + 2) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast h2qD_r
  -- Apply `thm_pfaffian_lpn` to get `K` and advantage `≥ 1 - 2^{-n}`:
  obtain ⟨K, hK_adv⟩ := ((thm_pfaffian_lpn hd hh hL1 hD_le_m).2.2.2.1 n).2.2 S₀ hqD_le_m hcap_tot
  change 1 - ((2 : ℝ) ^ (∑ k ∈ Finset.Icc 1 (min q n), n.choose k)) *
      ((1 - (((2 : ℝ) ^ q)⁻¹)) ^ S₀) ≤ _ at hK_adv
  rw [hN_def] at hK_adv
  refine ⟨hqD_le_m, hcap_tot, hNmon_le_M, h2qD_le_M, K, ?_⟩
  exact (sub_le_sub_left (two_pow_mul_one_sub_inv_pow_le q N_mon n) 1).trans hK_adv


end RMCompactHE
