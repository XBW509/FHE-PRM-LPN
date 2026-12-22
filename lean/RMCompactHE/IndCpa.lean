/-
  RMCompactHE/IndCpa.lean
  Section 7.1–7.2 (Brakerski's Barrier, IND-CPA Security, and Key-Cascade Properties):
  - `glProb` (`c_GL(n₀) = ∏_{i=1}^{n₀} (1 - 2^{-i}) > 0.288 > 1/4`), exact `GL_{n₀}(𝔽₂)`
    density (`prob_isUnit_det_unif`), and Applebaum–Cash–Peikert–Sahai primal normal-form
    `DLPN` reduction (`acps_normal_form_dlpn`).
  - Theorem 7.4 (`thm_ind_cpa`, `thm:ind-cpa`):
    Straight-line black-box IND-CPA reductions (valid against quantum adversaries) for
    `SchemeLevel` / `SchemeLevelTwoB`, `SchemeLHE`, `SchemeFHE` (under `CircPRM1`), and
    `SchemeBoot` (under `CircPRM2`) under any `EncodingConfig`.
  - Remark 7.1 (`rem_brakerski`, `rem:brakerski`):
    Non-affinity of `decWithKey` over `𝔽₂` for `n ≥ 3`, and reduction from weak learning of
    encrypted bits to IND-CPA distinguishing (and hence to `DPRMLPN` / `DLPN`).
  - Proposition 7.5 (`prop_key_cascade`, `prop:key-cascade`):
    (1) Restriction to zero ciphertext `x_ct = 0` yields pure single-table `DPRMLPN` / `SPRMLPN`
        instances on the `r_op` randomness variables;
    (2) Input-key recovery of all `n²` bits of `S_in` from `K_ref : S_in → S_out` and one leaked
        column `s_{out, j₀}` using `q_rec ≤ 2^{d* + 1} - 1` low-weight routing queries under both
        binary Vandermonde and two-block one-hot index encodings.
-/
import RMCompactHE.Correctness

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

open scoped Classical

/-! ## Section 7.2a: Straight-Line Randomized Reduction Combinators -/

private lemma prob_pure_eq {α : Type*} (a : α) (P : α → Prop) :
    (FinDist.pure a).prob P = if P a then 1 else 0 := by
  unfold FinDist.prob
  rw [FinDist.expect_pure]

private lemma finDist_pure_bind_ic {α β : Type*} (a : α) (f : α → FinDist β) :
    (FinDist.pure a).bind f = f a := by
  ext b
  rw [FinDist.pmf_bind, FinDist.expect_pure]

private lemma finDist_bind_pure_ic {α : Type*} (d : FinDist α) :
    d.bind FinDist.pure = d := by
  ext a
  rw [FinDist.pmf_bind]
  have h1 : (fun x => (FinDist.pure x).pmf a) = (fun x => if x = a then (1 : ℝ) else 0) := by
    ext x
    rw [← FinDist.prob_eq_pmf, prob_pure_eq]
  rw [h1]
  have h2 : d.expect (fun x => if x = a then (1 : ℝ) else 0) = d.prob (fun x => x = a) := by
    unfold FinDist.prob
    refine FinDist.expect_congr d fun x _ => by by_cases h : x = a <;> simp [h]
  rw [h2, FinDist.prob_eq_pmf]

private lemma finDist_pure_map_ic {α β : Type*} (a : α) (g : α → β) :
    (FinDist.pure a).map g = FinDist.pure (g a) := by
  ext b
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, prob_pure_eq, prob_pure_eq]

private lemma finDist_map_eq_bind_pure_ic {α β : Type*} (d : FinDist α) (g : α → β) :
    d.map g = d.bind (fun a => FinDist.pure (g a)) := by
  ext b
  rw [FinDist.pmf_bind, ← FinDist.prob_eq_pmf, FinDist.prob_map]
  unfold FinDist.prob
  refine FinDist.expect_congr d fun a _ => ?_
  rw [← FinDist.prob_eq_pmf, prob_pure_eq]

private lemma finDist_map_comp_ic {X Y Z : Type*} (d : FinDist X) (f : X → Y) (g : Y → Z) :
    d.map (g ∘ f) = (d.map f).map g := by
  ext z
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_map, FinDist.prob_map]
  rfl

private lemma finDist_bind_assoc_ic {α β γ : Type*} (d : FinDist α) (f : α → FinDist β)
    (g : β → FinDist γ) :
    (d.bind f).bind g = d.bind (fun a => (f a).bind g) := by
  ext c
  simp only [FinDist.pmf_bind, FinDist.expect_bind]

private lemma finDist_map_bind_ic {α β γ : Type*} (d : FinDist α) (f : α → β)
    (g : β → FinDist γ) :
    (d.map f).bind g = d.bind (fun a => g (f a)) := by
  ext c
  simp only [FinDist.pmf_bind, FinDist.expect_map]

private lemma finDist_bind_map_ic {α β γ : Type*} (d : FinDist α) (f : α → FinDist β)
    (g : β → γ) :
    (d.bind f).map g = d.bind (fun a => (f a).map g) := by
  ext c
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_bind, FinDist.prob_bind]
  refine FinDist.expect_congr d fun a _ => ?_
  rw [FinDist.prob_map]

private lemma finDist_bind_comm_ic {α β γ : Type*} (d₁ : FinDist α) (d₂ : FinDist β)
    (f : α → β → FinDist γ) :
    (d₁.bind fun a => d₂.bind fun b => f a b) =
    (d₂.bind fun b => d₁.bind fun a => f a b) := by
  ext c
  simp only [FinDist.pmf_bind]
  unfold FinDist.expect Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma finDist_bind_const_ic {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) :
    d₁.bind (fun _ => d₂) = d₂ := by
  ext b
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  unfold FinDist.prob
  rw [FinDist.expect_bind, FinDist.expect_const]

private lemma finDist_prod_eq_bind {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) :
    d₁.prod d₂ = d₁.bind (fun a => d₂.map (fun b => (a, b))) := by
  ext ⟨a, b⟩
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  unfold FinDist.prob
  rw [FinDist.expect_prod, FinDist.expect_bind]
  refine FinDist.expect_congr d₁ fun x _ => ?_
  rw [FinDist.expect_map]

private lemma finDist_unifType_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    FinDist.unifType (α × β) = (FinDist.unifType α).prod (FinDist.unifType β) := by
  ext ⟨a, b⟩
  rw [pmf_prod_eq, FinDist.pmf_unifType, FinDist.pmf_unifType, FinDist.pmf_unifType,
    Fintype.card_prod, Nat.cast_mul, mul_inv]

/-- Pull a distinguisher `D : Distinguisher β` back along a straight-line randomized reduction
`R : α → FinDist β` with additive simulation overhead `T_ovhd`. Because `R` runs `D` once without
rewinding, this models black-box straight-line reductions valid against quantum adversaries. -/
abbrev pullDistinguisher := @pullDistinguisherPrelim

lemma adv_bind_eq_pullDistinguisher {α β : Type*} (d₀ d₁ : FinDist α)
    (R : α → FinDist β) (D : FinDist.Distinguisher β) (T_ovhd : ℕ) :
    FinDist.adv (d₀.bind R) (d₁.bind R) D.acc =
      FinDist.adv d₀ d₁ (pullDistinguisher D R T_ovhd).acc := by
  unfold FinDist.adv pullDistinguisher pullDistinguisherPrelim
  simp only [FinDist.expect_bind]

lemma adv_map_eq_pullDistinguisher {α β : Type*} (d₀ d₁ : FinDist α)
    (f : α → β) (D : FinDist.Distinguisher β) (T_ovhd : ℕ) :
    FinDist.adv (d₀.map f) (d₁.map f) D.acc =
      FinDist.adv d₀ d₁ (pullDistinguisher D (fun x => FinDist.pure (f x)) T_ovhd).acc := by
  unfold FinDist.adv pullDistinguisher pullDistinguisherPrelim
  simp only [FinDist.expect_map, FinDist.expect_pure]

/-! ## Section 7.2b: `GL_{n₀}(𝔽₂)` Density `c_GL(n₀) > 0.288 > 1/4` and ACPS Normal-Form `DLPN` -/

/-- Exact invertible-matrix density `c_GL(n₀) = ∏_{i=1}^{n₀} (1 - 2^{-i})` over `𝔽₂^{n₀ × n₀}`
(`Theorem 7.4`, `security.tex`). -/
def glProb (n₀ : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n₀, (1 - (1 / 2 : ℝ) ^ (i + 1))

lemma glProb_eq_fin_prod (n₀ : ℕ) :
    glProb n₀ = ∏ i : Fin n₀, (1 - (2 : ℝ) ^ (-((i.1 + 1 : ℕ) : ℝ))) := by
  unfold glProb
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- Lower bound `c_GL(n₀) > 0.288` (and hence `c_GL(n₀) > 1/4` and `0 < c_GL(n₀) ≤ 1`)
for every dimension `n₀ : ℕ` (`Theorem 7.4`, `security.tex`). -/
theorem glProb_gt_0288 (n₀ : ℕ) : (288 / 1000 : ℝ) < glProb n₀ ∧ glProb n₀ ≤ 1 := by
  have hterm_bnds : ∀ k : ℕ, 0 < 1 - (1 / 2 : ℝ) ^ (k + 1) ∧ 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
    intro k
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    exact ⟨by linarith, by linarith⟩
  have hle1 : glProb n₀ ≤ 1 := by
    unfold glProb
    exact Finset.prod_le_one (fun k _ => (hterm_bnds k).1.le) (fun k _ => (hterm_bnds k).2)
  refine ⟨?_, hle1⟩
  by_cases h7 : n₀ < 7
  · interval_cases n₀ <;>
      simp only [glProb, Finset.range_zero, Finset.prod_range_succ, Finset.prod_empty] <;>
      norm_num
  · have hge7 : 7 ≤ n₀ := Nat.le_of_not_lt h7
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge7
    -- Induction on `d`: `glProb (7 + d) ≥ glProb 7 * (1 - (1/2)^7 + (1/2)^(7 + d))`
    have htail : ∀ m : ℕ,
        glProb 7 * (1 - (1 / 2 : ℝ) ^ 7 + (1 / 2 : ℝ) ^ (7 + m)) ≤ glProb (7 + m) := by
      intro m
      induction m with
      | zero =>
          simp only [Nat.add_zero]
          linarith
      | succ m ih =>
          have hstep : glProb (7 + (m + 1)) =
              glProb (7 + m) * (1 - (1 / 2 : ℝ) ^ (7 + m + 1)) := by
            unfold glProb
            rw [show 7 + (m + 1) = (7 + m) + 1 by omega, Finset.prod_range_succ]
          rw [hstep]
          have hfac_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ (7 + m + 1) := (hterm_bnds (7 + m)).1.le
          have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
          refine le_trans ?_ hmul
          have hg7_pos : 0 < glProb 7 := by
            simp only [glProb, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
            norm_num
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hg7_pos.le
          have hhalf : (1 / 2 : ℝ) ^ (7 + (m + 1)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 + m) := by
            rw [show 7 + (m + 1) = (7 + m) + 1 by omega, pow_succ']
          have h7_ge : (1 / 2 : ℝ) ^ (7 + m) ≤ (1 / 2 : ℝ) ^ 7 := by
            rw [pow_add]
            have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            nlinarith
          have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 + m + 1) := by positivity
          have hprod_nn :
              0 ≤ ((1 / 2 : ℝ) ^ 7 - (1 / 2 : ℝ) ^ (7 + m)) * (1 / 2 : ℝ) ^ (7 + m + 1) :=
            mul_nonneg (by linarith) hpow_nn
          have hpow_eq : (1 / 2 : ℝ) ^ (7 + m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (7 + m) := by
            rw [pow_succ']
          nlinarith
    have hg7_val : glProb 7 = (78129765 : ℝ) / 268435456 := by
      simp only [glProb, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
      norm_num
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (7 + d) := by positivity
    have h1 := htail d
    rw [hg7_val] at h1
    linarith

lemma glProb_gt_quarter (n₀ : ℕ) : (1 / 4 : ℝ) < glProb n₀ := by
  linarith [(glProb_gt_0288 n₀).1]

/-- Finite-set `𝔽₂`-linear span of `k` row vectors in `𝔽₂^{n₀}`. -/
private def rowSpanFinset {n₀ k : ℕ} (R : Fin k → (Fin n₀ → F2)) : Finset (Fin n₀ → F2) :=
  (Finset.univ : Finset (Fin k → F2)).image (fun c => ∑ i : Fin k, (c i) • R i)

/-- `𝔽₂`-linear independence of `k` row vectors, characterized by injectivity of `c ↦ ∑ i, c_i R_i`. -/
private def rowsLinIndep {n₀ k : ℕ} (R : Fin k → (Fin n₀ → F2)) : Prop :=
  Function.Injective (fun c : Fin k → F2 => ∑ i : Fin k, (c i) • R i)

private lemma rowsLinIndep_snoc_iff {n₀ k : ℕ} (R : Fin k → (Fin n₀ → F2)) (v : Fin n₀ → F2) :
    rowsLinIndep (Fin.snoc (α := fun _ => Fin n₀ → F2) R v) ↔
      rowsLinIndep R ∧ v ∉ rowSpanFinset R := by
  let R' : Fin (k + 1) → (Fin n₀ → F2) := Fin.snoc (α := fun _ => Fin n₀ → F2) R v
  change rowsLinIndep R' ↔ _
  constructor
  · intro hInj
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ hEq
      let d₁ : Fin (k + 1) → F2 := Fin.snoc (α := fun _ => F2) c₁ 0
      let d₂ : Fin (k + 1) → F2 := Fin.snoc (α := fun _ => F2) c₂ 0
      have hsnoc : (∑ j : Fin (k + 1), (d₁ j) • R' j) = (∑ j : Fin (k + 1), (d₂ j) • R' j) := by
        dsimp [d₁, d₂, R']
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
        exact hEq
      have hc := hInj hsnoc
      ext i
      have hi := congrFun hc i.castSucc
      simpa [d₁, d₂] using hi
    · intro hv
      obtain ⟨c, _, hcv⟩ := Finset.mem_image.mp hv
      let d₁ : Fin (k + 1) → F2 := Fin.snoc (α := fun _ => F2) c 0
      let d₂ : Fin (k + 1) → F2 := Fin.snoc (α := fun _ => F2) 0 1
      have hsum_eq :
          (∑ j : Fin (k + 1), (d₁ j) • R' j) =
          (∑ j : Fin (k + 1), (d₂ j) • R' j) := by
        dsimp [d₁, d₂, R']
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp [hcv]
      have hd := congrFun (hInj hsum_eq) (Fin.last k)
      simp [d₁, d₂] at hd
  · rintro ⟨hR, hvNot⟩ d₁ d₂ hEq
    change (∑ j : Fin (k + 1), (d₁ j) • R' j) = (∑ j : Fin (k + 1), (d₂ j) • R' j) at hEq
    dsimp [R'] at hEq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hEq
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hEq
    have hlast_eq : d₁ (Fin.last k) = d₂ (Fin.last k) := by
      by_contra hne
      let cDiff : Fin k → F2 := fun i => d₁ i.castSucc + d₂ i.castSucc
      have hv_eq : v = ∑ i : Fin k, (cDiff i) • R i := by
        ext r
        have hr := congrFun hEq r
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cDiff] at hr ⊢
        have hsum_add :
            (∑ i : Fin k, (d₁ i.castSucc + d₂ i.castSucc) * R i r) =
            (∑ i : Fin k, d₁ i.castSucc * R i r) + (∑ i : Fin k, d₂ i.castSucc * R i r) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_add]
        rcases f2_eq_zero_or_one (d₁ (Fin.last k)) with h1 | h1 <;>
          rcases f2_eq_zero_or_one (d₂ (Fin.last k)) with h2 | h2
        · exact (hne (h1.trans h2.symm)).elim
        · rw [h1, h2, zero_mul, one_mul, add_zero] at hr
          calc
            v r = (∑ i, d₂ i.castSucc * R i r + ∑ i, d₂ i.castSucc * R i r) + v r := by
              rw [f2_add_self, zero_add]
            _ = ∑ i, d₂ i.castSucc * R i r + (∑ i, d₂ i.castSucc * R i r + v r) := by ring
            _ = ∑ i, d₂ i.castSucc * R i r + ∑ i, d₁ i.castSucc * R i r := by rw [← hr]
            _ = ∑ i, d₁ i.castSucc * R i r + ∑ i, d₂ i.castSucc * R i r := add_comm _ _
        · rw [h1, h2, one_mul, zero_mul, add_zero] at hr
          calc
            v r = (∑ i, d₁ i.castSucc * R i r + ∑ i, d₁ i.castSucc * R i r) + v r := by
              rw [f2_add_self, zero_add]
            _ = ∑ i, d₁ i.castSucc * R i r + (∑ i, d₁ i.castSucc * R i r + v r) := by ring
            _ = ∑ i, d₁ i.castSucc * R i r + ∑ i, d₂ i.castSucc * R i r := by rw [hr]
        · exact (hne (h1.trans h2.symm)).elim
      exact hvNot (Finset.mem_image.mpr ⟨cDiff, Finset.mem_univ _, hv_eq.symm⟩)
    have hcancel :
        (∑ i : Fin k, (d₁ i.castSucc) • R i) = (∑ i : Fin k, (d₂ i.castSucc) • R i) := by
      rw [hlast_eq] at hEq
      exact add_right_cancel hEq
    have hc_eq := hR hcancel
    ext j
    refine Fin.lastCases hlast_eq (fun i => congrFun hc_eq i) j

private lemma card_rowsLinIndep (n₀ : ℕ) :
    ∀ (k : ℕ), k ≤ n₀ →
      ((Finset.univ : Finset (Fin k → (Fin n₀ → F2))).filter rowsLinIndep).card =
        ∏ i ∈ Finset.range k, (2 ^ n₀ - 2 ^ i)
  | 0, _ => by
      have h0 : ∀ R : Fin 0 → (Fin n₀ → F2), rowsLinIndep R := by
        intro R c₁ c₂ _
        ext i; exact Fin.elim0 i
      have hfilt :
          (Finset.univ : Finset (Fin 0 → (Fin n₀ → F2))).filter rowsLinIndep = Finset.univ := by
        ext R; simp [h0 R]
      rw [hfilt, Finset.card_univ, Finset.range_zero, Finset.prod_empty]
      simp
  | k + 1, hk => by
      let V := Fin n₀ → F2
      have hcardV : Fintype.card V = 2 ^ n₀ := by
        dsimp [V]; rw [Fintype.card_pi]; simp [F2]
      let eSnoc : ((Fin k → V) × V) ≃ (Fin (k + 1) → V) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun R => (fun i => R i.castSucc, R (Fin.last k))
          left_inv := fun ⟨R₀, v⟩ => by
            refine Prod.ext ?_ ?_
            · ext i; simp
            · simp
          right_inv := fun R => by
            ext j; refine Fin.lastCases (by simp) (fun i => by simp) j }
      let S_prev := (Finset.univ : Finset (Fin k → V)).filter rowsLinIndep
      let Pairs : Finset ((Fin k → V) × V) :=
        S_prev.biUnion (fun R₀ => (Finset.univ \ rowSpanFinset R₀).map
          ⟨fun v => (R₀, v), fun _ _ h => (Prod.mk.inj h).2⟩)
      have hbij_card :
          ((Finset.univ : Finset (Fin (k + 1) → V)).filter rowsLinIndep).card = Pairs.card := by
        refine Finset.card_bij (fun R _ => eSnoc.symm R)
          (fun R hR => by
            have hli := (Finset.mem_filter.mp hR).2
            have heq : Fin.snoc (eSnoc.symm R).1 (eSnoc.symm R).2 = R := eSnoc.apply_symm_apply R
            rw [← heq, rowsLinIndep_snoc_iff] at hli
            refine Finset.mem_biUnion.mpr ⟨(eSnoc.symm R).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli.1⟩, ?_⟩
            refine Finset.mem_map.mpr ⟨(eSnoc.symm R).2,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hli.2⟩, rfl⟩)
          (fun _ _ _ _ h => eSnoc.symm.injective h)
          (fun p hp => by
            obtain ⟨R₀, hR₀, hpMap⟩ := Finset.mem_biUnion.mp hp
            obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hpMap
            refine ⟨eSnoc (R₀, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              eSnoc.symm_apply_apply (R₀, v)⟩
            dsimp [eSnoc]
            rw [rowsLinIndep_snoc_iff]
            exact ⟨(Finset.mem_filter.mp hR₀).2, (Finset.mem_sdiff.mp hv).2⟩)
      rw [hbij_card]
      have hdisj :
          (S_prev : Set (Fin k → V)).PairwiseDisjoint
            (fun R₀ => (Finset.univ \ rowSpanFinset R₀).map
              ⟨fun v => (R₀, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        intro R₁ _ R₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp hp₁
        obtain ⟨v₂, _, hEq⟩ := Finset.mem_map.mp hp₂
        exact hne (Prod.mk.inj hEq).1.symm
      dsimp [Pairs]
      rw [Finset.card_biUnion hdisj]
      have hfiber : ∀ R₀ ∈ S_prev,
          ((Finset.univ \ rowSpanFinset R₀).map
            ⟨fun v => (R₀, v), fun _ _ h => (Prod.mk.inj h).2⟩).card =
          2 ^ n₀ - 2 ^ k := by
        intro R₀ hR₀
        have hli := (Finset.mem_filter.mp hR₀).2
        rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, hcardV]
        have hspan_card : (rowSpanFinset R₀).card = 2 ^ k := by
          unfold rowSpanFinset
          rw [Finset.card_image_of_injective _ hli, Finset.card_univ, Fintype.card_pi]
          simp [F2]
        rw [hspan_card]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
        card_rowsLinIndep n₀ k (le_of_lt hk), Finset.prod_range_succ]

private lemma isUnit_det_iff_rowsLinIndep {n₀ : ℕ} (A₁ : Matrix (Fin n₀) (Fin n₀) F2) :
    IsUnit A₁.det ↔ rowsLinIndep (fun i j => A₁ i j) := by
  have hsum_eq_mv : ∀ c : Fin n₀ → F2,
      (∑ i : Fin n₀, (c i) • (fun j => A₁ i j)) = A₁.transpose.mulVec c := by
    intro c; ext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  constructor
  · intro hU c₁ c₂ hEq
    change (∑ i : Fin n₀, (c₁ i) • (fun j => A₁ i j)) =
      (∑ i : Fin n₀, (c₂ i) • (fun j => A₁ i j)) at hEq
    rw [hsum_eq_mv, hsum_eq_mv] at hEq
    have hinv : A₁⁻¹.transpose * A₁.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A₁ hU, Matrix.transpose_one]
    have h1 := congrArg (A₁⁻¹.transpose.mulVec) hEq
    simpa [Matrix.mulVec_mulVec, hinv] using h1
  · intro hli
    have hInj : Function.Injective (fun c : Fin n₀ → F2 => A₁.transpose.mulVec c) := by
      intro c₁ c₂ hEq
      apply hli
      change (∑ i : Fin n₀, (c₁ i) • (fun j => A₁ i j)) =
        (∑ i : Fin n₀, (c₂ i) • (fun j => A₁ i j))
      rwa [hsum_eq_mv, hsum_eq_mv]
    have hBij : Function.Bijective (fun c : Fin n₀ → F2 => A₁.transpose.mulVec c) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj, rfl⟩
    let g := (Equiv.ofBijective _ hBij).symm
    have hg : ∀ v : Fin n₀ → F2, A₁.transpose.mulVec (g v) = v :=
      (Equiv.ofBijective _ hBij).apply_symm_apply
    let B : Matrix (Fin n₀) (Fin n₀) F2 := fun i j => g (Pi.single i 1) j
    have hBA : B * A₁ = 1 := by
      ext i r
      change (∑ j : Fin n₀, g (Pi.single i 1) j * A₁ j r) = (1 : Matrix (Fin n₀) (Fin n₀) F2) i r
      have hmv : (∑ j : Fin n₀, g (Pi.single i 1) j * A₁ j r) =
          (A₁.transpose.mulVec (g (Pi.single i 1))) r := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hmv, hg (Pi.single i 1)]
      by_cases hir : i = r
      · subst hir; simp
      · rw [Pi.single_eq_of_ne (Ne.symm hir), Matrix.one_apply_ne hir]
    have hdet1 : B.det * A₁.det = 1 := by
      rw [← Matrix.det_mul, hBA, Matrix.det_one]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, mul_zero] at hdet1
    exact f2_one_ne_zero hdet1.symm

/-- Exact uniform probability `Pr_{A₁ ← Unif(𝔽₂^{n₀ × n₀})}[IsUnit A₁.det] = glProb n₀`. -/
theorem prob_isUnit_det_unif (n₀ : ℕ) :
    (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).prob (fun A₁ => IsUnit A₁.det) =
      glProb n₀ := by
  rw [FinDist.prob_fintype]
  simp only [FinDist.pmf_unifType, Finset.sum_const, nsmul_eq_mul]
  have hfilt_eq :
      ((Finset.univ : Finset (Matrix (Fin n₀) (Fin n₀) F2)).filter (fun A₁ => IsUnit A₁.det)).card =
      ∏ i ∈ Finset.range n₀, (2 ^ n₀ - 2 ^ i) := by
    let eM : Matrix (Fin n₀) (Fin n₀) F2 ≃ (Fin n₀ → Fin n₀ → F2) :=
      { toFun := fun M i j => M i j
        invFun := fun R => Matrix.of R
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hbij :
        ((Finset.univ : Finset (Matrix (Fin n₀) (Fin n₀) F2)).filter (fun A₁ => IsUnit A₁.det)).card =
        ((Finset.univ : Finset (Fin n₀ → Fin n₀ → F2)).filter rowsLinIndep).card := by
      refine Finset.card_bij (fun A₁ _ => eM A₁)
        (fun A₁ hA₁ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isUnit_det_iff_rowsLinIndep A₁).mp (Finset.mem_filter.mp hA₁).2⟩)
        (fun _ _ _ _ h => eM.injective h)
        (fun R hR => ⟨eM.symm R, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (isUnit_det_iff_rowsLinIndep (eM.symm R)).mpr (Finset.mem_filter.mp hR).2⟩,
          eM.apply_symm_apply R⟩)
    rw [hbij]
    exact card_rowsLinIndep n₀ n₀ le_rfl
  have hcardM : (Fintype.card (Matrix (Fin n₀) (Fin n₀) F2) : ℝ) = ((2 : ℝ) ^ n₀) ^ n₀ := by
    change (Fintype.card (Fin n₀ → Fin n₀ → F2) : ℝ) = _
    rw [Fintype.card_pi]
    simp [Fintype.card_pi, F2]
  rw [hfilt_eq, hcardM]
  have hcast_prod :
      ((∏ i ∈ Finset.range n₀, (2 ^ n₀ - 2 ^ i) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n₀, ((2 : ℝ) ^ n₀ - (2 : ℝ) ^ i) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hilt : i < n₀ := Finset.mem_range.mp hi
    have hpow_le : 2 ^ i ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by decide) (le_of_lt hilt)
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hden_prod :
      (((2 : ℝ) ^ n₀) ^ n₀)⁻¹ = ∏ _i ∈ Finset.range n₀, ((2 : ℝ) ^ n₀)⁻¹ := by
    rw [Finset.prod_const, Finset.card_range, inv_pow]
  rw [hcast_prod, hden_prod, ← Finset.prod_mul_distrib]
  have h2n_ne : ((2 : ℝ) ^ n₀) ≠ 0 := by positivity
  have hratio :
      (∏ i ∈ Finset.range n₀, (((2 : ℝ) ^ n₀ - (2 : ℝ) ^ i) * ((2 : ℝ) ^ n₀)⁻¹)) =
      ∏ i ∈ Finset.range n₀, (1 - (1 / 2 : ℝ) ^ (n₀ - 1 - i + 1)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hilt : i < n₀ := Finset.mem_range.mp hi
    have hsub : n₀ - 1 - i + 1 = n₀ - i := by omega
    rw [hsub, sub_mul, mul_inv_cancel₀ h2n_ne]
    congr 1
    have hsplit : (2 : ℝ) ^ n₀ = (2 : ℝ) ^ i * (2 : ℝ) ^ (n₀ - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ i) ≠ 0),
      one_mul, one_div, inv_pow]
  rw [hratio]
  unfold glProb
  exact Finset.prod_range_reflect (fun k => 1 - (1 / 2 : ℝ) ^ (k + 1)) n₀

/-- **Applebaum–Cash–Peikert–Sahai Primal Normal-Form `DLPN` Reduction**
(`acps_normal_form_dlpn`, `security.tex`, citing `\cite{ACPS09}`):
For `1 ≤ n₀` and `n₀ + m_nf ≤ N_tot`, partitioning the first `n₀ + m_nf` rows of a
`DLPN_{n₀, N_tot, p₀}` challenge into `(A₁, b₁) ∈ 𝔽₂^{n₀ × n₀} × 𝔽₂^{n₀}` and
`(A₂, b₂) ∈ 𝔽₂^{m_nf × n₀} × 𝔽₂^{m_nf}`, outputting `(A₂ A₁⁻¹, b₂ + A₂ A₁⁻¹ b₁)` when
`IsUnit A₁.det` and a uniform random bit (`1/2`) otherwise, achieves **exact** advantage
`glProb n₀ · adv(NormalFormDLPNReal n₀ m_nf p₀, DLPNUnif n₀ m_nf, D_nf.acc)`. -/
theorem acps_normal_form_dlpn {n₀ m_nf N_tot : ℕ} (hn₀ : 1 ≤ n₀) (hN : n₀ + m_nf ≤ N_tot)
    (D_nf : FinDist.Distinguisher (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2))) :
    ∃ D_dlpn : FinDist.Distinguisher (Matrix (Fin N_tot) (Fin n₀) F2 × (Fin N_tot → F2)),
      D_dlpn.time = D_nf.time + (n₀ ^ 3 + m_nf * n₀ ^ 2) ∧
      (∀ 𝓜 : CompModel, 𝓜.Admissible D_nf → 𝓜.Admissible D_dlpn) ∧
      FinDist.adv
        (DLPNReal n₀ N_tot (lowNoiseRate n₀) (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
        (DLPNUnif n₀ N_tot) D_dlpn.acc =
      glProb n₀ * FinDist.adv
        (NormalFormDLPNReal n₀ m_nf (lowNoiseRate n₀) (lowNoiseRate_nonneg n₀)
          (lowNoiseRate_le_one hn₀))
        (DLPNUnif n₀ m_nf) D_nf.acc := by
  let p₀ := lowNoiseRate n₀
  let hp0 := lowNoiseRate_nonneg n₀
  let hp1 := lowNoiseRate_le_one hn₀
  let topA (A : Matrix (Fin N_tot) (Fin n₀) F2) : Matrix (Fin n₀) (Fin n₀) F2 :=
    fun i j => A ⟨i.1, by omega⟩ j
  let topY (y : Fin N_tot → F2) : Fin n₀ → F2 :=
    fun i => y ⟨i.1, by omega⟩
  let botA (A : Matrix (Fin N_tot) (Fin n₀) F2) : Matrix (Fin m_nf) (Fin n₀) F2 :=
    fun r j => A ⟨n₀ + r.1, by omega⟩ j
  let botY (y : Fin N_tot → F2) : Fin m_nf → F2 :=
    fun r => y ⟨n₀ + r.1, by omega⟩
  let acpsAcc (chall : Matrix (Fin N_tot) (Fin n₀) F2 × (Fin N_tot → F2)) : ℝ :=
    let A₁ := topA chall.1
    if IsUnit A₁.det then
      let A' := botA chall.1 * A₁⁻¹
      D_nf.acc (A', botY chall.2 + A'.mulVec (topY chall.2))
    else
      (1 / 2 : ℝ)
  let D_dlpn : FinDist.Distinguisher (Matrix (Fin N_tot) (Fin n₀) F2 × (Fin N_tot → F2)) :=
    { time := D_nf.time + (n₀ ^ 3 + m_nf * n₀ ^ 2)
      acc := acpsAcc
      acc_nonneg := fun chall => by
        dsimp [acpsAcc]
        split_ifs
        · exact D_nf.acc_nonneg _
        · norm_num
      acc_le_one := fun chall => by
        dsimp [acpsAcc]
        split_ifs
        · exact D_nf.acc_le_one _
        · norm_num }
  refine ⟨D_dlpn, rfl,
    fun 𝓜 hAdm => 𝓜.mono_time _ _ rfl le_rfl (𝓜.acps_closed hn₀ hN D_nf hAdm), ?_⟩
  -- Step 1: Projecting `N_tot` rows onto `(topA, botA, topY, botY)` factors out the unused
  -- `N_tot - (n₀ + m_nf)` tail rows in both `DLPNReal` and `DLPNUnif`:
  let rem := N_tot - (n₀ + m_nf)
  let eMat : Matrix (Fin N_tot) (Fin n₀) F2 ≃
      (Matrix (Fin n₀) (Fin n₀) F2 × Matrix (Fin m_nf) (Fin n₀) F2 ×
        Matrix (Fin rem) (Fin n₀) F2) :=
    { toFun := fun A =>
        (topA A, botA A, fun k j => A ⟨(n₀ + m_nf) + k.1, by omega⟩ j)
      invFun := fun ⟨A₁, A₂, A₃⟩ i j =>
        if h1 : i.1 < n₀ then A₁ ⟨i.1, h1⟩ j
        else if h2 : i.1 < n₀ + m_nf then A₂ ⟨i.1 - n₀, by omega⟩ j
        else A₃ ⟨i.1 - (n₀ + m_nf), by omega⟩ j
      left_inv := fun A => by
        ext i j; dsimp [topA, botA]
        by_cases h1 : i.1 < n₀
        · rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : i.1 < n₀ + m_nf
          · rw [dif_pos h2]; congr 1; ext; dsimp; omega
          · rw [dif_neg h2]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨A₁, A₂, A₃⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i j; dsimp [topA]; rw [dif_pos i.2]
        · ext r j; dsimp [botA]
          have h1 : ¬ (n₀ + r.1 < n₀) := by omega
          have h2 : n₀ + r.1 < n₀ + m_nf := by omega
          rw [dif_neg h1, dif_pos h2]; congr 1; ext; dsimp; omega
        · ext k j; dsimp
          have h1 : ¬ ((n₀ + m_nf) + k.1 < n₀) := by omega
          have h2 : ¬ ((n₀ + m_nf) + k.1 < n₀ + m_nf) := by omega
          rw [dif_neg h1, dif_neg h2]; congr 1; ext; dsimp; omega }
  let eVec : (Fin N_tot → F2) ≃
      ((Fin n₀ → F2) × (Fin m_nf → F2) × (Fin rem → F2)) :=
    { toFun := fun y =>
        (topY y, botY y, fun k => y ⟨(n₀ + m_nf) + k.1, by omega⟩)
      invFun := fun ⟨y₁, y₂, y₃⟩ i =>
        if h1 : i.1 < n₀ then y₁ ⟨i.1, h1⟩
        else if h2 : i.1 < n₀ + m_nf then y₂ ⟨i.1 - n₀, by omega⟩
        else y₃ ⟨i.1 - (n₀ + m_nf), by omega⟩
      left_inv := fun y => by
        ext i; dsimp [topY, botY]
        by_cases h1 : i.1 < n₀
        · rw [dif_pos h1]
        · rw [dif_neg h1]
          by_cases h2 : i.1 < n₀ + m_nf
          · rw [dif_pos h2]; congr 1; ext; dsimp; omega
          · rw [dif_neg h2]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨y₁, y₂, y₃⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i; dsimp [topY]; rw [dif_pos i.2]
        · ext r; dsimp [botY]
          have h1 : ¬ (n₀ + r.1 < n₀) := by omega
          have h2 : n₀ + r.1 < n₀ + m_nf := by omega
          rw [dif_neg h1, dif_pos h2]; congr 1; ext; dsimp; omega
        · ext k; dsimp
          have h1 : ¬ ((n₀ + m_nf) + k.1 < n₀) := by omega
          have h2 : ¬ ((n₀ + m_nf) + k.1 < n₀ + m_nf) := by omega
          rw [dif_neg h1, dif_neg h2]; congr 1; ext; dsimp; omega }
  -- Prove `berVec N_tot` splits via `eVec.symm` into `berVec n₀ × berVec m_nf × berVec rem`:
  have hber_split :
      FinDist.berVec N_tot p₀ hp0 hp1 =
        ((FinDist.berVec n₀ p₀ hp0 hp1).prod
          ((FinDist.berVec m_nf p₀ hp0 hp1).prod (FinDist.berVec rem p₀ hp0 hp1))).map
          eVec.symm := by
    ext e
    rw [FinDist.pmf_map_fintype]
    have hfilt :
        Finset.univ.filter (fun t => eVec.symm t = e) = {eVec e} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, eVec.apply_symm_apply],
             fun h => by rw [h, eVec.symm_apply_apply]⟩
    rw [hfilt, Finset.sum_singleton, pmf_prod_eq', pmf_prod_eq']
    unfold FinDist.berVec
    rw [FinDist.pmf_piFintype, FinDist.pmf_piFintype, FinDist.pmf_piFintype, FinDist.pmf_piFintype]
    -- Partition `Finset.univ : Finset (Fin N_tot)` into the 3 intervals `[0, n₀)`, `[n₀, n₀ + m_nf)`, `[n₀ + m_nf, N_tot)`:
    let emb1 : Fin n₀ ↪ Fin N_tot := ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    let emb2 : Fin m_nf ↪ Fin N_tot :=
      ⟨fun r => ⟨n₀ + r.1, by omega⟩, fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
    let emb3 : Fin rem ↪ Fin N_tot :=
      ⟨fun k => ⟨(n₀ + m_nf) + k.1, by omega⟩, fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
    have hdisj12 : Disjoint (Finset.univ.map emb1) (Finset.univ.map emb2) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨r, _, hEq⟩ := Finset.mem_map.mp h2
      have hval : n₀ + r.1 = i.1 := congrArg Fin.val hEq
      omega
    have hdisj12_3 : Disjoint (Finset.univ.map emb1 ∪ Finset.univ.map emb2) (Finset.univ.map emb3) := by
      rw [Finset.disjoint_left]
      intro idx h12 h3
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨i, _, hEq⟩ := Finset.mem_map.mp h1
        have hval : i.1 = (n₀ + m_nf) + k.1 := congrArg Fin.val hEq
        omega
      · obtain ⟨r, _, hEq⟩ := Finset.mem_map.mp h2
        have hval : n₀ + r.1 = (n₀ + m_nf) + k.1 := congrArg Fin.val hEq
        omega
    have huniv_part :
        (Finset.univ.map emb1 ∪ Finset.univ.map emb2) ∪ Finset.univ.map emb3 =
        (Finset.univ : Finset (Fin N_tot)) := by
      ext idx
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : idx.1 < n₀
      · exact Or.inl (Or.inl ⟨⟨idx.1, h1⟩, by ext; rfl⟩)
      · by_cases h2 : idx.1 < n₀ + m_nf
        · exact Or.inl (Or.inr ⟨⟨idx.1 - n₀, by omega⟩,
            Fin.ext (by change n₀ + (idx.1 - n₀) = idx.1; omega)⟩)
        · exact Or.inr ⟨⟨idx.1 - (n₀ + m_nf), by omega⟩,
            Fin.ext (by change (n₀ + m_nf) + (idx.1 - (n₀ + m_nf)) = idx.1; omega)⟩
    conv_lhs => rw [← huniv_part]
    rw [Finset.prod_union hdisj12_3, Finset.prod_union hdisj12,
      Finset.prod_map, Finset.prod_map, Finset.prod_map, mul_assoc]
    rfl
  -- Step 2: Evaluate `(DLPNReal n₀ N_tot p₀).expect D_dlpn.acc`:
  have hReal_exp :
      (DLPNReal n₀ N_tot p₀ hp0 hp1).expect D_dlpn.acc =
      glProb n₀ * (NormalFormDLPNReal n₀ m_nf p₀ hp0 hp1).expect D_nf.acc +
        (1 - glProb n₀) * (1 / 2 : ℝ) := by
    unfold DLPNReal SLPN
    rw [FinDist.expect_bind]
    -- Re-parametrize `A ← unifType` via `eMat.symm` and `e ← berVec` via `hber_split`:
    have hA_unif :
        FinDist.unifType (Matrix (Fin N_tot) (Fin n₀) F2) =
        ((FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).prod
          ((FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).prod
            (FinDist.unifType (Matrix (Fin rem) (Fin n₀) F2)))).map eMat.symm := by
      rw [← finDist_unifType_prod, ← finDist_unifType_prod,
        FinDist.map_bijective_unifType eMat.symm eMat.symm.bijective]
    have hper_s : ∀ s : Fin n₀ → F2,
        ((FinDist.unifType (Matrix (Fin N_tot) (Fin n₀) F2)).bind fun A =>
          (FinDist.berVec N_tot p₀ hp0 hp1).map fun e => (A, A.mulVec s + e)).expect D_dlpn.acc =
        glProb n₀ * (NormalFormDLPNReal n₀ m_nf p₀ hp0 hp1).expect D_nf.acc +
          (1 - glProb n₀) * (1 / 2 : ℝ) := by
      intro s
      rw [hA_unif, hber_split]
      simp only [finDist_map_eq_bind_pure_ic, finDist_prod_eq_bind,
        finDist_bind_assoc_ic, finDist_pure_bind_ic,
        FinDist.expect_bind, FinDist.expect_pure]
      -- Simplify `topA (eMat.symm (A₁, A₂, A₃)) = A₁`, `botA = A₂`, `topY = A₁ s + e₁`, `botY = A₂ s + e₂`:
      have htopA_eq : ∀ A₁ A₂ A₃, topA (eMat.symm (A₁, A₂, A₃)) = A₁ :=
        fun A₁ A₂ A₃ => congrArg Prod.fst (eMat.apply_symm_apply (A₁, A₂, A₃))
      have hbotA_eq : ∀ A₁ A₂ A₃, botA (eMat.symm (A₁, A₂, A₃)) = A₂ :=
        fun A₁ A₂ A₃ => congrArg (Prod.fst ∘ Prod.snd) (eMat.apply_symm_apply (A₁, A₂, A₃))
      have htopY_eq : ∀ A₁ A₂ A₃ e₁ e₂ e₃,
          topY ((eMat.symm (A₁, A₂, A₃)).mulVec s + eVec.symm (e₁, e₂, e₃)) =
          A₁.mulVec s + e₁ := by
        intro A₁ A₂ A₃ e₁ e₂ e₃
        have he1 : topY (eVec.symm (e₁, e₂, e₃)) = e₁ :=
          congrArg Prod.fst (eVec.apply_symm_apply (e₁, e₂, e₃))
        ext i
        change ((eMat.symm (A₁, A₂, A₃)).mulVec s ⟨i.1, _⟩) + topY (eVec.symm (e₁, e₂, e₃)) i = _
        rw [he1]
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
        congr 1
        have hrow := congrFun (htopA_eq A₁ A₂ A₃) i
        exact congrArg (fun r => ∑ j, r j * s j) hrow
      have hbotY_eq : ∀ A₁ A₂ A₃ e₁ e₂ e₃,
          botY ((eMat.symm (A₁, A₂, A₃)).mulVec s + eVec.symm (e₁, e₂, e₃)) =
          A₂.mulVec s + e₂ := by
        intro A₁ A₂ A₃ e₁ e₂ e₃
        have he2 : botY (eVec.symm (e₁, e₂, e₃)) = e₂ :=
          congrArg (Prod.fst ∘ Prod.snd) (eVec.apply_symm_apply (e₁, e₂, e₃))
        ext r
        change ((eMat.symm (A₁, A₂, A₃)).mulVec s ⟨n₀ + r.1, _⟩) +
          botY (eVec.symm (e₁, e₂, e₃)) r = _
        rw [he2]
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
        congr 1
        have hrow := congrFun (hbotA_eq A₁ A₂ A₃) r
        exact congrArg (fun row => ∑ j, row j * s j) hrow
      -- Eliminate the unused `A₃` and `e₃` expectations via `FinDist.expect_const`:
      have hper_A₁ : ∀ A₁ : Matrix (Fin n₀) (Fin n₀) F2,
          (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).expect (fun A₂ =>
            (FinDist.unifType (Matrix (Fin rem) (Fin n₀) F2)).expect (fun A₃ =>
              (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun e₁ =>
                (FinDist.berVec m_nf p₀ hp0 hp1).expect (fun e₂ =>
                  (FinDist.berVec rem p₀ hp0 hp1).expect (fun e₃ =>
                    D_dlpn.acc (eMat.symm (A₁, A₂, A₃),
                      (eMat.symm (A₁, A₂, A₃)).mulVec s + eVec.symm (e₁, e₂, e₃))))))) =
          if IsUnit A₁.det then
            (NormalFormDLPNReal n₀ m_nf p₀ hp0 hp1).expect D_nf.acc
          else (1 / 2 : ℝ) := by
        intro A₁
        by_cases hU : IsUnit A₁.det
        · rw [if_pos hU]
          -- Rewrite `D_dlpn.acc` using `s`-cancellation `(A₂ s + e₂) + (A₂ A₁⁻¹)(A₁ s + e₁) = (A₂ A₁⁻¹) e₁ + e₂`!
          have hcancel_s : ∀ (A₂ : Matrix (Fin m_nf) (Fin n₀) F2) (A₃ : Matrix (Fin rem) (Fin n₀) F2)
              (e₁ : Fin n₀ → F2) (e₂ : Fin m_nf → F2) (e₃ : Fin rem → F2),
              D_dlpn.acc (eMat.symm (A₁, A₂, A₃),
                (eMat.symm (A₁, A₂, A₃)).mulVec s + eVec.symm (e₁, e₂, e₃)) =
              D_nf.acc (A₂ * A₁⁻¹, (A₂ * A₁⁻¹).mulVec e₁ + e₂) := by
            intro A₂ A₃ e₁ e₂ e₃
            change acpsAcc _ = _
            dsimp only [acpsAcc]
            rw [htopA_eq, if_pos hU, hbotA_eq, htopY_eq, hbotY_eq]
            congr 1; refine Prod.ext rfl ?_
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
              Matrix.nonsing_inv_mul A₁ hU, Matrix.mul_one]
            ext r; simp only [Pi.add_apply]
            have h11 : A₂.mulVec s r + A₂.mulVec s r = 0 := f2_add_self _
            calc
              (A₂.mulVec s r + e₂ r) + (A₂.mulVec s r + (A₂ * A₁⁻¹).mulVec e₁ r)
                = (A₂.mulVec s r + A₂.mulVec s r) + ((A₂ * A₁⁻¹).mulVec e₁ r + e₂ r) := by ring
              _ = (A₂ * A₁⁻¹).mulVec e₁ r + e₂ r := by rw [h11, zero_add]
          simp_rw [hcancel_s, FinDist.expect_const]
          -- Bijection `A₂ ↦ A₂ * A₁⁻¹` on `Matrix (Fin m_nf) (Fin n₀) F2`:
          let eMulInv : Matrix (Fin m_nf) (Fin n₀) F2 ≃ Matrix (Fin m_nf) (Fin n₀) F2 :=
            { toFun := fun A₂ => A₂ * A₁⁻¹
              invFun := fun A' => A' * A₁
              left_inv := fun A₂ => by
                dsimp; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A₁ hU, Matrix.mul_one]
              right_inv := fun A' => by
                dsimp; rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A₁ hU, Matrix.mul_one] }
          have hbij := FinDist.map_bijective_unifType eMulInv eMulInv.bijective
          have hexp_A' :
              (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).expect (fun A₂ =>
                (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun e₁ =>
                  (FinDist.berVec m_nf p₀ hp0 hp1).expect (fun e₂ =>
                    D_nf.acc (eMulInv A₂, (eMulInv A₂).mulVec e₁ + e₂)))) =
              (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).expect (fun A' =>
                (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun e₁ =>
                  (FinDist.berVec m_nf p₀ hp0 hp1).expect (fun e₂ =>
                    D_nf.acc (A', A'.mulVec e₁ + e₂)))) := by
            conv_rhs => rw [← hbij, FinDist.expect_map]
          change (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).expect (fun A₂ =>
            (FinDist.berVec n₀ p₀ hp0 hp1).expect (fun e₁ =>
              (FinDist.berVec m_nf p₀ hp0 hp1).expect (fun e₂ =>
                D_nf.acc (eMulInv A₂, (eMulInv A₂).mulVec e₁ + e₂)))) = _
          rw [hexp_A']
          -- Reorder `(A', e₁)` to `(e₁, A')` to match `NormalFormDLPNReal`:
          unfold NormalFormDLPNReal SLPN
          have hcomm := finDist_bind_comm_ic
            (FinDist.berVec n₀ p₀ hp0 hp1)
            (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2))
            (fun e₁ A' => (FinDist.berVec m_nf p₀ hp0 hp1).map fun e₂ => (A', A'.mulVec e₁ + e₂))
          rw [hcomm, FinDist.expect_bind]
          refine FinDist.expect_congr _ fun A' _ => ?_
          rw [FinDist.expect_bind]
          refine FinDist.expect_congr _ fun e₁ _ => ?_
          rw [FinDist.expect_map]
        · rw [if_neg hU]
          have hnotU : ∀ A₂ A₃ e₁ e₂ e₃,
              D_dlpn.acc (eMat.symm (A₁, A₂, A₃),
                (eMat.symm (A₁, A₂, A₃)).mulVec s + eVec.symm (e₁, e₂, e₃)) = (1 / 2 : ℝ) := by
            intro A₂ A₃ e₁ e₂ e₃
            change acpsAcc _ = _
            dsimp only [acpsAcc]
            rw [htopA_eq, if_neg hU]
          simp_rw [hnotU, FinDist.expect_const]
      rw [FinDist.expect_congr _ (fun A₁ _ => hper_A₁ A₁)]
      let c_nf := (NormalFormDLPNReal n₀ m_nf p₀ hp0 hp1).expect D_nf.acc
      have hite_lin : ∀ A₁ : Matrix (Fin n₀) (Fin n₀) F2,
          (if IsUnit A₁.det then c_nf else (1 / 2 : ℝ)) =
          (c_nf - (1 / 2 : ℝ)) * (if IsUnit A₁.det then (1 : ℝ) else 0) + (1 / 2 : ℝ) := by
        intro A₁
        by_cases h : IsUnit A₁.det
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      rw [FinDist.expect_congr _ (fun A₁ _ => hite_lin A₁),
        FinDist.expect_add, FinDist.expect_smul, FinDist.expect_const]
      have hprob_gl :
          (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).expect
            (fun A₁ => if IsUnit A₁.det then (1 : ℝ) else 0) = glProb n₀ := by
        rw [← prob_isUnit_det_unif n₀]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun A₁ _ => by simp
      rw [hprob_gl]; ring
    simp_rw [hper_s]
    exact FinDist.expect_const _ _
  -- Step 3: Evaluate `(DLPNUnif n₀ N_tot).expect D_dlpn.acc`:
  have hUnif_exp :
      (DLPNUnif n₀ N_tot).expect D_dlpn.acc =
      glProb n₀ * (DLPNUnif n₀ m_nf).expect D_nf.acc +
        (1 - glProb n₀) * (1 / 2 : ℝ) := by
    unfold DLPNUnif
    rw [finDist_unifType_prod]
    have hA_unif :
        FinDist.unifType (Matrix (Fin N_tot) (Fin n₀) F2) =
        ((FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).prod
          ((FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).prod
            (FinDist.unifType (Matrix (Fin rem) (Fin n₀) F2)))).map eMat.symm := by
      rw [← finDist_unifType_prod, ← finDist_unifType_prod,
        FinDist.map_bijective_unifType eMat.symm eMat.symm.bijective]
    have hy_unif :
        FinDist.unifType (Fin N_tot → F2) =
        ((FinDist.unifType (Fin n₀ → F2)).prod
          ((FinDist.unifType (Fin m_nf → F2)).prod
            (FinDist.unifType (Fin rem → F2)))).map eVec.symm := by
      rw [← finDist_unifType_prod, ← finDist_unifType_prod,
        FinDist.map_bijective_unifType eVec.symm eVec.symm.bijective]
    rw [hA_unif, hy_unif]
    simp only [finDist_map_eq_bind_pure_ic, finDist_prod_eq_bind,
      finDist_bind_assoc_ic, finDist_pure_bind_ic,
      FinDist.expect_bind, FinDist.expect_pure]
    have htopA_eq : ∀ A₁ A₂ A₃, topA (eMat.symm (A₁, A₂, A₃)) = A₁ :=
      fun A₁ A₂ A₃ => congrArg Prod.fst (eMat.apply_symm_apply (A₁, A₂, A₃))
    have hbotA_eq : ∀ A₁ A₂ A₃, botA (eMat.symm (A₁, A₂, A₃)) = A₂ :=
      fun A₁ A₂ A₃ => congrArg (Prod.fst ∘ Prod.snd) (eMat.apply_symm_apply (A₁, A₂, A₃))
    have htopY_eq : ∀ y₁ y₂ y₃, topY (eVec.symm (y₁, y₂, y₃)) = y₁ :=
      fun y₁ y₂ y₃ => congrArg Prod.fst (eVec.apply_symm_apply (y₁, y₂, y₃))
    have hbotY_eq : ∀ y₁ y₂ y₃, botY (eVec.symm (y₁, y₂, y₃)) = y₂ :=
      fun y₁ y₂ y₃ => congrArg (Prod.fst ∘ Prod.snd) (eVec.apply_symm_apply (y₁, y₂, y₃))
    have hper_A₁ : ∀ A₁ : Matrix (Fin n₀) (Fin n₀) F2,
        (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2)).expect (fun A₂ =>
          (FinDist.unifType (Matrix (Fin rem) (Fin n₀) F2)).expect (fun A₃ =>
            (FinDist.unifType (Fin n₀ → F2)).expect (fun y₁ =>
              (FinDist.unifType (Fin m_nf → F2)).expect (fun y₂ =>
                (FinDist.unifType (Fin rem → F2)).expect (fun y₃ =>
                  D_dlpn.acc (eMat.symm (A₁, A₂, A₃), eVec.symm (y₁, y₂, y₃))))))) =
        if IsUnit A₁.det then
          (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2))).expect D_nf.acc
        else (1 / 2 : ℝ) := by
      intro A₁
      by_cases hU : IsUnit A₁.det
      · rw [if_pos hU]
        have hval : ∀ A₂ A₃ y₁ y₂ y₃,
            D_dlpn.acc (eMat.symm (A₁, A₂, A₃), eVec.symm (y₁, y₂, y₃)) =
            D_nf.acc (A₂ * A₁⁻¹, y₂ + (A₂ * A₁⁻¹).mulVec y₁) := by
          intro A₂ A₃ y₁ y₂ y₃
          change acpsAcc _ = _
          dsimp only [acpsAcc]
          rw [htopA_eq, if_pos hU, hbotA_eq, htopY_eq, hbotY_eq]
        simp_rw [hval, FinDist.expect_const]
        -- For fixed `(A₂, y₁)`, `y₂ ↦ y₂ + (A₂ * A₁⁻¹).mulVec y₁` is a bijection on `Fin m_nf → F2`:
        have hshift_y₂ : ∀ (A' : Matrix (Fin m_nf) (Fin n₀) F2) (y₁ : Fin n₀ → F2),
            (FinDist.unifType (Fin m_nf → F2)).expect
              (fun y₂ => D_nf.acc (A', y₂ + A'.mulVec y₁)) =
            (FinDist.unifType (Fin m_nf → F2)).expect (fun b' => D_nf.acc (A', b')) := by
          intro A' y₁
          let eShift : (Fin m_nf → F2) ≃ (Fin m_nf → F2) :=
            { toFun := fun y₂ => y₂ + A'.mulVec y₁
              invFun := fun b' => b' + A'.mulVec y₁
              left_inv := fun y₂ => by
                ext r; simp only [Pi.add_apply]; rw [add_assoc, f2_add_self, add_zero]
              right_inv := fun b' => by
                ext r; simp only [Pi.add_apply]; rw [add_assoc, f2_add_self, add_zero] }
          have hbij := FinDist.map_bijective_unifType eShift eShift.bijective
          conv_rhs => rw [← hbij, FinDist.expect_map]
          rfl
        simp_rw [hshift_y₂, FinDist.expect_const]
        let eMulInv : Matrix (Fin m_nf) (Fin n₀) F2 ≃ Matrix (Fin m_nf) (Fin n₀) F2 :=
          { toFun := fun A₂ => A₂ * A₁⁻¹
            invFun := fun A' => A' * A₁
            left_inv := fun A₂ => by
              dsimp; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A₁ hU, Matrix.mul_one]
            right_inv := fun A' => by
              dsimp; rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A₁ hU, Matrix.mul_one] }
        have hbijA := FinDist.map_bijective_unifType eMulInv eMulInv.bijective
        rw [finDist_unifType_prod, finDist_prod_eq_bind, FinDist.expect_bind]
        simp_rw [FinDist.expect_map]
        conv_rhs => rw [← hbijA, FinDist.expect_map]
        rfl
      · rw [if_neg hU]
        have hnotU : ∀ A₂ A₃ y₁ y₂ y₃,
            D_dlpn.acc (eMat.symm (A₁, A₂, A₃), eVec.symm (y₁, y₂, y₃)) = (1 / 2 : ℝ) := by
          intro A₂ A₃ y₁ y₂ y₃
          change acpsAcc _ = _
          dsimp only [acpsAcc]
          rw [htopA_eq, if_neg hU]
        simp_rw [hnotU, FinDist.expect_const]
    rw [FinDist.expect_congr _ (fun A₁ _ => hper_A₁ A₁)]
    let c_un := (FinDist.unifType (Matrix (Fin m_nf) (Fin n₀) F2 × (Fin m_nf → F2))).expect D_nf.acc
    have hite_lin : ∀ A₁ : Matrix (Fin n₀) (Fin n₀) F2,
        (if IsUnit A₁.det then c_un else (1 / 2 : ℝ)) =
        (c_un - (1 / 2 : ℝ)) * (if IsUnit A₁.det then (1 : ℝ) else 0) + (1 / 2 : ℝ) := by
      intro A₁
      by_cases h : IsUnit A₁.det
      · rw [if_pos h, if_pos h]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [FinDist.expect_congr _ (fun A₁ _ => hite_lin A₁),
      FinDist.expect_add, FinDist.expect_smul, FinDist.expect_const]
    have hprob_gl :
        (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).expect
          (fun A₁ => if IsUnit A₁.det then (1 : ℝ) else 0) = glProb n₀ := by
      rw [← prob_isUnit_det_unif n₀]
      unfold FinDist.prob
      refine FinDist.expect_congr _ fun A₁ _ => by simp
    rw [hprob_gl]; ring
  -- Subtract `hUnif_exp` from `hReal_exp`:
  unfold FinDist.adv
  rw [hReal_exp, hUnif_exp]
  have hgl_pos : 0 < glProb n₀ := (lt_trans (by norm_num) (glProb_gt_0288 n₀).1)
  have hdiff :
      (glProb n₀ * (NormalFormDLPNReal n₀ m_nf p₀ hp0 hp1).expect D_nf.acc +
        (1 - glProb n₀) * (1 / 2 : ℝ)) -
      (glProb n₀ * (DLPNUnif n₀ m_nf).expect D_nf.acc + (1 - glProb n₀) * (1 / 2 : ℝ)) =
      glProb n₀ *
        ((NormalFormDLPNReal n₀ m_nf p₀ hp0 hp1).expect D_nf.acc -
          (DLPNUnif n₀ m_nf).expect D_nf.acc) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos hgl_pos]

/-! ## Section 7.2c: Key-Switching `DPRMLPN` Equivalence and Public-Key / Challenge Hybrids -/

/-- Exact distributional identity between `n`-column `DPRMLPNReal` on `c` tables and
averaging `c` zero-payload `sampleKeySwitchKey` tables over a shared uniform output key
`S_out ← Unif(𝔽₂^{n × n})`. -/
lemma dprmlpn_eq_avg_keySwitch_zero (n : ℕ) {c : ℕ} (mVec : Fin c → ℕ)
    (dStar h_mask L_sum : ℕ) :
    DPRMLPNReal n n mVec dStar h_mask L_sum =
      ((FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_out =>
        FinDist.piFintype fun ι : Fin c =>
          sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
            S_out (fun _ : Fin n => (0 : RM (h_mask * dStar) (mVec ι)))) := by
  unfold DPRMLPNReal
  let D := h_mask * dStar
  ext M
  -- Factor `U : ∀ ι, Fin n → RM D (mVec ι)` via `coeffMatrix_bijective`:
  let eU : (∀ ι : Fin c, Fin n → RM D (mVec ι)) ≃ (∀ ι : Fin c, CoeffMat D (mVec ι) n) :=
    Equiv.piCongrRight fun ι => Equiv.ofBijective _ (coeffMatrix_bijective D (mVec ι) n)
  let U₀ : ∀ ι : Fin c, Fin n → RM D (mVec ι) := eU.symm (fun ι => (M ι).1)
  have hU₀ : ∀ ι, coeffMatrix (U₀ ι) = (M ι).1 := fun ι =>
    congrFun (eU.apply_symm_apply (fun ι => (M ι).1)) ι
  -- Evaluate LHS `.pmf M`:
  rw [FinDist.pmf_bind, FinDist.expect_fintype, Finset.sum_eq_single U₀]
  · rw [FinDist.pmf_piFintype]
    simp only [FinDist.pmf_unifType]
    rw [FinDist.pmf_bind, FinDist.expect_fintype]
    rw [FinDist.pmf_map_fintype]
    -- For each `(S_out, E)`, `E` is uniquely determined by `M`, `U₀`, `S_out`:
    let E_of (S_out : Matrix (Fin n) (Fin n) F2) (ι : Fin c) (j : Fin n) : RM D (mVec ι) :=
      (rmCoeffEquiv D (mVec ι)).symm (fun I => (M ι).2 I j + ((M ι).1 * S_out) I j)
    have hcoeff_zero : ∀ ι : Fin c,
        coeffMatrix (fun _ : Fin n => (0 : RM D (mVec ι))) = 0 := by
      intro ι; ext I j; rfl
    -- Compute RHS inner `pmf M` for fixed `S_out`:
    have hrhs_S : ∀ S_out : Matrix (Fin n) (Fin n) F2,
        (FinDist.piFintype fun ι : Fin c =>
          sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
            S_out (fun _ : Fin n => (0 : RM D (mVec ι)))).pmf M =
        (∏ ι : Fin c, (Fintype.card (Fin n → RM D (mVec ι)) : ℝ)⁻¹) *
          (∏ ι : Fin c, ∏ j : Fin n, (ERM dStar (mVec ι) h_mask L_sum).pmf (E_of S_out ι j)) := by
      intro S_out
      rw [FinDist.pmf_piFintype]
      have hfactor : ∀ ι : Fin c,
          (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
            S_out (fun _ : Fin n => (0 : RM D (mVec ι)))).pmf (M ι) =
          (Fintype.card (Fin n → RM D (mVec ι)) : ℝ)⁻¹ *
            (∏ j : Fin n, (ERM dStar (mVec ι) h_mask L_sum).pmf (E_of S_out ι j)) := by
        intro ι
        unfold sampleKeySwitchKey
        rw [FinDist.pmf_bind, FinDist.expect_fintype, Finset.sum_eq_single (U₀ ι)]
        · rw [FinDist.pmf_unifType, FinDist.pmf_map_fintype]
          congr 1
          have hfiltE :
              Finset.univ.filter (fun E_op : Fin n → RM D (mVec ι) =>
                makeKeySwitchKey (U₀ ι) E_op S_out (fun _ => 0) = M ι) =
              {E_of S_out ι} := by
            have hE_of_coeff : ∀ (j : Fin n) (I : {I : Finset (Fin (mVec ι)) // I.card ≤ D}),
                (E_of S_out ι j).1.coeff I.1 = (M ι).2 I j + ((M ι).1 * S_out) I j := by
              intro j I
              change ((rmCoeffEquiv D (mVec ι)) (E_of S_out ι j)) I = _
              exact congrFun ((rmCoeffEquiv D (mVec ι)).apply_symm_apply _) I
            ext E_op
            rw [Finset.mem_filter, Finset.mem_singleton]
            refine ⟨fun ⟨_, hEq⟩ => ?_, fun hEq => ⟨Finset.mem_univ _, ?_⟩⟩
            · have hEq2 : (coeffMatrix (U₀ ι) * S_out + coeffMatrix (fun _ : Fin n => (0 : RM D (mVec ι))) +
                  coeffMatrix E_op) = (M ι).2 := (Prod.mk.inj hEq).2
              rw [hU₀ ι, hcoeff_zero ι, add_zero] at hEq2
              funext j
              apply (rmCoeffEquiv D (mVec ι)).injective
              ext I
              change (E_op j).1.coeff I.1 = (E_of S_out ι j).1.coeff I.1
              rw [hE_of_coeff j I]
              have hI := congrFun (congrFun hEq2 I) j
              change ((M ι).1 * S_out) I j + (E_op j).1.coeff I.1 = (M ι).2 I j at hI
              rw [← hI]
              set X := ((M ι).1 * S_out) I j
              set Y := (E_op j).1.coeff I.1
              calc
                Y = (X + X) + Y := by rw [f2_add_self, zero_add]
                _ = X + Y + X := by ring
            · subst hEq
              unfold makeKeySwitchKey
              rw [hU₀ ι, hcoeff_zero ι, add_zero]
              refine Prod.ext rfl ?_
              ext I j
              change ((M ι).1 * S_out) I j + (E_of S_out ι j).1.coeff I.1 = (M ι).2 I j
              rw [hE_of_coeff j I, add_comm ((M ι).2 I j), ← add_assoc, f2_add_self, zero_add]
          rw [hfiltE, Finset.sum_singleton, FinDist.pmf_piFintype]
        · intro U_ι _ hne
          rw [FinDist.pmf_map_fintype]
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun E_op hmem => ?_)
          have hEq := (Finset.mem_filter.mp hmem).2
          have h1 : coeffMatrix U_ι = (M ι).1 := (Prod.mk.inj hEq).1
          exact (hne ((coeffMatrix_bijective D (mVec ι) n).1 (h1.trans (hU₀ ι).symm))).elim
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      simp_rw [hfactor]
      exact Finset.prod_mul_distrib
    simp_rw [hrhs_S]
    have hrhs_pull :
        (∑ S_out : Matrix (Fin n) (Fin n) F2,
          (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).pmf S_out *
            ((∏ ι : Fin c, (Fintype.card (Fin n → RM D (mVec ι)) : ℝ)⁻¹) *
              (∏ ι : Fin c, ∏ j : Fin n, (ERM dStar (mVec ι) h_mask L_sum).pmf (E_of S_out ι j)))) =
        (∏ ι : Fin c, (Fintype.card (Fin n → RM D (mVec ι)) : ℝ)⁻¹) *
          (∑ S_out : Matrix (Fin n) (Fin n) F2,
            (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).pmf S_out *
              (∏ ι : Fin c, ∏ j : Fin n, (ERM dStar (mVec ι) h_mask L_sum).pmf (E_of S_out ι j))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S_out _ => by ring
    rw [hrhs_pull]
    congr 1
    let colOfS (S_out : Matrix (Fin n) (Fin n) F2) :
        Fin n → (Fin n → F2) × (∀ ι : Fin c, RM D (mVec ι)) :=
      fun j => (fun i => S_out i j, fun ι => E_of S_out ι j)
    have hE_of_coeff : ∀ (S_out : Matrix (Fin n) (Fin n) F2) (ι : Fin c) (j : Fin n)
        (I : {I : Finset (Fin (mVec ι)) // I.card ≤ D}),
        (E_of S_out ι j).1.coeff I.1 = (M ι).2 I j + ((M ι).1 * S_out) I j := by
      intro S_out ι j I
      change ((rmCoeffEquiv D (mVec ι)) (E_of S_out ι j)) I = _
      exact congrFun ((rmCoeffEquiv D (mVec ι)).apply_symm_apply _) I
    have hcol_fwd : ∀ (cols : Fin n → (Fin n → F2) × (∀ ι : Fin c, RM D (mVec ι))),
        (fun ι => (coeffMatrix (U₀ ι),
          (fun I j => (coeffMatrix (U₀ ι)).mulVec (cols j).1 I +
            ((cols j).2 ι).1.coeff I.1 : CoeffMat D (mVec ι) n))) = M →
        colOfS (Matrix.of (fun i j => (cols j).1 i)) = cols := by
      intro cols hEq
      funext j
      refine Prod.ext rfl ?_
      funext ι
      have hι := (Prod.mk.inj (congrFun hEq ι)).2
      rw [hU₀ ι] at hι
      apply (rmCoeffEquiv D (mVec ι)).injective
      ext I
      change (E_of (Matrix.of (fun i r => (cols r).1 i)) ι j).1.coeff I.1 =
        ((cols j).2 ι).1.coeff I.1
      rw [hE_of_coeff _ ι j I]
      have hIJ := congrFun (congrFun hι I) j
      have hmv : ((M ι).1).mulVec (cols j).1 I =
          ((M ι).1 * Matrix.of (fun i r => (cols r).1 i)) I j := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [← hmv, ← hIJ]
      set X := ((M ι).1).mulVec (cols j).1 I
      set Y := ((cols j).2 ι).1.coeff I.1
      calc
        (X + Y) + X = (X + X) + Y := by ring
        _ = Y := by rw [f2_add_self, zero_add]
    have hcol_bwd : ∀ S_out : Matrix (Fin n) (Fin n) F2,
        (fun ι => (coeffMatrix (U₀ ι),
          (fun I j => (coeffMatrix (U₀ ι)).mulVec (colOfS S_out j).1 I +
            ((colOfS S_out j).2 ι).1.coeff I.1 : CoeffMat D (mVec ι) n))) = M := by
      intro S_out
      funext ι
      refine Prod.ext (hU₀ ι) ?_
      ext I j
      rw [hU₀ ι]
      change ((M ι).1).mulVec (fun i => S_out i j) I + (E_of S_out ι j).1.coeff I.1 = (M ι).2 I j
      rw [hE_of_coeff S_out ι j I]
      have hmv : ((M ι).1).mulVec (fun i => S_out i j) I = ((M ι).1 * S_out) I j := by
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hmv, add_comm ((M ι).2 I j), ← add_assoc, f2_add_self, zero_add]
    refine Finset.sum_nbij'
      (fun cols => Matrix.of (fun i j => (cols j).1 i))
      colOfS
      (fun _ _ => Finset.mem_univ _)
      (fun S_out _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_bwd S_out⟩)
      (fun cols hmem => hcol_fwd cols (Finset.mem_filter.mp hmem).2)
      (fun S_out _ => by ext i j; rfl)
      (fun cols hmem => ?_)
    have hEq_col := (hcol_fwd cols (Finset.mem_filter.mp hmem).2).symm
    let S_out : Matrix (Fin n) (Fin n) F2 := Matrix.of (fun i j => (cols j).1 i)
    change _ = (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).pmf S_out *
      (∏ ι : Fin c, ∏ j : Fin n, (ERM dStar (mVec ι) h_mask L_sum).pmf (E_of S_out ι j))
    have hcols : cols = colOfS S_out := hEq_col
    rw [hcols, FinDist.pmf_piFintype]
    have hprod_pmf : ∀ j : Fin n,
        (((FinDist.unifType (Fin n → F2)).prod
          (FinDist.piFintype fun ι : Fin c => ERM dStar (mVec ι) h_mask L_sum)).pmf
          (colOfS S_out j)) =
        (FinDist.unifType (Fin n → F2)).pmf (fun i => S_out i j) *
          (∏ ι : Fin c, (ERM dStar (mVec ι) h_mask L_sum).pmf (E_of S_out ι j)) := by
      intro j
      rw [pmf_prod_eq, FinDist.pmf_piFintype]
    simp_rw [hprod_pmf]
    rw [Finset.prod_mul_distrib, Finset.prod_comm (s := (Finset.univ : Finset (Fin n)))]
    congr 1
    simp only [FinDist.pmf_unifType, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (((Fintype.card (Fin n → F2) : ℝ)⁻¹) ^ n) =
      (Fintype.card (Fin n → Fin n → F2) : ℝ)⁻¹
    conv_rhs => rw [Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, inv_pow]
  · intro U _ hne
    rw [FinDist.pmf_map_fintype]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun cols hmem => ?_)
    have hEq := (Finset.mem_filter.mp hmem).2
    refine (hne ?_).elim
    funext ι
    have h1 : coeffMatrix (U ι) = coeffMatrix (U₀ ι) :=
      (Prod.mk.inj (congrFun hEq ι)).1.trans (hU₀ ι).symm
    exact (coeffMatrix_bijective D (mVec ι) n).1 h1
  · intro hnot; exact (hnot (Finset.mem_univ U₀)).elim

/-- Single-table (`c = 1`) key-switching shift: adding `(0, coeffMatrix F₁)` maps `DPRMLPNReal` to
`S_out ← Unif; sampleKeySwitchKey S_out F₁` and maps `DPRMLPNUnif` to `unifType (KeySwitchKey D* m₁ n)`. -/
lemma dprmlpn_one_table_shift {n m₁ dStar h_mask L_sum : ℕ}
    (F₁ : Fin n → RM (h_mask * dStar) m₁) :
    let D := h_mask * dStar
    let shift : (∀ _ : Fin 1, CoeffMat D m₁ n × CoeffMat D m₁ n) → KeySwitchKey D m₁ n :=
      fun T => ((T 0).1, (T 0).2 + coeffMatrix F₁)
    (DPRMLPNReal n n (fun _ : Fin 1 => m₁) dStar h_mask L_sum).map shift =
      ((FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_out =>
        sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F₁) ∧
    (DPRMLPNUnif n n (fun _ : Fin 1 => m₁) dStar h_mask).map shift =
      FinDist.unifType (KeySwitchKey D m₁ n) := by
  dsimp only
  let D := h_mask * dStar
  let shift : (∀ _ : Fin 1, CoeffMat D m₁ n × CoeffMat D m₁ n) → KeySwitchKey D m₁ n :=
    fun T => ((T 0).1, (T 0).2 + coeffMatrix F₁)
  have hbij : Function.Bijective shift := by
    let e : (∀ _ : Fin 1, CoeffMat D m₁ n × CoeffMat D m₁ n) ≃ KeySwitchKey D m₁ n :=
      { toFun := shift
        invFun := fun K _ => (K.1, K.2 + coeffMatrix F₁)
        left_inv := fun T => by
          funext ι
          have hι : ι = 0 := Subsingleton.elim ι 0
          subst hι
          dsimp [shift]
          refine Prod.ext rfl ?_
          ext I j
          change (T 0).2 I j + coeffMatrix F₁ I j + coeffMatrix F₁ I j = (T 0).2 I j
          rw [add_assoc, f2_add_self, add_zero]
        right_inv := fun K => by
          dsimp [shift]
          refine Prod.ext rfl ?_
          ext I j
          change K.2 I j + coeffMatrix F₁ I j + coeffMatrix F₁ I j = K.2 I j
          rw [add_assoc, f2_add_self, add_zero] }
    exact e.bijective
  refine ⟨?_, FinDist.map_bijective_unifType shift hbij⟩
  rw [dprmlpn_eq_avg_keySwitch_zero, finDist_bind_map_ic]
  refine congrArg (FinDist.bind _) (funext fun S_out => ?_)
  -- For fixed `S_out`, `(piFintype (Fin 1) ...).map shift = sampleKeySwitchKey S_out F₁`:
  have hpi1 : ∀ (d : FinDist (KeySwitchKey D m₁ n)),
      (FinDist.piFintype fun _ : Fin 1 => d).map (fun T => T 0) = d := by
    intro d
    ext K
    rw [FinDist.pmf_map_fintype]
    have hf : Finset.univ.filter (fun T : Fin 1 → KeySwitchKey D m₁ n => T 0 = K) =
        {fun _ => K} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by funext ι; rw [Subsingleton.elim ι 0, h], fun h => by rw [h]⟩
    rw [hf, Finset.sum_singleton, FinDist.pmf_piFintype]
    simp
  have hcomp :
      (FinDist.piFintype fun _ : Fin 1 =>
        sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
          S_out (fun _ : Fin n => (0 : RM D m₁))).map shift =
      ((FinDist.piFintype fun _ : Fin 1 =>
        sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
          S_out (fun _ : Fin n => (0 : RM D m₁))).map (fun T => T 0)).map
        (fun K => (K.1, K.2 + coeffMatrix F₁)) := by
    rw [← finDist_map_comp_ic]; rfl
  rw [hcomp, hpi1]
  unfold sampleKeySwitchKey
  rw [finDist_bind_map_ic]
  refine congrArg (FinDist.bind _) (funext fun U_op => ?_)
  rw [← finDist_map_comp_ic]
  congr 1; funext E_op
  dsimp [Function.comp, makeKeySwitchKey]
  refine Prod.ext rfl ?_
  ext I j
  simp only [Matrix.add_apply, coeffMatrix]
  change (coeffMatrix U_op * S_out) I j + (0 : F2) + (E_op j).1.coeff I.1 + (F₁ j).1.coeff I.1 =
    (coeffMatrix U_op * S_out) I j + (F₁ j).1.coeff I.1 + (E_op j).1.coeff I.1
  ring

/-- Reducible two-table variable-count vector on `Fin 2` so `twoTableMVec m₁ m₂ 0` and
`twoTableMVec m₁ m₂ 1` are definitionally `m₁` and `m₂` at `reducible` transparency. -/
@[reducible] def twoTableMVec (m₁ m₂ : ℕ) (ι : Fin 2) : ℕ :=
  match ι.1 with
  | 0 => m₁
  | _ => m₂

/-- Two-table (`c = 2`) key-switching shift: adding `(0, coeffMatrix F₁)` and `(0, coeffMatrix F₂)`
maps `DPRMLPNReal` to `S_out ← Unif; (sampleKeySwitchKey S_out F₁).prod (sampleKeySwitchKey S_out F₂)`
and maps `DPRMLPNUnif` to `(unifType (KeySwitchKey D* m₁ n)).prod (unifType (KeySwitchKey D* m₂ n))`. -/
lemma dprmlpn_two_table_shift {n m₁ m₂ dStar h_mask L_sum : ℕ}
    (F₁ : Fin n → RM (h_mask * dStar) m₁)
    (F₂ : Fin n → RM (h_mask * dStar) m₂) :
    let D := h_mask * dStar
    let mVec : Fin 2 → ℕ := twoTableMVec m₁ m₂
    let shift : (∀ ι : Fin 2, CoeffMat D (mVec ι) n × CoeffMat D (mVec ι) n) →
        KeySwitchKey D m₁ n × KeySwitchKey D m₂ n :=
      fun T => (((T 0).1, (T 0).2 + coeffMatrix F₁), ((T 1).1, (T 1).2 + coeffMatrix F₂))
    (DPRMLPNReal n n mVec dStar h_mask L_sum).map shift =
      ((FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_out =>
        (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F₁).prod
        (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F₂)) ∧
    (DPRMLPNUnif n n mVec dStar h_mask).map shift =
      (FinDist.unifType (KeySwitchKey D m₁ n)).prod
      (FinDist.unifType (KeySwitchKey D m₂ n)) := by
  dsimp only
  let D := h_mask * dStar
  let mVec : Fin 2 → ℕ := twoTableMVec m₁ m₂
  let shift : (∀ ι : Fin 2, CoeffMat D (mVec ι) n × CoeffMat D (mVec ι) n) →
      KeySwitchKey D m₁ n × KeySwitchKey D m₂ n :=
    fun T => (((T 0).1, (T 0).2 + coeffMatrix F₁), ((T 1).1, (T 1).2 + coeffMatrix F₂))
  let unshift (p : KeySwitchKey D m₁ n × KeySwitchKey D m₂ n) :
      ∀ ι : Fin 2, CoeffMat D (mVec ι) n × CoeffMat D (mVec ι) n :=
    fun ι =>
      match ι with
      | ⟨0, _⟩ => (p.1.1, p.1.2 + coeffMatrix F₁)
      | ⟨_ + 1, _⟩ => (p.2.1, p.2.2 + coeffMatrix F₂)
  have hbij : Function.Bijective shift := by
    let e : (∀ ι : Fin 2, CoeffMat D (mVec ι) n × CoeffMat D (mVec ι) n) ≃
        KeySwitchKey D m₁ n × KeySwitchKey D m₂ n :=
      { toFun := shift
        invFun := unshift
        left_inv := fun T => by
          funext ι
          rcases ι with ⟨_ | k, hk⟩
          · change ((T 0).1, (T 0).2 + coeffMatrix F₁ + coeffMatrix F₁) = T 0
            refine Prod.ext rfl ?_
            ext I r
            change (T 0).2 I r + coeffMatrix F₁ I r + coeffMatrix F₁ I r = (T 0).2 I r
            rw [add_assoc, f2_add_self, add_zero]
          · have hk0 : k = 0 := by omega
            subst hk0
            change ((T 1).1, (T 1).2 + coeffMatrix F₂ + coeffMatrix F₂) = T 1
            refine Prod.ext rfl ?_
            ext I r
            change (T 1).2 I r + coeffMatrix F₂ I r + coeffMatrix F₂ I r = (T 1).2 I r
            rw [add_assoc, f2_add_self, add_zero]
        right_inv := fun ⟨K₁, K₂⟩ => by
          dsimp [shift, unshift]
          refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
          · ext I r
            change K₁.2 I r + coeffMatrix F₁ I r + coeffMatrix F₁ I r = K₁.2 I r
            rw [add_assoc, f2_add_self, add_zero]
          · ext I r
            change K₂.2 I r + coeffMatrix F₂ I r + coeffMatrix F₂ I r = K₂.2 I r
            rw [add_assoc, f2_add_self, add_zero] }
    exact e.bijective
  refine ⟨?_, ?_⟩
  · rw [dprmlpn_eq_avg_keySwitch_zero, finDist_bind_map_ic]
    refine congrArg (FinDist.bind _) (funext fun S_out => ?_)
    let d_fam : ∀ ι : Fin 2, FinDist (KeySwitchKey D (mVec ι) n) :=
      fun ι => sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
        S_out (fun _ : Fin n => (0 : RM D (mVec ι)))
    have hpi2 :
        (FinDist.piFintype d_fam).map (fun T => (T 0, T 1)) =
          (d_fam 0).prod (d_fam 1) := by
      ext ⟨a₁, a₂⟩
      rw [FinDist.pmf_map_fintype, pmf_prod_eq]
      let pairT : ∀ ι : Fin 2, KeySwitchKey D (mVec ι) n := fun ι =>
        match ι with
        | ⟨0, _⟩ => a₁
        | ⟨_ + 1, _⟩ => a₂
      have hf : Finset.univ.filter (fun T : ∀ ι : Fin 2, KeySwitchKey D (mVec ι) n =>
          (T 0, T 1) = (a₁, a₂)) = {pairT} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h0, h1⟩
          funext ι
          rcases ι with ⟨_ | k, hk⟩
          · exact h0
          · have hk0 : k = 0 := by omega
            subst hk0; exact h1
        · intro h; subst h; exact ⟨rfl, rfl⟩
      rw [hf, Finset.sum_singleton, FinDist.pmf_piFintype, Fin.prod_univ_two]
    have hcomp :
        (FinDist.piFintype d_fam).map shift =
          ((FinDist.piFintype d_fam).map (fun T => (T 0, T 1))).map
            (fun p : KeySwitchKey D m₁ n × KeySwitchKey D m₂ n =>
              ((p.1.1, p.1.2 + coeffMatrix F₁), (p.2.1, p.2.2 + coeffMatrix F₂))) := by
      rw [← finDist_map_comp_ic]; rfl
    change (FinDist.piFintype d_fam).map shift = _
    rw [hcomp, hpi2]
    have hsh1 : (d_fam 0).map (fun K : KeySwitchKey D m₁ n => (K.1, K.2 + coeffMatrix F₁)) =
        sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F₁ := by
      change (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
        S_out (fun _ : Fin n => (0 : RM D m₁))).map _ = _
      unfold sampleKeySwitchKey
      rw [finDist_bind_map_ic]
      refine congrArg (FinDist.bind _) (funext fun U_op => ?_)
      rw [← finDist_map_comp_ic]; congr 1; funext E_op
      dsimp [Function.comp, makeKeySwitchKey]; refine Prod.ext rfl ?_
      ext I j; simp only [Matrix.add_apply, coeffMatrix]
      change (coeffMatrix U_op * S_out) I j + (0 : F2) + (E_op j).1.coeff I.1 + (F₁ j).1.coeff I.1 =
        (coeffMatrix U_op * S_out) I j + (F₁ j).1.coeff I.1 + (E_op j).1.coeff I.1
      ring
    have hsh2 : (d_fam 1).map (fun K : KeySwitchKey D m₂ n => (K.1, K.2 + coeffMatrix F₂)) =
        sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F₂ := by
      change (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
        S_out (fun _ : Fin n => (0 : RM D m₂))).map _ = _
      unfold sampleKeySwitchKey
      rw [finDist_bind_map_ic]
      refine congrArg (FinDist.bind _) (funext fun U_op => ?_)
      rw [← finDist_map_comp_ic]; congr 1; funext E_op
      dsimp [Function.comp, makeKeySwitchKey]; refine Prod.ext rfl ?_
      ext I j; simp only [Matrix.add_apply, coeffMatrix]
      change (coeffMatrix U_op * S_out) I j + (0 : F2) + (E_op j).1.coeff I.1 + (F₂ j).1.coeff I.1 =
        (coeffMatrix U_op * S_out) I j + (F₂ j).1.coeff I.1 + (E_op j).1.coeff I.1
      ring
    rw [← hsh1, ← hsh2, finDist_prod_eq_bind, finDist_prod_eq_bind,
      finDist_bind_map_ic, finDist_map_bind_ic]
    refine congrArg (FinDist.bind _) (funext fun K₁ => ?_)
    rw [← finDist_map_comp_ic, ← finDist_map_comp_ic]; rfl
  · unfold DPRMLPNUnif
    exact (FinDist.map_bijective_unifType shift hbij).trans
      (finDist_unifType_prod (α := KeySwitchKey D m₁ n) (β := KeySwitchKey D m₂ n))

/-- Public-key and challenge-ciphertext `DLPN` hybrid bound (`H_{2L+1}^{(1)} ↔ H_{2L+1}^{(0)}`,
`security.tex`):
Once `evk` is sampled from any fixed distribution `dEvk : FinDist EVK` independent of `(pk, S_init)`,
distinguishing `(pk, evk, Enc(pk, 1))` from `(pk, evk, Enc(pk, 0))` in time `T_Adv` reduces via
`2(n + 1)` normal-form `DLPN` steps (`n` columns of `B₀` for `b = 1` and `b = 0`, plus `2` challenge
steps `H_{2L+2}^{(b)} ↔ H_{2L+3}^{(b)}` where `H_{2L+3}^{(1)} = H_{2L+3}^{(0)}`) and ACPS normal-form
conversion (`acps_normal_form_dlpn`) to `DLPN_{n₀, 2 n₀ + n, p₀}` with advantage loss `2(n + 1) / glProb n₀`. -/
private lemma piFintype_map_dep {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [DecidableEq β]
    (d : FinDist α) (f : ι → α → β) :
    FinDist.piFintype (fun i : ι => d.map (f i)) =
      (FinDist.piFintype fun _ : ι => d).map (fun cols i => f i (cols i)) := by
  ext w
  rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
  simp_rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype, Finset.sum_filter]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun cols _ => ?_
  by_cases hw : (fun i => f i (cols i)) = w
  · rw [if_pos hw]
    exact Finset.prod_congr rfl fun i _ => if_pos (congrFun hw i)
  · rw [if_neg hw]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private lemma prod_map_fst_ic {X Y : Type*} (d₁ : FinDist X) (d₂ : FinDist Y) :
    (d₁.prod d₂).map Prod.fst = d₁ := by
  ext x
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    finDist_prod_eq_bind, FinDist.prob_bind]
  unfold FinDist.prob
  refine FinDist.expect_congr d₁ fun a _ => ?_
  rw [FinDist.expect_map]
  exact (FinDist.expect_congr d₂ fun _ _ => by simp).trans (FinDist.expect_const d₂ _)

private lemma prod_map_snd_ic {X Y : Type*} (d₁ : FinDist X) (d₂ : FinDist Y) :
    (d₁.prod d₂).map Prod.snd = d₂ := by
  ext y
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    finDist_prod_eq_bind, FinDist.prob_bind]
  unfold FinDist.prob
  exact (FinDist.expect_congr d₁ fun _ _ => by
    rw [FinDist.expect_map]).trans (FinDist.expect_const d₁ _)

private lemma map_const_eq_pure_ic {X Y : Type*} (d : FinDist X) (y : Y) :
    d.map (fun _ => y) = FinDist.pure y := by
  ext z
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map, prob_pure_eq]
  unfold FinDist.prob
  exact FinDist.expect_const d _

private lemma admissible_pull_of_pk_evk_ct_coins
    {α Ω EVK : Type} [AddCommGroup α] [beα : BitEncoding α] [LinearBitEncoding α]
    [beEVK : BitEncoding EVK] {n₀ n T_ovhd : ℕ}
    (𝓜 : CompModel)
    (D : FinDist.Distinguisher (PubKey n₀ n × EVK × Ct n₀ n)) (hAdm : 𝓜.Admissible D)
    (R : α → FinDist (PubKey n₀ n × EVK × Ct n₀ n))
    (dCoins : FinDist Ω)
    (pkLin : Ω → α → PubKey n₀ n) (pkConst : Ω → PubKey n₀ n)
    (evkOf : Ω → EVK)
    (ctLin : Ω → α → Ct n₀ n) (ctConst : Ω → Ct n₀ n)
    (hT : 1 ≤ T_ovhd) (hw : beα.bitLen ≤ T_ovhd)
    (hpk0 : ∀ ω, pkLin ω 0 = 0) (hpkAdd : ∀ ω x y, pkLin ω (x + y) = pkLin ω x + pkLin ω y)
    (hct0 : ∀ ω, ctLin ω 0 = 0) (hctAdd : ∀ ω x y, ctLin ω (x + y) = ctLin ω x + ctLin ω y)
    (hexp : ∀ x : α, (R x).expect D.acc =
      dCoins.expect (fun ω => D.acc (pkLin ω x + pkConst ω, evkOf ω, ctLin ω x + ctConst ω))) :
    𝓜.Admissible (pullDistinguisher D R T_ovhd) := by
  let bePK : BitEncoding (PubKey n₀ n) := inferInstance
  let beCT : BitEncoding (Ct n₀ n) := inferInstance
  let beOut : BitEncoding (PubKey n₀ n × EVK × Ct n₀ n) := inferInstance
  let sim (ω : Ω) (x : α) : PubKey n₀ n × EVK × Ct n₀ n :=
    (pkLin ω x + pkConst ω, evkOf ω, ctLin ω x + ctConst ω)
  have hker : IsAffineBitKernel beα beOut (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd := by
    refine isAffineBitKernel_of_bitLen_le beα beOut dCoins sim hT hw (fun ω j u v => ?_)
    rw [LinearBitEncoding.equiv_symm_add (α := α), LinearBitEncoding.equiv_symm_zero (α := α)]
    let x := beα.equiv.symm u
    let y := beα.equiv.symm v
    change beOut.equiv (sim ω (x + y)) j + beOut.equiv (sim ω 0) j =
      (beOut.equiv (sim ω x) j + beOut.equiv (sim ω 0) j) +
      (beOut.equiv (sim ω y) j + beOut.equiv (sim ω 0) j)
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · have hleft : ∀ z : α,
          beOut.equiv (sim ω z) (Fin.castAdd (BitEncoding.bitLen (EVK × Ct n₀ n)) j₁) =
            bePK.equiv (pkLin ω z + pkConst ω) j₁ :=
        fun z => Fin.append_left _ _ j₁
      rw [hleft, hleft, hleft, hleft]
      simp only [hpk0 ω, zero_add, hpkAdd ω x y,
        LinearBitEncoding.equiv_add (α := PubKey n₀ n), Pi.add_apply]
      set lx := bePK.equiv (pkLin ω x) j₁
      set ly := bePK.equiv (pkLin ω y) j₁
      set c := bePK.equiv (pkConst ω) j₁
      have hcc : c + c = 0 := f2_add_self c
      calc
        lx + ly + c + c = (lx + ly) + (c + c) := by ring
        _ = lx + ly := by rw [hcc, add_zero]
        _ = (lx + (c + c)) + (ly + (c + c)) := by rw [hcc, add_zero, add_zero]
        _ = (lx + c + c) + (ly + c + c) := by ring
    · refine Fin.addCases (fun j_evk => ?_) (fun j_ct => ?_) j₂
      · have hmid : ∀ z : α,
            beOut.equiv (sim ω z)
              (Fin.natAdd bePK.bitLen (Fin.castAdd beCT.bitLen j_evk)) =
              beEVK.equiv (evkOf ω) j_evk := by
          intro z
          exact (Fin.append_right _ _ _).trans (Fin.append_left _ _ j_evk)
        rw [hmid, hmid, hmid, hmid]
        simp only [f2_add_self, add_zero]
      · have hright : ∀ z : α,
            beOut.equiv (sim ω z)
              (Fin.natAdd bePK.bitLen (Fin.natAdd beEVK.bitLen j_ct)) =
              beCT.equiv (ctLin ω z + ctConst ω) j_ct := by
          intro z
          exact (Fin.append_right _ _ _).trans (Fin.append_right _ _ j_ct)
        rw [hright, hright, hright, hright]
        simp only [hct0 ω, zero_add, hctAdd ω x y,
          LinearBitEncoding.equiv_add (α := Ct n₀ n), Pi.add_apply]
        set lx := beCT.equiv (ctLin ω x) j_ct
        set ly := beCT.equiv (ctLin ω y) j_ct
        set c := beCT.equiv (ctConst ω) j_ct
        have hcc : c + c = 0 := f2_add_self c
        calc
          lx + ly + c + c = (lx + ly) + (c + c) := by ring
          _ = lx + ly := by rw [hcc, add_zero]
          _ = (lx + (c + c)) + (ly + (c + c)) := by rw [hcc, add_zero, add_zero]
          _ = (lx + c + c) + (ly + c + c) := by ring
  have h1 : 𝓜.Admissible (pullDistinguisher D (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd) :=
    𝓜.affine_pull_closed D _ T_ovhd hAdm hker
  refine 𝓜.mono_time (pullDistinguisher D (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd)
    (pullDistinguisher D R T_ovhd) ?_ le_rfl h1
  funext x
  dsimp [pullDistinguisher, pullDistinguisherPrelim]
  rw [FinDist.expect_map, ← hexp x]

lemma pk_challenge_dlpn_bound {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) {EVK : Type} [BitEncoding EVK]
    (dEvk : FinDist EVK)
    (T_evk_sim : ℕ)
    (D_adv : FinDist.Distinguisher (PubKey n₀ n × EVK × Ct n₀ n)) :
    let view (b : F2) : FinDist (PubKey n₀ n × EVK × Ct n₀ n) :=
      (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, _S_init⟩ =>
        dEvk.bind fun evk =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    ∃ D_lpn : FinDist.Distinguisher
        (Matrix (Fin (2 * n₀ + n)) (Fin n₀) F2 × (Fin (2 * n₀ + n) → F2)),
      D_lpn.time ≤ D_adv.time + (T_evk_sim + 3 * (n₀ + n + 1) ^ 3) ∧
      (∀ 𝓜 : CompModel, 𝓜.Admissible D_adv → 𝓜.Admissible D_lpn) ∧
      FinDist.adv (view 1) (view 0) D_adv.acc ≤
        (2 * ((n + 1 : ℕ) : ℝ) / glProb n₀) *
          FinDist.adv
            (DLPNReal n₀ (2 * n₀ + n) (lowNoiseRate n₀)
              (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
            (DLPNUnif n₀ (2 * n₀ + n)) D_lpn.acc := by
  dsimp only
  let p₀ := lowNoiseRate n₀
  let hp0 := lowNoiseRate_nonneg n₀
  let hp1 := lowNoiseRate_le_one hn₀
  have hp_eq : freshNoiseRate n₀ = p₀ := rfl
  let view (b : F2) : FinDist (PubKey n₀ n × EVK × Ct n₀ n) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, _S_init⟩ =>
      dEvk.bind fun evk =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  -- Hybrid `pkColHybrid k` (`0 ≤ k ≤ n`): columns `< k` of `B₀` are uniform in `𝔽₂^{n₀}`,
  -- columns `≥ k` of `B₀` are `A₀.mulVec s_j + e_j` with `s_j, e_j ← Ber(p₀)^{n₀}`:
  let pkColDist (k : ℕ) : FinDist (PubKey n₀ n) :=
    (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).bind fun A₀ =>
      (FinDist.piFintype fun j : Fin n =>
        if j.1 < k then
          FinDist.unifType (Fin n₀ → F2)
        else
          (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s_j =>
            (FinDist.berVec n₀ p₀ hp0 hp1).map fun e_j => A₀.mulVec s_j + e_j).map
        fun cols => (A₀, Matrix.of (fun i j => cols j i))
  -- Verify `(pkKeyGenDist n₀ n hn₀).map Prod.fst = pkColDist 0`:
  have hpk_zero : (pkKeyGenDist n₀ n hn₀).map Prod.fst = pkColDist 0 := by
    unfold pkKeyGenDist
    simp_rw [finDist_bind_map_ic]
    -- Commute `S_init` inside `A₀`:
    have hcomm :
        ((FinDist.berMat n₀ n (freshNoiseRate n₀) (freshNoiseRate_nonneg n₀)
          (freshNoiseRate_le_one hn₀)).bind fun S_init =>
          (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).bind fun A₀ =>
            ((FinDist.berMat n₀ n (freshNoiseRate n₀) (freshNoiseRate_nonneg n₀)
              (freshNoiseRate_le_one hn₀)).map fun E₀ => ((A₀, A₀ * S_init + E₀), S_init)).map
              Prod.fst) =
        (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).bind fun A₀ =>
          (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
            (FinDist.berMat n₀ n p₀ hp0 hp1).map fun E₀ => (A₀, A₀ * S_init + E₀) := by
      rw [finDist_bind_comm_ic]
      refine congrArg (FinDist.bind _) (funext fun A₀ => ?_)
      refine congrArg (FinDist.bind _) (funext fun S_init => ?_)
      rw [← finDist_map_comp_ic]; rfl
    rw [hcomm]
    dsimp [pkColDist]
    refine congrArg (FinDist.bind _) (funext fun A₀ => ?_)
    -- Factor `berMat n₀ n` into `n` columns for `S_init` and `E₀`:
    ext ⟨A', B'⟩
    rw [FinDist.pmf_bind, FinDist.expect_fintype, FinDist.pmf_map_fintype]
    by_cases hAA : A₀ = A'
    · subst hAA
      -- Both sides equal `∏ j : Fin n, (colDist A₀).pmf (fun i => B' i j)`:
      let colD := (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s_j =>
        (FinDist.berVec n₀ p₀ hp0 hp1).map fun e_j => A₀.mulVec s_j + e_j
      have hrhs :
          (∑ cols ∈ Finset.univ.filter
              (fun cols : Fin n → Fin n₀ → F2 =>
                ((A₀, Matrix.of (fun i j => cols j i)) : PubKey n₀ n) = (A₀, B')),
            (FinDist.piFintype fun _ : Fin n => colD).pmf cols) =
          ∏ j : Fin n, colD.pmf (fun i => B' i j) := by
        have hf :
            Finset.univ.filter
              (fun cols : Fin n → Fin n₀ → F2 =>
                ((A₀, Matrix.of (fun i j => cols j i)) : PubKey n₀ n) = (A₀, B')) =
            {fun j i => B' i j} := by
          ext cols
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, true_and,
            Finset.mem_singleton]
          exact ⟨fun h => by ext j i; exact congrFun (congrFun h i) j,
                 fun h => by subst h; ext i j; rfl⟩
        rw [hf, Finset.sum_singleton, FinDist.pmf_piFintype]
      rw [hrhs]
      -- LHS: for fixed `S_init`, `E₀ = B' + A₀ * S_init` is unique!
      have hlhs_S : ∀ S_init : Matrix (Fin n₀) (Fin n) F2,
          ((FinDist.berMat n₀ n p₀ hp0 hp1).map fun E₀ => ((A₀, A₀ * S_init + E₀) : PubKey n₀ n)).pmf
            (A₀, B') =
          (FinDist.berMat n₀ n p₀ hp0 hp1).pmf (B' + A₀ * S_init) := by
        intro S_init
        rw [FinDist.pmf_map_fintype]
        have hf : Finset.univ.filter
            (fun E₀ : Matrix (Fin n₀) (Fin n) F2 =>
              ((A₀, A₀ * S_init + E₀) : PubKey n₀ n) = (A₀, B')) =
            {B' + A₀ * S_init} := by
          ext E₀
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, true_and,
            Finset.mem_singleton]
          constructor
          · intro h; ext i j
            have hij : (A₀ * S_init) i j + E₀ i j = B' i j := congrFun (congrFun h i) j
            change E₀ i j = B' i j + (A₀ * S_init) i j
            calc
              E₀ i j = ((A₀ * S_init) i j + (A₀ * S_init) i j) + E₀ i j := by
                rw [f2_add_self, zero_add]
              _ = ((A₀ * S_init) i j + E₀ i j) + (A₀ * S_init) i j := by ring
              _ = B' i j + (A₀ * S_init) i j := by rw [hij]
          · intro h; subst h; ext i j
            change (A₀ * S_init) i j + (B' i j + (A₀ * S_init) i j) = B' i j
            calc
              (A₀ * S_init) i j + (B' i j + (A₀ * S_init) i j) =
                  ((A₀ * S_init) i j + (A₀ * S_init) i j) + B' i j := by ring
              _ = B' i j := by rw [f2_add_self, zero_add]
        rw [hf, Finset.sum_singleton]
      simp_rw [hlhs_S]
      have hberMat_pmf : ∀ M : Matrix (Fin n₀) (Fin n) F2,
          (FinDist.berMat n₀ n p₀ hp0 hp1).pmf M =
          ∏ j : Fin n, (FinDist.berVec n₀ p₀ hp0 hp1).pmf (fun i => M i j) := by
        intro M
        unfold FinDist.berMat FinDist.berVec
        change ((FinDist.piFintype fun _ : Fin n₀ × Fin n => FinDist.ber p₀ hp0 hp1).map
          (fun f : Fin n₀ × Fin n → F2 => Matrix.of (fun i j => f (i, j)))).pmf M = _
        rw [FinDist.pmf_map_fintype]
        have hf : Finset.univ.filter
            (fun f : Fin n₀ × Fin n → F2 =>
              Matrix.of (fun i j => f (i, j)) = M) = {fun ij => M ij.1 ij.2} := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by ext ⟨i, j⟩; exact congrFun (congrFun h i) j,
                 fun h => by subst h; ext i j; rfl⟩
        rw [hf, Finset.sum_singleton, FinDist.pmf_piFintype]
        simp_rw [FinDist.pmf_piFintype]
        rw [Fintype.prod_prod_type, Finset.prod_comm]
      simp_rw [hberMat_pmf]
      -- Equivalence `Matrix (Fin n₀) (Fin n) F2 ≃ (Fin n → Fin n₀ → F2)` (`S_init ↦ fun j i => S_init i j`):
      let eColM : Matrix (Fin n₀) (Fin n) F2 ≃ (Fin n → Fin n₀ → F2) :=
        { toFun := fun M j i => M i j
          invFun := fun cols => Matrix.of (fun i j => cols j i)
          left_inv := fun M => by ext i j; rfl
          right_inv := fun cols => by ext j i; rfl }
      rw [← Equiv.sum_comp eColM.symm]
      have hcol_prod :
          (∑ cols : Fin n → Fin n₀ → F2,
            (∏ j : Fin n, (FinDist.berVec n₀ p₀ hp0 hp1).pmf (fun i => eColM.symm cols i j)) *
              (∏ j : Fin n, (FinDist.berVec n₀ p₀ hp0 hp1).pmf
                (fun i => (B' + A₀ * eColM.symm cols) i j))) =
          ∏ j : Fin n, colD.pmf (fun i => B' i j) := by
        let fCol (j : Fin n) (s_j : Fin n₀ → F2) : ℝ :=
          (FinDist.berVec n₀ p₀ hp0 hp1).pmf s_j *
            (FinDist.berVec n₀ p₀ hp0 hp1).pmf (fun i => B' i j + (A₀.mulVec s_j) i)
        have hterm_eq : ∀ (cols : Fin n → Fin n₀ → F2) (j : Fin n),
            (FinDist.berVec n₀ p₀ hp0 hp1).pmf (fun i => eColM.symm cols i j) *
              (FinDist.berVec n₀ p₀ hp0 hp1).pmf (fun i => (B' + A₀ * eColM.symm cols) i j) =
            fCol j (cols j) := by
          intro cols j
          refine congrArg₂ (· * ·) rfl (congrArg _ (funext fun i => ?_))
          simp [eColM, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        simp_rw [← Finset.prod_mul_distrib, hterm_eq]
        refine (Fintype.prod_sum fCol).symm.trans ?_
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [colD, fCol]
        rw [FinDist.pmf_bind, FinDist.expect_fintype]
        refine Finset.sum_congr rfl fun s_j _ => ?_
        congr 1
        rw [FinDist.pmf_map_fintype]
        have hf : Finset.univ.filter
            (fun e_j : Fin n₀ → F2 => A₀.mulVec s_j + e_j = fun i => B' i j) =
            {fun i => B' i j + (A₀.mulVec s_j) i} := by
          ext e_j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; ext i
            have hi : (A₀.mulVec s_j) i + e_j i = B' i j := congrFun h i
            calc
              e_j i = ((A₀.mulVec s_j) i + (A₀.mulVec s_j) i) + e_j i := by
                rw [f2_add_self, zero_add]
              _ = ((A₀.mulVec s_j) i + e_j i) + (A₀.mulVec s_j) i := by ring
              _ = B' i j + (A₀.mulVec s_j) i := by rw [hi]
          · intro h; subst h; ext i
            change (A₀.mulVec s_j) i + (B' i j + (A₀.mulVec s_j) i) = B' i j
            calc
              (A₀.mulVec s_j) i + (B' i j + (A₀.mulVec s_j) i) =
                  ((A₀.mulVec s_j) i + (A₀.mulVec s_j) i) + B' i j := by ring
              _ = B' i j := by rw [f2_add_self, zero_add]
        rw [hf, Finset.sum_singleton]
      exact hcol_prod
    · have hlhs0 : ∀ S_init : Matrix (Fin n₀) (Fin n) F2,
          ((FinDist.berMat n₀ n p₀ hp0 hp1).map fun E₀ => ((A₀, A₀ * S_init + E₀) : PubKey n₀ n)).pmf
            (A', B') = 0 := by
        intro S_init
        rw [FinDist.pmf_map_fintype]
        have hf : Finset.univ.filter
            (fun E₀ : Matrix (Fin n₀) (Fin n) F2 =>
              ((A₀, A₀ * S_init + E₀) : PubKey n₀ n) = (A', B')) = ∅ := by
          ext E₀; simp [hAA]
        rw [hf, Finset.sum_empty]
      simp_rw [hlhs0, mul_zero, Finset.sum_const_zero]
      have hf2 : Finset.univ.filter
          (fun cols : Fin n → Fin n₀ → F2 =>
            ((A₀, Matrix.of (fun i j => cols j i)) : PubKey n₀ n) = (A', B')) = ∅ := by
        ext cols; simp [hAA]
      rw [hf2, Finset.sum_empty]
  -- Verify `pkColDist n = unifType (PubKey n₀ n)`:
  have hpk_n : pkColDist n = FinDist.unifType (PubKey n₀ n) := by
    dsimp [pkColDist]
    have hlt : ∀ j : Fin n, j.1 < n := fun j => j.2
    simp_rw [if_pos (hlt _)]
    rw [FinDist.piFintype_unifType]
    let eB : (Fin n → Fin n₀ → F2) ≃ Matrix (Fin n₀) (Fin n) F2 :=
      { toFun := fun cols => Matrix.of (fun i j => cols j i)
        invFun := fun B j i => B i j
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmapB :
        (FinDist.unifType (Fin n → Fin n₀ → F2)).map
          (fun cols => Matrix.of (fun i j => cols j i)) =
        FinDist.unifType (Matrix (Fin n₀) (Fin n) F2) :=
      FinDist.map_bijective_unifType eB eB.bijective
    rw [finDist_unifType_prod, finDist_prod_eq_bind]
    refine congrArg (FinDist.bind _) (funext fun A₀ => ?_)
    rw [← hmapB, ← finDist_map_comp_ic]; rfl
  -- For each `b ∈ F2` and `j : Fin n`, `pkColDist j` vs `pkColDist (j + 1)` is simulated by
  -- ONE `NormalFormDLPN n₀ n₀ p₀` challenge!
  let viewCol (b : F2) (k : ℕ) : FinDist (PubKey n₀ n × EVK × Ct n₀ n) :=
    (pkColDist k).bind fun pk =>
      dEvk.bind fun evk =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  have hview_eq0 : ∀ b : F2, view b = viewCol b 0 := by
    intro b
    dsimp [view, viewCol]
    rw [← hpk_zero, finDist_map_bind_ic]
  let T_col := T_evk_sim + (n + 2) * n₀ ^ 2
  have hcol_sim : ∀ (b : F2) (j : Fin n),
      ∃ R_col : (Matrix (Fin n₀) (Fin n₀) F2 × (Fin n₀ → F2)) →
          FinDist (PubKey n₀ n × EVK × Ct n₀ n),
        (∀ 𝓜 : CompModel, 𝓜.Admissible D_adv →
          𝓜.Admissible (pullDistinguisher D_adv R_col T_col)) ∧
        (NormalFormDLPNReal n₀ n₀ p₀ hp0 hp1).bind R_col = viewCol b j.1 ∧
        (DLPNUnif n₀ n₀).bind R_col = viewCol b (j.1 + 1) := by
    intro b j
    let R_pk (chall : Matrix (Fin n₀) (Fin n₀) F2 × (Fin n₀ → F2)) : FinDist (PubKey n₀ n) :=
      let A₀ := chall.1
      (FinDist.piFintype fun r : Fin n =>
        if r.1 < j.1 then
          FinDist.unifType (Fin n₀ → F2)
        else if r = j then
          FinDist.pure chall.2
        else
          (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s_r =>
            (FinDist.berVec n₀ p₀ hp0 hp1).map fun e_r => A₀.mulVec s_r + e_r).map
        fun cols => (A₀, Matrix.of (fun i r => cols r i))
    let R_col (chall : Matrix (Fin n₀) (Fin n₀) F2 × (Fin n₀ → F2)) :
        FinDist (PubKey n₀ n × EVK × Ct n₀ n) :=
      (R_pk chall).bind fun pk =>
        dEvk.bind fun evk =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    have hpi_insert : ∀ (d_j : FinDist (Fin n₀ → F2))
        (ds : Fin n → FinDist (Fin n₀ → F2)),
        (d_j.bind fun y_j =>
          FinDist.piFintype fun r : Fin n => if r = j then FinDist.pure y_j else ds r) =
        FinDist.piFintype (fun r : Fin n => if r = j then d_j else ds r) := by
      intro d_j ds
      ext cols
      rw [FinDist.pmf_bind, FinDist.expect_fintype, FinDist.pmf_piFintype]
      simp_rw [FinDist.pmf_piFintype]
      rw [Finset.sum_eq_single (cols j)]
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ
            (fun r => (if r = j then d_j else ds r).pmf (cols r)) (Finset.mem_univ j)]
        simp only [↓reduceIte]
        have hpure1 : (FinDist.pure (cols j)).pmf (cols j) = 1 := by
          rw [← FinDist.prob_eq_pmf, prob_pure_eq, if_pos rfl]
        rw [hpure1, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ j := Finset.ne_of_mem_erase hr
        simp [hne]
      · intro y_j _ hne
        have hzero : (∏ r : Fin n, (if r = j then FinDist.pure y_j else ds r).pmf (cols r)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [if_pos rfl, ← FinDist.prob_eq_pmf, prob_pure_eq, if_neg hne]
        rw [hzero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    refine ⟨R_col, ?_, ?_, ?_⟩
    · intro 𝓜 hAdm
      let dOneCol : FinDist ((Fin n₀ → F2) × (Fin n₀ → F2) × (Fin n₀ → F2)) :=
        (FinDist.unifType (Fin n₀ → F2)).prod
          ((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1))
      let dCoinsCol :=
        (FinDist.piFintype fun _ : Fin n => dOneCol).prod
          (dEvk.prod
            ((FinDist.berVec n₀ p₀ hp0 hp1).prod
              ((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n p₀ hp0 hp1))))
      let colLin (cCols : Fin n → (Fin n₀ → F2) × (Fin n₀ → F2) × (Fin n₀ → F2))
          (chall : Matrix (Fin n₀) (Fin n₀) F2 × (Fin n₀ → F2)) (r : Fin n) : Fin n₀ → F2 :=
        if r.1 < j.1 then 0 else if r = j then chall.2 else chall.1.mulVec (cCols r).2.1
      let colConst (cCols : Fin n → (Fin n₀ → F2) × (Fin n₀ → F2) × (Fin n₀ → F2))
          (r : Fin n) : Fin n₀ → F2 :=
        if r.1 < j.1 then (cCols r).1 else if r = j then 0 else (cCols r).2.2
      have hcolLin_zero : ∀ cCols r, colLin cCols 0 r = 0 := by
        intro cCols r; dsimp [colLin]
        by_cases h1 : r.1 < j.1
        · simp [h1]
        · by_cases h2 : r = j
          · simp [h2]
          · simp [h1, h2, Matrix.zero_mulVec]
      have hcolLin_add : ∀ cCols x y r,
          colLin cCols (x + y) r = colLin cCols x r + colLin cCols y r := by
        intro cCols x y r; dsimp [colLin]
        by_cases h1 : r.1 < j.1
        · simp [h1]
        · by_cases h2 : r = j
          · simp [h2]
          · simp [h1, h2, Matrix.add_mulVec]
      have hRpk_eq : ∀ chall,
          R_pk chall =
            (FinDist.piFintype fun _ : Fin n => dOneCol).map
              (fun cCols =>
                (chall.1, Matrix.of (fun i r => (colLin cCols chall r + colConst cCols r) i))) := by
        intro chall
        dsimp [R_pk]
        have hfac :
            (fun r : Fin n =>
              if r.1 < j.1 then FinDist.unifType (Fin n₀ → F2)
              else if r = j then FinDist.pure chall.2
              else (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s_r =>
                (FinDist.berVec n₀ p₀ hp0 hp1).map fun e_r => chall.1.mulVec s_r + e_r) =
            (fun r : Fin n => dOneCol.map (fun c =>
              if r.1 < j.1 then c.1 else if r = j then chall.2 else chall.1.mulVec c.2.1 + c.2.2)) := by
          ext r : 1
          by_cases h1 : r.1 < j.1
          · simp only [h1, ↓reduceIte]
            exact (prod_map_fst_ic _ _).symm
          · by_cases h2 : r = j
            · simp only [if_neg h1, if_pos h2]
              exact (map_const_eq_pure_ic dOneCol chall.2).symm
            · simp only [h1, h2, ↓reduceIte]
              have hsnd := prod_map_snd_ic (FinDist.unifType (Fin n₀ → F2))
                ((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1))
              have hpr :
                  (((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n₀ p₀ hp0 hp1)).map
                    (fun se => chall.1.mulVec se.1 + se.2)) =
                  ((FinDist.berVec n₀ p₀ hp0 hp1).bind fun s_r =>
                    (FinDist.berVec n₀ p₀ hp0 hp1).map fun e_r => chall.1.mulVec s_r + e_r) := by
                rw [finDist_prod_eq_bind, finDist_bind_map_ic]
                refine congrArg (FinDist.bind _) (funext fun s_r => ?_)
                rw [← finDist_map_comp_ic]; rfl
              rw [← hpr, ← hsnd, ← finDist_map_comp_ic]; rfl
        rw [hfac, piFintype_map_dep, ← finDist_map_comp_ic]
        refine congrArg (fun g => (FinDist.piFintype fun _ : Fin n => dOneCol).map g)
          (funext fun cCols => Prod.ext rfl ?_)
        ext i r
        dsimp [Function.comp, colLin, colConst]
        by_cases h1 : r.1 < j.1
        · simp [h1]
        · by_cases h2 : r = j
          · simp [h2]
          · simp [h1, h2]
      have hT1 : 1 ≤ T_col := by
        dsimp [T_col]
        have : 1 ≤ n₀ ^ 2 := Nat.one_le_pow 2 n₀ hn₀
        nlinarith
      have hw : BitEncoding.bitLen (Matrix (Fin n₀) (Fin n₀) F2 × (Fin n₀ → F2)) ≤ T_col := by
        change n₀ * n₀ + n₀ ≤ T_evk_sim + (n + 2) * n₀ ^ 2
        nlinarith
      refine admissible_pull_of_pk_evk_ct_coins 𝓜 D_adv hAdm R_col dCoinsCol
        (fun ω chall => (chall.1, Matrix.of (fun i r => colLin ω.1 chall r i)))
        (fun ω => (0, Matrix.of (fun i r => colConst ω.1 r i)))
        (fun ω => ω.2.1)
        (fun ω chall =>
          (chall.1.transpose.mulVec ω.2.2.1,
           (Matrix.of (fun i r => colLin ω.1 chall r i)).transpose.mulVec ω.2.2.1))
        (fun ω =>
          (ω.2.2.2.1,
           fun r => ((Matrix.of (fun i r' => colConst ω.1 r' i)).transpose.mulVec ω.2.2.1) r +
             ω.2.2.2.2 r + b))
        hT1 hw
        (fun ω => Prod.ext rfl (by ext i r; simp [hcolLin_zero]))
        (fun ω x y => Prod.ext rfl (by ext i r; simp [hcolLin_add]))
        (fun ω => Prod.ext (by simp) (by
          have h0 : Matrix.of (fun i r => colLin ω.1 0 r i) = 0 := by ext i r; simp [hcolLin_zero]
          simp [h0]))
        (fun ω x y => Prod.ext
          (by change (x.1 + y.1).transpose.mulVec ω.2.2.1 = _; rw [Matrix.transpose_add, Matrix.add_mulVec]; rfl)
          (by
            have hm : Matrix.of (fun i r => colLin ω.1 (x + y) r i) =
                Matrix.of (fun i r => colLin ω.1 x r i) + Matrix.of (fun i r => colLin ω.1 y r i) := by
              ext i r; simp [hcolLin_add]
            rw [hm, Matrix.transpose_add, Matrix.add_mulVec]; rfl))
        (fun chall => ?_)
      dsimp [R_col, encDist, dCoinsCol]
      rw [hRpk_eq chall]
      simp only [FinDist.expect_bind, FinDist.expect_map, FinDist.expect_prod]
      refine FinDist.expect_congr _ fun cCols _ =>
        FinDist.expect_congr _ fun evk _ =>
          FinDist.expect_congr _ fun ξ _ =>
            FinDist.expect_congr _ fun e_u _ =>
              FinDist.expect_congr _ fun e_v _ => ?_
      congr 1
      refine Prod.ext (Prod.ext (by simp) (by ext i r; simp)) (Prod.ext rfl (Prod.ext rfl ?_))
      ext r
      have hm : Matrix.of (fun i r' => (colLin cCols chall r' + colConst cCols r') i) =
          Matrix.of (fun i r' => colLin cCols chall r' i) +
          Matrix.of (fun i r' => colConst cCols r' i) := by ext i r'; rfl
      rw [hm, Matrix.transpose_add, Matrix.add_mulVec]
      simp only [Pi.add_apply, add_assoc]
    -- Prove `(dChall.bind R_pk) = pkColDist ...` for both `NormalFormDLPNReal` and `DLPNUnif`:
    · dsimp [R_col, viewCol]
      rw [← finDist_bind_assoc_ic]
      refine congrArg (fun d : FinDist (PubKey n₀ n) => d.bind _) ?_
      -- Show `(NormalFormDLPNReal n₀ n₀ p₀ hp0 hp1).bind R_pk = pkColDist j.1`:
      unfold NormalFormDLPNReal SLPN
      rw [finDist_bind_comm_ic, finDist_bind_assoc_ic]
      dsimp [pkColDist]
      refine congrArg (FinDist.bind _) (funext fun A₀ => ?_)
      have hrew_inner :
          (((FinDist.berVec n₀ p₀ hp0 hp1).bind fun s =>
            (FinDist.berVec n₀ p₀ hp0 hp1).map fun e => (A₀, A₀.mulVec s + e)).bind R_pk) =
          (((FinDist.berVec n₀ p₀ hp0 hp1).bind fun s =>
            (FinDist.berVec n₀ p₀ hp0 hp1).map fun e => A₀.mulVec s + e).bind fun y_j =>
            R_pk (A₀, y_j)) := by
        simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      rw [hrew_inner]
      let dCol := (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s =>
        (FinDist.berVec n₀ p₀ hp0 hp1).map fun e => A₀.mulVec s + e
      dsimp [R_pk]
      rw [← finDist_bind_map_ic]
      congr 1
      let dsOther (r : Fin n) : FinDist (Fin n₀ → F2) :=
        if r.1 < j.1 then FinDist.unifType (Fin n₀ → F2) else dCol
      have hcond1 : ∀ y_j : Fin n₀ → F2,
          (fun r : Fin n =>
            if r.1 < j.1 then FinDist.unifType (Fin n₀ → F2)
            else if r = j then FinDist.pure y_j
            else dCol) =
          (fun r : Fin n => if r = j then FinDist.pure y_j else dsOther r) := by
        intro y_j; ext r; dsimp [dsOther]
        by_cases hrj : r = j
        · subst hrj; simp
        · by_cases hlt : r.1 < j.1 <;> simp [hrj, hlt]
      refine (congrArg (FinDist.bind dCol)
        (funext fun y_j => congrArg FinDist.piFintype (hcond1 y_j))).trans ?_
      rw [hpi_insert dCol dsOther]
      congr 1; ext r; dsimp [dsOther]
      by_cases hrj : r = j
      · subst hrj
        rw [if_pos rfl, if_neg (Nat.lt_irrefl _)]
      · rw [if_neg hrj]
    · dsimp [R_col, viewCol]
      rw [← finDist_bind_assoc_ic]
      refine congrArg (fun d : FinDist (PubKey n₀ n) => d.bind _) ?_
      unfold DLPNUnif
      rw [finDist_unifType_prod, finDist_prod_eq_bind, finDist_bind_assoc_ic]
      dsimp [pkColDist]
      refine congrArg (FinDist.bind _) (funext fun A₀ => ?_)
      rw [finDist_map_bind_ic]
      let dCol := (FinDist.berVec n₀ p₀ hp0 hp1).bind fun s =>
        (FinDist.berVec n₀ p₀ hp0 hp1).map fun e => A₀.mulVec s + e
      dsimp [R_pk]
      rw [← finDist_bind_map_ic]
      congr 1
      let dsOther (r : Fin n) : FinDist (Fin n₀ → F2) :=
        if r.1 < j.1 then FinDist.unifType (Fin n₀ → F2) else dCol
      have hcond1 : ∀ y_j : Fin n₀ → F2,
          (fun r : Fin n =>
            if r.1 < j.1 then FinDist.unifType (Fin n₀ → F2)
            else if r = j then FinDist.pure y_j
            else dCol) =
          (fun r : Fin n => if r = j then FinDist.pure y_j else dsOther r) := by
        intro y_j; ext r; dsimp [dsOther]
        by_cases hrj : r = j
        · subst hrj; simp
        · by_cases hlt : r.1 < j.1 <;> simp [hrj, hlt]
      refine (congrArg (FinDist.bind (FinDist.unifType (Fin n₀ → F2)))
        (funext fun y_j => congrArg FinDist.piFintype (hcond1 y_j))).trans ?_
      rw [hpi_insert (FinDist.unifType (Fin n₀ → F2)) dsOther]
      congr 1; ext r; dsimp [dsOther]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hval_ne : r.1 ≠ j.1 := fun h => hrj (Fin.ext h)
        have hiff : (r.1 < j.1 + 1) ↔ (r.1 < j.1) := by omega
        by_cases hlt : r.1 < j.1
        · rw [if_neg hrj, if_pos hlt, if_pos (hiff.mpr hlt)]
        · rw [if_neg hrj, if_neg hlt, if_neg (fun h => hlt (hiff.mp h))]
  -- Challenge step `viewCol b n` ↔ uniform `(pk, ct*)` (`viewUnif`):
  let viewUnif : FinDist (PubKey n₀ n × EVK × Ct n₀ n) :=
    (FinDist.unifType (PubKey n₀ n)).bind fun pk =>
      dEvk.bind fun evk =>
        (FinDist.unifType (Ct n₀ n)).map fun ct => (pk, evk, ct)
  let T_ch := T_evk_sim + (n₀ + 1) * (n₀ + n)
  have hchall_sim : ∀ b : F2,
      ∃ R_ch : (Matrix (Fin (n₀ + n)) (Fin n₀) F2 × (Fin (n₀ + n) → F2)) →
          FinDist (PubKey n₀ n × EVK × Ct n₀ n),
        (∀ 𝓜 : CompModel, 𝓜.Admissible D_adv →
          𝓜.Admissible (pullDistinguisher D_adv R_ch T_ch)) ∧
        (NormalFormDLPNReal n₀ (n₀ + n) p₀ hp0 hp1).bind R_ch = viewCol b n ∧
        (DLPNUnif n₀ (n₀ + n)).bind R_ch = viewUnif := by
    intro b
    let splitMat : Matrix (Fin (n₀ + n)) (Fin n₀) F2 ≃ PubKey n₀ n :=
      { toFun := fun M =>
          (Matrix.of (fun i k => M (Fin.castAdd n k) i),
           Matrix.of (fun i j => M (Fin.natAdd n₀ j) i))
        invFun := fun ⟨A₀, B₀⟩ r i =>
          Fin.addCases (fun k => A₀ i k) (fun j => B₀ i j) r
        left_inv := fun M => by
          ext r i
          refine Fin.addCases (fun k => ?_) (fun j => ?_) r
          · simp
          · simp
        right_inv := fun ⟨A₀, B₀⟩ => by
          refine Prod.ext ?_ ?_
          · ext i k; simp
          · ext i j; simp }
    let splitCt (b_bit : F2) : (Fin (n₀ + n) → F2) ≃ Ct n₀ n :=
      { toFun := fun y =>
          (fun k => y (Fin.castAdd n k), fun j => y (Fin.natAdd n₀ j) + b_bit)
        invFun := fun ct =>
          Fin.append ct.1 (fun j => ct.2 j + b_bit)
        left_inv := fun y => by
          ext r
          refine Fin.addCases (fun k => ?_) (fun j => ?_) r
          · simp [Fin.append_left]
          · simp only [Fin.append_right]
            rw [add_assoc, f2_add_self, add_zero]
        right_inv := fun ct => by
          refine Prod.ext ?_ ?_
          · ext k; simp [Fin.append_left]
          · ext j; simp only [Fin.append_right]
            rw [add_assoc, f2_add_self, add_zero] }
    let eAppend : ((Fin n₀ → F2) × (Fin n → F2)) ≃ (Fin (n₀ + n) → F2) :=
      { toFun := fun p => Fin.append p.1 p.2
        invFun := fun y => (fun k => y (Fin.castAdd n k), fun j => y (Fin.natAdd n₀ j))
        left_inv := fun ⟨u, v⟩ => by
          refine Prod.ext ?_ ?_
          · ext k; simp [Fin.append_left]
          · ext j; simp [Fin.append_right]
        right_inv := fun y => by
          ext r
          refine Fin.addCases (fun k => ?_) (fun j => ?_) r
          · simp [Fin.append_left]
          · simp [Fin.append_right] }
    have hber_append :
        FinDist.berVec (n₀ + n) p₀ hp0 hp1 =
          ((FinDist.berVec n₀ p₀ hp0 hp1).prod (FinDist.berVec n p₀ hp0 hp1)).map eAppend := by
      ext y
      rw [FinDist.pmf_map_fintype]
      have hf : Finset.univ.filter (fun p => eAppend p = y) = {eAppend.symm y} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => by rw [← h, eAppend.symm_apply_apply],
               fun h => by rw [h, eAppend.apply_symm_apply]⟩
      rw [hf, Finset.sum_singleton, pmf_prod_eq]
      unfold FinDist.berVec
      rw [FinDist.pmf_piFintype, FinDist.pmf_piFintype, FinDist.pmf_piFintype, Fin.prod_univ_add]
      rfl
    let R_ch (chall : Matrix (Fin (n₀ + n)) (Fin n₀) F2 × (Fin (n₀ + n) → F2)) :
        FinDist (PubKey n₀ n × EVK × Ct n₀ n) :=
      dEvk.map fun evk => (splitMat chall.1, evk, splitCt b chall.2)
    refine ⟨R_ch, ?_, ?_, ?_⟩
    · intro 𝓜 hAdm
      have hT1 : 1 ≤ T_ch := by
        dsimp [T_ch]; nlinarith
      have hw : BitEncoding.bitLen
          (Matrix (Fin (n₀ + n)) (Fin n₀) F2 × (Fin (n₀ + n) → F2)) ≤ T_ch := by
        change (n₀ + n) * n₀ + (n₀ + n) ≤ T_evk_sim + (n₀ + 1) * (n₀ + n)
        nlinarith
      refine admissible_pull_of_pk_evk_ct_coins 𝓜 D_adv hAdm R_ch dEvk
        (fun _ chall => splitMat chall.1)
        (fun _ => 0)
        (fun evk => evk)
        (fun _ chall => (fun k => chall.2 (Fin.castAdd n k), fun r => chall.2 (Fin.natAdd n₀ r)))
        (fun _ => (0, fun _ => b))
        hT1 hw
        (fun _ => Prod.ext (by ext i k; rfl) (by ext i r; rfl))
        (fun _ x y => Prod.ext (by ext i k; rfl) (by ext i r; rfl))
        (fun _ => Prod.ext (by ext k; rfl) (by ext r; rfl))
        (fun _ x y => Prod.ext (by ext k; rfl) (by ext r; rfl))
        (fun chall => ?_)
      dsimp [R_ch]
      rw [FinDist.expect_map]
      refine FinDist.expect_congr dEvk fun evk _ => ?_
      congr 1
      refine Prod.ext (by dsimp [splitMat]; simp)
        (Prod.ext rfl (Prod.ext (by ext k; dsimp [splitCt]; simp) (by ext r; rfl)))
    · dsimp [viewCol, R_ch]
      rw [hpk_n]
      unfold NormalFormDLPNReal SLPN encDist
      have hM_unif :
          FinDist.unifType (Matrix (Fin (n₀ + n)) (Fin n₀) F2) =
            (FinDist.unifType (PubKey n₀ n)).map splitMat.symm :=
        (FinDist.map_bijective_unifType splitMat.symm splitMat.symm.bijective).symm
      rw [hM_unif, hber_append, finDist_bind_comm_ic]
      simp only [finDist_map_eq_bind_pure_ic, finDist_prod_eq_bind,
        finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun pk => ?_)
      simp_rw [finDist_bind_comm_ic (FinDist.berVec n p₀ hp0 hp1) dEvk]
      simp_rw [finDist_bind_comm_ic (FinDist.berVec n₀ p₀ hp0 hp1) dEvk]
      refine congrArg (FinDist.bind _) (funext fun evk => ?_)
      refine congrArg (FinDist.bind _) (funext fun ξ => ?_)
      refine congrArg (FinDist.bind _) (funext fun e_u => ?_)
      refine congrArg (FinDist.bind _) (funext fun e_v => ?_)
      congr 1
      rw [splitMat.apply_symm_apply]
      rcases pk with ⟨A₀, B₀⟩
      have hsymm : ∀ r i, splitMat.symm (A₀, B₀) r i =
          Fin.addCases (fun k => A₀ i k) (fun j => B₀ i j) r := fun _ _ => rfl
      have hct1 : ∀ y k, (splitCt b y).1 k = y (Fin.castAdd n k) := fun _ _ => rfl
      have hct2 : ∀ y j, (splitCt b y).2 j = y (Fin.natAdd n₀ j) + b := fun _ _ => rfl
      have happ : ∀ u v, eAppend (u, v) = Fin.append u v := fun _ _ => rfl
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
      · ext k
        dsimp only
        rw [hct1, happ]
        simp only [Pi.add_apply, Fin.append_left, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, hsymm, Fin.addCases_left]
      · ext j
        dsimp only
        rw [hct2, happ]
        simp only [Pi.add_apply, Fin.append_right, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, hsymm, Fin.addCases_right]
    · dsimp [viewUnif, R_ch]
      unfold DLPNUnif
      have hM_unif :
          FinDist.unifType (Matrix (Fin (n₀ + n)) (Fin n₀) F2) =
            (FinDist.unifType (PubKey n₀ n)).map splitMat.symm :=
        (FinDist.map_bijective_unifType splitMat.symm splitMat.symm.bijective).symm
      have hy_unif :
          FinDist.unifType (Fin (n₀ + n) → F2) =
            (FinDist.unifType (Ct n₀ n)).map (splitCt b).symm :=
        (FinDist.map_bijective_unifType (splitCt b).symm (splitCt b).symm.bijective).symm
      rw [finDist_unifType_prod, hM_unif, hy_unif]
      simp only [finDist_map_eq_bind_pure_ic, finDist_prod_eq_bind,
        finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun pk => ?_)
      rw [finDist_bind_comm_ic]
      refine congrArg (FinDist.bind _) (funext fun evk => ?_)
      refine congrArg (FinDist.bind _) (funext fun ct => ?_)
      rw [splitMat.apply_symm_apply, (splitCt b).apply_symm_apply]
  -- Assemble the `2(n + 1)` normal-form `DLPN` steps via ACPS into `DLPN_{n₀, 2 n₀ + n, p₀}`:
  let dReal := DLPNReal n₀ (2 * n₀ + n) p₀ hp0 hp1
  let dUnif := DLPNUnif n₀ (2 * n₀ + n)
  let bitOf (u : Fin 2) : F2 := if u.1 = 0 then 1 else 0
  have hcol_dlpn : ∀ (u : Fin 2) (j : Fin n),
      ∃ D_step : FinDist.Distinguisher
          (Matrix (Fin (2 * n₀ + n)) (Fin n₀) F2 × (Fin (2 * n₀ + n) → F2)),
        D_step.time ≤ D_adv.time + (T_evk_sim + 3 * (n₀ + n + 1) ^ 3) ∧
        (∀ 𝓜 : CompModel, 𝓜.Admissible D_adv → 𝓜.Admissible D_step) ∧
        glProb n₀ * FinDist.adv (viewCol (bitOf u) j.1) (viewCol (bitOf u) (j.1 + 1)) D_adv.acc =
          FinDist.adv dReal dUnif D_step.acc := by
    intro u j
    obtain ⟨R_col, hRadm, hR1, hR2⟩ := hcol_sim (bitOf u) j
    let D_nf := pullDistinguisher D_adv R_col T_col
    obtain ⟨D_step, htime, hstepAdm, hadv⟩ :=
      acps_normal_form_dlpn (N_tot := 2 * n₀ + n) hn₀ (by omega) D_nf
    refine ⟨D_step, ?_, fun 𝓜 hAdm => hstepAdm 𝓜 (hRadm 𝓜 hAdm), ?_⟩
    · have h1 : D_nf.time = D_adv.time + T_col := rfl
      rw [htime, h1]
      dsimp [T_col]
      have hpoly : 3 * (n₀ + n + 1) ^ 3 =
          ((n + 2) * n₀ ^ 2 + (n₀ ^ 3 + n₀ * n₀ ^ 2)) +
          (n₀ ^ 3 + 8 * n₀ ^ 2 * n + 7 * n₀ ^ 2 + 9 * n₀ * n ^ 2 + 18 * n₀ * n + 9 * n₀ +
            3 * n ^ 3 + 9 * n ^ 2 + 9 * n + 3) := by ring
      omega
    · rw [← hR1, ← hR2, adv_bind_eq_pullDistinguisher _ _ R_col D_adv T_col]
      exact hadv.symm
  have hch_dlpn : ∀ u : Fin 2,
      ∃ D_step : FinDist.Distinguisher
          (Matrix (Fin (2 * n₀ + n)) (Fin n₀) F2 × (Fin (2 * n₀ + n) → F2)),
        D_step.time ≤ D_adv.time + (T_evk_sim + 3 * (n₀ + n + 1) ^ 3) ∧
        (∀ 𝓜 : CompModel, 𝓜.Admissible D_adv → 𝓜.Admissible D_step) ∧
        glProb n₀ * FinDist.adv (viewCol (bitOf u) n) viewUnif D_adv.acc =
          FinDist.adv dReal dUnif D_step.acc := by
    intro u
    obtain ⟨R_ch, hRadm, hR1, hR2⟩ := hchall_sim (bitOf u)
    let D_nf := pullDistinguisher D_adv R_ch T_ch
    obtain ⟨D_step, htime, hstepAdm, hadv⟩ :=
      acps_normal_form_dlpn (N_tot := 2 * n₀ + n) hn₀ (by omega) D_nf
    refine ⟨D_step, ?_, fun 𝓜 hAdm => hstepAdm 𝓜 (hRadm 𝓜 hAdm), ?_⟩
    · have h1 : D_nf.time = D_adv.time + T_ch := rfl
      rw [htime, h1]
      dsimp [T_ch]
      have hpoly : 3 * (n₀ + n + 1) ^ 3 =
          ((n₀ + 1) * (n₀ + n) + (n₀ ^ 3 + (n₀ + n) * n₀ ^ 2)) +
          (n₀ ^ 3 + 8 * n₀ ^ 2 * n + 8 * n₀ ^ 2 + 9 * n₀ * n ^ 2 + 17 * n₀ * n + 8 * n₀ +
            3 * n ^ 3 + 9 * n ^ 2 + 8 * n + 3) := by ring
      omega
    · rw [← hR1, ← hR2, adv_bind_eq_pullDistinguisher _ _ R_ch D_adv T_ch]
      exact hadv.symm
  -- Index all `2(n + 1)` distinguishers by `Fin 2 × Fin (n + 1)`:
  let D_all (idx : Fin 2 × Fin (n + 1)) :
      FinDist.Distinguisher (Matrix (Fin (2 * n₀ + n)) (Fin n₀) F2 × (Fin (2 * n₀ + n) → F2)) :=
    if h : idx.2.1 < n then
      Classical.choose (hcol_dlpn idx.1 ⟨idx.2.1, h⟩)
    else
      Classical.choose (hch_dlpn idx.1)
  have hD_all_time : ∀ idx : Fin 2 × Fin (n + 1),
      (D_all idx).time ≤ D_adv.time + (T_evk_sim + 3 * (n₀ + n + 1) ^ 3) := by
    intro idx
    dsimp [D_all]
    split_ifs with h
    · exact (Classical.choose_spec (hcol_dlpn idx.1 ⟨idx.2.1, h⟩)).1
    · exact (Classical.choose_spec (hch_dlpn idx.1)).1
  have hD_all_adm : ∀ (idx : Fin 2 × Fin (n + 1)) (𝓜 : CompModel),
      𝓜.Admissible D_adv → 𝓜.Admissible (D_all idx) := by
    intro idx 𝓜 hAdm
    dsimp [D_all]
    split_ifs with h
    · exact (Classical.choose_spec (hcol_dlpn idx.1 ⟨idx.2.1, h⟩)).2.1 𝓜 hAdm
    · exact (Classical.choose_spec (hch_dlpn idx.1)).2.1 𝓜 hAdm
  obtain ⟨idx_max, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin (n + 1)))
      (fun idx => FinDist.adv dReal dUnif (D_all idx).acc) Finset.univ_nonempty
  refine ⟨D_all idx_max, hD_all_time idx_max, hD_all_adm idx_max, ?_⟩
  let A_max := FinDist.adv dReal dUnif (D_all idx_max).acc
  have hbranch_bound : ∀ u : Fin 2,
      glProb n₀ * FinDist.adv (view (bitOf u)) viewUnif D_adv.acc ≤
        ((n + 1 : ℕ) : ℝ) * A_max := by
    intro u
    rw [hview_eq0 (bitOf u)]
    have htri := FinDist.adv_triangle (viewCol (bitOf u) 0) (viewCol (bitOf u) n) viewUnif D_adv.acc
    have hchain := FinDist.adv_chain n (fun r : Fin (n + 1) => viewCol (bitOf u) r.1) D_adv.acc
    have hgl_pos : 0 < glProb n₀ := lt_trans (by norm_num) (glProb_gt_0288 n₀).1
    have h1 : glProb n₀ * FinDist.adv (viewCol (bitOf u) 0) viewUnif D_adv.acc ≤
        (∑ j : Fin n,
          glProb n₀ * FinDist.adv (viewCol (bitOf u) j.1) (viewCol (bitOf u) (j.1 + 1)) D_adv.acc) +
        glProb n₀ * FinDist.adv (viewCol (bitOf u) n) viewUnif D_adv.acc := by
      have hm1 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hchain le_rfl)) hgl_pos.le
      rwa [mul_add, Finset.mul_sum] at hm1
    have hcol_le :
        (∑ j : Fin n,
          glProb n₀ * FinDist.adv (viewCol (bitOf u) j.1) (viewCol (bitOf u) (j.1 + 1)) D_adv.acc) ≤
        (n : ℝ) * A_max := by
      calc
        (∑ j : Fin n,
          glProb n₀ * FinDist.adv (viewCol (bitOf u) j.1) (viewCol (bitOf u) (j.1 + 1)) D_adv.acc)
          ≤ ∑ _j : Fin n, A_max := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [(Classical.choose_spec (hcol_dlpn u j)).2.2]
              have hd_eq : D_all (u, j.castSucc) = Classical.choose (hcol_dlpn u j) := by
                dsimp [D_all]
                rw [dif_pos j.2]
              rw [← hd_eq]
              exact hmax (u, j.castSucc) (Finset.mem_univ _)
        _ = (n : ℝ) * A_max := by simp
    have hch_le :
        glProb n₀ * FinDist.adv (viewCol (bitOf u) n) viewUnif D_adv.acc ≤ A_max := by
      rw [(Classical.choose_spec (hch_dlpn u)).2.2]
      have hd_eq : D_all (u, Fin.last n) = Classical.choose (hch_dlpn u) := by
        dsimp [D_all]
        rw [dif_neg (Nat.lt_irrefl n)]
      rw [← hd_eq]
      exact hmax (u, Fin.last n) (Finset.mem_univ _)
    calc
      glProb n₀ * FinDist.adv (viewCol (bitOf u) 0) viewUnif D_adv.acc
        ≤ (n : ℝ) * A_max + A_max := h1.trans (add_le_add hcol_le hch_le)
      _ = ((n + 1 : ℕ) : ℝ) * A_max := by push_cast; ring
  have hgl_pos : 0 < glProb n₀ := lt_trans (by norm_num) (glProb_gt_0288 n₀).1
  have htri_main :
      FinDist.adv (view 1) (view 0) D_adv.acc ≤
        FinDist.adv (view 1) viewUnif D_adv.acc + FinDist.adv (view 0) viewUnif D_adv.acc := by
    have ht := FinDist.adv_triangle (view 1) viewUnif (view 0) D_adv.acc
    have hsymm : FinDist.adv viewUnif (view 0) D_adv.acc = FinDist.adv (view 0) viewUnif D_adv.acc := by
      unfold FinDist.adv
      exact abs_sub_comm _ _
    rwa [hsymm] at ht
  have hb0 : glProb n₀ * FinDist.adv (view 1) viewUnif D_adv.acc ≤ ((n + 1 : ℕ) : ℝ) * A_max :=
    hbranch_bound 0
  have hb1 : glProb n₀ * FinDist.adv (view 0) viewUnif D_adv.acc ≤ ((n + 1 : ℕ) : ℝ) * A_max :=
    hbranch_bound 1
  have hprod_le :
      glProb n₀ * FinDist.adv (view 1) (view 0) D_adv.acc ≤
        (2 * ((n + 1 : ℕ) : ℝ)) * A_max := by
    have hm := mul_le_mul_of_nonneg_left htri_main hgl_pos.le
    linarith
  have hdiv :
      FinDist.adv (view 1) (view 0) D_adv.acc ≤
        ((2 * ((n + 1 : ℕ) : ℝ)) * A_max) / glProb n₀ :=
    (le_div_iff₀ hgl_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  ring

/-! ## Section 7.2d: Theorem 7.4 (`thm_ind_cpa`) and Remark 7.1 (`rem_brakerski`) -/

private lemma piFin_snoc : ∀ {k : ℕ} {α : Type*} (d : Fin (k + 1) → FinDist α),
    FinDist.piFin d =
      (FinDist.piFin (fun i : Fin k => d i.castSucc)).bind fun init =>
        (d (Fin.last k)).map fun x_last => Fin.snoc (α := fun _ => α) init x_last
  | 0, α, d => by
      change ((d 0).bind fun x₀ =>
        (FinDist.pure Fin.elim0).map fun xs => Fin.cons (α := fun _ => α) x₀ xs) =
        ((FinDist.pure Fin.elim0).bind fun init =>
          (d (Fin.last 0)).map fun x_last => Fin.snoc (α := fun _ => α) init x_last)
      rw [finDist_pure_bind_ic]
      simp_rw [finDist_pure_map_ic, ← finDist_map_eq_bind_pure_ic]
      congr 1; funext x; ext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      rfl
  | k + 1, α, d => by
      conv_lhs =>
        change (d 0).bind fun x₀ =>
          (FinDist.piFin (fun i : Fin (k + 1) => d i.succ)).map
            fun xs => Fin.cons (α := fun _ => α) x₀ xs
      rw [piFin_snoc (fun i : Fin (k + 1) => d i.succ)]
      have hcast : (fun j : Fin k => d j.castSucc.succ) =
          (fun j : Fin k => (fun i : Fin (k + 1) => d i.castSucc) j.succ) := by
        funext j; exact congrArg d (Fin.succ_castSucc j)
      have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
      rw [hcast, hlast]
      conv_rhs =>
        change ((d 0).bind fun x₀ =>
          (FinDist.piFin (fun j : Fin k => d j.succ.castSucc)).map
            fun tl => Fin.cons (α := fun _ => α) x₀ tl).bind
          fun init => (d (Fin.last (k + 1))).map
            fun x_last => Fin.snoc (α := fun _ => α) init x_last
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun x₀ => ?_)
      refine congrArg (FinDist.bind _) (funext fun tl => ?_)
      refine congrArg (FinDist.bind _) (funext fun x_last => ?_)
      congr 1
      ext idx
      refine Fin.cases ?_ (fun i => ?_) idx
      · change x₀ =
          Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) x₀ tl) x_last
            (0 : Fin (k + 1)).castSucc
        rw [Fin.snoc_castSucc]; rfl
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
        · rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.succ_castSucc,
            Fin.snoc_castSucc, Fin.cons_succ]

private lemma piFin_of_eq_zero {m : ℕ} (hm : m = 0) {α : Type*} (f : Fin m → FinDist α) :
    FinDist.piFin f = FinDist.pure (fun i => Fin.elim0 (Fin.cast hm i)) := by
  subst hm; rfl

private lemma piFin_bind_congr_len {m₁ m₂ : ℕ} (hm : m₁ = m₂) {α β : Type*}
    (d : FinDist α) (g : (Fin m₁ → α) → FinDist β) :
    (FinDist.piFin fun _ : Fin m₁ => d).bind g =
      (FinDist.piFin fun _ : Fin m₂ => d).bind (fun xs => g (fun i => xs (Fin.cast hm i))) := by
  subst hm; rfl

private lemma unifType_fin_snoc (k : ℕ) (M : Type*) [Fintype M] [Nonempty M] :
    FinDist.unifType (Fin (k + 1) → M) =
      (FinDist.unifType (Fin k → M)).bind fun init =>
        (FinDist.unifType M).map fun x_last => Fin.snoc init x_last := by
  let e : ((Fin k → M) × M) ≃ (Fin (k + 1) → M) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
      left_inv := fun ⟨init, x⟩ => by
        refine Prod.ext ?_ ?_
        · ext i; simp
        · simp
      right_inv := fun f => by
        ext j; refine Fin.lastCases (by simp) (fun i => by simp) j }
  rw [← FinDist.map_bijective_unifType e e.bijective, finDist_unifType_prod,
    finDist_prod_eq_bind, finDist_bind_map_ic]
  refine congrArg (FinDist.bind _) (funext fun init => ?_)
  rw [← finDist_map_comp_ic]; rfl

/-- Uniform distribution over `LevelEvk a n₀ cfg` (`K_xor, K_ref, K_nand` sampled independently
and uniformly from their respective `KeySwitchKey` spaces). -/
def unifLevelEvk {a n₀ : ℕ} (cfg : EncodingConfig a n₀) : FinDist (LevelEvk a n₀ cfg) :=
  (FinDist.unifType _).bind fun K_xor =>
    (FinDist.unifType _).bind fun K_ref =>
      (FinDist.unifType _).map fun K_nand =>
        { K_xor := K_xor, K_ref := K_ref, K_nand := K_nand }

/-- Largest variable count `m_max` across all key-switching tables of `cfg` (`Theorem 7.4`). -/
def cfgMaxVars {a n₀ : ℕ} (cfg : EncodingConfig a n₀) : ℕ :=
  let n := 2 ^ a
  max (n₀ + n + cfg.r_maj)
    (max ((n + n) + (n + n) + cfg.r_maj)
         ((n + n) + (n + n) + cfg.r_nand))

/-- Polynomial simulation overhead `poly(n₀, n, L, L_sum, M(D*_{enc}, m_max))` for the straight-line
black-box IND-CPA reductions in `Theorem 7.4` (`thm:ind-cpa`). -/
def indCpaSimOverhead {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (L : ℕ) : ℕ :=
  let n := 2 ^ a
  let M_max := rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
  (3 * L + 7) * n * (cfg.L_sum + 1) * M_max ^ 2 + n ^ 4 + 4 * (n₀ + n + 1) ^ 3

lemma indCpaSimOverhead_pos {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (L : ℕ) :
    1 ≤ indCpaSimOverhead cfg L := by
  unfold indCpaSimOverhead
  dsimp only
  have h1 : 1 ≤ (n₀ + 2 ^ a + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  exact (show 1 ≤ 4 * (n₀ + 2 ^ a + 1) ^ 3 by omega).trans (Nat.le_add_left _ _)

private lemma admissible_pull_of_singleWire_coins
    {α β Ω : Type} [beα : BitEncoding α] [beβ : BitEncoding β]
    (𝓜 : CompModel) (D : FinDist.Distinguisher β) (hAdm : 𝓜.Admissible D)
    (R : α → FinDist β) (dCoins : FinDist Ω) (sim : Ω → α → β)
    {T_ovhd : ℕ} (hT : 1 ≤ T_ovhd)
    (hexp : ∀ x : α, (R x).expect D.acc = dCoins.expect (fun ω => D.acc (sim ω x)))
    (hsw : ∀ ω : Ω, IsSingleWireMap beα beβ (sim ω)) :
    𝓜.Admissible (pullDistinguisher D R T_ovhd) := by
  have hker : IsAffineBitKernel beα beβ (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd :=
    isAffineBitKernel_of_singleWire beα beβ dCoins sim hT hsw
  have h1 : 𝓜.Admissible (pullDistinguisher D (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd) :=
    𝓜.affine_pull_closed D _ T_ovhd hAdm hker
  refine 𝓜.mono_time (pullDistinguisher D (fun x => dCoins.map (fun ω => sim ω x)) T_ovhd)
    (pullDistinguisher D R T_ovhd) ?_ le_rfl h1
  funext x
  dsimp [pullDistinguisher, pullDistinguisherPrelim]
  rw [FinDist.expect_map, ← hexp x]

private lemma isSingleWire_piProd_shift {c D n : ℕ} {mVec : Fin c → ℕ}
    (ι : Fin c) (C₀ : CoeffMat D (mVec ι) n) :
    IsSingleWireMap
      (@instBitEncodingPiProd c
        (fun j => CoeffMat D (mVec j) n) (fun j => CoeffMat D (mVec j) n)
        (fun _ => inferInstance) (fun _ => inferInstance))
      inferInstance
      (fun (T : ∀ j : Fin c, CoeffMat D (mVec j) n × CoeffMat D (mVec j) n) =>
        ((T ι).1, (T ι).2 + C₀)) := by
  have hp := IsSingleWireMap.piProdProj
    (b₁ := fun j => instBitEncodingCoeffMat D (mVec j) n)
    (b₂ := fun j => instBitEncodingCoeffMat D (mVec j) n) ι
  exact ((IsSingleWireMap.fst _ _).comp hp).prod
    ((IsSingleWireMap.addConstCoeffMat D (mVec ι) n C₀).comp
      ((IsSingleWireMap.snd _ _).comp hp))

private lemma isSingleWire_fst_shift {D m n : ℕ} {Rest : Type} [beR : BitEncoding Rest]
    (C₀ : CoeffMat D m n) :
    IsSingleWireMap
      (@instBitEncodingProd (KeySwitchKey D m n) Rest inferInstance beR)
      inferInstance
      (fun (chall : KeySwitchKey D m n × Rest) => (chall.1.1, chall.1.2 + C₀)) := by
  have hf := IsSingleWireMap.fst
    (inferInstance : BitEncoding (KeySwitchKey D m n)) beR
  exact ((IsSingleWireMap.fst _ _).comp hf).prod
    ((IsSingleWireMap.addConstCoeffMat D m n C₀).comp ((IsSingleWireMap.snd _ _).comp hf))

private lemma isSingleWire_splice_snoc {α β : Type} (beα : BitEncoding α) (beβ : BitEncoding β)
    {L k : ℕ} (hk1 : k + 1 ≤ L)
    (lvls_k : Fin k → β) (tail : Fin (L - (k + 1)) → β)
    {g : α → β} (hg : IsSingleWireMap beα beβ g) (τ : Fin L) :
    IsSingleWireMap beα beβ
      (fun x =>
        if h : τ.1 < k + 1 then
          Fin.snoc (α := fun _ => β) lvls_k (g x) ⟨τ.1, h⟩
        else
          tail ⟨τ.1 - (k + 1), by omega⟩) := by
  by_cases h1 : τ.1 < k + 1
  · by_cases h0 : τ.1 < k
    · have hEq : (fun x =>
          if h : τ.1 < k + 1 then Fin.snoc (α := fun _ => β) lvls_k (g x) ⟨τ.1, h⟩
          else tail ⟨τ.1 - (k + 1), by omega⟩) =
          (fun _ => lvls_k ⟨τ.1, h0⟩) := by
        funext x
        rw [dif_pos h1]
        have hc : (⟨τ.1, h1⟩ : Fin (k + 1)) = (⟨τ.1, h0⟩ : Fin k).castSucc := rfl
        rw [hc, Fin.snoc_castSucc]
      rw [hEq]
      exact IsSingleWireMap.const beα beβ _
    · have hEq : (fun x =>
          if h : τ.1 < k + 1 then Fin.snoc (α := fun _ => β) lvls_k (g x) ⟨τ.1, h⟩
          else tail ⟨τ.1 - (k + 1), by omega⟩) = g := by
        funext x
        rw [dif_pos h1]
        have hl : (⟨τ.1, h1⟩ : Fin (k + 1)) = Fin.last k := by ext; dsimp; omega
        rw [hl, Fin.snoc_last]
      rwa [hEq]
  · have hEq : (fun x =>
        if h : τ.1 < k + 1 then Fin.snoc (α := fun _ => β) lvls_k (g x) ⟨τ.1, h⟩
        else tail ⟨τ.1 - (k + 1), by omega⟩) =
        (fun _ => tail ⟨τ.1 - (k + 1), by omega⟩) := by
      funext x; rw [dif_neg h1]
    rw [hEq]
    exact IsSingleWireMap.const beα beβ _

/-- Predicate identifying the four key-switching variable counts `{m_in, m_ref, m_xor, m_nand}` of `cfg`. -/
def IsCfgTableVarCount {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (m : ℕ) : Prop :=
  let n := 2 ^ a
  m = n₀ + n + cfg.r_maj ∨
  m = n + n + cfg.r_maj ∨
  m = (n + n) + (n + n) + cfg.r_maj ∨
  m = (n + n) + (n + n) + cfg.r_nand

/-- Existence of an `𝓜`-admissible `c ≤ 2` `DPRMLPN` reduction distinguisher running in time `≤ T_bound`
with advantage at least `adv_lb` (`Theorem 7.4`). -/
def ExistsPRMDistinguisher {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (𝓜 : CompModel) (T_bound : ℕ) (adv_lb : ℝ) : Prop :=
  let n := 2 ^ a
  ∃ (c : ℕ), (c = 1 ∨ c = 2) ∧
    ∃ (mVec : Fin c → ℕ), (∀ ι : Fin c, IsCfgTableVarCount cfg (mVec ι)) ∧
      ∃ D_prm : FinDist.Distinguisher
          (∀ ι : Fin c,
            CoeffMat (cfg.h_mask * cfg.dStar) (mVec ι) n ×
            CoeffMat (cfg.h_mask * cfg.dStar) (mVec ι) n),
        𝓜.Admissible D_prm ∧
        D_prm.time ≤ T_bound ∧
        adv_lb ≤ FinDist.adv
          (DPRMLPNReal n n mVec cfg.dStar cfg.h_mask cfg.L_sum)
          (DPRMLPNUnif n n mVec cfg.dStar cfg.h_mask) D_prm.acc

private lemma existsPRMDistinguisher_mono {a n₀ : ℕ} {cfg : EncodingConfig a n₀}
    {𝓜 : CompModel} {T_bound : ℕ} {lb₁ lb₂ : ℝ} (hle : lb₁ ≤ lb₂)
    (h : ExistsPRMDistinguisher cfg 𝓜 T_bound lb₂) :
    ExistsPRMDistinguisher cfg 𝓜 T_bound lb₁ := by
  rcases h with ⟨c, hc, mVec, hm, D_prm, hAdm, hT, hadv⟩
  exact ⟨c, hc, mVec, hm, D_prm, hAdm, hT, hle.trans hadv⟩

/-- Existence of an `𝓜`-admissible `DLPN_{n₀, 2 n₀ + n, p₀}` (`p₀ = 1 / (4 √n₀)`) reduction distinguisher
running in time `≤ T_bound` with advantage at least `glProb n₀ · eps / (4 (n + 1)) ≥ eps / (16 (n + 1))`
(`Theorem 7.4`, `security.tex`). -/
def ExistsDLPNDistinguisher {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (n : ℕ)
    (𝓜 : CompModel) (T_bound : ℕ) (eps : ℝ) : Prop :=
  ∃ D_lpn : FinDist.Distinguisher
      (Matrix (Fin (2 * n₀ + n)) (Fin n₀) F2 × (Fin (2 * n₀ + n) → F2)),
    𝓜.Admissible D_lpn ∧
    D_lpn.time ≤ T_bound ∧
    glProb n₀ * eps / (4 * ((n + 1 : ℕ) : ℝ)) ≤
      FinDist.adv
        (DLPNReal n₀ (2 * n₀ + n) (lowNoiseRate n₀)
          (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
        (DLPNUnif n₀ (2 * n₀ + n)) D_lpn.acc ∧
    eps / (16 * ((n + 1 : ℕ) : ℝ)) ≤ glProb n₀ * eps / (4 * ((n + 1 : ℕ) : ℝ))

private lemma existsDLPNDistinguisher_of_unif_evk {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) (L : ℕ) {EVK : Type} [BitEncoding EVK]
    (dEvk : FinDist EVK) (T_evk : ℕ)
    (hTevk : T_evk + 3 * (n₀ + 2 ^ a + 1) ^ 3 ≤ indCpaSimOverhead cfg L)
    (𝓜 : CompModel)
    (D_adv : FinDist.Distinguisher (PubKey n₀ (2 ^ a) × EVK × Ct n₀ (2 ^ a)))
    (hAdm : 𝓜.Admissible D_adv)
    {eps : ℝ} (heps_nn : 0 ≤ eps)
    (hgap : eps / 2 ≤ FinDist.adv
      ((pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, _S_init⟩ =>
        dEvk.bind fun evk => (encDist hn₀ pk 1).map fun ct => (pk, evk, ct))
      ((pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, _S_init⟩ =>
        dEvk.bind fun evk => (encDist hn₀ pk 0).map fun ct => (pk, evk, ct))
      D_adv.acc) :
    ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg L) eps := by
  let n := 2 ^ a
  obtain ⟨D_lpn, htime, hDadm, hadv⟩ := pk_challenge_dlpn_bound hn₀ dEvk T_evk D_adv
  refine ⟨D_lpn, hDadm 𝓜 hAdm, by omega, ?_, ?_⟩
  · have hgl_pos : 0 < glProb n₀ := lt_trans (by norm_num) (glProb_gt_0288 n₀).1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : eps / 2 ≤
        (2 * ((n + 1 : ℕ) : ℝ) / glProb n₀) *
          FinDist.adv
            (DLPNReal n₀ (2 * n₀ + n) (lowNoiseRate n₀)
              (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
            (DLPNUnif n₀ (2 * n₀ + n)) D_lpn.acc :=
      hgap.trans hadv
    have hm1 := mul_le_mul_of_nonneg_left h1 hgl_pos.le
    have hcancel :
        glProb n₀ * ((2 * ((n + 1 : ℕ) : ℝ) / glProb n₀) *
          FinDist.adv
            (DLPNReal n₀ (2 * n₀ + n) (lowNoiseRate n₀)
              (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
            (DLPNUnif n₀ (2 * n₀ + n)) D_lpn.acc) =
        (2 * ((n + 1 : ℕ) : ℝ)) *
          FinDist.adv
            (DLPNReal n₀ (2 * n₀ + n) (lowNoiseRate n₀)
              (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
            (DLPNUnif n₀ (2 * n₀ + n)) D_lpn.acc := by
      rw [← mul_assoc]
      congr 1
      exact mul_div_cancel₀ _ (ne_of_gt hgl_pos)
    rw [hcancel] at hm1
    have hdiv :
        (glProb n₀ * (eps / 2)) / (2 * ((n + 1 : ℕ) : ℝ)) ≤
          FinDist.adv
            (DLPNReal n₀ (2 * n₀ + n) (lowNoiseRate n₀)
              (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
            (DLPNUnif n₀ (2 * n₀ + n)) D_lpn.acc :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ))).mpr (by linarith)
    refine le_trans ?_ hdiv
    apply le_of_eq; ring
  · have hq : (1 / 4 : ℝ) ≤ glProb n₀ := (glProb_gt_quarter n₀).le
    have hden_pos : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) := by positivity
    have hrew : eps / (16 * ((n + 1 : ℕ) : ℝ)) =
        ((1 / 4 : ℝ) * eps) / (4 * ((n + 1 : ℕ) : ℝ)) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq heps_nn) hden_pos.le

/-- **Theorem 7.4(a)** (`thm:ind-cpa` for `SchemeLevel` and `SchemeLevelTwoB`):
IND-CPA security reduction for `leveledKeyGen` under any `EncodingConfig a n₀`. -/
theorem thm_ind_cpa_leveled {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) (L : ℕ) (𝓜 : CompModel)
    (D_adv : FinDist.Distinguisher
      (PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a)))
    (hAdm : 𝓜.Admissible D_adv) :
    let view (b : F2) : FinDist (PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a)) :=
      (leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    let eps := FinDist.adv (view 1) (view 0) D_adv.acc
    ExistsPRMDistinguisher cfg 𝓜 (D_adv.time + indCpaSimOverhead cfg L)
      (eps / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
    ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg L) eps := by
  dsimp only
  let n := 2 ^ a
  let D := cfg.h_mask * cfg.dStar
  let m_in := n₀ + n + cfg.r_maj
  let m_ref := n + n + cfg.r_maj
  let m_xor := (n + n) + (n + n) + cfg.r_maj
  let m_nand := (n + n) + (n + n) + cfg.r_nand
  let T_sim := indCpaSimOverhead cfg L
  let view (b : F2) : FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    (leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
      (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  let dEvkUnif : FinDist (FullLeveledEvk a n₀ cfg L) :=
    (FinDist.unifType (KeySwitchKey D m_in n)).bind fun K_in =>
      (FinDist.piFin fun _ : Fin L => unifLevelEvk cfg).map fun lvls =>
        { K_in := K_in, levels := lvls }
  let viewEvkUnif (b : F2) : FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, _S_init⟩ =>
      dEvkUnif.bind fun evk =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  -- Prefix distribution for `k` real levels (`0 ≤ k ≤ L`), retaining `(pk, K_in, lvls_k, S_k)`:
  let lvlPrefix (k : ℕ) :
      FinDist (PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → LevelEvk a n₀ cfg) ×
        Matrix (Fin n) (Fin n) F2) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (FinDist.unifType (Fin (k + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
        (FinDist.unifType (Fin k → Matrix (Fin n) (Fin n) F2)).bind fun S_mid =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
            (FinDist.piFin fun τ : Fin k =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
                  (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                    ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).map
              fun lvls => (pk, K_in, lvls, S_lvl (Fin.last k))
  let spliceLvls {k : ℕ} (hk : k ≤ L) (lvls_k : Fin k → LevelEvk a n₀ cfg)
      (tail : Fin (L - k) → LevelEvk a n₀ cfg) : Fin L → LevelEvk a n₀ cfg :=
    fun τ => if h : τ.1 < k then lvls_k ⟨τ.1, h⟩ else tail ⟨τ.1 - k, by omega⟩
  let completeTail (b : F2) (k : ℕ) (hk : k ≤ L)
      (pref : PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → LevelEvk a n₀ cfg)) :
      FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    (FinDist.piFin fun _ : Fin (L - k) => unifLevelEvk cfg).bind fun tail =>
      (encDist hn₀ pref.1 b).map fun ct =>
        (pref.1, { K_in := pref.2.1, levels := spliceLvls hk pref.2.2 tail }, ct)
  let dropLastS {k : ℕ}
      (p : PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → LevelEvk a n₀ cfg) ×
        Matrix (Fin n) (Fin n) F2) :
      PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → LevelEvk a n₀ cfg) :=
    (p.1, p.2.1, p.2.2.1)
  let hybridView (b : F2) (k : ℕ) (hk : k ≤ L) :
      FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    ((lvlPrefix k).map dropLastS).bind (completeTail b k hk)
  -- Check `hybridView b L le_rfl = view b`:
  have hview_L : ∀ b : F2, hybridView b L le_rfl = view b := by
    intro b
    dsimp [hybridView, lvlPrefix, view, leveledKeyGen, completeTail]
    have hsub0 : L - L = 0 := Nat.sub_self L
    have hpi0 : (FinDist.piFin fun _ : Fin (L - L) => unifLevelEvk cfg) =
        FinDist.pure (fun i : Fin (L - L) => Fin.elim0 (Fin.cast hsub0 i)) :=
      piFin_of_eq_zero hsub0 _
    rw [hpi0]
    simp_rw [finDist_map_bind_ic, finDist_bind_assoc_ic, finDist_map_bind_ic,
      finDist_pure_bind_ic]
    refine congrArg (FinDist.bind _) (funext fun ⟨pk, S_init⟩ => ?_)
    refine congrArg (FinDist.bind _) (funext fun S_lvl => ?_)
    refine congrArg (FinDist.bind _) (funext fun S_mid => ?_)
    refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
    refine congrArg (FinDist.bind _) (funext fun lvls => ?_)
    congr 1; funext ct
    have hsp : spliceLvls le_rfl lvls (fun i : Fin (L - L) => Fin.elim0 (Fin.cast hsub0 i)) = lvls := by
      ext τ; dsimp [spliceLvls]; rw [dif_pos τ.2]
    dsimp [dropLastS]
    rw [hsp]
  -- By induction on `k ≤ L`, prove `(hybridView b k hk ↔ viewEvkUnif b)` yields a `2 k + 1` PRM bound:
  have hevk_ind : ∀ (b : F2) (k : ℕ) (hk : k ≤ L),
      ExistsPRMDistinguisher cfg 𝓜 (D_adv.time + T_sim)
        (FinDist.adv (hybridView b k hk) (viewEvkUnif b) D_adv.acc /
          ((2 * k + 1 : ℕ) : ℝ)) := by
    intro b k
    induction k with
    | zero =>
        intro hk0
        -- At `k = 0`, `lvlPrefix 0` samples `(pk, S_init)`, `S_lvl : Fin 1 → Matrix`, `S_mid : Fin 0 → Matrix`,
        -- `K_in ← sampleKeySwitchKey (S_lvl 0) (cfg.F_in S_init)`, and `lvls = Fin.elim0`:
        let R₀ (T : ∀ _ : Fin 1, CoeffMat D m_in n × CoeffMat D m_in n) :
            FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
          (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            let K_in : KeySwitchKey D m_in n := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_in S_init))
            completeTail b 0 hk0 (pk, K_in, Fin.elim0)
        have hR₀_real :
            (DPRMLPNReal n n (fun _ : Fin 1 => m_in) cfg.dStar cfg.h_mask cfg.L_sum).bind R₀ =
              hybridView b 0 hk0 := by
          dsimp [R₀, hybridView, lvlPrefix, FinDist.piFin]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, S_init⟩
          dsimp only
          have hS1 :
              FinDist.unifType (Fin 1 → Matrix (Fin n) (Fin n) F2) =
                (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).map (fun S₀ _ => S₀) := by
            let e1 : Matrix (Fin n) (Fin n) F2 ≃ (Fin 1 → Matrix (Fin n) (Fin n) F2) :=
              { toFun := fun S₀ _ => S₀
                invFun := fun f => f 0
                left_inv := fun _ => rfl
                right_inv := fun f => by ext i; rw [Subsingleton.elim i 0] }
            exact (FinDist.map_bijective_unifType e1 e1.bijective).symm
          rw [hS1]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic,
            finDist_bind_const_ic]
          have hshift := (dprmlpn_one_table_shift (n := n) (m₁ := m_in)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_in S_init)).1
          dsimp only [dropLastS]
          conv_rhs => rw [← finDist_bind_assoc_ic, ← hshift]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
        have hR₀_unif :
            (DPRMLPNUnif n n (fun _ : Fin 1 => m_in) cfg.dStar cfg.h_mask).bind R₀ =
              viewEvkUnif b := by
          dsimp [R₀, viewEvkUnif, dEvkUnif, completeTail]
          rw [finDist_bind_comm_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, S_init⟩
          dsimp only
          have hshift_u := (dprmlpn_one_table_shift (n := n) (m₁ := m_in)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_in S_init)).2
          conv_rhs => rw [← hshift_u]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun T => ?_)
          refine congrArg (FinDist.bind _) (funext fun tail => ?_)
          refine congrArg (FinDist.bind _) (funext fun ct => rfl)
        have hR₀_adm : 𝓜.Admissible (pullDistinguisher D_adv R₀ T_sim) := by
          let dCoins₀ :=
            (pkKeyGenDist n₀ n hn₀).bind fun p =>
              (FinDist.piFin fun _ : Fin (L - 0) => unifLevelEvk cfg).bind fun tail =>
                (encDist hn₀ p.1 b).map fun ct => (p, tail, ct)
          refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R₀ dCoins₀
            (fun ω T =>
              (ω.1.1,
               { K_in := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_in ω.1.2)),
                 levels := spliceLvls hk0 Fin.elim0 ω.2.1 },
               ω.2.2))
            (indCpaSimOverhead_pos cfg L)
            (fun T => by
              dsimp [R₀, completeTail, dCoins₀]
              simp only [FinDist.expect_bind, FinDist.expect_map])
            (fun ω =>
              (IsSingleWireMap.const _ _ ω.1.1).prod
                ((IsSingleWireMap.mkFullLeveledEvk cfg
                  (isSingleWire_piProd_shift (mVec := fun _ : Fin 1 => m_in) 0
                    (coeffMatrix (cfg.F_in ω.1.2)))
                  (IsSingleWireMap.const _ _ (spliceLvls hk0 Fin.elim0 ω.2.1))).prod
                  (IsSingleWireMap.const _ _ ω.2.2)))
        refine ⟨1, Or.inl rfl, fun _ => m_in, fun _ => Or.inl rfl,
          pullDistinguisher D_adv R₀ T_sim, hR₀_adm, le_rfl, ?_⟩
        rw [← adv_bind_eq_pullDistinguisher _ _ R₀ D_adv T_sim, hR₀_real, hR₀_unif]
        simp
    | succ k ih =>
        intro hk1
        have hk : k ≤ L := le_of_lt hk1
        -- Express `((lvlPrefix (k + 1)).map dropLastS)` by unrolling the top level `k` from `lvlPrefix k`:
        have hunroll_real :
            (lvlPrefix (k + 1)).map dropLastS =
              (lvlPrefix k).bind fun ⟨pk, K_in, lvls_k, S_k⟩ =>
                (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid_k =>
                  (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_mid_k (cfg.F_ref S_k)).bind fun K_ref_k =>
                    (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_next =>
                      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                        S_next (cfg.F_xor S_k)).bind fun K_xor_k =>
                        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                          S_next (cfg.F_nand S_mid_k)).map fun K_nand_k =>
                          (pk, K_in,
                           Fin.snoc lvls_k { K_xor := K_xor_k, K_ref := K_ref_k, K_nand := K_nand_k }) := by
          dsimp [lvlPrefix]
          rw [unifType_fin_snoc (k + 1) (Matrix (Fin n) (Fin n) F2)]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, S_init⟩
          dsimp only
          refine congrArg (FinDist.bind _) (funext fun S_lvl_k => ?_)
          rw [finDist_bind_comm_ic
            (FinDist.unifType (Matrix (Fin n) (Fin n) F2))
            (FinDist.unifType (Fin (k + 1) → Matrix (Fin n) (Fin n) F2))]
          rw [unifType_fin_snoc k (Matrix (Fin n) (Fin n) F2)]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun S_mid_k_init => ?_)
          have hS0_all : ∀ S_next : Matrix (Fin n) (Fin n) F2,
              Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2) S_lvl_k S_next 0 = S_lvl_k 0 := fun S_next => by
            change Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2) S_lvl_k S_next (0 : Fin (k + 1)).castSucc = S_lvl_k 0
            rw [Fin.snoc_castSucc]
          simp_rw [hS0_all, piFin_snoc]
          simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
            finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          -- Commute `S_mid_last` and `S_next` past `K_in` and `lvls_k`:
          simp_rw [finDist_bind_comm_ic (FinDist.unifType (Matrix (Fin n) (Fin n) F2))
            (sampleKeySwitchKey (S_lvl_k 0) (cfg.F_in S_init))]
          refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
          simp_rw [finDist_bind_comm_ic (FinDist.unifType (Matrix (Fin n) (Fin n) F2))
            (FinDist.piFin _)]
          refine congrArg (FinDist.bind _) (funext fun lvls_k => ?_)
          refine congrArg (FinDist.bind _) (funext fun S_mid_last => ?_)
          refine (congrArg (FinDist.bind _) (funext fun S_next =>
            finDist_bind_comm_ic _ _ _)).trans ?_
          rw [finDist_bind_comm_ic]
        -- Also express `hybridView b k hk` via `completeTail b (k + 1) hk1` with `u₀ ← unifLevelEvk cfg`:
        have hunroll_unif :
            hybridView b k hk =
              ((lvlPrefix k).bind fun ⟨pk, K_in, lvls_k, _S_k⟩ =>
                (unifLevelEvk cfg).map fun u₀ =>
                  (pk, K_in, Fin.snoc lvls_k u₀)).bind (completeTail b (k + 1) hk1) := by
          dsimp [hybridView, completeTail]
          have hsub_eq : L - k = (L - (k + 1)) + 1 := by omega
          have hpi_cons :
              ∀ (f_k : (Fin (L - k) → LevelEvk a n₀ cfg) →
                  FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n)),
                (FinDist.piFin fun _ : Fin (L - k) => unifLevelEvk cfg).bind f_k =
                  (unifLevelEvk cfg).bind fun u₀ =>
                    (FinDist.piFin fun _ : Fin (L - (k + 1)) => unifLevelEvk cfg).bind fun rest =>
                      f_k (fun idx =>
                        Fin.cons (α := fun _ => LevelEvk a n₀ cfg) u₀ rest (Fin.cast hsub_eq idx)) := by
            intro f_k
            have hLk : L - k = (L - (k + 1)) + 1 := hsub_eq
            rw [piFin_bind_congr_len hLk]
            change ((unifLevelEvk cfg).bind fun u₀ =>
              (FinDist.piFin fun _ : Fin (L - (k + 1)) => unifLevelEvk cfg).map fun rest =>
                Fin.cons (α := fun _ => LevelEvk a n₀ cfg) u₀ rest).bind _ = _
            simp_rw [finDist_bind_assoc_ic, finDist_map_bind_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, K_in, lvls_k, _S_k⟩
          rw [hpi_cons]
          refine congrArg (FinDist.bind _) (funext fun u₀ => ?_)
          refine congrArg (FinDist.bind _) (funext fun rest => ?_)
          refine congrArg (FinDist.bind _) (funext fun ct => ?_)
          dsimp [dropLastS]
          have hsp_eq :
              spliceLvls hk lvls_k (fun idx =>
                Fin.cons (α := fun _ => LevelEvk a n₀ cfg) u₀ rest (Fin.cast hsub_eq idx)) =
              spliceLvls hk1 (Fin.snoc lvls_k u₀) rest := by
            ext τ
            dsimp [spliceLvls]
            by_cases h1 : τ.1 < k
            · have h2 : τ.1 < k + 1 := by omega
              rw [dif_pos h1, dif_pos h2]
              have hcast : (⟨τ.1, h2⟩ : Fin (k + 1)) = (⟨τ.1, h1⟩ : Fin k).castSucc := rfl
              rw [hcast, Fin.snoc_castSucc]
            · rw [dif_neg h1]
              by_cases h2 : τ.1 < k + 1
              · have heqk : τ.1 = k := by omega
                rw [dif_pos h2]
                have hlast : (⟨τ.1, h2⟩ : Fin (k + 1)) = Fin.last k := by ext; exact heqk
                have hzero : (⟨τ.1 - k, by omega⟩ : Fin ((L - (k + 1)) + 1)) = 0 := by
                  ext; dsimp; omega
                rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
              · rw [dif_neg h2]
                have hsucc : (⟨τ.1 - k, by omega⟩ : Fin ((L - (k + 1)) + 1)) =
                    (⟨τ.1 - (k + 1), by omega⟩ : Fin (L - (k + 1))).succ := by
                  ext; dsimp; omega
                rw [hsucc, Fin.cons_succ]
          rw [hsp_eq]
        -- Intermediate hybrid `midView`: `(K_xor_k, K_nand_k)` replaced by uniform, `K_ref_k` still real!
        let midView : FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
          ((lvlPrefix k).bind fun ⟨pk, K_in, lvls_k, S_k⟩ =>
            (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid_k =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S_mid_k (cfg.F_ref S_k)).bind fun K_ref_k =>
                (FinDist.unifType _).bind fun K_xor_k =>
                  (FinDist.unifType _).map fun K_nand_k =>
                    (pk, K_in,
                     Fin.snoc lvls_k { K_xor := K_xor_k, K_ref := K_ref_k, K_nand := K_nand_k })).bind
            (completeTail b (k + 1) hk1)
        -- Step 1 (`c = 2`): `hybridView b (k + 1) hk1 ↔ midView` via `dprmlpn_two_table_shift`:
        let mVec2 : Fin 2 → ℕ := twoTableMVec m_xor m_nand
        let R_step1 (T : ∀ ι : Fin 2, CoeffMat D (mVec2 ι) n × CoeffMat D (mVec2 ι) n) :
            FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
          (lvlPrefix k).bind fun ⟨pk, K_in, lvls_k, S_k⟩ =>
            (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid_k =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S_mid_k (cfg.F_ref S_k)).bind fun K_ref_k =>
                let K_xor_k : KeySwitchKey D m_xor n :=
                  ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k))
                let K_nand_k : KeySwitchKey D m_nand n :=
                  ((T 1).1, (T 1).2 + coeffMatrix (cfg.F_nand S_mid_k))
                completeTail b (k + 1) hk1
                  (pk, K_in,
                   Fin.snoc lvls_k { K_xor := K_xor_k, K_ref := K_ref_k, K_nand := K_nand_k })
        have hstep1_real :
            (DPRMLPNReal n n mVec2 cfg.dStar cfg.h_mask cfg.L_sum).bind R_step1 =
              hybridView b (k + 1) hk1 := by
          dsimp [hybridView]
          rw [hunroll_real]
          dsimp [R_step1]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, K_in, lvls_k, S_k⟩
          dsimp only
          rw [finDist_bind_comm_ic]
          refine congrArg (FinDist.bind _) (funext fun S_mid_k => ?_)
          rw [finDist_bind_comm_ic]
          refine congrArg (FinDist.bind _) (funext fun K_ref_k => ?_)
          have hsh2 := (dprmlpn_two_table_shift (n := n) (m₁ := m_xor) (m₂ := m_nand)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_xor S_k) (cfg.F_nand S_mid_k)).1
          have hrew :
              ((DPRMLPNReal n n mVec2 cfg.dStar cfg.h_mask cfg.L_sum).bind fun T =>
                completeTail b (k + 1) hk1
                  (pk, K_in, Fin.snoc lvls_k
                    { K_xor := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k)),
                      K_ref := K_ref_k,
                      K_nand := ((T 1).1, (T 1).2 + coeffMatrix (cfg.F_nand S_mid_k)) })) =
              (((DPRMLPNReal n n mVec2 cfg.dStar cfg.h_mask cfg.L_sum).map fun T =>
                (((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k)),
                 ((T 1).1, (T 1).2 + coeffMatrix (cfg.F_nand S_mid_k)))).bind fun p =>
                completeTail b (k + 1) hk1
                  (pk, K_in, Fin.snoc lvls_k
                    { K_xor := p.1, K_ref := K_ref_k, K_nand := p.2 })) := by
            rw [finDist_map_bind_ic]
          rw [hrew, hsh2]
          simp only [finDist_prod_eq_bind, finDist_map_eq_bind_pure_ic,
            finDist_bind_assoc_ic, finDist_pure_bind_ic]
          rfl
        have hstep1_unif :
            (DPRMLPNUnif n n mVec2 cfg.dStar cfg.h_mask).bind R_step1 = midView := by
          dsimp [midView, R_step1]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, K_in, lvls_k, S_k⟩
          dsimp only
          rw [finDist_bind_comm_ic]
          refine congrArg (FinDist.bind _) (funext fun S_mid_k => ?_)
          rw [finDist_bind_comm_ic]
          refine congrArg (FinDist.bind _) (funext fun K_ref_k => ?_)
          have hsh2_u := (dprmlpn_two_table_shift (n := n) (m₁ := m_xor) (m₂ := m_nand)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_xor S_k) (cfg.F_nand S_mid_k)).2
          have hrew :
              ((DPRMLPNUnif n n mVec2 cfg.dStar cfg.h_mask).bind fun T =>
                completeTail b (k + 1) hk1
                  (pk, K_in, Fin.snoc lvls_k
                    { K_xor := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k)),
                      K_ref := K_ref_k,
                      K_nand := ((T 1).1, (T 1).2 + coeffMatrix (cfg.F_nand S_mid_k)) })) =
              (((DPRMLPNUnif n n mVec2 cfg.dStar cfg.h_mask).map fun T =>
                (((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k)),
                 ((T 1).1, (T 1).2 + coeffMatrix (cfg.F_nand S_mid_k)))).bind fun p =>
                completeTail b (k + 1) hk1
                  (pk, K_in, Fin.snoc lvls_k
                    { K_xor := p.1, K_ref := K_ref_k, K_nand := p.2 })) := by
            rw [finDist_map_bind_ic]
          rw [hrew, hsh2_u]
          simp only [finDist_prod_eq_bind, finDist_map_eq_bind_pure_ic,
            finDist_bind_assoc_ic, finDist_pure_bind_ic]
          rfl
        -- Step 2 (`c = 1`): `midView ↔ hybridView b k hk` via `dprmlpn_one_table_shift`:
        let R_step2 (T : ∀ _ : Fin 1, CoeffMat D m_ref n × CoeffMat D m_ref n) :
            FinDist (PubKey n₀ n × FullLeveledEvk a n₀ cfg L × Ct n₀ n) :=
          (lvlPrefix k).bind fun ⟨pk, K_in, lvls_k, S_k⟩ =>
            let K_ref_k : KeySwitchKey D m_ref n :=
              ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_ref S_k))
            (FinDist.unifType _).bind fun K_xor_k =>
              (FinDist.unifType _).bind fun K_nand_k =>
                completeTail b (k + 1) hk1
                  (pk, K_in,
                   Fin.snoc lvls_k { K_xor := K_xor_k, K_ref := K_ref_k, K_nand := K_nand_k })
        have hstep2_real :
            (DPRMLPNReal n n (fun _ : Fin 1 => m_ref) cfg.dStar cfg.h_mask cfg.L_sum).bind R_step2 =
              midView := by
          dsimp [midView, R_step2]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, K_in, lvls_k, S_k⟩
          dsimp only
          have hsh1 := (dprmlpn_one_table_shift (n := n) (m₁ := m_ref)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_ref S_k)).1
          have hrew :
              ((DPRMLPNReal n n (fun _ : Fin 1 => m_ref) cfg.dStar cfg.h_mask cfg.L_sum).bind fun T =>
                (FinDist.unifType _).bind fun K_xor_k =>
                  (FinDist.unifType _).bind fun K_nand_k =>
                    completeTail b (k + 1) hk1
                      (pk, K_in, Fin.snoc lvls_k
                        { K_xor := K_xor_k,
                          K_ref := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_ref S_k)),
                          K_nand := K_nand_k })) =
              (((DPRMLPNReal n n (fun _ : Fin 1 => m_ref) cfg.dStar cfg.h_mask cfg.L_sum).map fun T =>
                ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_ref S_k))).bind fun K_ref_k =>
                (FinDist.unifType _).bind fun K_xor_k =>
                  (FinDist.unifType _).bind fun K_nand_k =>
                    completeTail b (k + 1) hk1
                      (pk, K_in, Fin.snoc lvls_k
                        { K_xor := K_xor_k, K_ref := K_ref_k, K_nand := K_nand_k })) := by
            rw [finDist_map_bind_ic]
          rw [hrew, hsh1, finDist_bind_assoc_ic]
        have hstep2_unif :
            (DPRMLPNUnif n n (fun _ : Fin 1 => m_ref) cfg.dStar cfg.h_mask).bind R_step2 =
              hybridView b k hk := by
          rw [hunroll_unif]
          dsimp [R_step2, unifLevelEvk]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, K_in, lvls_k, S_k⟩
          dsimp only
          have hsh1_u := (dprmlpn_one_table_shift (n := n) (m₁ := m_ref)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_ref S_k)).2
          have hrew :
              ((DPRMLPNUnif n n (fun _ : Fin 1 => m_ref) cfg.dStar cfg.h_mask).bind fun T =>
                (FinDist.unifType _).bind fun K_xor_k =>
                  (FinDist.unifType _).bind fun K_nand_k =>
                    completeTail b (k + 1) hk1
                      (pk, K_in, Fin.snoc lvls_k
                        { K_xor := K_xor_k,
                          K_ref := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_ref S_k)),
                          K_nand := K_nand_k })) =
              (((DPRMLPNUnif n n (fun _ : Fin 1 => m_ref) cfg.dStar cfg.h_mask).map fun T =>
                ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_ref S_k))).bind fun K_ref_k =>
                (FinDist.unifType _).bind fun K_xor_k =>
                  (FinDist.unifType _).bind fun K_nand_k =>
                    completeTail b (k + 1) hk1
                      (pk, K_in, Fin.snoc lvls_k
                        { K_xor := K_xor_k, K_ref := K_ref_k, K_nand := K_nand_k })) := by
            rw [finDist_map_bind_ic]
          rw [hrew, hsh1_u, finDist_bind_comm_ic]
        -- Combine Step 1, Step 2, and `ih hk` via triangle inequality:
        let A := FinDist.adv (hybridView b (k + 1) hk1) (viewEvkUnif b) D_adv.acc
        let x₁ := FinDist.adv (hybridView b (k + 1) hk1) midView D_adv.acc
        let x₂ := FinDist.adv midView (hybridView b k hk) D_adv.acc
        let y := FinDist.adv (hybridView b k hk) (viewEvkUnif b) D_adv.acc
        have htri_all : A ≤ x₁ + x₂ + y := by
          have h1 := FinDist.adv_triangle (hybridView b (k + 1) hk1) midView (viewEvkUnif b) D_adv.acc
          have h2 := FinDist.adv_triangle midView (hybridView b k hk) (viewEvkUnif b) D_adv.acc
          dsimp [A, x₁, x₂, y]
          linarith
        let target := A / ((2 * (k + 1) + 1 : ℕ) : ℝ)
        by_cases hc1 : target ≤ x₁
        · have hstep1_adm : 𝓜.Admissible (pullDistinguisher D_adv R_step1 T_sim) := by
            let dCoins₁ :=
              (lvlPrefix k).bind fun p =>
                (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_mid_k =>
                  (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    S_mid_k (cfg.F_ref p.2.2.2)).bind fun K_ref_k =>
                    (FinDist.piFin fun _ : Fin (L - (k + 1)) => unifLevelEvk cfg).bind fun tail =>
                      (encDist hn₀ p.1 b).map fun ct => (p, S_mid_k, K_ref_k, tail, ct)
            refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R_step1 dCoins₁
              (fun ω T =>
                (ω.1.1,
                 { K_in := ω.1.2.1,
                   levels := spliceLvls hk1
                     (Fin.snoc ω.1.2.2.1
                       { K_xor := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor ω.1.2.2.2)),
                         K_ref := ω.2.2.1,
                         K_nand := ((T 1).1, (T 1).2 + coeffMatrix (cfg.F_nand ω.2.1)) })
                     ω.2.2.2.1 },
                 ω.2.2.2.2))
              (indCpaSimOverhead_pos cfg L)
              (fun T => by
                dsimp [R_step1, completeTail, dCoins₁]
                simp only [FinDist.expect_bind, FinDist.expect_map])
              (fun ω =>
                (IsSingleWireMap.const _ _ ω.1.1).prod
                  ((IsSingleWireMap.mkFullLeveledEvk cfg
                    (IsSingleWireMap.const _ _ ω.1.2.1)
                    (IsSingleWireMap.finLevelEvk fun τ =>
                      isSingleWire_splice_snoc _ (instBitEncodingLevelEvk a n₀ cfg) hk1
                        ω.1.2.2.1 ω.2.2.2.1
                        (IsSingleWireMap.mkLevelEvk cfg
                          (isSingleWire_piProd_shift (mVec := mVec2) 0
                            (coeffMatrix (cfg.F_xor ω.1.2.2.2)))
                          (IsSingleWireMap.const _ _ ω.2.2.1)
                          (isSingleWire_piProd_shift (mVec := mVec2) 1
                            (coeffMatrix (cfg.F_nand ω.2.1))))
                        τ)).prod
                    (IsSingleWireMap.const _ _ ω.2.2.2.2)))
          refine ⟨2, Or.inr rfl, mVec2, ?_,
            pullDistinguisher D_adv R_step1 T_sim, hstep1_adm, le_rfl, ?_⟩
          · intro ι
            refine Fin.cases ?_ (fun j => ?_) ι
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rw [Subsingleton.elim j 0]; exact Or.inr (Or.inr (Or.inr rfl))
          · rw [← adv_bind_eq_pullDistinguisher _ _ R_step1 D_adv T_sim, hstep1_real, hstep1_unif]
            exact hc1
        · by_cases hc2 : target ≤ x₂
          · have hstep2_adm : 𝓜.Admissible (pullDistinguisher D_adv R_step2 T_sim) := by
              let dCoins₂ :=
                (lvlPrefix k).bind fun p =>
                  (FinDist.unifType
                    (KeySwitchKey D m_xor n)).bind fun K_xor_k =>
                    (FinDist.unifType
                      (KeySwitchKey D m_nand n)).bind fun K_nand_k =>
                      (FinDist.piFin fun _ : Fin (L - (k + 1)) => unifLevelEvk cfg).bind fun tail =>
                        (encDist hn₀ p.1 b).map fun ct => (p, K_xor_k, K_nand_k, tail, ct)
              refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R_step2 dCoins₂
                (fun ω T =>
                  (ω.1.1,
                   { K_in := ω.1.2.1,
                     levels := spliceLvls hk1
                       (Fin.snoc ω.1.2.2.1
                         { K_xor := ω.2.1,
                           K_ref := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_ref ω.1.2.2.2)),
                           K_nand := ω.2.2.1 })
                       ω.2.2.2.1 },
                   ω.2.2.2.2))
                (indCpaSimOverhead_pos cfg L)
                (fun T => by
                  dsimp [R_step2, completeTail, dCoins₂, D, m_xor, m_nand, n]
                  simp only [FinDist.expect_bind, FinDist.expect_map])
                (fun ω =>
                  (IsSingleWireMap.const _ _ ω.1.1).prod
                    ((IsSingleWireMap.mkFullLeveledEvk cfg
                      (IsSingleWireMap.const _ _ ω.1.2.1)
                      (IsSingleWireMap.finLevelEvk fun τ =>
                        isSingleWire_splice_snoc _ (instBitEncodingLevelEvk a n₀ cfg) hk1
                          ω.1.2.2.1 ω.2.2.2.1
                          (IsSingleWireMap.mkLevelEvk cfg
                            (IsSingleWireMap.const _ _ ω.2.1)
                            (isSingleWire_piProd_shift (mVec := fun _ : Fin 1 => m_ref) 0
                              (coeffMatrix (cfg.F_ref ω.1.2.2.2)))
                            (IsSingleWireMap.const _ _ ω.2.2.1))
                          τ)).prod
                      (IsSingleWireMap.const _ _ ω.2.2.2.2)))
            refine ⟨1, Or.inl rfl, fun _ => m_ref, fun _ => Or.inr (Or.inl rfl),
              pullDistinguisher D_adv R_step2 T_sim, hstep2_adm, le_rfl, ?_⟩
            rw [← adv_bind_eq_pullDistinguisher _ _ R_step2 D_adv T_sim, hstep2_real, hstep2_unif]
            exact hc2
          · have hc3 : target ≤ y / ((2 * k + 1 : ℕ) : ℝ) := by
              push Not at hc1 hc2
              have hden1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
              have hden2 : (0 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by positivity
              have hsum_den : ((2 * (k + 1) + 1 : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) + 2 := by
                push_cast; ring
              rw [le_div_iff₀ hden1]
              have htarget_mul : target * ((2 * (k + 1) + 1 : ℕ) : ℝ) = A := by
                dsimp [target]; exact div_mul_cancel₀ A (ne_of_gt hden2)
              have hsplit : target * (((2 * k + 1 : ℕ) : ℝ) + 2) = A := by
                rw [← hsum_den]; exact htarget_mul
              have hsplit2 : target * ((2 * k + 1 : ℕ) : ℝ) + 2 * target = A := by
                linarith [show target * (((2 * k + 1 : ℕ) : ℝ) + 2) =
                  target * ((2 * k + 1 : ℕ) : ℝ) + 2 * target by ring]
              linarith
            exact existsPRMDistinguisher_mono hc3 (ih hk)
  -- Finish `thm_ind_cpa_leveled` by splitting `eps` across `b = 1`, `b = 0`, and `viewEvkUnif 1 ↔ viewEvkUnif 0`:
  let eps := FinDist.adv (view 1) (view 0) D_adv.acc
  have heps_nn : 0 ≤ eps := abs_nonneg _
  have htri1 := FinDist.adv_triangle (view 1) (viewEvkUnif 1) (view 0) D_adv.acc
  have htri2 := FinDist.adv_triangle (viewEvkUnif 1) (viewEvkUnif 0) (view 0) D_adv.acc
  have hsymm0 : FinDist.adv (viewEvkUnif 0) (view 0) D_adv.acc =
      FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc := abs_sub_comm _ _
  rw [hsymm0] at htri2
  by_cases h1 : eps / 4 ≤ FinDist.adv (view 1) (viewEvkUnif 1) D_adv.acc
  · left
    have hw1 := hevk_ind 1 L le_rfl
    rw [hview_L 1] at hw1
    refine existsPRMDistinguisher_mono ?_ hw1
    have hden_pos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
    have hrew : eps / (4 * ((2 * L + 1 : ℕ) : ℝ)) = (eps / 4) / ((2 * L + 1 : ℕ) : ℝ) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right h1 hden_pos.le
  · by_cases h0 : eps / 4 ≤ FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc
    · left
      have hw0 := hevk_ind 0 L le_rfl
      rw [hview_L 0] at hw0
      refine existsPRMDistinguisher_mono ?_ hw0
      have hden_pos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
      have hrew : eps / (4 * ((2 * L + 1 : ℕ) : ℝ)) = (eps / 4) / ((2 * L + 1 : ℕ) : ℝ) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right h0 hden_pos.le
    · right
      have hmid : eps / 2 ≤ FinDist.adv (viewEvkUnif 1) (viewEvkUnif 0) D_adv.acc := by
        dsimp [eps] at h1 h0 ⊢
        linarith
      let M_max := rmDim D (cfgMaxVars cfg)
      let T_evk := (3 * L + 1) * n * (cfg.L_sum + 1) * M_max ^ 2
      have hTevk : T_evk + 3 * (n₀ + n + 1) ^ 3 ≤ T_sim := by
        dsimp [T_evk, T_sim, indCpaSimOverhead, n, D, M_max]
        have hEq :
            (3 * L + 7) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + 4 * (n₀ + 2 ^ a + 1) ^ 3 =
            ((3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              3 * (n₀ + 2 ^ a + 1) ^ 3) +
            (6 * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + (n₀ + 2 ^ a + 1) ^ 3) := by ring
        omega
      exact existsDLPNDistinguisher_of_unif_evk hn₀ cfg L dEvkUnif T_evk hTevk 𝓜 D_adv hAdm heps_nn hmid

/-- **Theorem 7.4(b)** (`thm:ind-cpa` for `SchemeLHE`):
IND-CPA security reduction for `linearLeveledKeyGen` (`c = 1` `DPRMLPN` throughout, advantage
`≥ eps / (4 (L + 1)) ≥ eps / (4 (2 L + 1))`). -/
theorem thm_ind_cpa_linear {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) (L : ℕ) (𝓜 : CompModel)
    (D_adv : FinDist.Distinguisher
      (PubKey n₀ (2 ^ a) × LinearLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a)))
    (hAdm : 𝓜.Admissible D_adv) :
    let view (b : F2) : FinDist (PubKey n₀ (2 ^ a) × LinearLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a)) :=
      (linearLeveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    let eps := FinDist.adv (view 1) (view 0) D_adv.acc
    ExistsPRMDistinguisher cfg 𝓜 (D_adv.time + indCpaSimOverhead cfg L)
      (eps / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
    ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg L) eps := by
  dsimp only
  let n := 2 ^ a
  let D := cfg.h_mask * cfg.dStar
  let m_in := n₀ + n + cfg.r_maj
  let m_xor := (n + n) + (n + n) + cfg.r_maj
  let T_sim := indCpaSimOverhead cfg L
  let view (b : F2) : FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    (linearLeveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
      (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  let dEvkUnif : FinDist (LinearLeveledEvk a n₀ cfg L) :=
    (FinDist.unifType (KeySwitchKey D m_in n)).bind fun K_in =>
      (FinDist.piFin fun _ : Fin L => FinDist.unifType (KeySwitchKey D m_xor n)).map fun lvls =>
        { K_in := K_in, xorLevels := lvls }
  let viewEvkUnif (b : F2) : FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, _S_init⟩ =>
      dEvkUnif.bind fun evk =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  let linPrefix (k : ℕ) :
      FinDist (PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → KeySwitchKey D m_xor n) ×
        Matrix (Fin n) (Fin n) F2) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
      (FinDist.unifType (Fin (k + 1) → Matrix (Fin n) (Fin n) F2)).bind fun S_lvl =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          (FinDist.piFin fun τ : Fin k =>
            sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).map
            fun lvls => (pk, K_in, lvls, S_lvl (Fin.last k))
  let spliceXor {k : ℕ} (hk : k ≤ L) (lvls_k : Fin k → KeySwitchKey D m_xor n)
      (tail : Fin (L - k) → KeySwitchKey D m_xor n) : Fin L → KeySwitchKey D m_xor n :=
    fun τ => if h : τ.1 < k then lvls_k ⟨τ.1, h⟩ else tail ⟨τ.1 - k, by omega⟩
  let completeTail (b : F2) (k : ℕ) (hk : k ≤ L)
      (pref : PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → KeySwitchKey D m_xor n)) :
      FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    (FinDist.piFin fun _ : Fin (L - k) => FinDist.unifType (KeySwitchKey D m_xor n)).bind fun tail =>
      (encDist hn₀ pref.1 b).map fun ct =>
        (pref.1, { K_in := pref.2.1, xorLevels := spliceXor hk pref.2.2 tail }, ct)
  let dropLastS {k : ℕ}
      (p : PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → KeySwitchKey D m_xor n) ×
        Matrix (Fin n) (Fin n) F2) :
      PubKey n₀ n × KeySwitchKey D m_in n × (Fin k → KeySwitchKey D m_xor n) :=
    (p.1, p.2.1, p.2.2.1)
  let hybridView (b : F2) (k : ℕ) (hk : k ≤ L) :
      FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n) :=
    ((linPrefix k).map dropLastS).bind (completeTail b k hk)
  have hview_L : ∀ b : F2, hybridView b L le_rfl = view b := by
    intro b
    dsimp [hybridView, linPrefix, view, linearLeveledKeyGen, completeTail]
    have hsub0 : L - L = 0 := Nat.sub_self L
    have hpi0 : (FinDist.piFin fun _ : Fin (L - L) => FinDist.unifType (KeySwitchKey D m_xor n)) =
        FinDist.pure (fun i : Fin (L - L) => Fin.elim0 (Fin.cast hsub0 i)) :=
      piFin_of_eq_zero hsub0 _
    rw [hpi0]
    simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
    refine congrArg (FinDist.bind _) (funext fun p => ?_)
    rcases p with ⟨pk, S_init⟩
    dsimp only
    refine congrArg (FinDist.bind _) (funext fun S_lvl => ?_)
    refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
    refine congrArg (FinDist.bind _) (funext fun lvls => ?_)
    refine congrArg (FinDist.bind _) (funext fun ct => ?_)
    have hsp : spliceXor le_rfl lvls (fun i : Fin (L - L) => Fin.elim0 (Fin.cast hsub0 i)) = lvls := by
      funext τ; dsimp [spliceXor]; rw [dif_pos τ.2]
    dsimp [dropLastS]; rw [hsp]
  have hevk_ind : ∀ (b : F2) (k : ℕ) (hk : k ≤ L),
      ExistsPRMDistinguisher cfg 𝓜 (D_adv.time + T_sim)
        (FinDist.adv (hybridView b k hk) (viewEvkUnif b) D_adv.acc /
          ((k + 1 : ℕ) : ℝ)) := by
    intro b k
    induction k with
    | zero =>
        intro hk0
        let R₀ (T : ∀ _ : Fin 1, CoeffMat D m_in n × CoeffMat D m_in n) :
            FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n) :=
          (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
            let K_in : KeySwitchKey D m_in n := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_in S_init))
            completeTail b 0 hk0 (pk, K_in, Fin.elim0)
        have hR₀_real :
            (DPRMLPNReal n n (fun _ : Fin 1 => m_in) cfg.dStar cfg.h_mask cfg.L_sum).bind R₀ =
              hybridView b 0 hk0 := by
          dsimp [R₀, hybridView, linPrefix, FinDist.piFin]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, S_init⟩
          dsimp only
          have hS1 :
              FinDist.unifType (Fin 1 → Matrix (Fin n) (Fin n) F2) =
                (FinDist.unifType (Matrix (Fin n) (Fin n) F2)).map (fun S₀ _ => S₀) := by
            let e1 : Matrix (Fin n) (Fin n) F2 ≃ (Fin 1 → Matrix (Fin n) (Fin n) F2) :=
              { toFun := fun S₀ _ => S₀
                invFun := fun f => f 0
                left_inv := fun _ => rfl
                right_inv := fun f => by ext i; rw [Subsingleton.elim i 0] }
            exact (FinDist.map_bijective_unifType e1 e1.bijective).symm
          rw [hS1]
          have hshift := (dprmlpn_one_table_shift (n := n) (m₁ := m_in)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_in S_init)).1
          have hbind_shift :
              ((DPRMLPNReal n n (fun _ : Fin 1 => m_in) cfg.dStar cfg.h_mask cfg.L_sum).bind
                fun T => completeTail b 0 hk0
                  (pk, ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_in S_init)), Fin.elim0)) =
              (((DPRMLPNReal n n (fun _ : Fin 1 => m_in) cfg.dStar cfg.h_mask cfg.L_sum).map
                fun T => ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_in S_init))).bind
                fun K_in => completeTail b 0 hk0 (pk, K_in, Fin.elim0)) := by
            rw [finDist_map_bind_ic]
          rw [hbind_shift, hshift]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          rfl
        have hR₀_unif :
            (DPRMLPNUnif n n (fun _ : Fin 1 => m_in) cfg.dStar cfg.h_mask).bind R₀ =
              viewEvkUnif b := by
          dsimp [R₀, viewEvkUnif, dEvkUnif, completeTail]
          rw [finDist_bind_comm_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, S_init⟩
          dsimp only
          have hshift_u := (dprmlpn_one_table_shift (n := n) (m₁ := m_in)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_in S_init)).2
          conv_rhs => rw [← hshift_u]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun T => ?_)
          refine congrArg (FinDist.bind _) (funext fun tail => ?_)
          refine congrArg (FinDist.bind _) (funext fun ct => rfl)
        have hR₀_adm : 𝓜.Admissible (pullDistinguisher D_adv R₀ T_sim) := by
          let dCoins₀ :=
            (pkKeyGenDist n₀ n hn₀).bind fun p =>
              (FinDist.piFin fun _ : Fin (L - 0) =>
                FinDist.unifType (KeySwitchKey D m_xor n)).bind fun tail =>
                (encDist hn₀ p.1 b).map fun ct => (p, tail, ct)
          refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R₀ dCoins₀
            (fun ω T =>
              (ω.1.1,
               { K_in := ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_in ω.1.2)),
                 xorLevels := spliceXor hk0 Fin.elim0 ω.2.1 },
               ω.2.2))
            (indCpaSimOverhead_pos cfg L)
            (fun T => by
              dsimp [R₀, completeTail, dCoins₀]
              simp only [FinDist.expect_bind, FinDist.expect_map])
            (fun ω =>
              (IsSingleWireMap.const _ _ ω.1.1).prod
                ((IsSingleWireMap.mkLinearLeveledEvk cfg
                  (isSingleWire_piProd_shift (mVec := fun _ : Fin 1 => m_in) 0
                    (coeffMatrix (cfg.F_in ω.1.2)))
                  (IsSingleWireMap.const _ _ (spliceXor hk0 Fin.elim0 ω.2.1))).prod
                  (IsSingleWireMap.const _ _ ω.2.2)))
        refine ⟨1, Or.inl rfl, fun _ => m_in, fun _ => Or.inl rfl,
          pullDistinguisher D_adv R₀ T_sim, hR₀_adm, le_rfl, ?_⟩
        rw [← adv_bind_eq_pullDistinguisher _ _ R₀ D_adv T_sim, hR₀_real, hR₀_unif]
        simp
    | succ k ih =>
        intro hk1
        have hk : k ≤ L := le_of_lt hk1
        let R_step (T : ∀ _ : Fin 1, CoeffMat D m_xor n × CoeffMat D m_xor n) :
            FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n) :=
          (linPrefix k).bind fun ⟨pk, K_in, lvls_k, S_k⟩ =>
            let K_xor_k : KeySwitchKey D m_xor n :=
              ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k))
            completeTail b (k + 1) hk1 (pk, K_in, Fin.snoc lvls_k K_xor_k)
        have hstep_real :
            (DPRMLPNReal n n (fun _ : Fin 1 => m_xor) cfg.dStar cfg.h_mask cfg.L_sum).bind R_step =
              hybridView b (k + 1) hk1 := by
          dsimp [hybridView, linPrefix, R_step]
          rw [unifType_fin_snoc (k + 1) (Matrix (Fin n) (Fin n) F2), finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, S_init⟩
          dsimp only
          refine congrArg (FinDist.bind _) (funext fun S_lvl_k => ?_)
          have hS0 : ∀ S_next : Matrix (Fin n) (Fin n) F2,
              Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2) S_lvl_k S_next 0 = S_lvl_k 0 :=
            fun S_next => by
              change Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2)
                S_lvl_k S_next (0 : Fin (k + 1)).castSucc = S_lvl_k 0
              rw [Fin.snoc_castSucc]
          have hpi_step : ∀ S_next : Matrix (Fin n) (Fin n) F2,
              (FinDist.piFin fun τ : Fin (k + 1) =>
                sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2) S_lvl_k S_next τ.succ)
                  (cfg.F_xor (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2)
                    S_lvl_k S_next τ.castSucc))) =
              ((FinDist.piFin fun τ : Fin k =>
                sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_lvl_k τ.succ) (cfg.F_xor (S_lvl_k τ.castSucc))).bind fun lvls_k =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  S_next (cfg.F_xor (S_lvl_k (Fin.last k)))).map fun K_xor_k =>
                  Fin.snoc lvls_k K_xor_k) := by
            intro S_next
            rw [piFin_snoc]
            have hinit :
                (fun τ : Fin k =>
                  sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2)
                      S_lvl_k S_next τ.castSucc.succ)
                    (cfg.F_xor (Fin.snoc (α := fun _ => Matrix (Fin n) (Fin n) F2)
                      S_lvl_k S_next τ.castSucc.castSucc))) =
                (fun τ : Fin k =>
                  sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                    (S_lvl_k τ.succ) (cfg.F_xor (S_lvl_k τ.castSucc))) := by
              ext τ
              rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            rw [hinit, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          simp_rw [hS0, hpi_step]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          rw [finDist_bind_comm_ic (FinDist.unifType (Matrix (Fin n) (Fin n) F2))]
          refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
          rw [finDist_bind_comm_ic (FinDist.unifType (Matrix (Fin n) (Fin n) F2))]
          refine congrArg (FinDist.bind _) (funext fun lvls_k => ?_)
          have hsh1 := (dprmlpn_one_table_shift (n := n) (m₁ := m_xor)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_xor (S_lvl_k (Fin.last k)))).1
          dsimp only [dropLastS]
          conv_rhs => rw [← finDist_bind_assoc_ic, ← hsh1]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
        have hstep_unif :
            (DPRMLPNUnif n n (fun _ : Fin 1 => m_xor) cfg.dStar cfg.h_mask).bind R_step =
              hybridView b k hk := by
          dsimp [R_step, hybridView, completeTail]
          rw [finDist_bind_comm_ic]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun p => ?_)
          rcases p with ⟨pk, K_in, lvls_k, S_k⟩
          dsimp only
          have hsh1_u := (dprmlpn_one_table_shift (n := n) (m₁ := m_xor)
            (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (cfg.F_xor S_k)).2
          have hsub_eq : L - k = (L - (k + 1)) + 1 := by omega
          have hpi_cons :
              ∀ (f_k : (Fin (L - k) → KeySwitchKey D m_xor n) →
                  FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n)),
                (FinDist.piFin fun _ : Fin (L - k) => FinDist.unifType (KeySwitchKey D m_xor n)).bind f_k =
                  (FinDist.unifType (KeySwitchKey D m_xor n)).bind fun u₀ =>
                    (FinDist.piFin fun _ : Fin (L - (k + 1)) => FinDist.unifType _).bind fun rest =>
                      f_k (fun idx =>
                        Fin.cons (α := fun _ => KeySwitchKey D m_xor n) u₀ rest (Fin.cast hsub_eq idx)) := by
            intro f_k
            have hLk : L - k = (L - (k + 1)) + 1 := hsub_eq
            rw [piFin_bind_congr_len hLk]
            change ((FinDist.unifType _).bind fun u₀ =>
              (FinDist.piFin fun _ : Fin (L - (k + 1)) => FinDist.unifType _).map fun rest =>
                Fin.cons (α := fun _ => KeySwitchKey D m_xor n) u₀ rest).bind _ = _
            simp_rw [finDist_bind_assoc_ic, finDist_map_bind_ic]
          have hrw_top : ∀ g : KeySwitchKey D m_xor n →
              FinDist (PubKey n₀ n × LinearLeveledEvk a n₀ cfg L × Ct n₀ n),
              (FinDist.unifType (KeySwitchKey D m_xor n)).bind g =
                ((DPRMLPNUnif n n (fun _ : Fin 1 => m_xor) cfg.dStar cfg.h_mask).map
                  (fun T => ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k)))).bind g :=
            fun g => congrArg (·.bind g) hsh1_u.symm
          conv_rhs => rw [hpi_cons, hrw_top]
          simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
          refine congrArg (FinDist.bind _) (funext fun T => ?_)
          refine congrArg (FinDist.bind _) (funext fun rest => ?_)
          refine congrArg (FinDist.bind _) (funext fun ct => ?_)
          dsimp [dropLastS]
          have hsp_eq :
              spliceXor hk1
                (Fin.snoc lvls_k ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k))) rest =
              spliceXor hk lvls_k (fun idx =>
                Fin.cons (α := fun _ => KeySwitchKey D m_xor n)
                  ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor S_k))
                  rest (Fin.cast hsub_eq idx)) := by
            funext τ
            dsimp [spliceXor]
            by_cases h1 : τ.1 < k
            · have h2 : τ.1 < k + 1 := by omega
              rw [dif_pos h2, dif_pos h1]
              have hcast : (⟨τ.1, h2⟩ : Fin (k + 1)) = (⟨τ.1, h1⟩ : Fin k).castSucc := rfl
              rw [hcast, Fin.snoc_castSucc]
            · rw [dif_neg h1]
              by_cases h2 : τ.1 < k + 1
              · have heqk : τ.1 = k := by omega
                rw [dif_pos h2]
                have hlast : (⟨τ.1, h2⟩ : Fin (k + 1)) = Fin.last k := by ext; exact heqk
                have hzero : (⟨τ.1 - k, by omega⟩ : Fin ((L - (k + 1)) + 1)) = 0 := by
                  ext; dsimp; omega
                rw [hlast, Fin.snoc_last, hzero, Fin.cons_zero]
              · rw [dif_neg h2]
                have hsucc : (⟨τ.1 - k, by omega⟩ : Fin ((L - (k + 1)) + 1)) =
                    (⟨τ.1 - (k + 1), by omega⟩ : Fin (L - (k + 1))).succ := by
                  ext; dsimp; omega
                rw [hsucc, Fin.cons_succ]
          rw [hsp_eq]
        let A := FinDist.adv (hybridView b (k + 1) hk1) (viewEvkUnif b) D_adv.acc
        let x := FinDist.adv (hybridView b (k + 1) hk1) (hybridView b k hk) D_adv.acc
        let y := FinDist.adv (hybridView b k hk) (viewEvkUnif b) D_adv.acc
        have htri : A ≤ x + y :=
          FinDist.adv_triangle (hybridView b (k + 1) hk1) (hybridView b k hk) (viewEvkUnif b) D_adv.acc
        let target := A / ((k + 1 + 1 : ℕ) : ℝ)
        by_cases hcx : target ≤ x
        · have hstep_adm : 𝓜.Admissible (pullDistinguisher D_adv R_step T_sim) := by
            let dCoins :=
              (linPrefix k).bind fun p =>
                (FinDist.piFin fun _ : Fin (L - (k + 1)) =>
                  FinDist.unifType (KeySwitchKey D m_xor n)).bind fun tail =>
                  (encDist hn₀ p.1 b).map fun ct => (p, tail, ct)
            refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R_step dCoins
              (fun ω T =>
                (ω.1.1,
                 { K_in := ω.1.2.1,
                   xorLevels := spliceXor hk1
                     (Fin.snoc ω.1.2.2.1 ((T 0).1, (T 0).2 + coeffMatrix (cfg.F_xor ω.1.2.2.2)))
                     ω.2.1 },
                 ω.2.2))
              (indCpaSimOverhead_pos cfg L)
              (fun T => by
                dsimp [R_step, completeTail, dCoins]
                simp only [FinDist.expect_bind, FinDist.expect_map])
              (fun ω =>
                (IsSingleWireMap.const _ _ ω.1.1).prod
                  ((IsSingleWireMap.mkLinearLeveledEvk cfg
                    (IsSingleWireMap.const _ _ ω.1.2.1)
                    (IsSingleWireMap.piProd
                      (b₁ := fun _ => instBitEncodingCoeffMat D m_xor n)
                      (b₂ := fun _ => instBitEncodingCoeffMat D m_xor n)
                      fun τ =>
                        isSingleWire_splice_snoc _ inferInstance hk1
                          ω.1.2.2.1 ω.2.1
                          (isSingleWire_piProd_shift (mVec := fun _ : Fin 1 => m_xor) 0
                            (coeffMatrix (cfg.F_xor ω.1.2.2.2)))
                          τ)).prod
                    (IsSingleWireMap.const _ _ ω.2.2)))
          refine ⟨1, Or.inl rfl, fun _ => m_xor, fun _ => Or.inr (Or.inr (Or.inl rfl)),
            pullDistinguisher D_adv R_step T_sim, hstep_adm, le_rfl, ?_⟩
          rw [← adv_bind_eq_pullDistinguisher _ _ R_step D_adv T_sim, hstep_real, hstep_unif]
          exact hcx
        · have hcy : target ≤ y / ((k + 1 : ℕ) : ℝ) := by
            push Not at hcx
            have hd1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hd2 : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
            have hsum_d : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [le_div_iff₀ hd1]
            have htm : target * ((k + 1 + 1 : ℕ) : ℝ) = A := div_mul_cancel₀ A (ne_of_gt hd2)
            have hsplit : target * (((k + 1 : ℕ) : ℝ) + 1) = A := by
              rw [← hsum_d]; exact htm
            have hsplit2 : target * ((k + 1 : ℕ) : ℝ) + target = A := by
              linarith [show target * (((k + 1 : ℕ) : ℝ) + 1) =
                target * ((k + 1 : ℕ) : ℝ) + target by ring]
            linarith
          exact existsPRMDistinguisher_mono hcy (ih hk)
  let eps := FinDist.adv (view 1) (view 0) D_adv.acc
  have heps_nn : 0 ≤ eps := abs_nonneg _
  have htri1 := FinDist.adv_triangle (view 1) (viewEvkUnif 1) (view 0) D_adv.acc
  have htri2 := FinDist.adv_triangle (viewEvkUnif 1) (viewEvkUnif 0) (view 0) D_adv.acc
  rw [show FinDist.adv (viewEvkUnif 0) (view 0) D_adv.acc =
      FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc from abs_sub_comm _ _] at htri2
  have hden_le : ((L + 1 : ℕ) : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  by_cases h1 : eps / 4 ≤ FinDist.adv (view 1) (viewEvkUnif 1) D_adv.acc
  · left
    have hw1 := hevk_ind 1 L le_rfl
    rw [hview_L 1] at hw1
    refine existsPRMDistinguisher_mono ?_ hw1
    calc
      eps / (4 * ((2 * L + 1 : ℕ) : ℝ))
        ≤ eps / (4 * ((L + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left heps_nn (by positivity) (by linarith)
      _ = (eps / 4) / ((L + 1 : ℕ) : ℝ) := by ring
      _ ≤ FinDist.adv (view 1) (viewEvkUnif 1) D_adv.acc / ((L + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 (by positivity)
  · by_cases h0 : eps / 4 ≤ FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc
    · left
      have hw0 := hevk_ind 0 L le_rfl
      rw [hview_L 0] at hw0
      refine existsPRMDistinguisher_mono ?_ hw0
      calc
        eps / (4 * ((2 * L + 1 : ℕ) : ℝ))
          ≤ eps / (4 * ((L + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left heps_nn (by positivity) (by linarith)
        _ = (eps / 4) / ((L + 1 : ℕ) : ℝ) := by ring
        _ ≤ FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc / ((L + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right h0 (by positivity)
    · right
      have hmid : eps / 2 ≤ FinDist.adv (viewEvkUnif 1) (viewEvkUnif 0) D_adv.acc := by
        dsimp [eps] at h1 h0 ⊢; linarith
      let M_max := rmDim D (cfgMaxVars cfg)
      let T_evk := (L + 1) * n * (cfg.L_sum + 1) * M_max ^ 2
      have hTevk : T_evk + 3 * (n₀ + n + 1) ^ 3 ≤ T_sim := by
        dsimp [T_evk, T_sim, indCpaSimOverhead, n, D, M_max]
        have hEq :
            (3 * L + 7) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + 4 * (n₀ + 2 ^ a + 1) ^ 3 =
            ((L + 1) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              3 * (n₀ + 2 ^ a + 1) ^ 3) +
            ((2 * L + 6) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + (n₀ + 2 ^ a + 1) ^ 3) := by ring
        omega
      exact existsDLPNDistinguisher_of_unif_evk hn₀ cfg L dEvkUnif T_evk hTevk 𝓜 D_adv hAdm heps_nn hmid

/-- **Theorem 7.4(c)** (`thm:ind-cpa` for `SchemeFHE` under Assumption 6.6(1)):
IND-CPA security reduction for `cyclicFHEKeyGen` under any `EncodingConfig a n₀`. -/
theorem thm_ind_cpa_cyclic_fhe {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) (𝓜 : CompModel)
    (D_adv : FinDist.Distinguisher
      (PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × Ct n₀ (2 ^ a)))
    (hAdm : 𝓜.Admissible D_adv) :
    let view (b : F2) : FinDist (PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × Ct n₀ (2 ^ a)) :=
      (cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    let eps := FinDist.adv (view 1) (view 0) D_adv.acc
    (∃ D_circ : FinDist.Distinguisher
        (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
         LevelEvk a n₀ cfg × LevelEvk a n₀ cfg),
      𝓜.Admissible D_circ ∧
      D_circ.time ≤ D_adv.time + indCpaSimOverhead cfg 2 ∧
      eps / 4 ≤ FinDist.adv (CircPRMReal1 cfg) (CircPRMUnif1 cfg) D_circ.acc) ∨
    ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg 2) eps := by
  dsimp only
  let n := 2 ^ a
  let D := cfg.h_mask * cfg.dStar
  let m_in := n₀ + n + cfg.r_maj
  let T_sim := indCpaSimOverhead cfg 2
  let view (b : F2) : FinDist (PubKey n₀ n × CyclicFHEEvk a n₀ cfg × Ct n₀ n) :=
    (cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
      (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  let dEvkUnif : FinDist (CyclicFHEEvk a n₀ cfg) :=
    (CircPRMUnif1 cfg).map fun ⟨K_in, evk₁, evk₂⟩ =>
      { K_in := K_in, evk₁ := evk₁, evk₂ := evk₂ }
  let viewEvkUnif (b : F2) : FinDist (PubKey n₀ n × CyclicFHEEvk a n₀ cfg × Ct n₀ n) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, _S_init⟩ =>
      dEvkUnif.bind fun evk =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  have hshift_in : ∀ (S₁ : Matrix (Fin n) (Fin n) F2) (S_init : Matrix (Fin n₀) (Fin n) F2),
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S₁ (fun _ : Fin n => (0 : RM D m_in))).map
        (fun sample_in : KeySwitchKey D m_in n =>
          (sample_in.1, sample_in.2 + coeffMatrix (cfg.F_in S_init))) =
      sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S₁ (cfg.F_in S_init) := by
    intro S₁ S_init
    unfold sampleKeySwitchKey
    rw [finDist_bind_map_ic]
    refine congrArg (FinDist.bind _) (funext fun U_in => ?_)
    rw [← finDist_map_comp_ic]; congr 1; funext E_in
    dsimp [Function.comp, makeKeySwitchKey]; refine Prod.ext rfl ?_
    ext I j; simp only [Matrix.add_apply, coeffMatrix]
    change (coeffMatrix U_in * S₁) I j + (0 : F2) + (E_in j).1.coeff I.1 + (cfg.F_in S_init j).1.coeff I.1 =
      (coeffMatrix U_in * S₁) I j + (cfg.F_in S_init j).1.coeff I.1 + (E_in j).1.coeff I.1
    ring
  have hshift_unif_in : ∀ (S_init : Matrix (Fin n₀) (Fin n) F2),
      (FinDist.unifType (KeySwitchKey D m_in n)).map
        (fun sample_in : KeySwitchKey D m_in n =>
          (sample_in.1, sample_in.2 + coeffMatrix (cfg.F_in S_init))) =
      FinDist.unifType (KeySwitchKey D m_in n) := by
    intro S_init
    let e : KeySwitchKey D m_in n ≃ KeySwitchKey D m_in n :=
      { toFun := fun K => (K.1, K.2 + coeffMatrix (cfg.F_in S_init))
        invFun := fun K => (K.1, K.2 + coeffMatrix (cfg.F_in S_init))
        left_inv := fun K => by
          refine Prod.ext rfl ?_; ext I j; simp only [Matrix.add_apply]
          rw [add_assoc, f2_add_self, add_zero]
        right_inv := fun K => by
          refine Prod.ext rfl ?_; ext I j; simp only [Matrix.add_apply]
          rw [add_assoc, f2_add_self, add_zero] }
    exact FinDist.map_bijective_unifType e e.bijective
  have hcirc_sim : ∀ b : F2,
      ∃ R_c : (KeySwitchKey D m_in n × LevelEvk a n₀ cfg × LevelEvk a n₀ cfg) →
          FinDist (PubKey n₀ n × CyclicFHEEvk a n₀ cfg × Ct n₀ n),
        𝓜.Admissible (pullDistinguisher D_adv R_c T_sim) ∧
        (CircPRMReal1 cfg).bind R_c = view b ∧
        (CircPRMUnif1 cfg).bind R_c = viewEvkUnif b := by
    intro b
    let R_c (chall : KeySwitchKey D m_in n × LevelEvk a n₀ cfg × LevelEvk a n₀ cfg) :
        FinDist (PubKey n₀ n × CyclicFHEEvk a n₀ cfg × Ct n₀ n) :=
      (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        let evk : CyclicFHEEvk a n₀ cfg :=
          { K_in := (chall.1.1, chall.1.2 + coeffMatrix (cfg.F_in S_init))
            evk₁ := chall.2.1
            evk₂ := chall.2.2 }
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    have hRc_adm : 𝓜.Admissible (pullDistinguisher D_adv R_c T_sim) := by
      let dCoins := (pkKeyGenDist n₀ n hn₀).bind fun p =>
        (encDist hn₀ p.1 b).map fun ct => (p, ct)
      let beL := instBitEncodingLevelEvk a n₀ cfg
      let beLL := @instBitEncodingProd _ _ beL beL
      let beK : BitEncoding (KeySwitchKey D m_in n) := inferInstance
      refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R_c dCoins
        (fun ω chall =>
          (ω.1.1,
           { K_in := (chall.1.1, chall.1.2 + coeffMatrix (cfg.F_in ω.1.2)),
             evk₁ := chall.2.1,
             evk₂ := chall.2.2 },
           ω.2))
        (indCpaSimOverhead_pos cfg 2)
        (fun chall => by
          dsimp [R_c, dCoins]
          simp only [FinDist.expect_bind, FinDist.expect_map])
        (fun ω =>
          (IsSingleWireMap.const _ _ ω.1.1).prod
            ((IsSingleWireMap.mkCyclicFHEEvk cfg
              (isSingleWire_fst_shift (beR := beLL) (coeffMatrix (cfg.F_in ω.1.2)))
              ((IsSingleWireMap.fst beL beL).comp (IsSingleWireMap.snd beK beLL))
              ((IsSingleWireMap.snd beL beL).comp (IsSingleWireMap.snd beK beLL))).prod
              (IsSingleWireMap.const _ _ ω.2)))
    refine ⟨R_c, hRc_adm, ?_, ?_⟩
    · dsimp [R_c, view, cyclicFHEKeyGen, CircPRMReal1]
      rw [finDist_bind_comm_ic]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun p => ?_)
      rcases p with ⟨pk, S_init⟩
      refine congrArg (FinDist.bind _) (funext fun S₁ => ?_)
      refine congrArg (FinDist.bind _) (funext fun S₂ => ?_)
      refine congrArg (FinDist.bind _) (funext fun S_mid₁ => ?_)
      refine congrArg (FinDist.bind _) (funext fun S_mid₂ => ?_)
      rw [← hshift_in S₁ S_init]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
      refine congrArg (FinDist.bind _) (funext fun evk₁ => ?_)
      refine congrArg (FinDist.bind _) (funext fun evk₂ => ?_)
      rfl
    · dsimp [R_c, viewEvkUnif, dEvkUnif, CircPRMUnif1]
      rw [finDist_bind_comm_ic]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun p => ?_)
      rcases p with ⟨pk, S_init⟩
      conv_rhs => rw [← hshift_unif_in S_init]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
      refine congrArg (FinDist.bind _) (funext fun evk₁ => ?_)
      refine congrArg (FinDist.bind _) (funext fun evk₂ => ?_)
      rfl
  let eps := FinDist.adv (view 1) (view 0) D_adv.acc
  have heps_nn : 0 ≤ eps := abs_nonneg _
  have htri1 := FinDist.adv_triangle (view 1) (viewEvkUnif 1) (view 0) D_adv.acc
  have htri2 := FinDist.adv_triangle (viewEvkUnif 1) (viewEvkUnif 0) (view 0) D_adv.acc
  rw [show FinDist.adv (viewEvkUnif 0) (view 0) D_adv.acc =
      FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc from abs_sub_comm _ _] at htri2
  by_cases h1 : eps / 4 ≤ FinDist.adv (view 1) (viewEvkUnif 1) D_adv.acc
  · left
    obtain ⟨R_c, hRadm, hR1, hR2⟩ := hcirc_sim 1
    refine ⟨pullDistinguisher D_adv R_c T_sim, hRadm, le_rfl, ?_⟩
    rw [← adv_bind_eq_pullDistinguisher _ _ R_c D_adv T_sim, hR1, hR2]
    exact h1
  · by_cases h0 : eps / 4 ≤ FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc
    · left
      obtain ⟨R_c, hRadm, hR1, hR2⟩ := hcirc_sim 0
      refine ⟨pullDistinguisher D_adv R_c T_sim, hRadm, le_rfl, ?_⟩
      rw [← adv_bind_eq_pullDistinguisher _ _ R_c D_adv T_sim, hR1, hR2]
      exact h0
    · right
      have hmid : eps / 2 ≤ FinDist.adv (viewEvkUnif 1) (viewEvkUnif 0) D_adv.acc := by
        dsimp [eps] at h1 h0 ⊢; linarith
      let M_max := rmDim D (cfgMaxVars cfg)
      let T_evk := 7 * n * (cfg.L_sum + 1) * M_max ^ 2
      have hTevk : T_evk + 3 * (n₀ + n + 1) ^ 3 ≤ T_sim := by
        dsimp [T_evk, T_sim, indCpaSimOverhead, n, D, M_max]
        have hEq :
            13 * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + 4 * (n₀ + 2 ^ a + 1) ^ 3 =
            (7 * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              3 * (n₀ + 2 ^ a + 1) ^ 3) +
            (6 * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + (n₀ + 2 ^ a + 1) ^ 3) := by ring
        omega
      exact existsDLPNDistinguisher_of_unif_evk hn₀ cfg 2 dEvkUnif T_evk hTevk 𝓜 D_adv hAdm heps_nn hmid

/-- **Theorem 7.4(d)** (`thm:ind-cpa` for `SchemeBoot` under Assumption 6.6(2)):
IND-CPA security reduction for `bootFHEKeyGen` under any `EncodingConfig a n₀`. -/
theorem thm_ind_cpa_boot_fhe {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) (𝓜 : CompModel)
    (D_adv : FinDist.Distinguisher
      (PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × Ct n₀ (2 ^ a)))
    (hAdm : 𝓜.Admissible D_adv) :
    let view (b : F2) : FinDist (PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × Ct n₀ (2 ^ a)) :=
      (bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    let eps := FinDist.adv (view 1) (view 0) D_adv.acc
    let L_tot := bootDepth a + 1
    (∃ D_circ : FinDist.Distinguisher
        (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
         (Fin L_tot → LevelEvk a n₀ cfg) ×
         (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))),
      𝓜.Admissible D_circ ∧
      D_circ.time ≤ D_adv.time + indCpaSimOverhead cfg L_tot ∧
      eps / 4 ≤ FinDist.adv (CircPRMReal2 cfg) (CircPRMUnif2 cfg) D_circ.acc) ∨
    ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜
      (D_adv.time + indCpaSimOverhead cfg L_tot) eps := by
  dsimp only
  let n := 2 ^ a
  let D := cfg.h_mask * cfg.dStar
  let m_in := n₀ + n + cfg.r_maj
  let L_tot := bootDepth a + 1
  let T_sim := indCpaSimOverhead cfg L_tot
  let view (b : F2) : FinDist (PubKey n₀ n × BootFHEEvk a n₀ cfg × Ct n₀ n) :=
    (bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
      (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  let dEvkUnif : FinDist (BootFHEEvk a n₀ cfg) :=
    (CircPRMUnif2 cfg).map fun ⟨K_in, lvls, bk⟩ =>
      { K_in := K_in, levels := lvls, bk := bk }
  let viewEvkUnif (b : F2) : FinDist (PubKey n₀ n × BootFHEEvk a n₀ cfg × Ct n₀ n) :=
    (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, _S_init⟩ =>
      dEvkUnif.bind fun evk =>
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
  have hshift_in : ∀ (S₀ : Matrix (Fin n) (Fin n) F2) (S_init : Matrix (Fin n₀) (Fin n) F2),
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S₀ (fun _ : Fin n => (0 : RM D m_in))).map
        (fun sample_in : KeySwitchKey D m_in n =>
          (sample_in.1, sample_in.2 + coeffMatrix (cfg.F_in S_init))) =
      sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        S₀ (cfg.F_in S_init) := by
    intro S₀ S_init
    unfold sampleKeySwitchKey
    rw [finDist_bind_map_ic]
    refine congrArg (FinDist.bind _) (funext fun U_in => ?_)
    rw [← finDist_map_comp_ic]; congr 1; funext E_in
    dsimp [Function.comp, makeKeySwitchKey]; refine Prod.ext rfl ?_
    ext I j; simp only [Matrix.add_apply, coeffMatrix]
    change (coeffMatrix U_in * S₀) I j + (0 : F2) + (E_in j).1.coeff I.1 + (cfg.F_in S_init j).1.coeff I.1 =
      (coeffMatrix U_in * S₀) I j + (cfg.F_in S_init j).1.coeff I.1 + (E_in j).1.coeff I.1
    ring
  have hshift_unif_in : ∀ (S_init : Matrix (Fin n₀) (Fin n) F2),
      (FinDist.unifType (KeySwitchKey D m_in n)).map
        (fun sample_in : KeySwitchKey D m_in n =>
          (sample_in.1, sample_in.2 + coeffMatrix (cfg.F_in S_init))) =
      FinDist.unifType (KeySwitchKey D m_in n) := by
    intro S_init
    let e : KeySwitchKey D m_in n ≃ KeySwitchKey D m_in n :=
      { toFun := fun K => (K.1, K.2 + coeffMatrix (cfg.F_in S_init))
        invFun := fun K => (K.1, K.2 + coeffMatrix (cfg.F_in S_init))
        left_inv := fun K => by
          refine Prod.ext rfl ?_; ext I j; simp only [Matrix.add_apply]
          rw [add_assoc, f2_add_self, add_zero]
        right_inv := fun K => by
          refine Prod.ext rfl ?_; ext I j; simp only [Matrix.add_apply]
          rw [add_assoc, f2_add_self, add_zero] }
    exact FinDist.map_bijective_unifType e e.bijective
  have hcirc_sim : ∀ b : F2,
      ∃ R_c : (KeySwitchKey D m_in n × (Fin L_tot → LevelEvk a n₀ cfg) ×
               (Fin (n * n) → Ct n n)) →
          FinDist (PubKey n₀ n × BootFHEEvk a n₀ cfg × Ct n₀ n),
        𝓜.Admissible (pullDistinguisher D_adv R_c T_sim) ∧
        (CircPRMReal2 cfg).bind R_c = view b ∧
        (CircPRMUnif2 cfg).bind R_c = viewEvkUnif b := by
    intro b
    let R_c (chall : KeySwitchKey D m_in n × (Fin L_tot → LevelEvk a n₀ cfg) ×
                     (Fin (n * n) → Ct n n)) :
        FinDist (PubKey n₀ n × BootFHEEvk a n₀ cfg × Ct n₀ n) :=
      (pkKeyGenDist n₀ n hn₀).bind fun ⟨pk, S_init⟩ =>
        let evk : BootFHEEvk a n₀ cfg :=
          { K_in := (chall.1.1, chall.1.2 + coeffMatrix (cfg.F_in S_init))
            levels := chall.2.1
            bk := chall.2.2 }
        (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
    have hRc_adm : 𝓜.Admissible (pullDistinguisher D_adv R_c T_sim) := by
      let dCoins := (pkKeyGenDist n₀ n hn₀).bind fun p =>
        (encDist hn₀ p.1 b).map fun ct => (p, ct)
      let beLvls := instBitEncodingFinLevelEvk a n₀ cfg L_tot
      let beBk : BitEncoding (Fin (n * n) → Ct n n) := inferInstance
      let beLB := @instBitEncodingProd _ _ beLvls beBk
      let beK : BitEncoding (KeySwitchKey D m_in n) := inferInstance
      refine admissible_pull_of_singleWire_coins 𝓜 D_adv hAdm R_c dCoins
        (fun ω chall =>
          (ω.1.1,
           { K_in := (chall.1.1, chall.1.2 + coeffMatrix (cfg.F_in ω.1.2)),
             levels := chall.2.1,
             bk := chall.2.2 },
           ω.2))
        (indCpaSimOverhead_pos cfg L_tot)
        (fun chall => by
          dsimp [R_c, dCoins]
          simp only [FinDist.expect_bind, FinDist.expect_map])
        (fun ω =>
          (IsSingleWireMap.const _ _ ω.1.1).prod
            ((IsSingleWireMap.mkBootFHEEvk cfg
              (isSingleWire_fst_shift (beR := beLB) (coeffMatrix (cfg.F_in ω.1.2)))
              ((IsSingleWireMap.fst beLvls beBk).comp (IsSingleWireMap.snd beK beLB))
              ((IsSingleWireMap.snd beLvls beBk).comp (IsSingleWireMap.snd beK beLB))).prod
              (IsSingleWireMap.const _ _ ω.2)))
    refine ⟨R_c, hRc_adm, ?_, ?_⟩
    · dsimp [R_c, view, bootFHEKeyGen, CircPRMReal2]
      rw [finDist_bind_comm_ic]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun p => ?_)
      rcases p with ⟨pk, S_init⟩
      refine congrArg (FinDist.bind _) (funext fun S_lvl => ?_)
      refine congrArg (FinDist.bind _) (funext fun S_mid => ?_)
      rw [← hshift_in (S_lvl 0) S_init]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
      refine congrArg (FinDist.bind _) (funext fun lvls => ?_)
      refine congrArg (FinDist.bind _) (funext fun bk => ?_)
      rfl
    · dsimp [R_c, viewEvkUnif, dEvkUnif, CircPRMUnif2]
      rw [finDist_bind_comm_ic]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun p => ?_)
      rcases p with ⟨pk, S_init⟩
      conv_rhs => rw [← hshift_unif_in S_init]
      simp only [finDist_map_eq_bind_pure_ic, finDist_bind_assoc_ic, finDist_pure_bind_ic]
      refine congrArg (FinDist.bind _) (funext fun K_in => ?_)
      refine congrArg (FinDist.bind _) (funext fun lvls => ?_)
      refine congrArg (FinDist.bind _) (funext fun bk => ?_)
      rfl
  let eps := FinDist.adv (view 1) (view 0) D_adv.acc
  have heps_nn : 0 ≤ eps := abs_nonneg _
  have htri1 := FinDist.adv_triangle (view 1) (viewEvkUnif 1) (view 0) D_adv.acc
  have htri2 := FinDist.adv_triangle (viewEvkUnif 1) (viewEvkUnif 0) (view 0) D_adv.acc
  rw [show FinDist.adv (viewEvkUnif 0) (view 0) D_adv.acc =
      FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc from abs_sub_comm _ _] at htri2
  by_cases h1 : eps / 4 ≤ FinDist.adv (view 1) (viewEvkUnif 1) D_adv.acc
  · left
    obtain ⟨R_c, hRadm, hR1, hR2⟩ := hcirc_sim 1
    refine ⟨pullDistinguisher D_adv R_c T_sim, hRadm, le_rfl, ?_⟩
    rw [← adv_bind_eq_pullDistinguisher _ _ R_c D_adv T_sim, hR1, hR2]
    exact h1
  · by_cases h0 : eps / 4 ≤ FinDist.adv (view 0) (viewEvkUnif 0) D_adv.acc
    · left
      obtain ⟨R_c, hRadm, hR1, hR2⟩ := hcirc_sim 0
      refine ⟨pullDistinguisher D_adv R_c T_sim, hRadm, le_rfl, ?_⟩
      rw [← adv_bind_eq_pullDistinguisher _ _ R_c D_adv T_sim, hR1, hR2]
      exact h0
    · right
      have hmid : eps / 2 ≤ FinDist.adv (viewEvkUnif 1) (viewEvkUnif 0) D_adv.acc := by
        dsimp [eps] at h1 h0 ⊢; linarith
      let M_max := rmDim D (cfgMaxVars cfg)
      let T_evk := (3 * L_tot + 1) * n * (cfg.L_sum + 1) * M_max ^ 2 + n ^ 4
      have hTevk : T_evk + 3 * (n₀ + n + 1) ^ 3 ≤ T_sim := by
        dsimp [T_evk, T_sim, indCpaSimOverhead, n, D, M_max]
        have hEq :
            (3 * L_tot + 7) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + 4 * (n₀ + 2 ^ a + 1) ^ 3 =
            ((3 * L_tot + 1) * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (2 ^ a) ^ 4 + 3 * (n₀ + 2 ^ a + 1) ^ 3) +
            (6 * 2 ^ a * (cfg.L_sum + 1) *
                rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ^ 2 +
              (n₀ + 2 ^ a + 1) ^ 3) := by ring
        omega
      exact existsDLPNDistinguisher_of_unif_evk hn₀ cfg L_tot dEvkUnif T_evk hTevk 𝓜 D_adv hAdm heps_nn hmid

/-- **Theorem 7.4 (IND-CPA Security, `thm:ind-cpa`, `security.tex`):**
Bundled straight-line black-box IND-CPA security reductions preserving `𝓜.Admissible`
for `SchemeLevel` / `SchemeLevelTwoB`, `SchemeLHE`, `SchemeFHE`, and `SchemeBoot` under either
binary or two-block index encoding, together with `c_GL(n₀) > 0.288`. -/
theorem thm_ind_cpa {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ)
    (𝓜 : CompModel) :
    ((288 / 1000 : ℝ) < glProb n₀ ∧ glProb n₀ ≤ 1) ∧
    (∀ D_adv : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a)),
      𝓜.Admissible D_adv →
      let view (b : F2) :=
        (leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      let eps := FinDist.adv (view 1) (view 0) D_adv.acc
      ExistsPRMDistinguisher cfg 𝓜 (D_adv.time + indCpaSimOverhead cfg L)
        (eps / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
      ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg L) eps) ∧
    (∀ D_adv : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × LinearLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a)),
      𝓜.Admissible D_adv →
      let view (b : F2) :=
        (linearLeveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      let eps := FinDist.adv (view 1) (view 0) D_adv.acc
      ExistsPRMDistinguisher cfg 𝓜 (D_adv.time + indCpaSimOverhead cfg L)
        (eps / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
      ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg L) eps) ∧
    (∀ D_adv : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × Ct n₀ (2 ^ a)),
      𝓜.Admissible D_adv →
      let view (b : F2) :=
        (cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      let eps := FinDist.adv (view 1) (view 0) D_adv.acc
      (∃ D_circ : FinDist.Distinguisher
          (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
           LevelEvk a n₀ cfg × LevelEvk a n₀ cfg),
        𝓜.Admissible D_circ ∧
        D_circ.time ≤ D_adv.time + indCpaSimOverhead cfg 2 ∧
        eps / 4 ≤ FinDist.adv (CircPRMReal1 cfg) (CircPRMUnif1 cfg) D_circ.acc) ∨
      ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg 2) eps) ∧
    (∀ D_adv : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × Ct n₀ (2 ^ a)),
      𝓜.Admissible D_adv →
      let view (b : F2) :=
        (bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      let eps := FinDist.adv (view 1) (view 0) D_adv.acc
      let L_tot := bootDepth a + 1
      (∃ D_circ : FinDist.Distinguisher
          (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
           (Fin L_tot → LevelEvk a n₀ cfg) ×
           (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))),
        𝓜.Admissible D_circ ∧
        D_circ.time ≤ D_adv.time + indCpaSimOverhead cfg L_tot ∧
        eps / 4 ≤ FinDist.adv (CircPRMReal2 cfg) (CircPRMUnif2 cfg) D_circ.acc) ∨
      ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (D_adv.time + indCpaSimOverhead cfg L_tot) eps) :=
  ⟨glProb_gt_0288 n₀,
   thm_ind_cpa_leveled hn₀ cfg L 𝓜,
   thm_ind_cpa_linear hn₀ cfg L 𝓜,
   thm_ind_cpa_cyclic_fhe hn₀ cfg 𝓜,
   thm_ind_cpa_boot_fhe hn₀ cfg 𝓜⟩

/-- **Remark 7.1 (Relation to Brakerski's Barrier, `rem:brakerski`, `security.tex`):**
1. For every `n ≥ 3` and every secret key `S : Matrix (Fin n_in) (Fin n) F2`, `decWithKey S`
   (majority over `n` noisy parities) is **not** an `𝔽₂`-affine function on `Ct n_in n`;
2. Any `𝓜`-admissible randomized predictor `P` predicting a uniform plaintext bit `b ← Unif(𝔽₂)`
   from `(pk, evk, ct₀ ← Enc(pk, b))` with correlation `1/2 + γ / 2` immediately has IND-CPA
   distinguishing advantage `≥ γ`, which by `Theorem 7.4` (`thm_ind_cpa_leveled`) reduces directly
   to an `𝓜`-admissible `DPRMLPN` or `DLPN` distinguisher. -/
theorem rem_brakerski :
    (∀ {n_in n : ℕ}, 3 ≤ n → ∀ S : Matrix (Fin n_in) (Fin n) F2,
      ¬ ∃ (L_aff : Ct n_in n →+ F2) (c₀ : F2),
          ∀ ct : Ct n_in n, decWithKey S ct = L_aff ct + c₀) ∧
    (∀ {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ)
      (𝓜 : CompModel)
      (P : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a))),
      𝓜.Admissible P →
      ∀ {γ : ℝ}, 0 ≤ γ →
      let view (b : F2) :=
        (leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      (1 / 2 : ℝ) + γ / 2 ≤
        ((FinDist.unifType F2).bind fun b =>
          (view b).map fun v => (b, v)).expect
          (fun bv => if bv.1 = 1 then P.acc bv.2 else 1 - P.acc bv.2) →
      γ ≤ FinDist.adv (view 1) (view 0) P.acc ∧
      (ExistsPRMDistinguisher cfg 𝓜 (P.time + indCpaSimOverhead cfg L)
        (γ / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
       ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (P.time + indCpaSimOverhead cfg L) γ)) := by
  refine ⟨?_, ?_⟩
  · intro n_in n hn3 S ⟨L_aff, c₀, haff⟩
    let m := n / 2
    have hm_le : m ≤ (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      dsimp [m]; omega
    obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq hm_le
    have hnot_univ : A ≠ Finset.univ := by
      intro hEq
      have := congrArg Finset.card hEq
      simp only [hAcard, Finset.card_univ, Fintype.card_fin] at this
      dsimp [m] at this; omega
    have hex_out : ∃ j₁ : Fin n, j₁ ∉ A := by
      by_contra hall
      push Not at hall
      exact hnot_univ (Finset.eq_univ_of_forall hall)
    obtain ⟨j₁, hj₁⟩ := hex_out
    let ct₀ : Ct n_in n := (0, 0)
    let ct₁ : Ct n_in n := (0, indVec A)
    let ct₂ : Ct n_in n := (0, indVec ({j₁} : Finset (Fin n)))
    have hphase_zero : ∀ v : Fin n → F2, ctPhase S (0, v) = v := by
      intro v; ext j; simp [ctPhase]
    have hwt_ind : ∀ B : Finset (Fin n), wt (indVec B) = B.card := by
      intro B
      unfold wt indVec
      have hf : (Finset.univ.filter fun j : Fin n => (if j ∈ B then (1 : F2) else 0) ≠ 0) = B := by
        ext j; by_cases h : j ∈ B <;> simp [h]
      rw [hf]
    have hd₀ : decWithKey S ct₀ = 0 := by
      dsimp [decWithKey, ct₀]
      rw [hphase_zero]
      unfold majBool
      have hw0 : wt (0 : Fin n → F2) = 0 := by simp [wt]
      rw [hw0, if_neg (by omega)]
    have hd₁ : decWithKey S ct₁ = 0 := by
      dsimp [decWithKey, ct₁]
      rw [hphase_zero]
      unfold majBool
      rw [hwt_ind A, hAcard]
      have h2m : ¬ (n < 2 * m) := by dsimp [m]; omega
      exact if_neg h2m
    have hd₂ : decWithKey S ct₂ = 0 := by
      dsimp [decWithKey, ct₂]
      rw [hphase_zero]
      unfold majBool
      rw [hwt_ind, Finset.card_singleton]
      exact if_neg (by omega)
    have hsum_ind : indVec A + indVec ({j₁} : Finset (Fin n)) = indVec (insert j₁ A) := by
      ext j
      simp only [Pi.add_apply, indVec, Finset.mem_singleton, Finset.mem_insert]
      by_cases hj : j = j₁
      · subst hj; simp [hj₁]
      · by_cases hA : j ∈ A <;> simp [hj, hA]
    have hd₁₂ : decWithKey S (ct₁ + ct₂) = 1 := by
      have hct_add : ct₁ + ct₂ = (0, indVec (insert j₁ A)) := by
        dsimp [ct₁, ct₂]
        exact Prod.ext (by ext; simp) hsum_ind
      rw [hct_add]
      dsimp [decWithKey]
      rw [hphase_zero]
      unfold majBool
      rw [hwt_ind, Finset.card_insert_of_notMem hj₁, hAcard]
      have hgt : n < 2 * (m + 1) := by dsimp [m]; omega
      exact if_pos hgt
    -- Parity of `L_aff ct + c₀` across `ct₀, ct₁, ct₂, ct₁ + ct₂` is `0`, whereas `0 + 0 + 0 + 1 = 1`!
    have hpar_lhs :
        decWithKey S ct₀ + decWithKey S ct₁ + decWithKey S ct₂ + decWithKey S (ct₁ + ct₂) = 1 := by
      rw [hd₀, hd₁, hd₂, hd₁₂]; decide
    have hpar_rhs :
        decWithKey S ct₀ + decWithKey S ct₁ + decWithKey S ct₂ + decWithKey S (ct₁ + ct₂) = 0 := by
      have h0_ct : ct₀ = 0 := rfl
      rw [haff ct₀, haff ct₁, haff ct₂, haff (ct₁ + ct₂), h0_ct, map_zero, map_add]
      set x₁ := L_aff ct₁
      set x₂ := L_aff ct₂
      have hpair : ∀ u : F2, u + u = 0 := f2_add_self
      calc
        (0 + c₀) + (x₁ + c₀) + (x₂ + c₀) + (x₁ + x₂ + c₀)
          = (x₁ + x₁) + (x₂ + x₂) + (c₀ + c₀) + (c₀ + c₀) := by ring
        _ = 0 := by rw [hpair, hpair, hpair, hpair]; simp
    exact f2_one_ne_zero (hpar_lhs.symm.trans hpar_rhs)
  · intro a n₀ hn₀ cfg L 𝓜 P hPadm γ hγ view hcorr
    -- Evaluate expectation over `b ← unifType F2` (`pmf 0 = 1/2`, `pmf 1 = 1/2`):
    have hexp_unif :
        ((FinDist.unifType F2).bind fun b =>
          (view b).map fun v => (b, v)).expect
          (fun bv => if bv.1 = 1 then P.acc bv.2 else 1 - P.acc bv.2) =
        (1 / 2 : ℝ) + ((view 1).expect P.acc - (view 0).expect P.acc) / 2 := by
      rw [FinDist.expect_bind, FinDist.expect_fintype]
      have huniv_f2 : (Finset.univ : Finset F2) = {0, 1} := by decide
      rw [huniv_f2, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
      simp only [FinDist.pmf_unifType, ZMod.card, FinDist.expect_map]
      have h0_ne1 : ((0 : F2) = 1) ↔ False := ⟨by decide, False.elim⟩
      simp only [h0_ne1, ↓reduceIte]
      have h1_sub : (view 0).expect (fun v => 1 - P.acc v) = 1 - (view 0).expect P.acc := by
        have hrew : (fun v => 1 - P.acc v) = (fun v => (1 : ℝ) + (-1 : ℝ) * P.acc v) := by
          ext v; ring
        rw [hrew, FinDist.expect_add, FinDist.expect_const, FinDist.expect_smul]
        ring
      change (2 : ℝ)⁻¹ * (view 0).expect (fun v => 1 - P.acc v) +
        (2 : ℝ)⁻¹ * (view 1).expect P.acc = _
      rw [h1_sub]
      ring
    rw [hexp_unif] at hcorr
    have hdiff : γ ≤ (view 1).expect P.acc - (view 0).expect P.acc := by linarith
    have hadv_ge : γ ≤ FinDist.adv (view 1) (view 0) P.acc :=
      hdiff.trans (le_abs_self _)
    refine ⟨hadv_ge, ?_⟩
    rcases thm_ind_cpa_leveled hn₀ cfg L 𝓜 P hPadm with hprm | hdlpn
    · left
      refine existsPRMDistinguisher_mono ?_ hprm
      exact div_le_div_of_nonneg_right hadv_ge (by positivity)
    · right
      rcases hdlpn with ⟨D_lpn, hDadm, hT, h1, _⟩
      refine ⟨D_lpn, hDadm, hT, ?_, ?_⟩
      · have hgl_pos : 0 < glProb n₀ := lt_trans (by norm_num) (glProb_gt_0288 n₀).1
        refine le_trans ?_ h1
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hadv_ge hgl_pos.le) (by positivity)
      · have hq : (1 / 4 : ℝ) ≤ glProb n₀ := (glProb_gt_quarter n₀).le
        have hrew : γ / (16 * ((2 ^ a + 1 : ℕ) : ℝ)) =
            ((1 / 4 : ℝ) * γ) / (4 * ((2 ^ a + 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hγ) (by positivity)


/-! ### 0. Remark 7.1 Single-Challenge Prediction Reduction for `SchemeLHE`, `SchemeFHE`, `SchemeBoot` (`IndCpa.lean`) -/

private lemma unif_bit_corr_eq_half_add_diff {α : Type*}
    (view : F2 → FinDist α) (acc : α → ℝ) :
    ((FinDist.unifType F2).bind fun b =>
      (view b).map fun v => (b, v)).expect
      (fun bv => if bv.1 = 1 then acc bv.2 else 1 - acc bv.2) =
    (1 / 2 : ℝ) + ((view 1).expect acc - (view 0).expect acc) / 2 := by
  rw [FinDist.expect_bind, FinDist.expect_fintype]
  have huniv_f2 : (Finset.univ : Finset F2) = {0, 1} := by decide
  rw [huniv_f2, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
  simp only [FinDist.pmf_unifType, ZMod.card, FinDist.expect_map]
  have h0_ne1 : ((0 : F2) = 1) ↔ False := ⟨by decide, False.elim⟩
  simp only [h0_ne1, ↓reduceIte]
  have h1_sub : (view 0).expect (fun v => 1 - acc v) = 1 - (view 0).expect acc := by
    have hrew : (fun v => 1 - acc v) = (fun v => (1 : ℝ) + (-1 : ℝ) * acc v) := by
      ext v; ring
    rw [hrew, FinDist.expect_add, FinDist.expect_const, FinDist.expect_smul]
    ring
  change (2 : ℝ)⁻¹ * (view 0).expect (fun v => 1 - acc v) +
    (2 : ℝ)⁻¹ * (view 1).expect acc = _
  rw [h1_sub]
  ring

private lemma existsPRMDistinguisher_mono_b2 {a n₀ : ℕ} {cfg : EncodingConfig a n₀}
    {𝓜 : CompModel} {T_bound : ℕ} {lb₁ lb₂ : ℝ} (hle : lb₁ ≤ lb₂)
    (h : ExistsPRMDistinguisher cfg 𝓜 T_bound lb₂) :
    ExistsPRMDistinguisher cfg 𝓜 T_bound lb₁ := by
  rcases h with ⟨c, hc, mVec, hm, D_prm, hAdm, hT, hadv⟩
  exact ⟨c, hc, mVec, hm, D_prm, hAdm, hT, hle.trans hadv⟩

private lemma existsDLPNDistinguisher_mono {n₀ n : ℕ} {hn₀ : 1 ≤ n₀}
    {𝓜 : CompModel} {T : ℕ} {γ eps : ℝ} (hγ0 : 0 ≤ γ) (hle : γ ≤ eps)
    (h : ExistsDLPNDistinguisher hn₀ n 𝓜 T eps) :
    ExistsDLPNDistinguisher hn₀ n 𝓜 T γ := by
  rcases h with ⟨D_lpn, hDadm, hT, h1, _⟩
  refine ⟨D_lpn, hDadm, hT, ?_, ?_⟩
  · have hgl_pos : 0 < glProb n₀ := lt_trans (by norm_num) (glProb_gt_0288 n₀).1
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle hgl_pos.le) (by positivity)
  · have hq : (1 / 4 : ℝ) ≤ glProb n₀ := (glProb_gt_quarter n₀).le
    have hrew : γ / (16 * ((n + 1 : ℕ) : ℝ)) =
        ((1 / 4 : ℝ) * γ) / (4 * ((n + 1 : ℕ) : ℝ)) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hγ0) (by positivity)

/-- **Remark 7.1 Single-Challenge Prediction Reduction for `SchemeLHE`, `SchemeFHE`, and `SchemeBoot`**
(`security.tex:12`, complementing `rem_brakerski` for `SchemeLevel`):
Any `𝓜`-admissible randomized predictor `P` predicting a uniform bit `b ← Unif(𝔽₂)` from
`(pk, evk, ct₀ ← Enc(pk, b))` with correlation `≥ 1/2 + γ/2` (`γ ≥ 0`) achieves IND-CPA
distinguishing advantage `≥ γ` and reduces via Theorem 7.4 (`thm_ind_cpa`) directly to:
1. (`SchemeLHE`) a `DPRMLPN` distinguisher of advantage `≥ γ / (4 (2 L + 1))` or a `DLPN` distinguisher;
2. (`SchemeFHE`) a `CircPRM1` distinguisher of advantage `≥ γ / 4` or a `DLPN` distinguisher;
3. (`SchemeBoot`) a `CircPRM2` distinguisher of advantage `≥ γ / 4` or a `DLPN` distinguisher. -/
theorem rem_brakerski_fhe :
    (∀ {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ) (𝓜 : CompModel)
      (P : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × LinearLeveledEvk a n₀ cfg L × Ct n₀ (2 ^ a))),
      𝓜.Admissible P →
      ∀ {γ : ℝ}, 0 ≤ γ →
      let view (b : F2) :=
        (linearLeveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      (1 / 2 : ℝ) + γ / 2 ≤
        ((FinDist.unifType F2).bind fun b =>
          (view b).map fun v => (b, v)).expect
          (fun bv => if bv.1 = 1 then P.acc bv.2 else 1 - P.acc bv.2) →
      γ ≤ FinDist.adv (view 1) (view 0) P.acc ∧
      (ExistsPRMDistinguisher cfg 𝓜 (P.time + indCpaSimOverhead cfg L)
        (γ / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
       ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (P.time + indCpaSimOverhead cfg L) γ)) ∧
    (∀ {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (𝓜 : CompModel)
      (P : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × Ct n₀ (2 ^ a))),
      𝓜.Admissible P →
      ∀ {γ : ℝ}, 0 ≤ γ →
      let view (b : F2) :=
        (cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      (1 / 2 : ℝ) + γ / 2 ≤
        ((FinDist.unifType F2).bind fun b =>
          (view b).map fun v => (b, v)).expect
          (fun bv => if bv.1 = 1 then P.acc bv.2 else 1 - P.acc bv.2) →
      γ ≤ FinDist.adv (view 1) (view 0) P.acc ∧
      ((∃ D_circ : FinDist.Distinguisher
          (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
           LevelEvk a n₀ cfg × LevelEvk a n₀ cfg),
        𝓜.Admissible D_circ ∧
        D_circ.time ≤ P.time + indCpaSimOverhead cfg 2 ∧
        γ / 4 ≤ FinDist.adv (CircPRMReal1 cfg) (CircPRMUnif1 cfg) D_circ.acc) ∨
       ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (P.time + indCpaSimOverhead cfg 2) γ)) ∧
    (∀ {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (𝓜 : CompModel)
      (P : FinDist.Distinguisher
        (PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × Ct n₀ (2 ^ a))),
      𝓜.Admissible P →
      ∀ {γ : ℝ}, 0 ≤ γ →
      let view (b : F2) :=
        (bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, evk, _sk⟩ =>
          (encDist hn₀ pk b).map fun ct => (pk, evk, ct)
      let L_tot := bootDepth a + 1
      (1 / 2 : ℝ) + γ / 2 ≤
        ((FinDist.unifType F2).bind fun b =>
          (view b).map fun v => (b, v)).expect
          (fun bv => if bv.1 = 1 then P.acc bv.2 else 1 - P.acc bv.2) →
      γ ≤ FinDist.adv (view 1) (view 0) P.acc ∧
      ((∃ D_circ : FinDist.Distinguisher
          (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
           (Fin L_tot → LevelEvk a n₀ cfg) ×
           (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))),
        𝓜.Admissible D_circ ∧
        D_circ.time ≤ P.time + indCpaSimOverhead cfg L_tot ∧
        γ / 4 ≤ FinDist.adv (CircPRMReal2 cfg) (CircPRMUnif2 cfg) D_circ.acc) ∨
       ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 (P.time + indCpaSimOverhead cfg L_tot) γ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n₀ hn₀ cfg L 𝓜 P hPadm γ hγ view hcorr
    rw [unif_bit_corr_eq_half_add_diff] at hcorr
    have hadv_ge : γ ≤ FinDist.adv (view 1) (view 0) P.acc :=
      (show γ ≤ (view 1).expect P.acc - (view 0).expect P.acc by linarith).trans (le_abs_self _)
    refine ⟨hadv_ge, ?_⟩
    rcases thm_ind_cpa_linear hn₀ cfg L 𝓜 P hPadm with hprm | hdlpn
    · left
      exact existsPRMDistinguisher_mono_b2
        (div_le_div_of_nonneg_right hadv_ge (by positivity)) hprm
    · right
      exact existsDLPNDistinguisher_mono hγ hadv_ge hdlpn
  · intro a n₀ hn₀ cfg 𝓜 P hPadm γ hγ view hcorr
    rw [unif_bit_corr_eq_half_add_diff] at hcorr
    have hadv_ge : γ ≤ FinDist.adv (view 1) (view 0) P.acc :=
      (show γ ≤ (view 1).expect P.acc - (view 0).expect P.acc by linarith).trans (le_abs_self _)
    refine ⟨hadv_ge, ?_⟩
    rcases thm_ind_cpa_cyclic_fhe hn₀ cfg 𝓜 P hPadm with ⟨Dc, hDc, hT, hc⟩ | hdlpn
    · left
      exact ⟨Dc, hDc, hT, (div_le_div_of_nonneg_right hadv_ge (by norm_num)).trans hc⟩
    · right
      exact existsDLPNDistinguisher_mono hγ hadv_ge hdlpn
  · intro a n₀ hn₀ cfg 𝓜 P hPadm γ hγ view L_tot hcorr
    rw [unif_bit_corr_eq_half_add_diff] at hcorr
    have hadv_ge : γ ≤ FinDist.adv (view 1) (view 0) P.acc :=
      (show γ ≤ (view 1).expect P.acc - (view 0).expect P.acc by linarith).trans (le_abs_self _)
    refine ⟨hadv_ge, ?_⟩
    rcases thm_ind_cpa_boot_fhe hn₀ cfg 𝓜 P hPadm with ⟨Dc, hDc, hT, hc⟩ | hdlpn
    · left
      exact ⟨Dc, hDc, hT, (div_le_div_of_nonneg_right hadv_ge (by norm_num)).trans hc⟩
    · right
      exact existsDLPNDistinguisher_mono hγ hadv_ge hdlpn


end RMCompactHE
