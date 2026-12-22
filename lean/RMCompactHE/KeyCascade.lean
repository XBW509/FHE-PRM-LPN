/-
  RMCompactHE/KeyCascade.lean
  Section 7.2 (Proposition 7.5, `prop_key_cascade`, `prop:key-cascade`):
  - Item 1 (Restriction to zero ciphertext): Setting `x_ct = 0` makes
    `F^{in}_{S_in, j}(0, ρ) = F^{ref}_{S_in, j}(0, ρ) = F^{xor}_{S_in, j}(0, ρ) = 0` and
    `F^{nand}_{S_mid, j}(0, ρ) = 1` under both binary Vandermonde and two-block one-hot index
    encodings, so restricting `(Coeff(U_op), Coeff(P_op + 1{op = nand} 1_n))` to monomials
    supported on the `r_op` randomness variables produces a single-table real sample of
    `DPRMLPNReal n n (fun _ : Fin 1 => r_op) dStar h_mask L_sum` when `S_out ← Unif(𝔽₂^{n × n})`
    and `n` single-table `SPRMLPN` instances for any fixed `S_out`.
  - Item 2 (Input-key recovery): Given `K_ref : S_in → S_out` and one column `s_{out, j₀}` of
    `S_out`, sparse ANF evaluation (`sparseEvalRM`) and majority voting over `q_rec ≤ 2^{d* + 1} - 1`
    distinct weight-bounded queries routing `h_maj` sampled positions to `i₀` at `u = 1_{i}, v = 0`
    recovers all of `S_in ∈ 𝔽₂^{n × n}` with failure probability
    `≤ n² · exp(-2 (1/2 - p)² q_rec)`, making at most `4 n^{h_maj + 2} (n + 1) q_rec` coefficient
    reads under binary index encoding and at most `2^{2(h_maj + 1) + 1} n² (n + 1) q_rec`
    coefficient reads under two-block index encoding.
-/
import RMCompactHE.Security

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## Local `FinDist` Monad Combinators -/

private lemma prob_pure_kc {α : Type*} (a : α) (P : α → Prop) :
    (FinDist.pure a).prob P = @ite ℝ (P a) (Classical.propDecidable _) 1 0 := by
  unfold FinDist.prob
  rw [FinDist.expect_pure]

private lemma finDist_pure_bind_kc {α β : Type*} (a : α) (f : α → FinDist β) :
    (FinDist.pure a).bind f = f a := by
  ext b
  rw [FinDist.pmf_bind, FinDist.expect_pure]

private lemma finDist_map_eq_bind_pure_kc {α β : Type*} (d : FinDist α) (g : α → β) :
    d.map g = d.bind (fun a => FinDist.pure (g a)) := by
  ext b
  rw [FinDist.pmf_bind, ← FinDist.prob_eq_pmf, FinDist.prob_map]
  unfold FinDist.prob
  refine FinDist.expect_congr d fun a _ => ?_
  rw [← FinDist.prob_eq_pmf, prob_pure_kc]

private lemma finDist_map_comp_kc {X Y Z : Type*} (d : FinDist X) (f : X → Y) (g : Y → Z) :
    d.map (g ∘ f) = (d.map f).map g := by
  ext z
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_map, FinDist.prob_map]
  rfl

private lemma finDist_bind_assoc_kc {α β γ : Type*} (d : FinDist α) (f : α → FinDist β)
    (g : β → FinDist γ) :
    (d.bind f).bind g = d.bind (fun a => (f a).bind g) := by
  ext c
  simp only [FinDist.pmf_bind, FinDist.expect_bind]

private lemma finDist_bind_map_kc {α β γ : Type*} (d : FinDist α) (f : α → FinDist β)
    (g : β → γ) :
    (d.bind f).map g = d.bind (fun a => (f a).map g) := by
  ext c
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
    FinDist.prob_bind, FinDist.prob_bind]
  refine FinDist.expect_congr d fun a _ => ?_
  rw [FinDist.prob_map]

private lemma map_piFintype_eval {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (d : FinDist α) (j₀ : ι) :
    ((FinDist.piFintype fun _ : ι => d).map (fun f : ι → α => f j₀)) = d := by
  ext a₀
  rw [FinDist.pmf_map_fintype]
  let eSplit : ((Finset.univ.erase j₀ → α) × α) ≃ (ι → α) :=
    { toFun := fun ⟨rest, ej⟩ k =>
        if h : k = j₀ then ej else rest ⟨k, Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩⟩
      invFun := fun f => (fun k => f k.1, f j₀)
      left_inv := fun ⟨rest, ej⟩ => by
        refine Prod.ext ?_ (by simp)
        ext ⟨k, hk⟩
        have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        dsimp only; rw [dif_neg hne]
      right_inv := fun f => by
        ext k; dsimp only
        by_cases hk : k = j₀
        · subst hk; simp
        · rw [dif_neg hk] }
  have hfilt :
      Finset.univ.filter (fun f : ι → α => f j₀ = a₀) =
      (Finset.univ : Finset (Finset.univ.erase j₀ → α)).image
        (fun rest => eSplit (rest, a₀)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hEq => ⟨fun k => f k.1, by rw [← hEq]; exact eSplit.apply_symm_apply f⟩,
           fun ⟨rest, h⟩ => by subst h; dsimp [eSplit]; simp⟩
  rw [hfilt, Finset.sum_image (fun r₁ _ r₂ _ h =>
    congrArg Prod.fst (eSplit.injective h))]
  have hpmf_split : ∀ rest : Finset.univ.erase j₀ → α,
      (FinDist.piFintype fun _ : ι => d).pmf (eSplit (rest, a₀)) =
      d.pmf a₀ * (FinDist.piFintype fun _ : Finset.univ.erase j₀ => d).pmf rest := by
    intro rest
    rw [FinDist.pmf_piFintype, FinDist.pmf_piFintype,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    congr 1
    · dsimp [eSplit]; simp
    · rw [← Finset.prod_attach (Finset.univ.erase j₀)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hne : k.1 ≠ j₀ := (Finset.mem_erase.mp k.2).1
      have hev_ne : eSplit (rest, a₀) k.1 = rest k := dif_neg hne
      exact congrArg d.pmf hev_ne
  simp_rw [hpmf_split, ← Finset.mul_sum, FinDist.sum_fintype, mul_one]

/-! ## Section 7.2e: Item 1 — Zero-Ciphertext Restriction of Gate Polynomials and Key-Switching Keys -/

/-- Embedding of the `r_op` randomness variable indices into `m_ct + r_op`. -/
def zeroCtRandEmb (m_ct r_op : ℕ) : Fin r_op ↪ Fin (m_ct + r_op) :=
  ⟨Fin.natAdd m_ct, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp]
lemma zeroCtRandEmb_apply (m_ct r_op : ℕ) (k : Fin r_op) :
    zeroCtRandEmb m_ct r_op k = Fin.natAdd m_ct k := rfl

/-- Map a degree-`≤ D` randomness monomial `I ⊆ Fin r_op` to `Fin (m_ct + r_op)`. -/
def mapZeroCtMonom (D m_ct r_op : ℕ)
    (I : {I : Finset (Fin r_op) // I.card ≤ D}) :
    {J : Finset (Fin (m_ct + r_op)) // J.card ≤ D} :=
  ⟨I.1.map (zeroCtRandEmb m_ct r_op), by simpa using I.2⟩

/-- Restrict a key-switching key `K_op` on `m_ct + r_op` variables (after shifting `P_op` by
`b_zero • 1_n`, i.e., flipping the constant-term row `I = ∅` by `b_zero`) to the `M(D, r_op)`
monomials supported on the `r_op` randomness variables (`Proposition 7.5(1)`). -/
def restrictZeroCtKeySwitch {D m_ct r_op n : ℕ} (b_zero : F2)
    (K_op : KeySwitchKey D (m_ct + r_op) n) :
    ∀ _ : Fin 1, CoeffMat D r_op n × CoeffMat D r_op n :=
  fun _ =>
    (fun I j => K_op.1 (mapZeroCtMonom D m_ct r_op I) j,
     fun I j => K_op.2 (mapZeroCtMonom D m_ct r_op I) j + if I.1 = ∅ then b_zero else 0)

/-- Extract column `j` from `restrictZeroCtKeySwitch` as a single-table `SPRMLPN` sample. -/
def restrictZeroCtCol {D m_ct r_op n : ℕ} (b_zero : F2)
    (K_op : KeySwitchKey D (m_ct + r_op) n) (j : Fin n) :
    ∀ _ : Fin 1, CoeffMat D r_op n × ({I : Finset (Fin r_op) // I.card ≤ D} → F2) :=
  fun _ =>
    (fun I i => K_op.1 (mapZeroCtMonom D m_ct r_op I) i,
     fun I => K_op.2 (mapZeroCtMonom D m_ct r_op I) j + if I.1 = ∅ then b_zero else 0)

/-- Evaluating `restrictPoly (zeroCtRandEmb m_ct r_op) P` at `ρ` agrees with evaluating `P`
at `(0_{m_ct}, ρ) = Fin.append 0 ρ`. -/
lemma eval_restrictPoly_zeroCt (m_ct r_op : ℕ) (P : BoolPoly (m_ct + r_op))
    (ρ : Fin r_op → F2) :
    (restrictPoly (zeroCtRandEmb m_ct r_op) P).eval ρ =
      P.eval (Fin.append (0 : Fin m_ct → F2) ρ) := by
  unfold BoolPoly.eval restrictPoly
  dsimp only
  let img := (Finset.univ : Finset (Finset (Fin r_op))).image
    (fun I => I.map (zeroCtRandEmb m_ct r_op))
  symm
  rw [← Finset.sum_subset (s₁ := img) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun I₁ _ I₂ _ h => Finset.map_injective (zeroCtRandEmb m_ct r_op) h)]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [Fin.append_right]
  · intro J _ hnot
    have hex_ct : ∃ idx ∈ J, idx.1 < m_ct := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [Finset.mem_image]
      let I : Finset (Fin r_op) := Finset.univ.filter
        (fun k : Fin r_op => Fin.natAdd m_ct k ∈ J)
      refine ⟨I, Finset.mem_univ I, ?_⟩
      ext idx
      simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        zeroCtRandEmb_apply]
      refine ⟨fun ⟨k, hk, hEq⟩ => hEq ▸ hk, fun hJ => ?_⟩
      have hge := hall idx hJ
      refine ⟨⟨idx.1 - m_ct, by omega⟩, ?_, ?_⟩
      · convert hJ; ext; simp; omega
      · ext; simp; omega
    obtain ⟨idx, hidxJ, hlt⟩ := hex_ct
    have h0 : Fin.append (0 : Fin m_ct → F2) ρ idx = 0 := by
      have hcast : idx = Fin.castAdd r_op ⟨idx.1, hlt⟩ := Fin.ext rfl
      rw [hcast, Fin.append_left]; rfl
    rw [Finset.prod_eq_zero hidxJ h0, mul_zero]

/-- `restrictZeroCtRM` restricts `RM D (m_ct + r_op)` onto `RM D r_op` as an `AddMonoidHom`. -/
def restrictZeroCtRM (D m_ct r_op : ℕ) : RM D (m_ct + r_op) →+ RM D r_op where
  toFun Q := ⟨restrictPoly (zeroCtRandEmb m_ct r_op) Q.1,
              isDegLe_restrictPoly (zeroCtRandEmb m_ct r_op) Q.2⟩
  map_zero' := by
    apply Subtype.ext; apply BoolPoly.eval_injective; ext ρ
    rw [eval_restrictPoly_zeroCt]; simp
  map_add' Q₁ Q₂ := by
    apply Subtype.ext; apply BoolPoly.eval_injective; ext ρ
    change (restrictPoly _ (Q₁.1 + Q₂.1)).eval ρ =
      (restrictPoly _ Q₁.1 + restrictPoly _ Q₂.1).eval ρ
    rw [BoolPoly.eval_add, eval_restrictPoly_zeroCt, eval_restrictPoly_zeroCt,
      eval_restrictPoly_zeroCt, BoolPoly.eval_add]

lemma restrictZeroCtRM_surjective (D m_ct r_op : ℕ) :
    Function.Surjective (restrictZeroCtRM D m_ct r_op) := by
  intro Q
  refine ⟨⟨pullbackPoly (zeroCtRandEmb m_ct r_op) Q.1,
           isDegLe_pullbackPoly (zeroCtRandEmb m_ct r_op) Q.2⟩, ?_⟩
  apply Subtype.ext; apply BoolPoly.eval_injective; ext ρ
  change (restrictPoly (zeroCtRandEmb m_ct r_op)
    (pullbackPoly (zeroCtRandEmb m_ct r_op) Q.1)).eval ρ = Q.1.eval ρ
  rw [eval_restrictPoly_zeroCt, eval_pullbackPoly]
  congr 1; ext k; simp [Fin.append_right]

lemma map_restrictZeroCtRM_unifType (D m_ct r_op : ℕ) :
    (FinDist.unifType (RM D (m_ct + r_op))).map (restrictZeroCtRM D m_ct r_op) =
      FinDist.unifType (RM D r_op) :=
  FinDist.map_surjective_addHom_unifType (restrictZeroCtRM D m_ct r_op)
    (restrictZeroCtRM_surjective D m_ct r_op)

lemma map_restrictZeroCtRM_erm (dStar m_ct r_op h_mask L_sum : ℕ) :
    (ERM dStar (m_ct + r_op) h_mask L_sum).map
      (restrictZeroCtRM (h_mask * dStar) m_ct r_op) =
    ERM dStar r_op h_mask L_sum := by
  unfold ERM
  let homAll : (Fin L_sum × Fin h_mask → RM dStar (m_ct + r_op)) →+
      (Fin L_sum × Fin h_mask → RM dStar r_op) :=
    { toFun := fun Q p => restrictZeroCtRM dStar m_ct r_op (Q p)
      map_zero' := by funext p; exact map_zero (restrictZeroCtRM dStar m_ct r_op)
      map_add' := fun Q₁ Q₂ => by funext p; exact map_add (restrictZeroCtRM dStar m_ct r_op) _ _ }
  have hsurjAll : Function.Surjective homAll := by
    intro target
    refine ⟨fun p => Classical.choose (restrictZeroCtRM_surjective dStar m_ct r_op (target p)), ?_⟩
    funext p
    exact Classical.choose_spec (restrictZeroCtRM_surjective dStar m_ct r_op (target p))
  have hcomm : ∀ Q : Fin L_sum × Fin h_mask → RM dStar (m_ct + r_op),
      restrictZeroCtRM (h_mask * dStar) m_ct r_op (ermPolyFromFactors Q) =
      ermPolyFromFactors (homAll Q) := by
    intro Q
    apply Subtype.ext; apply BoolPoly.eval_injective; ext ρ
    change (restrictPoly (zeroCtRandEmb m_ct r_op) (ermPolyFromFactors Q).1).eval ρ =
      (ermPolyFromFactors (homAll Q)).1.eval ρ
    rw [eval_restrictPoly_zeroCt]
    unfold ermPolyFromFactors
    simp only [BoolPoly.eval_finset_sum, BoolPoly.eval_finset_prod]
    refine Finset.sum_congr rfl fun ν _ => Finset.prod_congr rfl fun τ _ => ?_
    exact (eval_restrictPoly_zeroCt m_ct r_op (Q (ν, τ)).1 ρ).symm
  rw [← finDist_map_comp_kc]
  have hfn : (restrictZeroCtRM (h_mask * dStar) m_ct r_op ∘ ermPolyFromFactors) =
      (ermPolyFromFactors ∘ homAll) := funext hcomm
  rw [hfn, finDist_map_comp_kc,
    FinDist.map_surjective_addHom_unifType homAll hsurjAll]

/-- At `x_ct = 0`, all six gate polynomials (`refreshGatePoly`, `xorGatePoly`, `nandGatePoly`,
`twoBlockRefreshPoly`, `twoBlockXorPoly`, `twoBlockNandPoly`) evaluate identically to
`1{op = nand}` across all `ρ ∈ 𝔽₂^{r_op}` (`Proposition 7.5(1)`, `security.tex`). -/
lemma gatePoly_eval_zeroCt {a : ℕ} {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2)) :
    (∀ {n_in ℓ k h_maj : ℕ}, 1 ≤ h_maj →
      ∀ (S_in : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (ℓ * (k * a)) → F2),
        (refreshGatePoly h_maj phi theta idxEquiv S_in j).eval
          (Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ) = 0) ∧
    (∀ {ℓ k h_maj : ℕ}, 1 ≤ h_maj →
      ∀ (S_in : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (ℓ * (k * a)) → F2),
        (xorGatePoly h_maj phi theta idxEquiv S_in j).eval
          (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 0) ∧
    (∀ {ℓ' k' h' : ℕ}, 1 ≤ h' →
      ∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (ℓ' * (k' * a)) → F2),
        (nandGatePoly h' phi theta idxEquiv S_mid j).eval
          (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 1) ∧
    (∀ {n_in ℓ_op h_maj : ℕ}, 1 ≤ h_maj →
      ∀ (S_in : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (twoBlockRandLen ℓ_op a) → F2),
        (twoBlockRefreshPoly h_maj S_in j).eval
          (Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ) = 0) ∧
    (∀ {ℓ_op h_maj : ℕ}, 1 ≤ h_maj →
      ∀ (S_in : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (twoBlockRandLen ℓ_op a) → F2),
        (twoBlockXorPoly h_maj S_in j).eval
          (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 0) ∧
    (∀ {ℓ' h' : ℕ}, 1 ≤ h' →
      ∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (twoBlockRandLen ℓ' a) → F2),
        (twoBlockNandPoly h' S_mid j).eval
          (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 1) := by
  have hphase0 : ∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (i : Fin (2 ^ a)),
      (phaseCoordPoly S i).eval (0 : Fin (n_in + 2 ^ a) → F2) = 0 := by
    intro n_in S i
    unfold phaseCoordPoly
    simp [BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_finset_sum, BoolPoly.eval_smul]
  have href0 : ∀ {n_in ℓ k h_maj : ℕ}, 1 ≤ h_maj →
      ∀ (S_in : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (ℓ * (k * a)) → F2),
        (refreshGatePoly h_maj phi theta idxEquiv S_in j).eval
          (Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ) = 0 := by
    intro n_in ℓ k h_maj hpos S_in j ρ
    unfold refreshGatePoly
    rw [BoolPoly.eval_finset_sum]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hcard : A.card = h_maj := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨t₀, ht₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    rw [BoolPoly.eval_finset_prod]
    refine Finset.prod_eq_zero ht₀ ?_
    unfold sampledZPoly
    rw [BoolPoly.eval_finset_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [BoolPoly.eval_mul, eval_pullbackPoly]
    have hct0 : (fun r : Fin (n_in + 2 ^ a) =>
        Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ (refCtEmb n_in (2 ^ a) (ℓ * (k * a)) r)) = 0 := by
      ext r; simp [Fin.append_left]
    rw [hct0, hphase0, zero_mul]
  have href2_0 : ∀ {n_in ℓ_op h_maj : ℕ}, 1 ≤ h_maj →
      ∀ (S_in : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ρ : Fin (twoBlockRandLen ℓ_op a) → F2),
        (twoBlockRefreshPoly h_maj S_in j).eval
          (Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ) = 0 := by
    intro n_in ℓ_op h_maj hpos S_in j ρ
    unfold twoBlockRefreshPoly
    rw [BoolPoly.eval_finset_sum]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hcard : A.card = h_maj := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨t₀, ht₀⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
    rw [BoolPoly.eval_finset_prod]
    refine Finset.prod_eq_zero ht₀ ?_
    unfold twoBlockZPoly
    rw [BoolPoly.eval_finset_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [BoolPoly.eval_mul, eval_pullbackPoly]
    have hct0 : (fun r : Fin (n_in + 2 ^ a) =>
        Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ
          (refCtEmb n_in (2 ^ a) (twoBlockRandLen ℓ_op a) r)) = 0 := by
      ext r; simp [Fin.append_left]
    rw [hct0, hphase0, zero_mul]
  have hpull1 : ∀ {r_len : ℕ} (ρ : Fin r_len → F2),
      (fun k : Fin (2 ^ a + 2 ^ a + r_len) =>
        Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ
          (xorFirstRefEmb (2 ^ a) r_len k)) =
      Fin.append (0 : Fin (2 ^ a + 2 ^ a) → F2) ρ := by
    intro r_len ρ; ext k
    refine Fin.addCases (fun k₁ => ?_) (fun t => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  have hpull2 : ∀ {r_len : ℕ} (ρ : Fin r_len → F2),
      (fun k : Fin (2 ^ a + 2 ^ a + r_len) =>
        Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ
          (xorSecondRefEmb (2 ^ a) r_len k)) =
      Fin.append (0 : Fin (2 ^ a + 2 ^ a) → F2) ρ := by
    intro r_len ρ; ext k
    refine Fin.addCases (fun k₁ => ?_) (fun t => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  refine ⟨href0, ?_, ?_, href2_0, ?_, ?_⟩
  · intro ℓ k h_maj hpos S_in j ρ
    unfold xorGatePoly
    rw [BoolPoly.eval_add, eval_pullbackPoly, eval_pullbackPoly, hpull1, hpull2,
      href0 hpos, add_zero]
  · intro ℓ' k' h' hpos S_mid j ρ
    unfold nandGatePoly
    rw [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_mul,
      eval_pullbackPoly, eval_pullbackPoly, hpull1, hpull2,
      href0 hpos, mul_zero, add_zero]
  · intro ℓ_op h_maj hpos S_in j ρ
    unfold twoBlockXorPoly
    rw [BoolPoly.eval_add, eval_pullbackPoly, eval_pullbackPoly, hpull1, hpull2,
      href2_0 hpos, add_zero]
  · intro ℓ' h' hpos S_mid j ρ
    unfold twoBlockNandPoly
    rw [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_mul,
      eval_pullbackPoly, eval_pullbackPoly, hpull1, hpull2,
      href2_0 hpos, mul_zero, add_zero]

/-- Distributional core of **Proposition 7.5(1)**: whenever `F_op` satisfies
`F_op(0, ρ) ≡ b_zero` across all `j ∈ [n]` and `ρ ∈ 𝔽₂^{r_op}`, restricting
`K_op ← sampleKeySwitchKey S_out F_op` via `restrictZeroCtKeySwitch b_zero` yields:
1. `sampleKeySwitchKey S_out 0` on `r_op` variables (and `SPRMLPN` on each column `j ∈ [n]`)
   for every fixed `S_out ∈ 𝔽₂^{n × n}`;
2. `DPRMLPNReal n n (fun _ : Fin 1 => r_op) dStar h_mask L_sum` when `S_out ← Unif(𝔽₂^{n × n})`. -/
theorem restrictZeroCt_keySwitch_dist {dStar m_ct r_op h_mask L_sum n : ℕ}
    (b_zero : F2)
    (F_op : Fin n → RM (h_mask * dStar) (m_ct + r_op))
    (hF0 : ∀ (j : Fin n) (ρ : Fin r_op → F2),
      (F_op j).1.eval (Fin.append (0 : Fin m_ct → F2) ρ) = b_zero) :
    (∀ S_out : Matrix (Fin n) (Fin n) F2,
      ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_op).map
        (restrictZeroCtKeySwitch b_zero)) =
        (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
          S_out (fun _ : Fin n => (0 : RM (h_mask * dStar) r_op))).map
          (fun K _ => K) ∧
      ∀ j : Fin n,
        ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_op).map
          (fun K => restrictZeroCtCol b_zero K j)) =
        SPRMLPN n (fun _ : Fin 1 => r_op) dStar h_mask L_sum (fun i => S_out i j)) ∧
    (((FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_out =>
      sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_op).map
      (restrictZeroCtKeySwitch b_zero)) =
    DPRMLPNReal n n (fun _ : Fin 1 => r_op) dStar h_mask L_sum := by
  let D := h_mask * dStar
  have hF_coeff : ∀ (j : Fin n) (I : Finset (Fin r_op)),
      (F_op j).1.coeff (I.map (zeroCtRandEmb m_ct r_op)) +
        (if I = ∅ then b_zero else 0) = 0 := by
    intro j I
    have hpoly : restrictPoly (zeroCtRandEmb m_ct r_op) (F_op j).1 =
        b_zero • (1 : BoolPoly r_op) := by
      apply BoolPoly.eval_injective; ext ρ
      simp [eval_restrictPoly_zeroCt, hF0 j ρ]
    have hc := congrArg (fun P : BoolPoly r_op => P.coeff I) hpoly
    change (F_op j).1.coeff (I.map (zeroCtRandEmb m_ct r_op)) =
      b_zero * ((1 : BoolPoly r_op).coeff I) at hc
    have h1_coeff : (1 : BoolPoly r_op).coeff I = if I = ∅ then 1 else 0 := rfl
    rw [hc, h1_coeff]
    by_cases hI : I = ∅ <;> simp [hI, f2_add_self]
  have hfixed : ∀ S_out : Matrix (Fin n) (Fin n) F2,
      ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_op).map
        (restrictZeroCtKeySwitch b_zero)) =
        (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
          S_out (fun _ : Fin n => (0 : RM D r_op))).map (fun K _ => K) := by
    intro S_out
    unfold sampleKeySwitchKey
    have hU_push :
        FinDist.unifType (Fin n → RM D r_op) =
          (FinDist.unifType (Fin n → RM D (m_ct + r_op))).map
            (fun U i => restrictZeroCtRM D m_ct r_op (U i)) := by
      rw [← FinDist.piFintype_unifType, ← FinDist.piFintype_unifType,
        ← map_restrictZeroCtRM_unifType D m_ct r_op, piFintype_map]
    have hE_push :
        (FinDist.piFintype fun _ : Fin n => ERM dStar r_op h_mask L_sum) =
          (FinDist.piFintype fun _ : Fin n => ERM dStar (m_ct + r_op) h_mask L_sum).map
            (fun E j => restrictZeroCtRM D m_ct r_op (E j)) := by
      rw [← map_restrictZeroCtRM_erm dStar m_ct r_op h_mask L_sum, piFintype_map]
    conv_rhs => rw [hU_push, hE_push]
    simp only [finDist_map_eq_bind_pure_kc, finDist_bind_assoc_kc, finDist_pure_bind_kc]
    refine congrArg (FinDist.bind _) (funext fun U_op => ?_)
    refine congrArg (FinDist.bind _) (funext fun E_op => ?_)
    congr 1
    funext _
    unfold restrictZeroCtKeySwitch makeKeySwitchKey
    refine Prod.ext rfl ?_
    ext I j
    dsimp only [coeffMatrix, restrictZeroCtRM, restrictPoly, mapZeroCtMonom]
    simp only [Matrix.add_apply, Matrix.mul_apply]
    change (((∑ i : Fin n, (U_op i).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op)) * S_out i j) +
        (F_op j).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op)) +
        (E_op j).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op))) +
        (if I.1 = ∅ then b_zero else 0)) =
      (∑ i : Fin n, (U_op i).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op)) * S_out i j) +
        (0 : RM D r_op).1.coeff I.1 +
        (E_op j).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op))
    have h0c : (0 : RM D r_op).1.coeff I.1 = 0 := rfl
    rw [h0c, add_zero]
    set sU := ∑ i : Fin n, (U_op i).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op)) * S_out i j
    set cF := (F_op j).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op))
    set cE := (E_op j).1.coeff (I.1.map (zeroCtRandEmb m_ct r_op))
    set cB := if I.1 = ∅ then b_zero else 0
    calc
      (sU + cF + cE) + cB = sU + (cF + cB) + cE := by ring
      _ = sU + cE := by rw [hF_coeff j I.1, add_zero]
  refine ⟨fun S_out => ⟨hfixed S_out, fun j => ?_⟩, ?_⟩
  · have hcol_proj :
        (fun K : KeySwitchKey D (m_ct + r_op) n => restrictZeroCtCol b_zero K j) =
        (fun K : ∀ _ : Fin 1, CoeffMat D r_op n × CoeffMat D r_op n =>
          fun ι : Fin 1 => ((K ι).1, fun I => (K ι).2 I j)) ∘
        restrictZeroCtKeySwitch b_zero := by
      funext K _
      rfl
    rw [hcol_proj, finDist_map_comp_kc, hfixed S_out, ← finDist_map_comp_kc]
    unfold SPRMLPN sampleKeySwitchKey
    have hpi1 : ∀ {α : Type} [Fintype α] [DecidableEq α] (d : FinDist α),
        (FinDist.piFintype fun _ : Fin 1 => d) = d.map (fun x _ => x) := by
      intro α _ _ d
      ext f
      rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
      have hf : Finset.univ.filter (fun x : α => (fun _ : Fin 1 => x) = f) = {f 0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => congrFun h 0,
               fun h => by subst h; funext ι; rw [Subsingleton.elim ι 0]⟩
      rw [hf, Finset.sum_singleton, Fin.prod_univ_one]
    have hprojE := map_piFintype_eval (ERM dStar r_op h_mask L_sum) j
    let dColRhs : FinDist (CoeffMat D r_op n × ({I : Finset (Fin r_op) // I.card ≤ D} → F2)) :=
      (FinDist.unifType (Fin n → RM D r_op)).bind fun U =>
        (ERM dStar r_op h_mask L_sum).map fun E =>
          (coeffMatrix U, fun I => (coeffMatrix U).mulVec (fun i => S_out i j) I + E.1.coeff I.1)
    refine Eq.trans ?_ (hpi1 dColRhs).symm
    dsimp only [dColRhs]
    have hE_sub :
        (FinDist.unifType (Fin n → RM D r_op)).bind
          (fun U => (ERM dStar r_op h_mask L_sum).map fun E =>
            (coeffMatrix U, fun I => (coeffMatrix U).mulVec (fun i => S_out i j) I + E.1.coeff I.1)) =
        (FinDist.unifType (Fin n → RM D r_op)).bind
          (fun U => ((FinDist.piFintype fun _ : Fin n => ERM dStar r_op h_mask L_sum).map
            (fun f => f j)).map fun E =>
            (coeffMatrix U, fun I => (coeffMatrix U).mulVec (fun i => S_out i j) I + E.1.coeff I.1)) :=
      congrArg (FinDist.bind _) (funext fun U =>
        congrArg (fun (dE : FinDist (RM D r_op)) =>
          dE.map (fun E =>
            (coeffMatrix U, fun I => (coeffMatrix U).mulVec (fun i => S_out i j) I + E.1.coeff I.1)))
          hprojE.symm)
    refine Eq.trans ?_ (congrArg (fun d0 => d0.map (fun x _ => x)) hE_sub).symm
    simp only [finDist_map_eq_bind_pure_kc, finDist_bind_assoc_kc, finDist_pure_bind_kc]
    refine congrArg (FinDist.bind _) (funext fun U_op => ?_)
    refine congrArg (FinDist.bind _) (funext fun E_op => ?_)
    congr 1
    funext _
    refine Prod.ext rfl ?_
    ext I
    dsimp only [Function.comp_apply, makeKeySwitchKey]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    change (∑ x, coeffMatrix U_op I x * S_out x j) + 0 + (E_op j).1.coeff I.1 =
      (∑ x, coeffMatrix U_op I x * S_out x j) + (E_op j).1.coeff I.1
    rw [add_zero]
  · rw [dprmlpn_eq_avg_keySwitch_zero, finDist_bind_map_kc]
    have hpi1_sample : ∀ S_out : Matrix (Fin n) (Fin n) F2,
        (FinDist.piFintype fun _ : Fin 1 =>
          sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
            S_out (fun _ : Fin n => (0 : RM D r_op))) =
        (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum)
          S_out (fun _ : Fin n => (0 : RM D r_op))).map (fun K _ => K) := by
      intro S_out
      ext f
      rw [FinDist.pmf_piFintype, FinDist.pmf_map_fintype]
      have hf : Finset.univ.filter
          (fun K : KeySwitchKey D r_op n => (fun _ : Fin 1 => K) = f) = {f 0} := by
        ext K
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => congrFun h 0,
               fun h => by subst h; funext ι; rw [Subsingleton.elim ι 0]⟩
      rw [hf, Finset.sum_singleton, Fin.prod_univ_one]
    refine congrArg (FinDist.bind _) (funext fun S_out => ?_)
    rw [hfixed S_out, hpi1_sample S_out]

/-! ## Section 7.2e: Item 2 — Sparse ANF Evaluation and Input-Key Recovery (`Proposition 7.5(2)`) -/

/-- Support `Finset` `{k ∈ Fin m | x k ≠ 0}` of a vector `x ∈ 𝔽₂^m`, of cardinality `wt x`. -/
def activeCoords {m : ℕ} (x : Fin m → F2) : Finset (Fin m) :=
  Finset.univ.filter (fun k => x k ≠ 0)

lemma card_activeCoords {m : ℕ} (x : Fin m → F2) :
    (activeCoords x).card = wt x := rfl

/-- Sparse ANF evaluation of a degree-`≤ DStar` coefficient column `col` at `x ∈ 𝔽₂^m`:
inspects ONLY subsets `I ⊆ activeCoords x` (at most `2^{wt(x)}` subsets per column). -/
def sparseEvalRM {DStar m : ℕ}
    (col : {I : Finset (Fin m) // I.card ≤ DStar} → F2)
    (x : Fin m → F2) : F2 :=
  ∑ I ∈ (activeCoords x).powerset,
    if hI : I.card ≤ DStar then col ⟨I, hI⟩ else 0

lemma sparseEvalRM_numSubsets {m : ℕ} (x : Fin m → F2) :
    (activeCoords x).powerset.card = 2 ^ wt x := by
  rw [Finset.card_powerset, card_activeCoords]

/-- `sparseEvalRM` agrees identically with full polynomial evaluation `((rmCoeffEquiv).symm col).eval x`. -/
lemma sparseEvalRM_eq_eval {DStar m : ℕ}
    (col : {I : Finset (Fin m) // I.card ≤ DStar} → F2)
    (x : Fin m → F2) :
    sparseEvalRM col x = ((rmCoeffEquiv DStar m).symm col).1.eval x := by
  let Q := (rmCoeffEquiv DStar m).symm col
  have hQ_coeff : ∀ (I : Finset (Fin m)) (hI : I.card ≤ DStar),
      Q.1.coeff I = col ⟨I, hI⟩ := by
    intro I hI
    change (rmCoeffEquiv DStar m Q) ⟨I, hI⟩ = col ⟨I, hI⟩
    exact congrFun ((rmCoeffEquiv DStar m).apply_symm_apply col) ⟨I, hI⟩
  unfold sparseEvalRM BoolPoly.eval
  symm
  rw [← Finset.sum_subset (s₁ := (activeCoords x).powerset) (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun I hI => ?_
    have hsub : I ⊆ activeCoords x := Finset.mem_powerset.mp hI
    have hprod1 : (∏ k ∈ I, x k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hne : x k ≠ 0 := (Finset.mem_filter.mp (hsub hk)).2
      rcases f2_eq_zero_or_one (x k) with h0 | h1
      · exact (hne h0).elim
      · exact h1
    rw [hprod1, mul_one]
    by_cases hle : I.card ≤ DStar
    · rw [dif_pos hle]; exact hQ_coeff I hle
    · rw [dif_neg hle]; exact Q.2 I (Nat.lt_of_not_le hle)
  · intro I _ hnot
    rw [Finset.mem_powerset, Finset.not_subset] at hnot
    obtain ⟨k, hkI, hknot⟩ := hnot
    have hxk0 : x k = 0 := by
      by_contra hne
      exact hknot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    rw [Finset.prod_eq_zero hkI hxk0, mul_zero]

/-- Recover entry `(i, i₀)` of `S_in ∈ 𝔽₂^{n × n}` from `K_ref : S_in → S_out` and column `j₀`
of `S_out` (`s_out_j0 = fun r => S_out r j₀`) by sparse ANF evaluation and majority vote across
`q_rec` queries `pts i i₀` (`Proposition 7.5(2)`). -/
def recoverInputKeyEntry {DStar m_ref n q_rec : ℕ}
    (K_ref : KeySwitchKey DStar m_ref n)
    (j₀ : Fin n) (s_out_j0 : Fin n → F2)
    (pts : Fin n → Fin n → Fin q_rec → (Fin m_ref → F2))
    (i i₀ : Fin n) : F2 :=
  majBool fun v : Fin q_rec =>
    sparseEvalRM (fun I => K_ref.2 I j₀) (pts i i₀ v) +
      ∑ r : Fin n, s_out_j0 r * sparseEvalRM (fun I => K_ref.1 I r) (pts i i₀ v)

/-- Recover the entire matrix `S_in ∈ 𝔽₂^{n × n}` (`Proposition 7.5(2)`). -/
def recoverInputKey {DStar m_ref n q_rec : ℕ}
    (K_ref : KeySwitchKey DStar m_ref n)
    (j₀ : Fin n) (s_out_j0 : Fin n → F2)
    (pts : Fin n → Fin n → Fin q_rec → (Fin m_ref → F2)) :
    Matrix (Fin n) (Fin n) F2 :=
  Matrix.of (recoverInputKeyEntry K_ref j₀ s_out_j0 pts)

/-- Total number of ANF coefficient subset evaluations performed by `recoverInputKey` across all
`(i, i₀) ∈ [n]²` and `v ∈ [q_rec]`. -/
def recoverInputKeyReads {m_ref n q_rec : ℕ}
    (pts : Fin n → Fin n → Fin q_rec → (Fin m_ref → F2)) : ℕ :=
  ∑ i : Fin n, ∑ i₀ : Fin n, ∑ v : Fin q_rec,
    (n + 1) * (activeCoords (pts i i₀ v)).powerset.card

lemma recoverInputKeyReads_le {m_ref n q_rec W_max : ℕ}
    (pts : Fin n → Fin n → Fin q_rec → (Fin m_ref → F2))
    (hwt : ∀ i i₀ v, wt (pts i i₀ v) ≤ W_max) :
    recoverInputKeyReads pts ≤ n * n * q_rec * ((n + 1) * 2 ^ W_max) := by
  unfold recoverInputKeyReads
  have h1 : ∀ (i i₀ : Fin n) (v : Fin q_rec),
      (n + 1) * (activeCoords (pts i i₀ v)).powerset.card ≤ (n + 1) * 2 ^ W_max := by
    intro i i₀ v
    rw [sparseEvalRM_numSubsets]
    exact Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_right (by decide) (hwt i i₀ v))
  calc
    (∑ i : Fin n, ∑ i₀ : Fin n, ∑ v : Fin q_rec,
        (n + 1) * (activeCoords (pts i i₀ v)).powerset.card)
      ≤ ∑ _i : Fin n, ∑ _i₀ : Fin n, ∑ _v : Fin q_rec, ((n + 1) * 2 ^ W_max) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i₀ _ =>
          Finset.sum_le_sum fun v _ => h1 i i₀ v
    _ = n * n * q_rec * ((n + 1) * 2 ^ W_max) := by
        simp [Nat.mul_assoc]

/-- Core accuracy bound for `recoverInputKey`: if `pts i i₀` consists of `q_rec ≤ 2^{d* + 1} - 1`
distinct points on which `(F_ref j₀)` evaluates to `S_in i i₀`, then `recoverInputKey` errs with
probability at most `n² · exp(-2 (1/2 - p)² q_rec)` (`p = ermRate h_mask L_sum`). -/
theorem recoverInputKey_prob_ne_le {dStar m_ref h_mask L_sum n q_rec : ℕ}
    (hh : 2 ≤ h_mask) (_hq1 : 1 ≤ q_rec) (hq_dual : q_rec ≤ 2 ^ (dStar + 1) - 1)
    (S_in S_out : Matrix (Fin n) (Fin n) F2)
    (F_ref : Fin n → RM (h_mask * dStar) m_ref)
    (j₀ : Fin n)
    (pts : Fin n → Fin n → Fin q_rec → (Fin m_ref → F2))
    (hinj : ∀ i i₀, Function.Injective (pts i i₀))
    (heval : ∀ i i₀ v, (F_ref j₀).1.eval (pts i i₀ v) = S_in i i₀) :
    (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
      (fun K_ref => recoverInputKey K_ref j₀ (fun r => S_out r j₀) pts ≠ S_in) ≤
    ((n * n : ℕ) : ℝ) * Real.exp (-2 * (1 / 2 - ermRate h_mask L_sum) ^ 2 * (q_rec : ℝ)) := by
  let D := h_mask * dStar
  let p := ermRate h_mask L_sum
  have hp0 : 0 ≤ p := ermRate_nonneg (by omega) L_sum
  have hp_half : p < 1 / 2 := ermRate_lt_half hh L_sum
  have hp1 : p ≤ 1 := ermRate_le_one hh L_sum
  let γ : ℝ := 1 / 2 - p
  have hγ : 0 ≤ γ := by dsimp [γ]; linarith
  have hentry : ∀ (i i₀ : Fin n),
      (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
        (fun K_ref => recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts i i₀ ≠ S_in i i₀) ≤
      Real.exp (-2 * γ ^ 2 * (q_rec : ℝ)) := by
    intro i i₀
    have hdet : ∀ (U_op E_op : Fin n → RM D m_ref),
        recoverInputKeyEntry (makeKeySwitchKey U_op E_op S_out F_ref)
          j₀ (fun r => S_out r j₀) pts i i₀ =
        majBool (fun v : Fin q_rec => S_in i i₀ + (E_op j₀).1.eval (pts i i₀ v)) := by
      intro U_op E_op
      unfold recoverInputKeyEntry
      congr 1; funext v
      simp_rw [sparseEvalRM_eq_eval]
      have hphase := ctPhase_evalKeySwitchAt U_op E_op F_ref S_out (pts i i₀ v) j₀
      have hlhs_eq :
          ((rmCoeffEquiv D m_ref).symm
            (fun I => (makeKeySwitchKey U_op E_op S_out F_ref).2 I j₀)).1.eval (pts i i₀ v) +
            ∑ r : Fin n, S_out r j₀ *
              ((rmCoeffEquiv D m_ref).symm
                (fun I => (makeKeySwitchKey U_op E_op S_out F_ref).1 I r)).1.eval (pts i i₀ v) =
          ctPhase S_out (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_ref) (pts i i₀ v)) j₀ := by
        unfold ctPhase evalKeySwitchAt
        simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [hlhs_eq, hphase, heval i i₀ v]
    have hmaj_wt : ∀ (b : F2) (e : Fin q_rec → F2),
        majBool (fun v => b + e v) ≠ b → (p + γ) * (q_rec : ℝ) ≤ (wt e : ℝ) := by
      intro b e hne
      have hpγ : p + γ = 1 / 2 := by dsimp [γ]; ring
      rw [hpγ]
      have h2wt : q_rec ≤ 2 * wt e := by
        unfold majBool at hne
        rcases f2_eq_zero_or_one b with rfl | rfl
        · have he : (fun v => (0 : F2) + e v) = e := by ext v; simp
          rw [he] at hne
          by_contra hlt
          rw [if_neg (by omega : ¬ (q_rec < 2 * wt e))] at hne
          exact hne rfl
        · have hcompl : wt (fun v : Fin q_rec => (1 : F2) + e v) + wt e = q_rec := by
            unfold wt
            have hpart :
                (Finset.univ.filter (fun v : Fin q_rec => (1 : F2) + e v ≠ 0)) ∪
                (Finset.univ.filter (fun v : Fin q_rec => e v ≠ 0)) = Finset.univ := by
              ext v
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rcases f2_eq_zero_or_one (e v) with h0 | h1
              · simp [h0]
              · simp [h1]
            have hdisj :
                Disjoint
                  (Finset.univ.filter (fun v : Fin q_rec => (1 : F2) + e v ≠ 0))
                  (Finset.univ.filter (fun v : Fin q_rec => e v ≠ 0)) := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              have h1 := (Finset.mem_filter.mp hv1).2
              have h2 := (Finset.mem_filter.mp hv2).2
              rcases f2_eq_zero_or_one (e v) with h0 | h1'
              · exact h2 h0
              · rw [h1'] at h1; exact h1 (by decide)
            rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
          by_contra hlt
          rw [if_pos (by omega : q_rec < 2 * wt (fun v : Fin q_rec => (1 : F2) + e v))] at hne
          exact hne rfl
      have hcast : (q_rec : ℝ) ≤ 2 * (wt e : ℝ) := by exact_mod_cast h2wt
      linarith
    have hprojE := map_piFintype_eval (ERM dStar m_ref h_mask L_sum) j₀
    have hprob_eq :
        (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
          (fun K_ref => recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts i i₀ ≠ S_in i i₀) =
        ((ERM dStar m_ref h_mask L_sum).map (fun E v => E.1.eval (pts i i₀ v))).prob
          (fun e => majBool (fun v => S_in i i₀ + e v) ≠ S_in i i₀) := by
      unfold sampleKeySwitchKey
      rw [FinDist.prob_bind]
      simp_rw [FinDist.prob_map, hdet]
      rw [FinDist.expect_const]
      let evPts : RM D m_ref → (Fin q_rec → F2) := fun E v => E.1.eval (pts i i₀ v)
      let badPred : (Fin q_rec → F2) → Prop :=
        fun e => majBool (fun v => S_in i i₀ + e v) ≠ S_in i i₀
      have h1 := FinDist.prob_map
        (fun f : Fin n → RM D m_ref => f j₀)
        (FinDist.piFintype fun _ : Fin n => ERM dStar m_ref h_mask L_sum)
        (fun E => badPred (evPts E))
      exact h1.symm.trans
        (congrArg (fun (dE : FinDist (RM D m_ref)) => dE.prob (fun E => badPred (evPts E))) hprojE)
    rw [hprob_eq, erm_dual_indep_ber hh (pts i i₀) (hinj i i₀) hq_dual]
    refine (FinDist.prob_mono _ (fun e he => hmaj_wt (S_in i i₀) e he)).trans ?_
    exact FinDist.hoeffding_berVec_ge q_rec hp0 hp1 hγ
  -- Union bound over `(i, i₀) ∈ Fin n × Fin n`:
  let dK := sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref
  have hunion :
      dK.prob (fun K_ref => recoverInputKey K_ref j₀ (fun r => S_out r j₀) pts ≠ S_in) ≤
      ∑ ij : Fin n × Fin n,
        dK.prob (fun K_ref =>
          recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts ij.1 ij.2 ≠ S_in ij.1 ij.2) := by
    let indFn (ij : Fin n × Fin n) (K_ref : KeySwitchKey D m_ref n) : ℝ :=
      if recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts ij.1 ij.2 ≠ S_in ij.1 ij.2
      then 1 else 0
    have hpt : ∀ K_ref : KeySwitchKey D m_ref n,
        (@ite ℝ (recoverInputKey K_ref j₀ (fun r => S_out r j₀) pts ≠ S_in)
          (Classical.propDecidable _) 1 0) ≤
        ∑ ij : Fin n × Fin n, indFn ij K_ref := by
      intro K_ref
      by_cases hne : recoverInputKey K_ref j₀ (fun r => S_out r j₀) pts ≠ S_in
      · rw [@if_pos _ _ hne]
        have hex : ∃ ij : Fin n × Fin n,
            recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts ij.1 ij.2 ≠
              S_in ij.1 ij.2 := by
          by_contra hall
          push Not at hall
          apply hne
          ext i₁ i₂
          exact hall (i₁, i₂)
        obtain ⟨ij₀, hij₀⟩ := hex
        have h1 : (1 : ℝ) = indFn ij₀ K_ref := by dsimp [indFn]; rw [if_pos hij₀]
        rw [h1]
        exact Finset.single_le_sum (f := fun ij => indFn ij K_ref)
          (fun ij _ => by dsimp [indFn]; split_ifs <;> norm_num) (Finset.mem_univ ij₀)
      · rw [@if_neg _ _ hne]
        exact Finset.sum_nonneg fun ij _ => by dsimp [indFn]; split_ifs <;> norm_num
    have hexp := FinDist.expect_mono dK hpt
    have hsum_exp : ∀ s : Finset (Fin n × Fin n),
        dK.expect (fun K_ref => ∑ ij ∈ s, indFn ij K_ref) =
        ∑ ij ∈ s, dK.prob (fun K_ref =>
          recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts ij.1 ij.2 ≠
            S_in ij.1 ij.2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [FinDist.expect_const]
      | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [FinDist.expect_add, ih]
          congr 1
          unfold FinDist.prob
          refine FinDist.expect_congr dK fun K_ref _ => ?_
          dsimp [indFn]
          by_cases h : recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts a.1 a.2 ≠ S_in a.1 a.2
          · rw [if_pos h, @if_pos _ _ h]
          · rw [if_neg h, @if_neg _ _ h]
    rw [hsum_exp Finset.univ] at hexp
    exact hexp
  calc
    dK.prob (fun K_ref => recoverInputKey K_ref j₀ (fun r => S_out r j₀) pts ≠ S_in)
      ≤ ∑ ij : Fin n × Fin n,
          dK.prob (fun K_ref =>
            recoverInputKeyEntry K_ref j₀ (fun r => S_out r j₀) pts ij.1 ij.2 ≠ S_in ij.1 ij.2) :=
        hunion
    _ ≤ ∑ _ij : Fin n × Fin n, Real.exp (-2 * γ ^ 2 * (q_rec : ℝ)) :=
        Finset.sum_le_sum fun ij _ => hentry ij.1 ij.2
    _ = ((n * n : ℕ) : ℝ) * Real.exp (-2 * γ ^ 2 * (q_rec : ℝ)) := by
        simp [Fintype.card_prod]

/-- Helper: Strict majority lock — if `ℓ = 2 * h_maj - 1` (`1 ≤ h_maj`) and the first `h_maj`
coordinates of `y : Fin ℓ → F2` all equal `b`, then `majBool y = b`. -/
private lemma majBool_of_first_hmaj_eq {ℓ h_maj : ℕ} (hh1 : 1 ≤ h_maj)
    (hℓ : ℓ = 2 * h_maj - 1) (y : Fin ℓ → F2) (b : F2)
    (hfirst : ∀ t : Fin ℓ, t.1 < h_maj → y t = b) :
    majBool y = b := by
  have hmaj_le : h_maj ≤ ℓ := by omega
  unfold majBool
  rcases f2_eq_zero_or_one b with rfl | rfl
  · have hwt_le : wt y ≤ ℓ - h_maj := by
      unfold wt
      let embHi : Fin (ℓ - h_maj) ↪ Fin ℓ :=
        ⟨fun s => ⟨h_maj + s.1, by omega⟩,
         fun s₁ s₂ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
      have hsub : Finset.univ.filter (fun t : Fin ℓ => y t ≠ 0) ⊆ Finset.univ.map embHi := by
        intro t ht
        have hne0 := (Finset.mem_filter.mp ht).2
        have hge : h_maj ≤ t.1 := by
          by_contra hlt
          exact hne0 (hfirst t (Nat.lt_of_not_le hlt))
        rw [Finset.mem_map]
        have hval_eq : h_maj + (t.1 - h_maj) = t.1 := Nat.add_sub_of_le hge
        exact ⟨⟨t.1 - h_maj, by have := t.2; omega⟩, Finset.mem_univ _,
          Fin.ext hval_eq⟩
      calc
        (Finset.univ.filter (fun t : Fin ℓ => y t ≠ 0)).card
          ≤ (Finset.univ.map embHi).card := Finset.card_le_card hsub
        _ = ℓ - h_maj := by simp
    exact if_neg (by omega)
  · have hwt_ge : h_maj ≤ wt y := by
      unfold wt
      let embLo : Fin h_maj ↪ Fin ℓ :=
        ⟨fun s => ⟨s.1, s.2.trans_le hmaj_le⟩,
         fun s₁ s₂ h => Fin.ext (Fin.mk.inj h)⟩
      have hsub : Finset.univ.map embLo ⊆ Finset.univ.filter (fun t : Fin ℓ => y t ≠ 0) := by
        intro t ht
        obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hfirst (embLo s) s.2]
        exact f2_one_ne_zero
      calc
        h_maj = (Finset.univ.map embLo).card := by simp
        _ ≤ (Finset.univ.filter (fun t : Fin ℓ => y t ≠ 0)).card := Finset.card_le_card hsub
    exact if_pos (by omega)

/-- Predicate identifying the `h_maj * a` base coordinates `{(t, (0, β)) | t < h_maj, β ∈ Fin a}`
in `Fin (ℓ * (k * a))`. -/
def isBaseAlpha0 {ℓ k a : ℕ} (h_maj : ℕ) (idx : Fin (ℓ * (k * a))) : Bool :=
  let tr := finProdFinEquiv.symm idx
  let ιβ := finProdFinEquiv.symm tr.2
  decide (tr.1.1 < h_maj ∧ ιβ.1.1 = 0)

lemma card_filter_isBaseAlpha0 {ℓ k a h_maj : ℕ} (hmaj_le : h_maj ≤ ℓ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun idx : Fin (ℓ * (k * a)) => isBaseAlpha0 h_maj idx = true)).card =
      h_maj * a := by
  let embBase : Fin h_maj × Fin a ↪ Fin (ℓ * (k * a)) :=
    ⟨fun p => finProdFinEquiv
      (⟨p.1.1, p.1.2.trans_le hmaj_le⟩, finProdFinEquiv (⟨0, hk⟩, p.2)),
     fun p₁ p₂ h => by
       have h1 := finProdFinEquiv.injective h
       have h2 := finProdFinEquiv.injective (Prod.mk.inj h1).2
       exact Prod.ext (Fin.ext (Fin.mk.inj (Prod.mk.inj h1).1)) (Prod.mk.inj h2).2⟩
  have hbase_eq :
      Finset.univ.filter (fun idx : Fin (ℓ * (k * a)) => isBaseAlpha0 h_maj idx = true) =
      Finset.univ.map embBase := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      isBaseAlpha0, decide_eq_true_eq]
    constructor
    · rintro ⟨ht, hι⟩
      let tr := finProdFinEquiv.symm idx
      let ιβ := finProdFinEquiv.symm tr.2
      refine ⟨(⟨tr.1.1, ht⟩, ιβ.2), ?_⟩
      change finProdFinEquiv
        (⟨tr.1.1, (⟨tr.1.1, ht⟩ : Fin h_maj).2.trans_le hmaj_le⟩,
         finProdFinEquiv (⟨0, hk⟩, ιβ.2)) = idx
      have hι_eq : (⟨0, hk⟩ : Fin k) = ιβ.1 := Fin.ext hι.symm
      have htr2 : finProdFinEquiv (⟨0, hk⟩, ιβ.2) = tr.2 := by
        rw [hι_eq]; exact finProdFinEquiv.apply_symm_apply tr.2
      have htr1 : (⟨tr.1.1, (⟨tr.1.1, ht⟩ : Fin h_maj).2.trans_le hmaj_le⟩ : Fin ℓ) = tr.1 :=
        Fin.ext rfl
      rw [htr2, htr1]
      exact finProdFinEquiv.apply_symm_apply idx
    · rintro ⟨p, rfl⟩
      have hemb : embBase p = finProdFinEquiv
          (⟨p.1.1, p.1.2.trans_le hmaj_le⟩, finProdFinEquiv (⟨0, hk⟩, p.2)) := rfl
      simp [hemb, p.1.2]
  rw [hbase_eq, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

lemma card_filter_not_isBaseAlpha0 {ℓ k a h_maj : ℕ} (hmaj_le : h_maj ≤ ℓ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun idx : Fin (ℓ * (k * a)) => ¬ (isBaseAlpha0 h_maj idx = true))).card =
      ℓ * (k * a) - h_maj * a := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (ℓ * (k * a)))))
    (p := fun idx => isBaseAlpha0 h_maj idx = true)
  rw [card_filter_isBaseAlpha0 hmaj_le hk, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Construct the explicit binary Vandermonde key-recovery queries (`Proposition 7.5(2)`,
`security.tex`). -/
def binKeyRecQueries {a ℓ k q_rec : ℕ} (h_maj : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (j₀ : Fin (2 ^ a))
    (freePick : Fin q_rec ↪ Fin (ℓ * (k * a)))
    (i i₀ : Fin (2 ^ a)) (v : Fin q_rec) :
    Fin (2 ^ a + 2 ^ a + ℓ * (k * a)) → F2 :=
  let hiMask : Fin (ℓ * (k * a)) → F2 := indVec ({freePick v} : Finset (Fin (ℓ * (k * a))))
  let ρ : Fin (ℓ * (k * a)) → F2 := fun idx =>
    let tr := finProdFinEquiv.symm idx
    let ιβ := finProdFinEquiv.symm tr.2
    if tr.1.1 < h_maj ∧ ιβ.1.1 = 0 then
      idxEquiv i₀ ιβ.2 + vandermondeIdx phi theta (seedBlock hiMask tr.1) j₀ ιβ.2
    else
      hiMask idx
  packRefVars (indVec ({i} : Finset (Fin (2 ^ a))), (0 : Fin (2 ^ a) → F2)) ρ

private lemma ctPhase_single_u {n : ℕ} (S_in : Matrix (Fin n) (Fin n) F2)
    (i i₀ : Fin n) :
    ctPhase S_in (indVec ({i} : Finset (Fin n)), (0 : Fin n → F2)) i₀ = S_in i i₀ := by
  unfold ctPhase
  simp only [Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_single i]
  · simp [indVec]
  · intro k' _ hne; simp [indVec, hne]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

lemma binKeyRecQueries_props {a r k q_rec : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S_in : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (j₀ : Fin (2 ^ a))
    (freePick : Fin q_rec ↪ Fin ((2 ^ r - 1) * (k * a)))
    (hfree : ∀ v : Fin q_rec, isBaseAlpha0 (2 ^ (r - 1)) (freePick v) = false) :
    let ℓ := 2 ^ r - 1
    let h_maj := 2 ^ (r - 1)
    let pts := binKeyRecQueries h_maj phi theta idxEquiv j₀ freePick
    (∀ i i₀, Function.Injective (pts i i₀)) ∧
    (∀ i i₀ v,
      (refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S_in j₀).eval (pts i i₀ v) =
        S_in i i₀) ∧
    (∀ i i₀ v, wt (pts i i₀ v) ≤ h_maj * a + 2) := by
  let ℓ := 2 ^ r - 1
  let h_maj := 2 ^ (r - 1)
  have hh1 : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
  have hℓ_eq : ℓ = 2 * h_maj - 1 := by
    have hr_succ : r = (r - 1) + 1 := by omega
    have hp : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [hr_succ, pow_succ']
    change 2 ^ r - 1 = 2 * 2 ^ (r - 1) - 1
    rw [hp]
  have hmaj_le : h_maj ≤ ℓ := by omega
  have hnot_base : ∀ v : Fin q_rec,
      ¬ ((finProdFinEquiv.symm (freePick v)).1.1 < h_maj ∧
         (finProdFinEquiv.symm (finProdFinEquiv.symm (freePick v)).2).1.1 = 0) := by
    intro v
    have hf := hfree v
    unfold isBaseAlpha0 at hf
    simpa [decide_eq_false_iff_not] using hf
  refine ⟨?_, ?_, ?_⟩
  · intro i i₀ v₁ v₂ hEq
    by_contra hne
    have hval := congrFun hEq (Fin.natAdd (2 ^ a + 2 ^ a) (freePick v₁))
    unfold binKeyRecQueries packRefVars at hval
    simp only [Fin.append_right] at hval
    rw [if_neg (hnot_base v₁), if_neg (hnot_base v₁)] at hval
    have hne_idx : freePick v₁ ≠ freePick v₂ := fun h => hne (freePick.injective h)
    dsimp only [indVec] at hval
    simp only [Finset.mem_singleton, ↓reduceIte] at hval
    rw [if_neg hne_idx] at hval
    exact f2_one_ne_zero hval
  · intro i i₀ v
    have href := ((prop_xor_deg hr hk phi theta idxEquiv).1 S_in j₀).2
    unfold binKeyRecQueries
    rw [href]
    let hiMask : Fin (ℓ * (k * a)) → F2 := indVec ({freePick v} : Finset (Fin (ℓ * (k * a))))
    let ρ : Fin (ℓ * (k * a)) → F2 := fun idx =>
      let tr := finProdFinEquiv.symm idx
      let ιβ := finProdFinEquiv.symm tr.2
      if tr.1.1 < h_maj ∧ ιβ.1.1 = 0 then
        idxEquiv i₀ ιβ.2 + vandermondeIdx phi theta (seedBlock hiMask tr.1) j₀ ιβ.2
      else
        hiMask idx
    have hvand_t : ∀ t : Fin ℓ, t.1 < h_maj →
        vandermondeIdx phi theta (seedBlock ρ t) j₀ = idxEquiv i₀ := by
      intro t ht
      unfold vandermondeIdx
      let ι₀ : Fin k := ⟨0, hk⟩
      have hα₀ : seedUnpack (seedBlock ρ t) ι₀ =
          idxEquiv i₀ + vandermondeIdx phi theta (seedBlock hiMask t) j₀ := by
        ext β
        dsimp [seedUnpack, seedBlock, ρ, ι₀]
        simp only [Equiv.symm_apply_apply, ht, true_and, ↓reduceIte]
      have hhi₀ : seedUnpack (seedBlock hiMask t) ι₀ = 0 := by
        ext β
        dsimp [seedUnpack, seedBlock, hiMask, indVec, ι₀]
        refine if_neg fun hmem => hnot_base v ?_
        have hEq : finProdFinEquiv (t, finProdFinEquiv (⟨0, hk⟩, β)) = freePick v :=
          Finset.mem_singleton.mp hmem
        rw [← hEq]; simp [ht]
      have hhigher : ∀ ι : Fin k, ι ≠ ι₀ →
          seedUnpack (seedBlock ρ t) ι = seedUnpack (seedBlock hiMask t) ι := by
        intro ι hne
        have hne0 : ι.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
        ext β
        dsimp [seedUnpack, seedBlock, ρ]
        simp only [Equiv.symm_apply_apply]
        exact if_neg (fun h => hne0 h.2)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ι₀)]
      have hsum_erase :
          (∑ ι ∈ Finset.univ.erase ι₀,
            phi.symm (seedUnpack (seedBlock ρ t) ι) * theta j₀ ^ ι.1) =
          (∑ ι : Fin k,
            phi.symm (seedUnpack (seedBlock hiMask t) ι) * theta j₀ ^ ι.1) := by
        conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ι₀)]
        rw [hhi₀, map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun ι hι => ?_
        rw [hhigher ι (Finset.ne_of_mem_erase hι)]
      change phi (phi.symm (seedUnpack (seedBlock ρ t) ι₀) * theta j₀ ^ (0 : ℕ) + _) = _
      rw [pow_zero, mul_one, hsum_erase, hα₀, map_add, AddEquiv.apply_symm_apply]
      unfold vandermondeIdx
      ext β
      simp only [Pi.add_apply]
      rw [add_assoc, f2_add_self, add_zero]
    refine majBool_of_first_hmaj_eq hh1 hℓ_eq _ (S_in i i₀) fun t ht => ?_
    change ctPhase S_in (indVec ({i} : Finset (Fin (2 ^ a))), 0)
      (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j₀)) = S_in i i₀
    rw [hvand_t t ht, Equiv.symm_apply_apply, ctPhase_single_u]
  · intro i i₀ v
    let baseIdx : Finset (Fin (2 ^ a + 2 ^ a + ℓ * (k * a))) :=
      (Finset.univ.filter (fun idx : Fin (ℓ * (k * a)) => isBaseAlpha0 h_maj idx = true)).map
        (refRandEmb (2 ^ a) (2 ^ a) (ℓ * (k * a)))
    let uIdx : Fin (2 ^ a + 2 ^ a + ℓ * (k * a)) :=
      Fin.castAdd (ℓ * (k * a)) (Fin.castAdd (2 ^ a) i)
    let freeIdx : Fin (2 ^ a + 2 ^ a + ℓ * (k * a)) :=
      Fin.natAdd (2 ^ a + 2 ^ a) (freePick v)
    let cover : Finset (Fin (2 ^ a + 2 ^ a + ℓ * (k * a))) :=
      insert uIdx (insert freeIdx baseIdx)
    have hsub : activeCoords (binKeyRecQueries h_maj phi theta idxEquiv j₀ freePick i i₀ v) ⊆
        cover := by
      intro x hx
      have hne0 := (Finset.mem_filter.mp hx).2
      unfold binKeyRecQueries packRefVars at hne0
      refine Fin.addCases (fun k₁ => ?_) (fun idx => ?_) x hne0
      · simp only [Fin.append_left]
        refine Fin.addCases (fun u_k => ?_) (fun v_k => ?_) k₁
        · simp only [Fin.append_left, indVec, Finset.mem_singleton]
          intro h
          have hu : u_k = i := by by_contra hne; exact h (if_neg hne)
          subst hu
          exact Finset.mem_insert_self uIdx _
        · simp only [Fin.append_right, Pi.zero_apply]
          intro h; exact (h rfl).elim
      · simp only [Fin.append_right]
        intro h
        by_cases hb : (finProdFinEquiv.symm idx).1.1 < h_maj ∧
            (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1.1 = 0
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          rw [Finset.mem_map]
          refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, ?_⟩, rfl⟩
          unfold isBaseAlpha0; exact decide_eq_true hb
        · rw [if_neg hb] at h
          simp only [indVec, Finset.mem_singleton] at h
          have hfv : idx = freePick v := by by_contra hne; exact h (if_neg hne)
          subst hfv
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self freeIdx _)
    have hbase_card : baseIdx.card = h_maj * a := by
      dsimp only [baseIdx]
      rw [Finset.card_map, card_filter_isBaseAlpha0 hmaj_le hk]
    rw [← card_activeCoords]
    calc
      (activeCoords (binKeyRecQueries h_maj phi theta idxEquiv j₀ freePick i i₀ v)).card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ (insert freeIdx baseIdx).card + 1 := Finset.card_insert_le _ _
      _ ≤ (baseIdx.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = h_maj * a + 2 := by rw [hbase_card]

/-- Construct the explicit sparse two-block one-hot key-recovery queries (`Proposition 7.5(2)`,
`security.tex`). -/
def twoBKeyRecQueries {a ℓ q_rec : ℕ} (h_maj : ℕ)
    (j₀ : Fin (2 ^ a))
    (vPick : Fin q_rec ↪ Fin (2 ^ a))
    (i i₀ : Fin (2 ^ a)) (v : Fin q_rec) :
    Fin (2 ^ a + 2 ^ a + twoBlockRandLen ℓ a) → F2 :=
  let ρ : Fin (twoBlockRandLen ℓ a) → F2 := fun k =>
    let pq := finProdFinEquiv.symm k
    let tj := finProdFinEquiv.symm pq.1
    if tj.2 = j₀ then
      if tj.1.1 < h_maj then
        let i12 := twoBlockIdxEquiv a i₀
        Fin.append (indVec ({i12.1} : Finset (Fin (twoBlockN1 a))))
                   (indVec ({i12.2} : Finset (Fin (twoBlockN2 a)))) pq.2
      else if tj.1.1 = h_maj then
        let i12 := twoBlockIdxEquiv a (vPick v)
        Fin.append (indVec ({i12.1} : Finset (Fin (twoBlockN1 a))))
                   (indVec ({i12.2} : Finset (Fin (twoBlockN2 a)))) pq.2
      else 0
    else 0
  packRefVars (indVec ({i} : Finset (Fin (2 ^ a))), (0 : Fin (2 ^ a) → F2)) ρ

lemma twoBKeyRecQueries_props {a r q_rec : ℕ} (hr : 2 ≤ r)
    (S_in : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (j₀ : Fin (2 ^ a))
    (vPick : Fin q_rec ↪ Fin (2 ^ a)) :
    let ℓ := 2 ^ r - 1
    let h_maj := 2 ^ (r - 1)
    let pts := twoBKeyRecQueries (ℓ := ℓ) h_maj j₀ vPick
    (∀ i i₀, Function.Injective (pts i i₀)) ∧
    (∀ i i₀ v,
      (twoBlockRefreshPoly (ℓ_op := ℓ) h_maj S_in j₀).eval (pts i i₀ v) = S_in i i₀) ∧
    (∀ i i₀ v, wt (pts i i₀ v) ≤ 2 * (h_maj + 1) + 1) := by
  let ℓ := 2 ^ r - 1
  let h_maj := 2 ^ (r - 1)
  have hh1 : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
  have hh2 : 2 ≤ h_maj := by
    have hr1 : 1 ≤ r - 1 := by omega
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) hr1
  have hℓ_eq : ℓ = 2 * h_maj - 1 := by
    have hr_succ : r = (r - 1) + 1 := by omega
    have hp : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [hr_succ, pow_succ']
    change 2 ^ r - 1 = 2 * 2 ^ (r - 1) - 1
    rw [hp]
  have hmaj_lt_ℓ : h_maj < ℓ := by omega
  let t_var : Fin ℓ := ⟨h_maj, hmaj_lt_ℓ⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i i₀ v₁ v₂ hEq
    apply vPick.injective
    apply (twoBlockIdxEquiv a).injective
    refine Prod.ext ?_ ?_
    · by_contra hne1
      let i₁ := (twoBlockIdxEquiv a (vPick v₁)).1
      let row := finProdFinEquiv (t_var, j₀)
      let k := finProdFinEquiv (row, Fin.castAdd (twoBlockN2 a) i₁)
      have hk := congrFun hEq (Fin.natAdd (2 ^ a + 2 ^ a) k)
      unfold twoBKeyRecQueries packRefVars at hk
      dsimp only [k, row, t_var, h_maj] at hk
      simp only [Fin.append_right, Equiv.symm_apply_apply, Nat.lt_irrefl, ↓reduceIte,
        Fin.append_left] at hk
      dsimp only [indVec, i₁] at hk
      simp only [Finset.mem_singleton, ↓reduceIte] at hk
      rw [if_neg hne1] at hk
      exact f2_one_ne_zero hk
    · by_contra hne2
      let i₂ := (twoBlockIdxEquiv a (vPick v₁)).2
      let row := finProdFinEquiv (t_var, j₀)
      let k := finProdFinEquiv (row, Fin.natAdd (twoBlockN1 a) i₂)
      have hk := congrFun hEq (Fin.natAdd (2 ^ a + 2 ^ a) k)
      unfold twoBKeyRecQueries packRefVars at hk
      dsimp only [k, row, t_var, h_maj] at hk
      simp only [Fin.append_right, Equiv.symm_apply_apply, Nat.lt_irrefl, ↓reduceIte] at hk
      dsimp only [indVec, i₂] at hk
      simp only [Finset.mem_singleton, ↓reduceIte] at hk
      rw [if_neg hne2] at hk
      exact f2_one_ne_zero hk
  · intro i i₀ v
    unfold twoBlockRefreshPoly
    rw [BoolPoly.eval_finset_sum]
    let xPt := twoBKeyRecQueries (ℓ := ℓ) h_maj j₀ vPick i i₀ v
    let y : Fin ℓ → F2 := fun t => (twoBlockZPoly S_in t j₀).eval xPt
    have hsum_y :
        (∑ A ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard h_maj,
          (∏ t ∈ A, twoBlockZPoly S_in t j₀).eval xPt) =
        majBool y := by
      simp_rw [BoolPoly.eval_finset_prod]
      exact ((lem_lucas_maj (by omega : 1 ≤ r)).1 y).symm
    rw [hsum_y]
    refine majBool_of_first_hmaj_eq hh1 hℓ_eq y (S_in i i₀) fun t ht => ?_
    dsimp only [y, xPt]
    unfold twoBlockZPoly
    rw [BoolPoly.eval_finset_sum, Finset.sum_eq_single i₀]
    · rw [BoolPoly.eval_mul, eval_pullbackPoly, eval_pullbackPoly]
      let ct_i : Ct (2 ^ a) (2 ^ a) := (indVec ({i} : Finset (Fin (2 ^ a))), 0)
      have hct : (fun r' => twoBKeyRecQueries (ℓ := ℓ) h_maj j₀ vPick i i₀ v
          (refCtEmb (2 ^ a) (2 ^ a) (twoBlockRandLen ℓ a) r')) =
          Fin.append ct_i.1 ct_i.2 := by
        ext r'; simp [twoBKeyRecQueries, packRefVars, Fin.append_left, ct_i]
      rw [hct, eval_phaseCoordPoly, ctPhase_single_u]
      unfold twoBlockIndPoly
      dsimp only
      rw [BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_var]
      unfold twoBKeyRecQueries packRefVars
      simp only [refRandEmb_apply, Fin.append_right, Equiv.symm_apply_apply, ↓reduceIte, ht,
        Fin.append_left, indVec, Finset.mem_singleton, mul_one]
    · intro i' _ hne
      rw [BoolPoly.eval_mul, eval_pullbackPoly, eval_pullbackPoly]
      unfold twoBlockIndPoly
      dsimp only
      rw [BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_var]
      unfold twoBKeyRecQueries packRefVars
      simp only [refRandEmb_apply, Fin.append_right, Equiv.symm_apply_apply, ↓reduceIte, ht,
        Fin.append_left, indVec, Finset.mem_singleton]
      have hnot_both : ¬ ((twoBlockIdxEquiv a i').1 = (twoBlockIdxEquiv a i₀).1 ∧
          (twoBlockIdxEquiv a i').2 = (twoBlockIdxEquiv a i₀).2) := fun ⟨h1, h2⟩ =>
        hne ((twoBlockIdxEquiv a).injective (Prod.ext h1 h2))
      by_cases h1 : (twoBlockIdxEquiv a i').1 = (twoBlockIdxEquiv a i₀).1
      · have h2 : (twoBlockIdxEquiv a i').2 ≠ (twoBlockIdxEquiv a i₀).2 :=
          fun h2 => hnot_both ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2, mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  · intro i i₀ v
    let uIdx : Fin (2 ^ a + 2 ^ a + twoBlockRandLen ℓ a) :=
      Fin.castAdd (twoBlockRandLen ℓ a) (Fin.castAdd (2 ^ a) i)
    let pairFn (s : Fin (h_maj + 1) × Bool) : Fin (2 ^ a + 2 ^ a + twoBlockRandLen ℓ a) :=
      let t_s : Fin ℓ := ⟨s.1.1, by omega⟩
      let i_s : Fin (2 ^ a) := if s.1.1 < h_maj then i₀ else vPick v
      let i12 := twoBlockIdxEquiv a i_s
      let col := if s.2 then Fin.castAdd (twoBlockN2 a) i12.1
                 else Fin.natAdd (twoBlockN1 a) i12.2
      Fin.natAdd (2 ^ a + 2 ^ a) (finProdFinEquiv (finProdFinEquiv (t_s, j₀), col))
    let cover : Finset (Fin (2 ^ a + 2 ^ a + twoBlockRandLen ℓ a)) :=
      insert uIdx (Finset.univ.image pairFn)
    have hsub : activeCoords (twoBKeyRecQueries (ℓ := ℓ) h_maj j₀ vPick i i₀ v) ⊆ cover := by
      intro x hx
      have hne0 := (Finset.mem_filter.mp hx).2
      unfold twoBKeyRecQueries packRefVars at hne0
      refine Fin.addCases (fun k₁ => ?_) (fun k => ?_) x hne0
      · simp only [Fin.append_left]
        refine Fin.addCases (fun u_k => ?_) (fun v_k => ?_) k₁
        · simp only [Fin.append_left, indVec, Finset.mem_singleton]
          intro h
          have hu : u_k = i := by by_contra hne; exact h (if_neg hne)
          subst hu; exact Finset.mem_insert_self uIdx _
        · simp only [Fin.append_right, Pi.zero_apply]
          intro h; exact (h rfl).elim
      · simp only [Fin.append_right]
        intro h
        let pq := finProdFinEquiv.symm k
        let tj := finProdFinEquiv.symm pq.1
        have hj : tj.2 = j₀ := by by_contra hnj; exact h (if_neg hnj)
        rw [if_pos hj] at h
        have hcol_split :
            (∃ c₁, pq.2 = Fin.castAdd (twoBlockN2 a) c₁) ∨
            (∃ c₂, pq.2 = Fin.natAdd (twoBlockN1 a) c₂) :=
          Fin.addCases (fun c₁ => Or.inl ⟨c₁, rfl⟩) (fun c₂ => Or.inr ⟨c₂, rfl⟩) pq.2
        by_cases hlt : tj.1.1 < h_maj
        · rw [if_pos hlt] at h
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
          rcases hcol_split with ⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩
          · rw [hc₁] at h
            simp only [Fin.append_left, indVec, Finset.mem_singleton] at h
            have hc1 : c₁ = (twoBlockIdxEquiv a i₀).1 := by
              by_contra hne; exact h (if_neg hne)
            refine ⟨(⟨tj.1.1, by omega⟩, true), Finset.mem_univ _, ?_⟩
            dsimp [pairFn]
            rw [if_pos hlt, ← hc1, ← hc₁, ← hj]
            have hpq1 : finProdFinEquiv (⟨tj.1.1, by omega⟩, tj.2) = pq.1 := by
              have ht_eq : (⟨tj.1.1, by omega⟩ : Fin ℓ) = tj.1 := Fin.ext rfl
              rw [ht_eq]; exact finProdFinEquiv.apply_symm_apply pq.1
            rw [hpq1, Prod.mk.eta]
            exact congrArg (Fin.natAdd (2 ^ a + 2 ^ a)) (finProdFinEquiv.apply_symm_apply k)
          · rw [hc₂] at h
            simp only [Fin.append_right, indVec, Finset.mem_singleton] at h
            have hc2 : c₂ = (twoBlockIdxEquiv a i₀).2 := by
              by_contra hne; exact h (if_neg hne)
            refine ⟨(⟨tj.1.1, by omega⟩, false), Finset.mem_univ _, ?_⟩
            dsimp [pairFn]
            rw [if_pos hlt, ← hc2, ← hc₂, ← hj]
            have hpq1 : finProdFinEquiv (⟨tj.1.1, by omega⟩, tj.2) = pq.1 := by
              have ht_eq : (⟨tj.1.1, by omega⟩ : Fin ℓ) = tj.1 := Fin.ext rfl
              rw [ht_eq]; exact finProdFinEquiv.apply_symm_apply pq.1
            rw [hpq1, Prod.mk.eta]
            exact congrArg (Fin.natAdd (2 ^ a + 2 ^ a)) (finProdFinEquiv.apply_symm_apply k)
        · rw [if_neg hlt] at h
          have heq_h : tj.1.1 = h_maj := by by_contra hne; exact h (if_neg hne)
          rw [if_pos heq_h] at h
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
          rcases hcol_split with ⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩
          · rw [hc₁] at h
            simp only [Fin.append_left, indVec, Finset.mem_singleton] at h
            have hc1 : c₁ = (twoBlockIdxEquiv a (vPick v)).1 := by
              by_contra hne; exact h (if_neg hne)
            refine ⟨(⟨tj.1.1, by omega⟩, true), Finset.mem_univ _, ?_⟩
            dsimp [pairFn]
            rw [if_neg hlt, ← hc1, ← hc₁, ← hj]
            have hpq1 : finProdFinEquiv (⟨tj.1.1, by omega⟩, tj.2) = pq.1 := by
              have ht_eq : (⟨tj.1.1, by omega⟩ : Fin ℓ) = tj.1 := Fin.ext rfl
              rw [ht_eq]; exact finProdFinEquiv.apply_symm_apply pq.1
            rw [hpq1, Prod.mk.eta]
            exact congrArg (Fin.natAdd (2 ^ a + 2 ^ a)) (finProdFinEquiv.apply_symm_apply k)
          · rw [hc₂] at h
            simp only [Fin.append_right, indVec, Finset.mem_singleton] at h
            have hc2 : c₂ = (twoBlockIdxEquiv a (vPick v)).2 := by
              by_contra hne; exact h (if_neg hne)
            refine ⟨(⟨tj.1.1, by omega⟩, false), Finset.mem_univ _, ?_⟩
            dsimp [pairFn]
            rw [if_neg hlt, ← hc2, ← hc₂, ← hj]
            have hpq1 : finProdFinEquiv (⟨tj.1.1, by omega⟩, tj.2) = pq.1 := by
              have ht_eq : (⟨tj.1.1, by omega⟩ : Fin ℓ) = tj.1 := Fin.ext rfl
              rw [ht_eq]; exact finProdFinEquiv.apply_symm_apply pq.1
            rw [hpq1, Prod.mk.eta]
            exact congrArg (Fin.natAdd (2 ^ a + 2 ^ a)) (finProdFinEquiv.apply_symm_apply k)
    have hcard_img : (Finset.univ.image pairFn).card ≤ 2 * (h_maj + 1) := by
      calc
        (Finset.univ.image pairFn).card
          ≤ (Finset.univ : Finset (Fin (h_maj + 1) × Bool)).card := Finset.card_image_le
        _ = (h_maj + 1) * 2 := by simp [Fintype.card_prod]
        _ = 2 * (h_maj + 1) := Nat.mul_comm _ _
    rw [← card_activeCoords]
    calc
      (activeCoords (twoBKeyRecQueries (ℓ := ℓ) h_maj j₀ vPick i i₀ v)).card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image pairFn).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 * (h_maj + 1) + 1 := Nat.add_le_add_right hcard_img 1

private lemma reads_bin_arith (n h_maj q_rec : ℕ) :
    n * n * q_rec * ((n + 1) * (4 * n ^ h_maj)) = 4 * n ^ (h_maj + 2) * (n + 1) * q_rec := by
  rw [pow_add, sq]; ring

private lemma reads_twoB_arith (n W q_rec : ℕ) :
    n * n * q_rec * ((n + 1) * W) = W * n ^ 2 * (n + 1) * q_rec := by
  rw [sq]; ring

/-- **Proposition 7.5** (`prop:key-cascade`, Restriction to Zero Ciphertext and Input-Key Recovery,
`security.tex`). -/
theorem prop_key_cascade :
    -- Item 1(a): Gate polynomial zero-ciphertext identities (`1{op = nand}`)
    (∀ {a : ℕ} {K : Type*} [Field K] [Fintype K]
      (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
      (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2)),
      (∀ {n_in ℓ k h_maj : ℕ}, 1 ≤ h_maj →
        ∀ (S_in : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
          (ρ : Fin (ℓ * (k * a)) → F2),
          (refreshGatePoly h_maj phi theta idxEquiv S_in j).eval
            (Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ) = 0) ∧
      (∀ {ℓ k h_maj : ℕ}, 1 ≤ h_maj →
        ∀ (S_in : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
          (ρ : Fin (ℓ * (k * a)) → F2),
          (xorGatePoly h_maj phi theta idxEquiv S_in j).eval
            (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 0) ∧
      (∀ {ℓ' k' h' : ℕ}, 1 ≤ h' →
        ∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
          (ρ : Fin (ℓ' * (k' * a)) → F2),
          (nandGatePoly h' phi theta idxEquiv S_mid j).eval
            (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 1) ∧
      (∀ {n_in ℓ_op h_maj : ℕ}, 1 ≤ h_maj →
        ∀ (S_in : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
          (ρ : Fin (twoBlockRandLen ℓ_op a) → F2),
          (twoBlockRefreshPoly h_maj S_in j).eval
            (Fin.append (0 : Fin (n_in + 2 ^ a) → F2) ρ) = 0) ∧
      (∀ {ℓ_op h_maj : ℕ}, 1 ≤ h_maj →
        ∀ (S_in : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
          (ρ : Fin (twoBlockRandLen ℓ_op a) → F2),
          (twoBlockXorPoly h_maj S_in j).eval
            (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 0) ∧
      (∀ {ℓ' h' : ℕ}, 1 ≤ h' →
        ∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
          (ρ : Fin (twoBlockRandLen ℓ' a) → F2),
          (twoBlockNandPoly h' S_mid j).eval
            (Fin.append (0 : Fin ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a)) → F2) ρ) = 1)) ∧
    -- Item 1(b): Exact `DPRMLPN` and `SPRMLPN` distributions under `restrictZeroCtKeySwitch`
    (∀ {dStar m_ct r_op h_mask L_sum n : ℕ} (b_zero : F2)
      (F_op : Fin n → RM (h_mask * dStar) (m_ct + r_op)),
      (∀ (j : Fin n) (ρ : Fin r_op → F2),
        (F_op j).1.eval (Fin.append (0 : Fin m_ct → F2) ρ) = b_zero) →
      (∀ S_out : Matrix (Fin n) (Fin n) F2,
        ∀ j : Fin n,
          ((sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_op).map
            (fun K => restrictZeroCtCol b_zero K j)) =
          SPRMLPN n (fun _ : Fin 1 => r_op) dStar h_mask L_sum (fun i => S_out i j)) ∧
      (((FinDist.unifType (Matrix (Fin n) (Fin n) F2)).bind fun S_out =>
        sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_op).map
        (restrictZeroCtKeySwitch b_zero)) =
      DPRMLPNReal n n (fun _ : Fin 1 => r_op) dStar h_mask L_sum) ∧
    -- Item 2(a): Binary index-encoding input-key recovery in `≤ 4 n^{h_maj + 2} (n + 1) q_rec` reads
    (∀ {a r k dStar h_mask L_sum q_rec : ℕ},
      1 ≤ r → 1 ≤ k → 2 ≤ h_mask →
      2 ^ (r - 1) * a + 1 ≤ h_mask * dStar →
      1 ≤ q_rec → q_rec ≤ 2 ^ (dStar + 1) - 1 →
      2 ^ (r - 1) * a + q_rec ≤ (2 ^ r - 1) * (k * a) →
      ∀ {K : Type*} [Field K] [Fintype K]
        (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
        (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
        (S_in S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
        (F_ref : Fin (2 ^ a) → RM (h_mask * dStar) (2 ^ a + 2 ^ a + (2 ^ r - 1) * (k * a))),
        (∀ j, (F_ref j).1 =
          refreshGatePoly (ℓ := 2 ^ r - 1) (k := k) (2 ^ (r - 1)) phi theta idxEquiv S_in j) →
        ∀ (j₀ : Fin (2 ^ a)),
        let n := 2 ^ a
        let h_maj := 2 ^ (r - 1)
        ∃ pts : Fin n → Fin n → Fin q_rec →
            (Fin (n + n + (2 ^ r - 1) * (k * a)) → F2),
          recoverInputKeyReads pts ≤ 4 * n ^ (h_maj + 2) * (n + 1) * q_rec ∧
          (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
            (fun K_ref => recoverInputKey K_ref j₀ (fun r' => S_out r' j₀) pts ≠ S_in) ≤
          ((n * n : ℕ) : ℝ) * Real.exp (-2 * (1 / 2 - ermRate h_mask L_sum) ^ 2 * (q_rec : ℝ))) ∧
    -- Item 2(b): Two-block index-encoding input-key recovery in `≤ 2^{2(h_maj+1)+1} n² (n+1) q_rec` reads
    (∀ {a r dStar h_mask L_sum q_rec : ℕ},
      2 ≤ r → 2 ≤ h_mask →
      3 * 2 ^ (r - 1) ≤ h_mask * dStar →
      1 ≤ q_rec → q_rec ≤ 2 ^ (dStar + 1) - 1 →
      q_rec ≤ 2 ^ a →
      ∀ (S_in S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
        (F_ref : Fin (2 ^ a) → RM (h_mask * dStar) (2 ^ a + 2 ^ a + twoBlockRandLen (2 ^ r - 1) a)),
        (∀ j, (F_ref j).1 =
          twoBlockRefreshPoly (ℓ_op := 2 ^ r - 1) (2 ^ (r - 1)) S_in j) →
        ∀ (j₀ : Fin (2 ^ a)),
        let n := 2 ^ a
        let h_maj := 2 ^ (r - 1)
        ∃ pts : Fin n → Fin n → Fin q_rec →
            (Fin (n + n + twoBlockRandLen (2 ^ r - 1) a) → F2),
          recoverInputKeyReads pts ≤ 2 ^ (2 * (h_maj + 1) + 1) * n ^ 2 * (n + 1) * q_rec ∧
          (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
            (fun K_ref => recoverInputKey K_ref j₀ (fun r' => S_out r' j₀) pts ≠ S_in) ≤
          ((n * n : ℕ) : ℝ) * Real.exp (-2 * (1 / 2 - ermRate h_mask L_sum) ^ 2 * (q_rec : ℝ))) := by
  refine ⟨fun phi theta idxEquiv => gatePoly_eval_zeroCt phi theta idxEquiv,
    fun b_zero F_op hF0 =>
      ⟨fun S_out j => ((restrictZeroCt_keySwitch_dist b_zero F_op hF0).1 S_out).2 j,
       (restrictZeroCt_keySwitch_dist b_zero F_op hF0).2⟩,
    ?_, ?_⟩
  · intro a r k dStar h_mask L_sum q_rec hr hk hh _hd_deg hq1 hq_dual hroom
      K _ _ phi theta idxEquiv S_in S_out F_ref hF_eq j₀
    let ℓ := 2 ^ r - 1
    let h_maj := 2 ^ (r - 1)
    let n := 2 ^ a
    have hmaj_le : h_maj ≤ ℓ := by
      have hr_succ : r = (r - 1) + 1 := by omega
      have hp : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [hr_succ, pow_succ']
      have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
      dsimp only [ℓ, h_maj]; omega
    let freeSet := Finset.univ.filter
      (fun idx : Fin (ℓ * (k * a)) => ¬ (isBaseAlpha0 h_maj idx = true))
    have hcard_free : q_rec ≤ freeSet.card := by
      rw [card_filter_not_isBaseAlpha0 hmaj_le hk]
      dsimp only [ℓ, h_maj]
      omega
    let eFree : {x // x ∈ freeSet} ≃ Fin freeSet.card := Finset.equivFin freeSet
    let freePick : Fin q_rec ↪ Fin (ℓ * (k * a)) :=
      ⟨fun v => (eFree.symm ⟨v.1, v.2.trans_le hcard_free⟩).1,
       fun v₁ v₂ h => by
         have hsub : eFree.symm ⟨v₁.1, v₁.2.trans_le hcard_free⟩ =
             eFree.symm ⟨v₂.1, v₂.2.trans_le hcard_free⟩ := Subtype.ext h
         exact Fin.ext (Fin.mk.inj (eFree.symm.injective hsub))⟩
    have hfree_false : ∀ v : Fin q_rec, isBaseAlpha0 h_maj (freePick v) = false := by
      intro v
      have hmem := (eFree.symm ⟨v.1, v.2.trans_le hcard_free⟩).2
      have hnot := (Finset.mem_filter.mp hmem).2
      cases hb : isBaseAlpha0 h_maj (freePick v)
      · rfl
      · exact (hnot hb).elim
    let pts := binKeyRecQueries h_maj phi theta idxEquiv j₀ freePick
    obtain ⟨hinj, hev, hwt⟩ :=
      binKeyRecQueries_props hr hk phi theta idxEquiv S_in j₀ freePick hfree_false
    refine ⟨pts, ?_, ?_⟩
    · have hreads := recoverInputKeyReads_le pts hwt
      have hpow : 2 ^ (h_maj * a + 2) = 4 * n ^ h_maj := by
        dsimp only [n]
        rw [pow_add, Nat.mul_comm h_maj a, pow_mul, Nat.mul_comm]
        norm_num
      calc
        recoverInputKeyReads pts
          ≤ n * n * q_rec * ((n + 1) * 2 ^ (h_maj * a + 2)) := hreads
        _ = n * n * q_rec * ((n + 1) * (4 * n ^ h_maj)) := by rw [hpow]
        _ = 4 * n ^ (h_maj + 2) * (n + 1) * q_rec := reads_bin_arith n h_maj q_rec
    · refine recoverInputKey_prob_ne_le hh hq1 hq_dual S_in S_out F_ref j₀ pts hinj ?_
      intro i i₀ v
      rw [hF_eq j₀]
      exact hev i i₀ v
  · intro a r dStar h_mask L_sum q_rec hr hh _hd_deg hq1 hq_dual hq_n
      S_in S_out F_ref hF_eq j₀
    let n := 2 ^ a
    let h_maj := 2 ^ (r - 1)
    let vPick : Fin q_rec ↪ Fin n :=
      ⟨fun v => ⟨v.1, v.2.trans_le hq_n⟩,
       fun v₁ v₂ h => Fin.ext (Fin.mk.inj h)⟩
    let pts := twoBKeyRecQueries (ℓ := 2 ^ r - 1) h_maj j₀ vPick
    obtain ⟨hinj, hev, hwt⟩ := twoBKeyRecQueries_props hr S_in j₀ vPick
    refine ⟨pts, ?_, ?_⟩
    · calc
        recoverInputKeyReads pts
          ≤ n * n * q_rec * ((n + 1) * 2 ^ (2 * (h_maj + 1) + 1)) :=
            recoverInputKeyReads_le pts hwt
        _ = 2 ^ (2 * (h_maj + 1) + 1) * n ^ 2 * (n + 1) * q_rec :=
            reads_twoB_arith n (2 ^ (2 * (h_maj + 1) + 1)) q_rec
    · refine recoverInputKey_prob_ne_le hh hq1 hq_dual S_in S_out F_ref j₀ pts hinj ?_
      intro i i₀ v
      rw [hF_eq j₀]
      exact hev i i₀ v


open Filter

/-! ### 1. Proposition 7.5(2) Logarithmic Query Instantiation (`KeyCascade.lean`, `security.tex:111`) -/

private lemma bernoulli_one_sub_le_b5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ L : ℕ, 1 - (L : ℝ) * x ≤ (1 - x) ^ L
  | 0 => by simp
  | L + 1 => by
      have ih := bernoulli_one_sub_le_b5 hx0 hx1 L
      have h1x : 0 ≤ 1 - x := by linarith only [hx1]
      have hmul := mul_le_mul_of_nonneg_right ih h1x
      rw [pow_succ]
      push_cast
      have hsq : 0 ≤ (L : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg L) (sq_nonneg x)
      nlinarith only [hmul, hsq]

private lemma ermRate_le_eighth_of_eight_mul_b5 {h_mask L_sum : ℕ}
    (hh : 2 ≤ h_mask) (h8 : 8 * L_sum ≤ 2 ^ h_mask) :
    ermRate h_mask L_sum ≤ 1 / 8 := by
  unfold ermRate
  let x : ℝ := 2 * ((1 / 2 : ℝ) ^ h_mask)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    have hpow : (1 / 2 : ℝ) ^ h_mask ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
    linarith only [hpow]
  have hbern := bernoulli_one_sub_le_b5 hx0 hx1 L_sum
  have hLx : (L_sum : ℝ) * x ≤ 1 / 4 := by
    dsimp [x]
    rw [one_div, inv_pow]
    have h2h : (0 : ℝ) < (2 : ℝ) ^ h_mask := by positivity
    have h8r : (8 : ℝ) * (L_sum : ℝ) ≤ (2 : ℝ) ^ h_mask := by exact_mod_cast h8
    rw [show (L_sum : ℝ) * (2 * ((2 : ℝ) ^ h_mask)⁻¹) = (2 * (L_sum : ℝ)) / (2 : ℝ) ^ h_mask by ring]
    rw [div_le_iff₀ h2h]
    linarith only [h8r]
  linarith only [hbern, hLx]

private lemma key_cascade_exp_tail_le {a k_err q_rec : ℕ} {p γ C : ℝ}
    (_ha : 1 ≤ a) (hγ : 0 < γ) (hγp : γ ≤ 1 / 2 - p)
    (hC : (7 / 10 : ℝ) * ((k_err + 2 : ℕ) : ℝ) ≤ 2 * γ ^ 2 * C)
    (hq : C * (a : ℝ) ≤ (q_rec : ℝ)) :
    let n : ℕ := 2 ^ a
    ((n * n : ℕ) : ℝ) * Real.exp (-2 * (1 / 2 - p) ^ 2 * (q_rec : ℝ)) ≤
      ((n : ℝ)) ^ (-(k_err : ℝ)) := by
  dsimp only
  let n : ℕ := 2 ^ a
  have hγ_sq : γ ^ 2 ≤ (1 / 2 - p) ^ 2 := pow_le_pow_left₀ hγ.le hγp 2
  have hprod1 : 2 * γ ^ 2 * (C * (a : ℝ)) ≤ 2 * (1 / 2 - p) ^ 2 * (q_rec : ℝ) := by
    calc
      2 * γ ^ 2 * (C * (a : ℝ)) ≤ 2 * γ ^ 2 * (q_rec : ℝ) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ 2 * (1 / 2 - p) ^ 2 * (q_rec : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hγ_sq (by norm_num)) (Nat.cast_nonneg _)
  have hexp_le :
      Real.exp (-2 * (1 / 2 - p) ^ 2 * (q_rec : ℝ)) ≤
        (2 : ℝ) ^ (-(((k_err + 2 : ℕ) : ℝ) * (a : ℝ))) := by
    have h1 : -2 * (1 / 2 - p) ^ 2 * (q_rec : ℝ) ≤ -(2 * γ ^ 2 * (C * (a : ℝ))) := by
      linarith only [hprod1]
    refine (Real.exp_le_exp.mpr h1).trans ?_
    have hCa_nn : 0 ≤ 2 * γ ^ 2 * (C * (a : ℝ)) := by
      have h2C : 0 ≤ 2 * γ ^ 2 * C := le_trans (by positivity) hC
      have hmul := mul_le_mul_of_nonneg_left (Nat.cast_nonneg a) h2C
      linarith only [hmul]
    refine (exp_neg_le_two_rpow_ten_sevenths hCa_nn).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hmul_a := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg a)
    have h10 : ((k_err + 2 : ℕ) : ℝ) * (a : ℝ) ≤
        (10 / 7 : ℝ) * (2 * γ ^ 2 * (C * (a : ℝ))) := by
      linarith only [hmul_a]
    linarith only [h10]
  have hnn_eq : ((n * n : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (a : ℝ)) := by
    dsimp [n]
    rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    congr 2; push_cast; ring
  have hnrpow : ((n : ℝ)) ^ (-(k_err : ℝ)) = (2 : ℝ) ^ (-(k_err : ℝ) * (a : ℝ)) := by
    dsimp [n]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) a,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hnn_eq, hnrpow]
  calc
    (2 : ℝ) ^ (2 * (a : ℝ)) * Real.exp (-2 * (1 / 2 - p) ^ 2 * (q_rec : ℝ))
      ≤ (2 : ℝ) ^ (2 * (a : ℝ)) * (2 : ℝ) ^ (-(((k_err + 2 : ℕ) : ℝ) * (a : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (2 * (a : ℝ) + (-(((k_err + 2 : ℕ) : ℝ) * (a : ℝ)))) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (-(k_err : ℝ) * (a : ℝ)) := by
        congr 1; push_cast; ring

/-- **Proposition 7.5(2) Logarithmic-Query Input-Key Recovery** (`security.tex:111`):
Instantiates `prop_key_cascade` Item 2 at `q_rec = ⌈C log₂ n⌉ = ⌈C a⌉`:
1. Whenever `0 < γ ≤ 1/2 - ermRate h_mask L_sum` (in particular whenever `8 * L_sum ≤ 2 ^ h_mask`,
   where `γ = 3/8` and `C = 3 * (k_err + 2)` suffices), `q_rec = ⌈C log₂ n⌉` recovers all of
   `S_in ∈ 𝔽₂^{n × n}` with failure probability at most `n^{-k_err}` (`1 - n^{-Ω(1)}`), using
   `≤ 8 * n^{h_maj + 3} * ⌈C log₂ n⌉ = O(n^{h_maj + 3} log n)` coefficient reads under binary
   index encoding and `≤ 2^{2(h_maj + 1) + 2} * n^3 * ⌈C log₂ n⌉ = O(n^3 log n)` coefficient
   reads under two-block index encoding.
2. On the calibrated binary parameters (`r = 4`, `h_maj = 8`, `k = kMajCalib a`, `prmHMask a`),
   all query-room and dual-distance conditions hold automatically for all sufficiently large `a`. -/
theorem prop_key_cascade_log_queries :
    (∀ {a r k dStar h_mask L_sum k_err : ℕ} {γ C : ℝ},
      1 ≤ a → 1 ≤ r → 1 ≤ k → 2 ≤ h_mask →
      0 < γ → γ ≤ 1 / 2 - ermRate h_mask L_sum →
      (7 / 10 : ℝ) * ((k_err + 2 : ℕ) : ℝ) ≤ 2 * γ ^ 2 * C →
      let n : ℕ := 2 ^ a
      let h_maj : ℕ := 2 ^ (r - 1)
      let q_rec : ℕ := Nat.ceil (C * Real.logb 2 (n : ℝ))
      h_maj * a + 1 ≤ h_mask * dStar →
      q_rec ≤ 2 ^ (dStar + 1) - 1 →
      h_maj * a + q_rec ≤ (2 ^ r - 1) * (k * a) →
      ∀ {K : Type*} [Field K] [Fintype K]
        (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
        (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
        (S_in S_out : Matrix (Fin n) (Fin n) F2)
        (F_ref : Fin n → RM (h_mask * dStar) (n + n + (2 ^ r - 1) * (k * a))),
        (∀ j, (F_ref j).1 =
          refreshGatePoly (ℓ := 2 ^ r - 1) (k := k) h_maj phi theta idxEquiv S_in j) →
        ∀ (j₀ : Fin n),
        ∃ pts : Fin n → Fin n → Fin q_rec →
            (Fin (n + n + (2 ^ r - 1) * (k * a)) → F2),
          recoverInputKeyReads pts ≤ 8 * n ^ (h_maj + 3) * q_rec ∧
          (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
            (fun K_ref => recoverInputKey K_ref j₀ (fun r' => S_out r' j₀) pts ≠ S_in) ≤
          (n : ℝ) ^ (-(k_err : ℝ))) ∧
    (∀ {a r dStar h_mask L_sum k_err : ℕ} {γ C : ℝ},
      1 ≤ a → 2 ≤ r → 2 ≤ h_mask →
      0 < γ → γ ≤ 1 / 2 - ermRate h_mask L_sum →
      (7 / 10 : ℝ) * ((k_err + 2 : ℕ) : ℝ) ≤ 2 * γ ^ 2 * C →
      let n : ℕ := 2 ^ a
      let h_maj : ℕ := 2 ^ (r - 1)
      let q_rec : ℕ := Nat.ceil (C * Real.logb 2 (n : ℝ))
      3 * h_maj ≤ h_mask * dStar →
      q_rec ≤ 2 ^ (dStar + 1) - 1 →
      q_rec ≤ n →
      ∀ (S_in S_out : Matrix (Fin n) (Fin n) F2)
        (F_ref : Fin n → RM (h_mask * dStar) (n + n + twoBlockRandLen (2 ^ r - 1) a)),
        (∀ j, (F_ref j).1 =
          twoBlockRefreshPoly (ℓ_op := 2 ^ r - 1) h_maj S_in j) →
        ∀ (j₀ : Fin n),
        ∃ pts : Fin n → Fin n → Fin q_rec →
            (Fin (n + n + twoBlockRandLen (2 ^ r - 1) a) → F2),
          recoverInputKeyReads pts ≤ 2 ^ (2 * (h_maj + 1) + 2) * n ^ 3 * q_rec ∧
          (sampleKeySwitchKey (dStar := dStar) (h_mask := h_mask) (L_sum := L_sum) S_out F_ref).prob
            (fun K_ref => recoverInputKey K_ref j₀ (fun r' => S_out r' j₀) pts ≠ S_in) ≤
          (n : ℝ) ^ (-(k_err : ℝ))) ∧
    (∀ {h_mask L_sum : ℕ}, 2 ≤ h_mask → 8 * L_sum ≤ 2 ^ h_mask →
      (3 / 8 : ℝ) ≤ 1 / 2 - ermRate h_mask L_sum) ∧
    (∀ (k_err : ℕ),
      let C : ℝ := 3 * ((k_err + 2 : ℕ) : ℝ)
      ∀ᶠ a : ℕ in atTop,
        let n : ℕ := 2 ^ a
        let q_rec : ℕ := Nat.ceil (C * Real.logb 2 (n : ℝ))
        1 ≤ q_rec ∧
        q_rec ≤ 2 ^ (dStarCalib 8 a (prmHMask a) + 1) - 1 ∧
        8 * a + q_rec ≤ 15 * (kMajCalib a * a) ∧
        q_rec ≤ n) := by
  have hlog_pow : ∀ a : ℕ, Real.logb 2 (((2 ^ a : ℕ) : ℝ)) = (a : ℝ) := fun a => by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hq_pos_of : ∀ {a k_err : ℕ} {γ C : ℝ},
      1 ≤ a → 0 < γ → (7 / 10 : ℝ) * ((k_err + 2 : ℕ) : ℝ) ≤ 2 * γ ^ 2 * C →
      1 ≤ Nat.ceil (C * (a : ℝ)) := by
    intro a k_err γ C ha hγ hC
    have hC_pos : 0 < C := by
      by_contra hle
      have h1 : 2 * γ ^ 2 * C ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [hle])
      have h2 : (0 : ℝ) < (7 / 10 : ℝ) * ((k_err + 2 : ℕ) : ℝ) := by positivity
      linarith only [hC, h1, h2]
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hC_pos ha_pos))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a r k dStar h_mask L_sum k_err γ C ha hr hk hh hγ hγp hC
    dsimp only
    rw [hlog_pow a]
    intro hd_deg hq_dual hroom K _ _ phi theta idxEquiv S_in S_out F_ref hF_eq j₀
    have hq1 : 1 ≤ Nat.ceil (C * (a : ℝ)) := hq_pos_of ha hγ hC
    obtain ⟨pts, hreads, herr⟩ :=
      prop_key_cascade.{0, _}.2.2.1 hr hk hh hd_deg hq1 hq_dual hroom phi theta idxEquiv S_in S_out F_ref hF_eq j₀
    refine ⟨pts, ?_, herr.trans (key_cascade_exp_tail_le ha hγ hγp hC (Nat.le_ceil _))⟩
    have hn2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    calc
      recoverInputKeyReads pts
        ≤ 4 * (2 ^ a) ^ (2 ^ (r - 1) + 2) * (2 ^ a + 1) * Nat.ceil (C * (a : ℝ)) := hreads
      _ ≤ 4 * (2 ^ a) ^ (2 ^ (r - 1) + 2) * (2 * 2 ^ a) * Nat.ceil (C * (a : ℝ)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 8 * (2 ^ a) ^ (2 ^ (r - 1) + 3) * Nat.ceil (C * (a : ℝ)) := by
          rw [show 2 ^ (r - 1) + 3 = (2 ^ (r - 1) + 2) + 1 by omega, pow_succ]; ring
  · intro a r dStar h_mask L_sum k_err γ C ha hr hh hγ hγp hC
    dsimp only
    rw [hlog_pow a]
    intro hd_deg hq_dual hq_n S_in S_out F_ref hF_eq j₀
    have hq1 : 1 ≤ Nat.ceil (C * (a : ℝ)) := hq_pos_of ha hγ hC
    obtain ⟨pts, hreads, herr⟩ :=
      prop_key_cascade.{0, 0}.2.2.2 hr hh hd_deg hq1 hq_dual hq_n S_in S_out F_ref hF_eq j₀
    refine ⟨pts, ?_, herr.trans (key_cascade_exp_tail_le ha hγ hγp hC (Nat.le_ceil _))⟩
    have hn2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    calc
      recoverInputKeyReads pts
        ≤ 2 ^ (2 * (2 ^ (r - 1) + 1) + 1) * (2 ^ a) ^ 2 * (2 ^ a + 1) * Nat.ceil (C * (a : ℝ)) := hreads
      _ ≤ 2 ^ (2 * (2 ^ (r - 1) + 1) + 1) * (2 ^ a) ^ 2 * (2 * 2 ^ a) * Nat.ceil (C * (a : ℝ)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 2 ^ (2 * (2 ^ (r - 1) + 1) + 2) * (2 ^ a) ^ 3 * Nat.ceil (C * (a : ℝ)) := by
          rw [pow_succ' 2 (2 * (2 ^ (r - 1) + 1) + 1)]; ring
  · intro h_mask L_sum hh h8
    have hp := ermRate_le_eighth_of_eight_mul_b5 hh h8
    linarith only [hp]
  · intro k_err
    let C_nat : ℕ := 3 * (k_err + 2)
    filter_upwards [eventually_ge_atTop (max 32 (2 ^ (C_nat + 17)))] with a ha
    dsimp only
    rw [hlog_pow a]
    have ha32 : 32 ≤ a := (le_max_left _ _).trans ha
    have ha8 : 8 ≤ a := by omega
    have ha_powC : 2 ^ (C_nat + 17) ≤ a := (le_max_right _ _).trans ha
    have hC_eq : (3 : ℝ) * ((k_err + 2 : ℕ) : ℝ) * (a : ℝ) = ((C_nat * a : ℕ) : ℝ) := by
      dsimp [C_nat]; push_cast; ring
    rw [hC_eq, Nat.ceil_natCast]
    have hq1 : 1 ≤ C_nat * a := Nat.mul_pos (by dsimp [C_nat]; omega) (by omega)
    let u := Nat.clog 2 a
    have hu_ge : C_nat + 17 ≤ u :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (ha_powC.trans (Nat.le_pow_clog (by decide : 1 < 2) a))
    have h2u_le_2a : 2 ^ u ≤ 2 * a := by
      have hlt : 2 ^ (u - 1) < a := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega)
      have hu_eq : u = (u - 1) + 1 := by omega
      calc 2 ^ u = 2 * 2 ^ (u - 1) := by conv_lhs => rw [hu_eq, pow_succ']
        _ ≤ 2 * a := Nat.mul_le_mul_left 2 hlt.le
    have hu4 : u ^ 4 ≤ 2 * a := (pow_four_le_two_pow (by omega : 16 ≤ u)).trans h2u_le_2a
    have hh_le : prmHMask a ≤ 4 * u := prmHMask_le_four_clog ha8
    have hd_ge : u + C_nat + 1 ≤ dStarCalib 8 a (prmHMask a) := by
      unfold dStarCalib
      have hh10 : 10 ≤ prmHMask a := prmHMask_ge_ten ha8
      have hmul : prmHMask a * (u + C_nat + 2) ≤ 8 * a := by
        have h1 : u + C_nat + 2 ≤ 2 * u := by omega
        have h2 : 8 ≤ u ^ 2 := by nlinarith only [hu_ge]
        calc
          prmHMask a * (u + C_nat + 2) ≤ (4 * u) * (2 * u) := Nat.mul_le_mul hh_le h1
          _ = 8 * u ^ 2 := by ring
          _ ≤ (u ^ 2) * (u ^ 2) := Nat.mul_le_mul_right _ h2
          _ = u ^ 4 := by ring
          _ ≤ 2 * a := hu4
          _ ≤ 8 * a := by omega
      let mq := (u + C_nat + 2) / 2
      have hq : mq ≤ (8 * a + 1 + (2 * prmHMask a - 1)) / (2 * prmHMask a) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * prmHMask a)]
        have h2 : mq * (2 * prmHMask a) ≤ prmHMask a * (u + C_nat + 2) := by
          have : 2 * mq ≤ u + C_nat + 2 := Nat.mul_div_le (u + C_nat + 2) 2
          calc mq * (2 * prmHMask a) = prmHMask a * (2 * mq) := by ring
            _ ≤ prmHMask a * (u + C_nat + 2) := Nat.mul_le_mul_left _ this
        omega
      have h2q : u + C_nat + 1 ≤ 2 * mq := by dsimp [mq]; omega
      exact (h2q.trans (Nat.mul_le_mul_left 2 hq)).trans (le_max_right 8 _)
    have hq_dual : C_nat * a ≤ 2 ^ (dStarCalib 8 a (prmHMask a) + 1) - 1 := by
      have h1 : (C_nat + 1) * a ≤ 2 ^ (u + C_nat + 1) := by
        rw [show u + C_nat + 1 = (C_nat + 1) + u by omega, pow_add]
        exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_pow_clog (by decide : 1 < 2) a)
      have h2 : 2 ^ (u + C_nat + 1) ≤ 2 ^ (dStarCalib 8 a (prmHMask a) + 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h3 := h1.trans h2
      have : C_nat * a + 1 ≤ (C_nat + 1) * a := by nlinarith only [ha32]
      omega
    have hC_lt_a : C_nat ≤ a := by
      have h1 : C_nat ≤ 2 ^ (C_nat + 17) :=
        (show C_nat ≤ C_nat + 17 by omega).trans Nat.lt_two_pow_self.le
      exact h1.trans ha_powC
    have ha5 : a ^ 5 ≤ 2 ^ a := pow_five_le_two_pow ha32
    have ha2_n : a * a ≤ 2 ^ a := by
      calc a * a = a ^ 2 := (sq a).symm
        _ ≤ a ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ 2 ^ a := ha5
    have hq_le_n : C_nat * a ≤ 2 ^ a :=
      (Nat.mul_le_mul_right a hC_lt_a).trans ha2_n
    obtain ⟨⟨hm_lo, _⟩, _⟩ := kMajCalib_kNandCalib_bounds ha8
    have hroom : 8 * a + C_nat * a ≤ 15 * (kMajCalib a * a) := by
      have h8a : 8 * a ≤ 2 ^ a := by
        calc 8 * a ≤ a * a := Nat.mul_le_mul_right a ha8
          _ ≤ 2 ^ a := ha2_n
      omega
    exact ⟨hq1, hq_dual, hroom, hq_le_n⟩


end RMCompactHE
