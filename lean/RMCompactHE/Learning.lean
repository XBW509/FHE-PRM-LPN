import RMCompactHE.Security

/-! # Remark 7.1. Distribution-free weak learning and IND-CPA

The success and confidence quantifiers follow Brakerski, Definition 2.4
(https://eprint.iacr.org/2012/225.pdf). The proof uses fresh correctness and
IND-CPA directly. It does not assume errorless decryption. As for Theorem 7.4,
the computational premise is expressed using CompModel.
-/

namespace RMCompactHE.Learning
open scoped Classical
noncomputable section

variable {X : Type} {t : ℕ}
abbrev Learner (X : Type) (t : ℕ) := (Fin t → X × F2) → FinDist (X → F2)

/-- Samples are IID. The second coordinate of the source is hidden and ignored
when forming both training and test labels. The target function supplies them. -/
def succeeds (A : Learner X t) (f : X → F2) (γ : ℝ) : Prop :=
  ∀ d : FinDist (X × F2),
    γ ≤ ((FinDist.piFin fun _ : Fin t => d).bind fun xs =>
      A (fun i => ((xs i).1, f (xs i).1))).prob
      (fun h => 1/2 + γ ≤ d.prob (fun z => h z.1 = f z.1))

def labeled (E : F2 → FinDist X) : FinDist (X × F2) :=
  (FinDist.ber (1/2) (by norm_num) (by norm_num)).bind fun b =>
    (E b).map fun x => (x,b)

def loss (E : F2 → FinDist X) (f : X → F2) : ℝ :=
  (labeled E).prob (fun z => f z.1 ≠ z.2)

def gap (E : F2 → FinDist X) (h : X → F2) : ℝ :=
  (E 1).prob (fun x => h x = 1) - (E 0).prob (fun x => h x = 1)

def hypotheses (A : Learner X t) (E : F2 → FinDist X) :=
  (FinDist.piFin fun _ : Fin t => labeled E).bind A

private lemma balanced (E : F2 → FinDist X) (f : X → F2) :
    loss E f = (1/2) * (E 0).prob (fun x => f x ≠ 0) +
      (1/2) * (E 1).prob (fun x => f x ≠ 1) := by
  simp only [loss, labeled, FinDist.prob_bind, FinDist.expect_ber, FinDist.prob_map]
  ring

private lemma accuracy (E : F2 → FinDist X) (h : X → F2) :
    (labeled E).prob (fun z => h z.1 = z.2) = (1 + gap E h) / 2 := by
  have h0 : (fun x => h x ≠ 0) = (fun x => h x = 1) := by
    funext x
    rcases f2_eq_zero_or_one (h x) with hx | hx <;> simp [hx]
  have hl := balanced E h
  rw [h0, show (E 1).prob (fun x => h x ≠ 1) =
    1 - (E 1).prob (fun x => h x = 1) from FinDist.prob_compl _ _] at hl
  have hc : loss E h = 1 - (labeled E).prob (fun z => h z.1 = z.2) :=
    FinDist.prob_compl _ _
  unfold gap
  linarith

/-- Errors on the t training labels and the held-out label are accounted for
separately. Squaring keeps the confidence term even for random hypotheses. -/
theorem moment_bound (A : Learner X t) (E : F2 → FinDist X) (f : X → F2)
    {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (hs : succeeds A f γ) :
    γ^3 ≤ (hypotheses A E).expect (fun h => gap E h ^ 2) + (t + 2 : ℝ) * loss E f := by
  let d := labeled E
  let good := fun h : X → F2 => 1/2 + γ ≤ d.prob (fun z => h z.1 = f z.1)
  let samples := FinDist.piFin fun _ : Fin t => d
  have hbad : samples.prob (fun xs => ¬ ∀ i, f (xs i).1 = (xs i).2) ≤ t * loss E f := by
    refine (piFin_prob_not_forall_le (fun _ : Fin t => d) (fun _ z => f z.1 = z.2)).trans ?_
    simp [loss, d, Ne]
  have hp : γ ≤ t * loss E f + (hypotheses A E).prob good := by
    refine (hs d).trans ?_
    rw [FinDist.prob_bind, hypotheses, FinDist.prob_bind]
    refine le_trans ?_ (add_le_add hbad le_rfl)
    unfold FinDist.prob
    rw [← FinDist.expect_add]
    apply FinDist.expect_mono
    intro xs
    by_cases hx : ∀ i, f (xs i).1 = (xs i).2
    · have he : (fun i => ((xs i).1, f (xs i).1)) = xs :=
        funext fun i => Prod.ext rfl (hx i)
      rw [he, if_neg (not_not.mpr hx), zero_add]
      exact le_rfl
    · rw [if_pos hx]
      exact (FinDist.prob_le_one _ good).trans (le_add_of_nonneg_right (FinDist.prob_nonneg _ good))
  have hloss : 0 ≤ loss E f := FinDist.prob_nonneg _ _
  have hpoint : ∀ h : X → F2,
      γ^2 * (if good h then (1:ℝ) else 0) ≤ gap E h ^ 2 + 2 * loss E f := by
    intro h
    split
    next hg =>
      have he : 1/2 + γ ≤ d.prob (fun z => h z.1 = z.2) + loss E f := by
        refine le_trans (show 1/2 + γ ≤ d.prob (fun z => h z.1 = f z.1) from hg)
          ((FinDist.prob_mono d ?_).trans
            (FinDist.prob_or_le d (fun z => h z.1 = z.2) (fun z => f z.1 ≠ z.2)))
        intro z hz
        by_cases hf : f z.1 = z.2
        · exact Or.inl (hz.trans hf)
        · exact Or.inr hf
      unfold d at he
      rw [accuracy] at he
      by_cases ht : γ ≤ gap E h
      · nlinarith
      · nlinarith [sq_nonneg (gap E h)]
    next => nlinarith [sq_nonneg (gap E h)]
  have hm := FinDist.expect_mono (hypotheses A E) hpoint
  rw [FinDist.expect_smul, FinDist.expect_add, FinDist.expect_const] at hm
  have hprob : (hypotheses A E).expect (fun h => if good h then (1:ℝ) else 0) =
      (hypotheses A E).prob good := by
    unfold FinDist.prob
    apply FinDist.expect_congr
    intro h _
    by_cases h' : good h <;> simp [h']
  rw [hprob] at hm
  have ht := mul_le_mul_of_nonneg_right (show γ^2 ≤ 1 by nlinarith)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hloss)
  nlinarith only [hm, ht, mul_le_mul_of_nonneg_left hp (sq_nonneg γ)]

private lemma exchange {Y : Type} (d : FinDist X) (e : FinDist Y) (g : X → Y → ℝ) :
    d.expect (fun x => e.expect (g x)) = e.expect (fun y => d.expect (fun x => g x y)) := by
  unfold FinDist.expect Finsupp.sum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A bounded public statistic. It averages over training and the learner's
randomness, never over any information given to the learner about the secret. -/
def score (A : Learner X t) (E : F2 → FinDist X) (x : X) : ℝ :=
  (hypotheses A E).expect fun h => (1/2 : ℝ) +
    (gap E h / 2) * (if h x = 1 then 1 else 0)

private lemma score_identity (A : Learner X t) (E : F2 → FinDist X) :
    (hypotheses A E).expect (fun h => gap E h ^ 2) =
      2 * ((E 1).expect (score A E) - (E 0).expect (score A E)) := by
  unfold score
  rw [exchange (E 1), exchange (E 0), ← FinDist.expect_sub, ← FinDist.expect_smul]
  apply FinDist.expect_congr
  intro h _
  rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_const, FinDist.expect_const,
    FinDist.expect_smul, FinDist.expect_smul]
  have he (b : F2) : (E b).expect (fun x => if h x = 1 then (1:ℝ) else 0) =
      (E b).prob (fun x => h x = 1) := by
    unfold FinDist.prob
    apply FinDist.expect_congr
    intro x _
    by_cases hx : h x = 1 <;> simp [hx]
  rw [he, he]
  unfold gap
  ring

/-- Model-relative weak learnability of fresh decryption. Sample count and
the reciprocals of both edge and confidence have a common polynomial bound.
As in the scheme specification, efficient computations must be admissible
in the chosen model. Here this is required of the complete public score. -/
def WeaklyLearnable (s : LeveledHEScheme) (M : CompModel) : Prop :=
  ∃ k l₀ : ℕ, ∀ l ≥ l₀, ∃ (t : ℕ) (A : Learner (s.CT0 l 0) t), t ≤ l^k ∧
    (∀ sk, succeeds A (s.decFresh (lam := l) (L := 0) sk) (1 / (l : ℝ)^k)) ∧
    ∃ D : FinDist.Distinguisher (s.PK l 0 × s.EVK l 0 × s.CT0 l 0),
      M.Admissible D ∧ D.time ≤ l^k ∧ D.acc = fun z => score A (s.enc z.1) z.2.2

private lemma numerical {l k t : ℕ} (hl : 6 ≤ l) (ht : t ≤ l^k)
    {x y : ℝ} (hx : x ≤ 1 / (l : ℝ)^(4*k+1)) (hy : y ≤ 1 / (l : ℝ)^(4*k+1)) :
    2*x + (t+2 : ℝ)*y < (1 / (l:ℝ)^k)^3 := by
  have hl' : (6:ℝ) ≤ l := by exact_mod_cast hl
  have ht' : (t:ℝ) ≤ (l:ℝ)^k := by exact_mod_cast ht
  have hk : 1 ≤ (l:ℝ)^k := one_le_pow₀ (by linarith)
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
    (mul_le_mul_of_nonneg_left hy (by positivity))) ?_
  rw [pow_succ, pow_mul' (l:ℝ) 4 k]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (l:ℝ)^k)]

/-- Any scheme satisfying Definition 3.5 excludes weak learners in this model.
The depth-zero key already suffices for the fresh-decryption family. -/
theorem no_weak_learner {s : LeveledHEScheme} {M : CompModel} (hs : LeveledHESpec s M) :
    ¬ WeaklyLearnable s M := by
  rintro ⟨k, l₀, h⟩
  obtain ⟨adv, ha, hadv⟩ := hs.2.2.2 0 k
  obtain ⟨err, _, he, _, hf⟩ := hs.1 0 0
  obtain ⟨l₁, h₁⟩ := ha (4*k+1)
  obtain ⟨l₂, h₂⟩ := he (4*k+1)
  let l := max (max 6 l₀) (max l₁ l₂)
  have hl : 6 ≤ l := by unfold l; omega
  obtain ⟨t, A, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
  have hnum := numerical hl ht
    ((le_abs_self _).trans (h₁ l (by unfold l; omega)))
    ((le_abs_self _).trans (h₂ l (by unfold l; omega)))
  have hav := hadv l 0 (by simp) D hd htime
  rw [hacc, FinDist.adv, indCpaDist, indCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
  simp only [FinDist.expect_map] at hav
  let keys := s.keygen l 0
  let C : LayeredCircuit 1 0 := ⟨fun _ => 1, rfl, by decide, fun i => Fin.elim0 i, 0⟩
  have hloss : keys.expect (fun q => loss (s.enc q.1) (s.decFresh q.2.2)) ≤ err l := by
    have hf' (b : F2) := (hf l 0 1 le_rfl (by simp) C
      (by simp [LayeredCircuit.size, C]) (fun _ => b)).1
    simp only [FinDist.prob_bind, FinDist.prob_map] at hf'
    simp only [balanced, FinDist.expect_add, FinDist.expect_smul]
    unfold keys
    linarith only [hf' 0, hf' 1]
  let γ := 1 / (l : ℝ)^k
  have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1:ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
  have hbound := FinDist.expect_mono keys (fun q =>
    moment_bound A (s.enc q.1) (s.decFresh q.2.2) (by unfold γ; positivity) hγ (hw q.2.2))
  simp only [score_identity, FinDist.expect_add, FinDist.expect_smul,
    FinDist.expect_sub, FinDist.expect_const] at hbound
  have h' := (le_abs_self _).trans hav
  apply (not_lt_of_ge (hbound.trans (add_le_add (mul_le_mul_of_nonneg_left h' (by norm_num))
    (mul_le_mul_of_nonneg_left hloss (by positivity)))))
  exact hnum

/-- The two leveled families in the remark, at arbitrary positive scales. -/
theorem rem_brakerski_learning (M : CompModel)
    (hLPN : SubexpLowNoiseLPNAssumption M) (hPRM : QuasiPolyPRMLPNAssumption M)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let bin := mkLeveledHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (hn₀PartB1_pos c₁)
      (fun l => binCorCfgFamily (aPartB1 c₁ l) (n₀PartB1 c₁ l))
    let two := mkLeveledHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (hn₀PartB2_pos c₂)
      (fun l => twoBCorCfgFamily (aPartB2 c₂ l) (n₀PartB2 c₂ l))
    ¬ WeaklyLearnable bin M ∧ ¬ WeaklyLearnable two M :=
  ⟨no_weak_learner ((cor_fhe_cpa_part_b1 M hc₁).2.1 hLPN hPRM).1,
   no_weak_learner ((cor_fhe_cpa_part_b2 M hc₂).2.1 hLPN hPRM).1⟩

end
end RMCompactHE.Learning
