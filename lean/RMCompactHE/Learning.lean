import RMCompactHE.Security
import RMCompactHE.PaperAlgorithm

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

/-- Distribution-free weak PAC success on ordinary examples. Both training
labels and test labels are supplied by the target, with no hidden tag. -/
def pacSuccess (A : Learner X t) (f : X → F2) (γ : ℝ) : Prop :=
  ∀ d : FinDist X, γ ≤ ((FinDist.piFin fun _ : Fin t => d).bind fun xs =>
    A (fun i => (xs i, f (xs i)))).prob
      (fun h => 1/2 + γ ≤ d.prob (fun x => h x = f x))

/-- Auxiliary tags used to couple noisy training do not strengthen the
learning hypothesis. The entire IID sample law projects to its marginal. -/
theorem succeeds_iff_pac (A : Learner X t) (f : X → F2) (γ : ℝ) :
    succeeds A f γ ↔ pacSuccess A f γ := by
  constructor
  · intro h d
    specialize h (d.map fun x => (x, (0 : F2)))
    rw [← piFin_map (fun _ : Fin t => d) (fun x => (x, (0 : F2)))] at h
    simpa only [FinDist.prob_bind, FinDist.prob_map, FinDist.expect_map] using h
  · intro h d
    specialize h (d.map Prod.fst)
    rw [← piFin_map (fun _ : Fin t => d) Prod.fst] at h
    simpa only [FinDist.prob_bind, FinDist.prob_map, FinDist.expect_map] using h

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

/-- Public input of the scoring experiment: public key, depth-zero evaluation
key and fresh ciphertext. -/
abbrev PubIn (s : LeveledHEScheme) (l : ℕ) : Type := s.PK l 0 × s.EVK l 0 × s.CT0 l 0

/-- A concrete specialization of the learning result. The public scoring
experiment is implemented by a randomized layered circuit. Its coin count,
depth and size are charged explicitly. There is no admissibility hypothesis
on the learner or on a distinguisher in this statement. -/
theorem no_pac_circuit {s : LeveledHEScheme} {M : CompModel} (hs : LeveledHESpec s M) :
    ¬ ∃ k l₀ : ℕ, ∀ l ≥ l₀, ∃ (t : ℕ) (A : Learner (s.CT0 l 0) t), t ≤ l^k ∧
      (∀ sk, pacSuccess A (s.decFresh (lam := l) (L := 0) sk) (1 / (l : ℝ)^k)) ∧
      ∃ (r L : ℕ) (C : LayeredCircuit (BitEncoding.bitLen (PubIn s l) + r) L),
        1 + r + L + C.size ≤ l^k ∧
        ∀ z : PubIn s l, (FinDist.unifType (Fin r → F2)).prob
          (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
          score A (s.enc z.1) z.2.2 := by
  rintro ⟨k, l₀, h⟩
  apply no_weak_learner hs
  refine ⟨k, l₀, fun l hl => ?_⟩
  obtain ⟨t, A, ht, hw, r, L, C, htime, hacc⟩ := h l hl
  exact ⟨t, A, ht, fun sk => (succeeds_iff_pac _ _ _).mpr (hw sk),
    distinguisherOfLayeredCircuit (α := PubIn s l) C,
    M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit (α := PubIn s l) C),
    htime, funext fun z => by
      rw [← hacc z]
      simp only [distinguisherOfLayeredCircuit, FinDist.prob]
      congr 1
      funext coins
      split_ifs <;> rfl⟩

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


open scoped BigOperators

private lemma piFin_one_expect {α : Type*} (d : FinDist α) (F : (Fin 1 → α) → ℝ) :
    (FinDist.piFin fun _ : Fin 1 => d).expect F = d.expect (fun x => F (fun _ => x)) := by
  unfold FinDist.piFin
  simp only [FinDist.expect_bind, FinDist.expect_map]
  refine FinDist.expect_congr d fun x _ => ?_
  unfold FinDist.piFin
  rw [FinDist.expect_pure]
  congr 1
  funext i; rw [Fin.eq_zero i]; rfl

private lemma numerical_b2 {l k t : ℕ} (hl : 6 ≤ l) (ht : t ≤ l ^ k)
    {x y : ℝ} (hx : x ≤ 1 / (l : ℝ) ^ (4 * k + 1)) (hy : y ≤ 1 / (l : ℝ) ^ (4 * k + 1)) :
    2 * x + (t + 2 : ℝ) * y < (1 / (l : ℝ) ^ k) ^ 3 := by
  have hl' : (6 : ℝ) ≤ l := by exact_mod_cast hl
  have ht' : (t : ℝ) ≤ (l : ℝ) ^ k := by exact_mod_cast ht
  have hk : 1 ≤ (l : ℝ) ^ k := one_le_pow₀ (by linarith)
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
    (mul_le_mul_of_nonneg_left hy (by positivity))) ?_
  rw [pow_succ, pow_mul' (l : ℝ) 4 k]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (l : ℝ) ^ k)]

private lemma score_identity_b2 {X : Type} {t : ℕ} (A : Learner X t) (E : F2 → FinDist X) :
    (hypotheses A E).expect (fun h => gap E h ^ 2) =
      2 * ((E 1).expect (score A E) - (E 0).expect (score A E)) := by
  have hex : ∀ (d : FinDist X) (e : FinDist (X → F2))
      (g : X → (X → F2) → ℝ),
      d.expect (fun x => e.expect (g x)) = e.expect (fun y => d.expect (fun x => g x y)) := by
    intro d e g
    unfold FinDist.expect Finsupp.sum
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold score
  rw [hex (E 1), hex (E 0), ← FinDist.expect_sub, ← FinDist.expect_smul]
  apply FinDist.expect_congr
  intro h _
  rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_const, FinDist.expect_const,
    FinDist.expect_smul, FinDist.expect_smul]
  have he (b : F2) : (E b).expect (fun x => if h x = 1 then (1 : ℝ) else 0) =
      (E b).prob (fun x => h x = 1) := by
    unfold FinDist.prob
    apply FinDist.expect_congr
    intro x _; by_cases hx : h x = 1 <;> simp [hx]
  rw [he, he]; unfold gap; ring

private lemma balanced_b2 {X : Type} (E : F2 → FinDist X) (f : X → F2) :
    loss E f = (1 / 2 : ℝ) * (E 0).prob (fun x => f x ≠ 0) +
      (1 / 2 : ℝ) * (E 1).prob (fun x => f x ≠ 1) := by
  simp only [loss, labeled, FinDist.prob_bind, FinDist.expect_ber, FinDist.prob_map]
  ring

/-- Identity single-wire circuit of arbitrary depth `L` (consisting of `L` `.pass` gates). -/
def idCircuit (L : ℕ) : LayeredCircuit 1 L :=
  (⟨fun _ => 1, rfl, by decide, fun i => Fin.elim0 i, 0⟩ : LayeredCircuit 1 0).padToDepth (Nat.zero_le L)

lemma idCircuit_eval (L : ℕ) (inp : Fin 1 → F2) :
    (idCircuit L).eval inp = inp 0 := by
  unfold idCircuit
  rw [LayeredCircuit.eval_padToDepth]
  unfold LayeredCircuit.eval LayeredCircuit.layerVals
  rfl

lemma idCircuit_size (L : ℕ) :
    (idCircuit L).size = L := by
  unfold idCircuit
  rw [LayeredCircuit.size_padToDepth]
  simp [LayeredCircuit.size]

/-- Distribution of a depth-`L` evaluated ciphertext encrypting `b ∈ 𝔽₂` via `idCircuit L`. -/
def evalSingleBitDist (s : LeveledHEScheme) {l L : ℕ} (pk : s.PK l L) (evk : s.EVK l L) (b : F2) :
    FinDist (s.CTEval l L) :=
  (s.enc pk b).bind fun ct₀ => s.eval evk (idCircuit L) (fun _ => ct₀)

/-- Public statistic on `(pk, evk, ct₀)` for scoring a weak learner of `decEval` at depth `L`. -/
def evalPublicScore (s : LeveledHEScheme) {l L t : ℕ}
    (A : Learner (s.CTEval l L) t) (pk : s.PK l L) (evk : s.EVK l L) (ct₀ : s.CT0 l L) : ℝ :=
  (s.eval evk (idCircuit L) (fun _ => ct₀)).expect (score A (evalSingleBitDist s pk evk))

/-- Distribution-free weak PAC learnability of evaluated decryption `decEval` along a polynomial
depth schedule `L(λ) ≤ λ^{dL}` (`CompModel`-admissible public scoring). -/
def WeaklyLearnableEval (s : LeveledHEScheme) (M : CompModel) : Prop :=
  ∃ dL k l₀ : ℕ, ∀ l ≥ l₀, ∃ (L t : ℕ) (A : Learner (s.CTEval l L) t),
    L ≤ l ^ dL ∧ t ≤ l ^ k ∧
    (∀ sk, pacSuccess A (s.decEval (lam := l) (L := L) sk) (1 / (l : ℝ) ^ k)) ∧
    ∃ D : FinDist.Distinguisher (s.PK l L × s.EVK l L × s.CT0 l L),
      M.Admissible D ∧ D.time ≤ l ^ k ∧
      D.acc = fun z => evalPublicScore s A z.1 z.2.1 z.2.2

/-- **No weak PAC learner for evaluated decryption `decEval`** (`LeveledHESpec`, Remark 7.1). -/
theorem no_weak_learner_eval {s : LeveledHEScheme} {M : CompModel} (hs : LeveledHESpec s M) :
    ¬ WeaklyLearnableEval s M := by
  rintro ⟨dL, k, l₀, h⟩
  obtain ⟨adv, ha, hadv⟩ := hs.2.2.2 dL k
  obtain ⟨_, errEval, _, he, hf⟩ := hs.1 dL dL
  obtain ⟨l₁, h₁⟩ := ha (4 * k + 1)
  obtain ⟨l₂, h₂⟩ := he (4 * k + 1)
  let l := max (max 6 l₀) (max l₁ l₂)
  have hl : 6 ≤ l := by unfold l; omega
  obtain ⟨L, t, A, hL, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
  have hnum := numerical_b2 hl ht
    ((le_abs_self _).trans (h₁ l (by unfold l; omega)))
    ((le_abs_self _).trans (h₂ l (by unfold l; omega)))
  have hav := hadv l L hL D hd htime
  rw [hacc, FinDist.adv, indCpaDist, indCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
  simp only [FinDist.expect_map] at hav
  let keys := s.keygen l L
  have hloss : keys.expect (fun q => loss (evalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)) ≤
      errEval l := by
    have h1b : ∀ b : F2,
        keys.expect (fun q => (evalSingleBitDist s q.1 q.2.1 b).prob
          (fun x => s.decEval q.2.2 x ≠ b)) ≤ errEval l := by
      intro b
      have hf' := (hf l L 1 le_rfl hL (idCircuit L)
        (by rw [idCircuit_size]; exact hL) (fun _ => b)).2
      rw [idCircuit_eval] at hf'
      refine le_trans (le_of_eq ?_) hf'
      dsimp [keys, evalSingleBitDist]
      simp only [FinDist.prob_bind, FinDist.prob_map]
      refine FinDist.expect_congr _ fun ⟨pk, evk, sk⟩ _ => ?_
      dsimp only
      exact (piFin_one_expect (s.enc pk b)
        (fun cts => (s.eval evk (idCircuit L) cts).prob (fun x => ¬s.decEval sk x = b))).symm
    simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
    linarith only [h1b 0, h1b 1]
  let γ := 1 / (l : ℝ) ^ k
  have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
  have hbound := FinDist.expect_mono keys (fun q =>
    moment_bound A (evalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)
      (by unfold γ; positivity) hγ ((succeeds_iff_pac _ _ _).mpr (hw q.2.2)))
  have hscore_id : ∀ (pk : s.PK l L) (evk : s.EVK l L),
      (hypotheses A (evalSingleBitDist s pk evk)).expect
        (fun h => gap (evalSingleBitDist s pk evk) h ^ 2) =
      2 * ((s.enc pk 1).expect (evalPublicScore s A pk evk) -
           (s.enc pk 0).expect (evalPublicScore s A pk evk)) := by
    intro pk evk
    rw [score_identity_b2]
    dsimp [evalSingleBitDist, evalPublicScore]
    rw [FinDist.expect_bind, FinDist.expect_bind]
    rfl
  simp only [hscore_id, FinDist.expect_add, FinDist.expect_smul,
    FinDist.expect_sub, FinDist.expect_const] at hbound
  have h' := (le_abs_self _).trans hav
  exact (not_lt_of_ge (hbound.trans (add_le_add
    (mul_le_mul_of_nonneg_left h' (by norm_num))
    (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum

/-- Concrete circuit specialization for evaluated decryption `decEval` (zero admissibility premise). -/
theorem no_pac_circuit_eval {s : LeveledHEScheme} {M : CompModel} (hs : LeveledHESpec s M) :
    ¬ ∃ dL k l₀ : ℕ, ∀ l ≥ l₀, ∃ (L t : ℕ) (A : Learner (s.CTEval l L) t),
      L ≤ l ^ dL ∧ t ≤ l ^ k ∧
      (∀ sk, pacSuccess A (s.decEval (lam := l) (L := L) sk) (1 / (l : ℝ) ^ k)) ∧
      ∃ (r Lc : ℕ) (C : LayeredCircuit
          (BitEncoding.bitLen (s.PK l L × s.EVK l L × s.CT0 l L) + r) Lc),
        1 + r + Lc + C.size ≤ l ^ k ∧
        ∀ z : s.PK l L × s.EVK l L × s.CT0 l L,
          (FinDist.unifType (Fin r → F2)).prob
            (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
          evalPublicScore s A z.1 z.2.1 z.2.2 := by
  rintro ⟨dL, k, l₀, h⟩
  apply no_weak_learner_eval hs
  refine ⟨dL, k, l₀, fun l hl => ?_⟩
  obtain ⟨L, t, A, hL, ht, hw, r, Lc, C, htime, hacc⟩ := h l hl
  exact ⟨L, t, A, hL, ht, hw,
    distinguisherOfLayeredCircuit (α := s.PK l L × s.EVK l L × s.CT0 l L) C,
    M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
    htime, funext fun z => by
      rw [← hacc z]
      simp only [distinguisherOfLayeredCircuit, FinDist.prob]
      congr 1; funext coins; split_ifs <;> rfl⟩

/-- Weak PAC learnability of fresh and evaluated decryption under `RelaxedLeveledHESpec`
(Corollary 7.6(a)), allowing public scoring time up to `poly(λ, |evk|)`. -/
def WeaklyLearnableRelaxed (s : LeveledHEScheme) (M : CompModel) : Prop :=
  (∃ dL k l₀ : ℕ, ∀ l ≥ l₀, ∃ (L t : ℕ) (A : Learner (s.CT0 l L) t),
    L ≤ l ^ dL ∧ t ≤ l ^ k ∧
    (∀ sk, pacSuccess A (s.decFresh (lam := l) (L := L) sk) (1 / (l : ℝ) ^ k)) ∧
    ∃ D : FinDist.Distinguisher (s.PK l L × s.EVK l L × s.CT0 l L),
      M.Admissible D ∧ D.time ≤ (l + (s.bitEVK l L).bitLen) ^ k ∧
      D.acc = fun z => score A (s.enc z.1) z.2.2) ∨
  (∃ dL k l₀ : ℕ, ∀ l ≥ l₀, ∃ (L t : ℕ) (A : Learner (s.CTEval l L) t),
    L ≤ l ^ dL ∧ t ≤ l ^ k ∧
    (∀ sk, pacSuccess A (s.decEval (lam := l) (L := L) sk) (1 / (l : ℝ) ^ k)) ∧
    ∃ D : FinDist.Distinguisher (s.PK l L × s.EVK l L × s.CT0 l L),
      M.Admissible D ∧ D.time ≤ (l + (s.bitEVK l L).bitLen) ^ k ∧
      D.acc = fun z => evalPublicScore s A z.1 z.2.1 z.2.2)

theorem no_weak_learner_relaxed {s : LeveledHEScheme} {quasiExp : ℕ → ℝ} {M : CompModel}
    (hs : RelaxedLeveledHESpec s quasiExp M)
    (hevk : ∀ lam L, (s.bitEVK lam L).bitLen ≤ s.evkBitLen lam L) :
    ¬ WeaklyLearnableRelaxed s M := by
  rintro (⟨dL, k, l₀, h⟩ | ⟨dL, k, l₀, h⟩)
  · obtain ⟨adv, ha, hadv⟩ := hs.2.2.2 dL k
    obtain ⟨err, _, he, _, hf⟩ := hs.1 dL dL
    obtain ⟨l₁, h₁⟩ := ha (4 * k + 1)
    obtain ⟨l₂, h₂⟩ := he (4 * k + 1)
    let l := max (max 6 l₀) (max l₁ l₂)
    have hl : 6 ≤ l := by unfold l; omega
    obtain ⟨L, t, A, hL, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
    have hnum := numerical_b2 hl ht
      ((le_abs_self _).trans (h₁ l (by unfold l; omega)))
      ((le_abs_self _).trans (h₂ l (by unfold l; omega)))
    have htime' : D.time ≤ (l + s.evkBitLen l L) ^ k :=
      htime.trans (Nat.pow_le_pow_left (Nat.add_le_add_left (hevk l L) l) k)
    have hav := hadv l L hL D hd htime'
    rw [hacc, FinDist.adv, indCpaDist, indCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
    simp only [FinDist.expect_map] at hav
    let keys := s.keygen l L
    have hloss : keys.expect (fun q => loss (s.enc q.1) (s.decFresh q.2.2)) ≤ err l := by
      have hf' (b : F2) := (hf l L 1 le_rfl hL (idCircuit L)
        (by rw [idCircuit_size]; exact hL) (fun _ => b)).1
      simp only [FinDist.prob_bind, FinDist.prob_map] at hf'
      simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
      unfold keys
      linarith only [hf' 0, hf' 1]
    let γ := 1 / (l : ℝ) ^ k
    have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
    have hbound := FinDist.expect_mono keys (fun q =>
      moment_bound A (s.enc q.1) (s.decFresh q.2.2)
        (by unfold γ; positivity) hγ ((succeeds_iff_pac _ _ _).mpr (hw q.2.2)))
    simp only [score_identity_b2, FinDist.expect_add, FinDist.expect_smul,
      FinDist.expect_sub, FinDist.expect_const] at hbound
    have h' := (le_abs_self _).trans hav
    exact (not_lt_of_ge (hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left h' (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum
  · obtain ⟨adv, ha, hadv⟩ := hs.2.2.2 dL k
    obtain ⟨_, errEval, _, he, hf⟩ := hs.1 dL dL
    obtain ⟨l₁, h₁⟩ := ha (4 * k + 1)
    obtain ⟨l₂, h₂⟩ := he (4 * k + 1)
    let l := max (max 6 l₀) (max l₁ l₂)
    have hl : 6 ≤ l := by unfold l; omega
    obtain ⟨L, t, A, hL, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
    have hnum := numerical_b2 hl ht
      ((le_abs_self _).trans (h₁ l (by unfold l; omega)))
      ((le_abs_self _).trans (h₂ l (by unfold l; omega)))
    have htime' : D.time ≤ (l + s.evkBitLen l L) ^ k :=
      htime.trans (Nat.pow_le_pow_left (Nat.add_le_add_left (hevk l L) l) k)
    have hav := hadv l L hL D hd htime'
    rw [hacc, FinDist.adv, indCpaDist, indCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
    simp only [FinDist.expect_map] at hav
    let keys := s.keygen l L
    have hloss : keys.expect (fun q => loss (evalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)) ≤
        errEval l := by
      have h1b : ∀ b : F2,
          keys.expect (fun q => (evalSingleBitDist s q.1 q.2.1 b).prob
            (fun x => s.decEval q.2.2 x ≠ b)) ≤ errEval l := by
        intro b
        have hf' := (hf l L 1 le_rfl hL (idCircuit L)
          (by rw [idCircuit_size]; exact hL) (fun _ => b)).2
        rw [idCircuit_eval] at hf'
        refine le_trans (le_of_eq ?_) hf'
        dsimp [keys, evalSingleBitDist]
        simp only [FinDist.prob_bind, FinDist.prob_map]
        refine FinDist.expect_congr _ fun ⟨pk, evk, sk⟩ _ => ?_
        dsimp only
        exact (piFin_one_expect (s.enc pk b)
          (fun cts => (s.eval evk (idCircuit L) cts).prob (fun x => ¬s.decEval sk x = b))).symm
      simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
      linarith only [h1b 0, h1b 1]
    let γ := 1 / (l : ℝ) ^ k
    have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
    have hbound := FinDist.expect_mono keys (fun q =>
      moment_bound A (evalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)
        (by unfold γ; positivity) hγ ((succeeds_iff_pac _ _ _).mpr (hw q.2.2)))
    have hscore_id : ∀ (pk : s.PK l L) (evk : s.EVK l L),
        (hypotheses A (evalSingleBitDist s pk evk)).expect
          (fun h => gap (evalSingleBitDist s pk evk) h ^ 2) =
        2 * ((s.enc pk 1).expect (evalPublicScore s A pk evk) -
             (s.enc pk 0).expect (evalPublicScore s A pk evk)) := by
      intro pk evk
      rw [score_identity_b2]
      dsimp [evalSingleBitDist, evalPublicScore]
      rw [FinDist.expect_bind, FinDist.expect_bind]
      rfl
    simp only [hscore_id, FinDist.expect_add, FinDist.expect_smul,
      FinDist.expect_sub, FinDist.expect_const] at hbound
    have h' := (le_abs_self _).trans hav
    exact (not_lt_of_ge (hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left h' (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum

/-- Concrete randomized layered circuit specialization of `no_weak_learner_relaxed`
(zero admissibility premise). -/
theorem no_pac_circuit_relaxed {s : LeveledHEScheme} {quasiExp : ℕ → ℝ} {M : CompModel}
    (hs : RelaxedLeveledHESpec s quasiExp M)
    (hevk : ∀ lam L, (s.bitEVK lam L).bitLen ≤ s.evkBitLen lam L) :
    (¬ ∃ dL k l₀ : ℕ, ∀ l ≥ l₀, ∃ (L t : ℕ) (A : Learner (s.CT0 l L) t),
      L ≤ l ^ dL ∧ t ≤ l ^ k ∧
      (∀ sk, pacSuccess A (s.decFresh (lam := l) (L := L) sk) (1 / (l : ℝ) ^ k)) ∧
      ∃ (r Lc : ℕ) (C : LayeredCircuit
          (BitEncoding.bitLen (s.PK l L × s.EVK l L × s.CT0 l L) + r) Lc),
        1 + r + Lc + C.size ≤ (l + (s.bitEVK l L).bitLen) ^ k ∧
        ∀ z : s.PK l L × s.EVK l L × s.CT0 l L,
          (FinDist.unifType (Fin r → F2)).prob
            (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
          score A (s.enc z.1) z.2.2) ∧
    (¬ ∃ dL k l₀ : ℕ, ∀ l ≥ l₀, ∃ (L t : ℕ) (A : Learner (s.CTEval l L) t),
      L ≤ l ^ dL ∧ t ≤ l ^ k ∧
      (∀ sk, pacSuccess A (s.decEval (lam := l) (L := L) sk) (1 / (l : ℝ) ^ k)) ∧
      ∃ (r Lc : ℕ) (C : LayeredCircuit
          (BitEncoding.bitLen (s.PK l L × s.EVK l L × s.CT0 l L) + r) Lc),
        1 + r + Lc + C.size ≤ (l + (s.bitEVK l L).bitLen) ^ k ∧
        ∀ z : s.PK l L × s.EVK l L × s.CT0 l L,
          (FinDist.unifType (Fin r → F2)).prob
            (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
          evalPublicScore s A z.1 z.2.1 z.2.2) := by
  constructor
  · rintro ⟨dL, k, l₀, h⟩
    apply no_weak_learner_relaxed hs hevk
    left
    refine ⟨dL, k, l₀, fun l hl => ?_⟩
    obtain ⟨L, t, A, hL, ht, hw, r, Lc, C, htime, hacc⟩ := h l hl
    exact ⟨L, t, A, hL, ht, hw,
      distinguisherOfLayeredCircuit (α := s.PK l L × s.EVK l L × s.CT0 l L) C,
      M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
      htime, funext fun z => by
        rw [← hacc z]; simp only [distinguisherOfLayeredCircuit, FinDist.prob]
        congr 1; funext coins; split_ifs <;> rfl⟩
  · rintro ⟨dL, k, l₀, h⟩
    apply no_weak_learner_relaxed hs hevk
    right
    refine ⟨dL, k, l₀, fun l hl => ?_⟩
    obtain ⟨L, t, A, hL, ht, hw, r, Lc, C, htime, hacc⟩ := h l hl
    exact ⟨L, t, A, hL, ht, hw,
      distinguisherOfLayeredCircuit (α := s.PK l L × s.EVK l L × s.CT0 l L) C,
      M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
      htime, funext fun z => by
        rw [← hacc z]; simp only [distinguisherOfLayeredCircuit, FinDist.prob]
        congr 1; funext coins; split_ifs <;> rfl⟩

/-- Multi-hop FHE weak PAC learnability of fresh decryption (`MultiHopFHESpec`). -/
def WeaklyLearnableFHEFresh (s : MultiHopFHEScheme) (M : CompModel) : Prop :=
  ∃ k l₀ : ℕ, ∀ l ≥ l₀, ∃ (t : ℕ) (A : Learner (s.CT0 l) t),
    t ≤ l ^ k ∧
    (∀ sk, pacSuccess A (s.decFresh (lam := l) sk) (1 / (l : ℝ) ^ k)) ∧
    ∃ D : FinDist.Distinguisher (s.PK l × s.EVK l × s.CT0 l),
      M.Admissible D ∧ D.time ≤ l ^ k ∧
      D.acc = fun z => score A (s.enc z.1) z.2.2

/-- Multi-hop FHE evaluated single-bit distribution (`enc` → `inConvert` → 1-hop `idCircuit 0`). -/
def fheEvalSingleBitDist (s : MultiHopFHEScheme) {l : ℕ} (pk : s.PK l) (evk : s.EVK l) (b : F2) :
    FinDist (s.CTEval l) :=
  ((s.enc pk b).bind (s.inConvert evk)).bind fun ct => s.evalHop evk (idCircuit 0) (fun _ => ct)

def fheEvalPublicScore (s : MultiHopFHEScheme) {l t : ℕ}
    (A : Learner (s.CTEval l) t) (pk : s.PK l) (evk : s.EVK l) (ct₀ : s.CT0 l) : ℝ :=
  ((s.inConvert evk ct₀).bind fun ct => s.evalHop evk (idCircuit 0) (fun _ => ct)).expect
    (score A (fheEvalSingleBitDist s pk evk))

/-- Multi-hop FHE weak PAC learnability of evaluated decryption (`MultiHopFHESpec`). -/
def WeaklyLearnableFHEEval (s : MultiHopFHEScheme) (M : CompModel) : Prop :=
  ∃ k l₀ : ℕ, ∀ l ≥ l₀, ∃ (t : ℕ) (A : Learner (s.CTEval l) t),
    t ≤ l ^ k ∧
    (∀ sk, pacSuccess A (s.decEval (lam := l) sk) (1 / (l : ℝ) ^ k)) ∧
    ∃ D : FinDist.Distinguisher (s.PK l × s.EVK l × s.CT0 l),
      M.Admissible D ∧ D.time ≤ l ^ k ∧
      D.acc = fun z => fheEvalPublicScore s A z.1 z.2.1 z.2.2

theorem no_weak_learner_fhe {s : MultiHopFHEScheme} {M : CompModel} (hs : MultiHopFHESpec s M) :
    ¬ WeaklyLearnableFHEFresh s M ∧ ¬ WeaklyLearnableFHEEval s M := by
  constructor
  · rintro ⟨k, l₀, h⟩
    obtain ⟨adv, ha, hadv⟩ := hs.2.2 k
    obtain ⟨err, _, he, _, hf, _⟩ := hs.1 0
    obtain ⟨l₁, h₁⟩ := ha (4 * k + 1)
    obtain ⟨l₂, h₂⟩ := he (4 * k + 1)
    let l := max (max 6 l₀) (max l₁ l₂)
    have hl : 6 ≤ l := by unfold l; omega
    obtain ⟨t, A, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
    have hnum := numerical_b2 hl ht
      ((le_abs_self _).trans (h₁ l (by unfold l; omega)))
      ((le_abs_self _).trans (h₂ l (by unfold l; omega)))
    have hav := hadv l D hd htime
    rw [hacc, FinDist.adv, fheIndCpaDist, fheIndCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
    simp only [FinDist.expect_map] at hav
    let keys := s.keygen l
    have hloss : keys.expect (fun q => loss (s.enc q.1) (s.decFresh q.2.2)) ≤ err l := by
      have hf' (b : F2) := hf l b
      simp only [FinDist.prob_bind, FinDist.prob_map] at hf'
      simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
      unfold keys; linarith only [hf' 0, hf' 1]
    let γ := 1 / (l : ℝ) ^ k
    have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
    have hbound := FinDist.expect_mono keys (fun q =>
      moment_bound A (s.enc q.1) (s.decFresh q.2.2)
        (by unfold γ; positivity) hγ ((succeeds_iff_pac _ _ _).mpr (hw q.2.2)))
    simp only [score_identity_b2, FinDist.expect_add, FinDist.expect_smul,
      FinDist.expect_sub, FinDist.expect_const] at hbound
    have h' := (le_abs_self _).trans hav
    exact (not_lt_of_ge (hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left h' (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum
  · rintro ⟨k, l₀, h⟩
    obtain ⟨adv, ha, hadv⟩ := hs.2.2 k
    obtain ⟨_, errHop, _, he, _, hhop⟩ := hs.1 0
    obtain ⟨l₁, h₁⟩ := ha (4 * k + 1)
    obtain ⟨l₂, h₂⟩ := he (4 * k + 1)
    let l := max (max 6 l₀) (max l₁ l₂)
    have hl : 6 ≤ l := by unfold l; omega
    obtain ⟨t, A, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
    have hnum := numerical_b2 hl ht
      ((le_abs_self _).trans (h₁ l (by unfold l; omega)))
      ((le_abs_self _).trans (h₂ l (by unfold l; omega)))
    have hav := hadv l D hd htime
    rw [hacc, FinDist.adv, fheIndCpaDist, fheIndCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
    simp only [FinDist.expect_map] at hav
    let keys := s.keygen l
    have hloss : keys.expect (fun q => loss (fheEvalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)) ≤
        errHop l := by
      have h1hop : ∀ b : F2,
          keys.expect (fun q => (fheEvalSingleBitDist s q.1 q.2.1 b).prob
            (fun ct₁ => s.decEval q.2.2 ct₁ ≠ b)) ≤ errHop l := by
        intro b
        have hf' := hhop l 1 0 0 le_rfl (idCircuit 0) (idCircuit 0)
          (by simp [idCircuit_size]) (fun _ => b)
        simp only [idCircuit_eval, FinDist.prob_bind, FinDist.prob_map] at hf'
        refine le_trans ?_ hf'
        dsimp [keys]
        refine FinDist.expect_mono _ fun ⟨pk, evk, sk⟩ => ?_
        dsimp only
        rw [piFin_one_expect ((s.enc pk b).bind (s.inConvert evk))]
        unfold fheEvalSingleBitDist
        rw [FinDist.prob_bind]
        unfold FinDist.prob
        refine FinDist.expect_mono _ fun ct₀ => ?_
        refine FinDist.expect_mono _ fun ct₁ => ?_
        by_cases hne : s.decEval sk ct₁ = b
        · simp only [hne, not_true_eq_false, ↓reduceIte]
          conv_lhs => rw [← FinDist.expect_const (s.evalHop evk (idCircuit 0) fun _ => ct₁) 0]
          refine FinDist.expect_mono _ fun _ => by split_ifs <;> norm_num
        · simp only [hne, not_false_eq_true, true_or, ↓reduceIte, FinDist.expect_const, le_rfl]
      simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
      linarith only [h1hop 0, h1hop 1]
    let γ := 1 / (l : ℝ) ^ k
    have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
    have hbound := FinDist.expect_mono keys (fun q =>
      moment_bound A (fheEvalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)
        (by unfold γ; positivity) hγ ((succeeds_iff_pac _ _ _).mpr (hw q.2.2)))
    have hscore_id : ∀ (pk : s.PK l) (evk : s.EVK l),
        (hypotheses A (fheEvalSingleBitDist s pk evk)).expect
          (fun h => gap (fheEvalSingleBitDist s pk evk) h ^ 2) =
        2 * ((s.enc pk 1).expect (fheEvalPublicScore s A pk evk) -
             (s.enc pk 0).expect (fheEvalPublicScore s A pk evk)) := by
      intro pk evk
      rw [score_identity_b2]
      have hfn : fheEvalPublicScore s A pk evk = fun ct₀ =>
          (s.inConvert evk ct₀).expect fun a =>
            (s.evalHop evk (idCircuit 0) fun _ => a).expect
              (score A (fheEvalSingleBitDist s pk evk)) := by
        funext ct₀; dsimp [fheEvalPublicScore]; rw [FinDist.expect_bind]
      rw [hfn]
      simp only [fheEvalSingleBitDist, FinDist.expect_bind]
    simp only [hscore_id, FinDist.expect_add, FinDist.expect_smul,
      FinDist.expect_sub, FinDist.expect_const] at hbound
    have h' := (le_abs_self _).trans hav
    exact (not_lt_of_ge (hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left h' (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum

/-- Concrete randomized layered circuit specialization of `no_weak_learner_fhe`
(zero admissibility premise). -/
theorem no_pac_circuit_fhe {s : MultiHopFHEScheme} {M : CompModel} (hs : MultiHopFHESpec s M) :
    (¬ ∃ k l₀ : ℕ, ∀ l ≥ l₀, ∃ (t : ℕ) (A : Learner (s.CT0 l) t),
      t ≤ l ^ k ∧
      (∀ sk, pacSuccess A (s.decFresh (lam := l) sk) (1 / (l : ℝ) ^ k)) ∧
      ∃ (r Lc : ℕ) (C : LayeredCircuit (BitEncoding.bitLen (s.PK l × s.EVK l × s.CT0 l) + r) Lc),
        1 + r + Lc + C.size ≤ l ^ k ∧
        ∀ z : s.PK l × s.EVK l × s.CT0 l,
          (FinDist.unifType (Fin r → F2)).prob
            (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
          score A (s.enc z.1) z.2.2) ∧
    (¬ ∃ k l₀ : ℕ, ∀ l ≥ l₀, ∃ (t : ℕ) (A : Learner (s.CTEval l) t),
      t ≤ l ^ k ∧
      (∀ sk, pacSuccess A (s.decEval (lam := l) sk) (1 / (l : ℝ) ^ k)) ∧
      ∃ (r Lc : ℕ) (C : LayeredCircuit (BitEncoding.bitLen (s.PK l × s.EVK l × s.CT0 l) + r) Lc),
        1 + r + Lc + C.size ≤ l ^ k ∧
        ∀ z : s.PK l × s.EVK l × s.CT0 l,
          (FinDist.unifType (Fin r → F2)).prob
            (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
          fheEvalPublicScore s A z.1 z.2.1 z.2.2) := by
  constructor
  · rintro ⟨k, l₀, h⟩
    apply (no_weak_learner_fhe hs).1
    refine ⟨k, l₀, fun l hl => ?_⟩
    obtain ⟨t, A, ht, hw, r, Lc, C, htime, hacc⟩ := h l hl
    exact ⟨t, A, ht, hw,
      distinguisherOfLayeredCircuit (α := s.PK l × s.EVK l × s.CT0 l) C,
      M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
      htime, funext fun z => by
        rw [← hacc z]; simp only [distinguisherOfLayeredCircuit, FinDist.prob]
        congr 1; funext coins; split_ifs <;> rfl⟩
  · rintro ⟨k, l₀, h⟩
    apply (no_weak_learner_fhe hs).2
    refine ⟨k, l₀, fun l hl => ?_⟩
    obtain ⟨t, A, ht, hw, r, Lc, C, htime, hacc⟩ := h l hl
    exact ⟨t, A, ht, hw,
      distinguisherOfLayeredCircuit (α := s.PK l × s.EVK l × s.CT0 l) C,
      M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
      htime, funext fun z => by
        rw [← hacc z]; simp only [distinguisherOfLayeredCircuit, FinDist.prob]
        congr 1; funext coins; split_ifs <;> rfl⟩

/-- Untagged Algorithm 1 ciphertext domain `𝔽₂^{n₀+n} ∪ 𝔽₂^{2n}` and total `paperDec` function. -/
def ValidPaperWord (n₀ n : ℕ) : Type :=
  {w : PaperWord // w.1 = n₀ + n ∨ w.1 = n + n}

def embedFreshWord {n₀ n : ℕ} (c : Ct n₀ n) : ValidPaperWord n₀ n :=
  ⟨packPaperCt c, Or.inl rfl⟩

def embedEvalWord {n₀ n : ℕ} (c : Ct n n) : ValidPaperWord n₀ n :=
  ⟨packPaperCt c, Or.inr rfl⟩

def paperDecTotal {n₀ n : ℕ} (sk : FullSecKey n₀ n) (w : ValidPaperWord n₀ n) : F2 :=
  (paperDec sk w.1).getD 0

lemma paperDecTotal_fresh {n₀ n : ℕ} (sk : FullSecKey n₀ n) (c : Ct n₀ n) :
    paperDecTotal sk (embedFreshWord c) = decWithKey sk.1 c := by
  simp [paperDecTotal, embedFreshWord, paperDec_fresh]

lemma paperDecTotal_eval {n₀ n : ℕ} (h : n < n₀) (sk : FullSecKey n₀ n) (c : Ct n n) :
    paperDecTotal sk (embedEvalWord c) = decWithKey sk.2 c := by
  simp [paperDecTotal, embedEvalWord, paperDec_eval h]

/-- Pull back a weak PAC learner on untagged `ValidPaperWord n₀ n` (`paperDec`) to `Ct n₀ n` (`decFresh`),
preserving `pacSuccess` and exact public `score` on fresh encryptions. -/
def restrictLearnerToFresh {n₀ n t : ℕ}
    (A : Learner (ValidPaperWord n₀ n) t) : Learner (Ct n₀ n) t :=
  fun xs => (A (fun i => (embedFreshWord (xs i).1, (xs i).2))).map (fun h c => h (embedFreshWord c))

theorem pacSuccess_restrictLearnerToFresh {n₀ n t : ℕ} {γ : ℝ}
    (sk : FullSecKey n₀ n) (A : Learner (ValidPaperWord n₀ n) t)
    (hA : pacSuccess A (paperDecTotal sk) γ) :
    pacSuccess (restrictLearnerToFresh A) (decWithKey sk.1) γ := by
  intro d
  specialize hA (d.map embedFreshWord)
  rw [← piFin_map (fun _ : Fin t => d) embedFreshWord] at hA
  simpa only [restrictLearnerToFresh, FinDist.prob_bind, FinDist.prob_map, FinDist.expect_map,
    paperDecTotal_fresh] using hA

theorem score_restrictLearnerToFresh {n₀ n t : ℕ}
    (A : Learner (ValidPaperWord n₀ n) t) (E : F2 → FinDist (Ct n₀ n)) (c : Ct n₀ n) :
    score (restrictLearnerToFresh A) E c =
      score A (fun b => (E b).map embedFreshWord) (embedFreshWord c) := by
  have hlab : labeled (fun b => (E b).map embedFreshWord) =
      (labeled E).map (fun z => (embedFreshWord z.1, z.2)) := by
    ext ⟨w, b⟩
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
    simp only [labeled, FinDist.prob_bind, FinDist.prob_map]
  have hgap : ∀ h : ValidPaperWord n₀ n → F2,
      gap E (fun x => h (embedFreshWord x)) = gap (fun b => (E b).map embedFreshWord) h := by
    intro h
    simp only [gap, FinDist.prob_map]
  unfold score hypotheses restrictLearnerToFresh
  rw [hlab, ← piFin_map (fun _ : Fin t => labeled E) (fun z => (embedFreshWord z.1, z.2))]
  simp only [FinDist.expect_bind, FinDist.expect_map, hgap]

/-- Pull back a weak PAC learner on untagged `ValidPaperWord n₀ n` (`paperDec`) to `Ct n n` (`decEval`)
whenever `n < n₀`, preserving `pacSuccess` and exact public `score` on evaluated ciphertexts. -/
def restrictLearnerToEval {n₀ n t : ℕ}
    (A : Learner (ValidPaperWord n₀ n) t) : Learner (Ct n n) t :=
  fun xs => (A (fun i => (embedEvalWord (xs i).1, (xs i).2))).map (fun h c => h (embedEvalWord c))

theorem pacSuccess_restrictLearnerToEval {n₀ n t : ℕ} {γ : ℝ} (hgt : n < n₀)
    (sk : FullSecKey n₀ n) (A : Learner (ValidPaperWord n₀ n) t)
    (hA : pacSuccess A (paperDecTotal sk) γ) :
    pacSuccess (restrictLearnerToEval A) (decWithKey sk.2) γ := by
  intro d
  specialize hA (d.map (embedEvalWord (n₀ := n₀)))
  rw [← piFin_map (fun _ : Fin t => d) (embedEvalWord (n₀ := n₀))] at hA
  simpa only [restrictLearnerToEval, FinDist.prob_bind, FinDist.prob_map, FinDist.expect_map,
    paperDecTotal_eval hgt] using hA

theorem score_restrictLearnerToEval {n₀ n t : ℕ}
    (A : Learner (ValidPaperWord n₀ n) t) (E : F2 → FinDist (Ct n n)) (c : Ct n n) :
    score (restrictLearnerToEval A) E c =
      score A (fun b => (E b).map (embedEvalWord (n₀ := n₀))) (embedEvalWord (n₀ := n₀) c) := by
  have hlab : labeled (fun b => (E b).map (embedEvalWord (n₀ := n₀))) =
      (labeled E).map (fun z => (embedEvalWord (n₀ := n₀) z.1, z.2)) := by
    ext ⟨w, b⟩
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
    simp only [labeled, FinDist.prob_bind, FinDist.prob_map]
  have hgap : ∀ h : ValidPaperWord n₀ n → F2,
      gap E (fun x => h (embedEvalWord (n₀ := n₀) x)) =
        gap (fun b => (E b).map (embedEvalWord (n₀ := n₀))) h := by
    intro h
    simp only [gap, FinDist.prob_map]
  unfold score hypotheses restrictLearnerToEval
  rw [hlab, ← piFin_map (fun _ : Fin t => labeled E) (fun z => (embedEvalWord (n₀ := n₀) z.1, z.2))]
  simp only [FinDist.expect_bind, FinDist.expect_map, hgap]

/-- Distribution-free weak PAC learnability of untagged Algorithm 1 decryption `paperDecTotal`
(tested via public scoring on fresh or evaluated ciphertexts). -/
def WeaklyLearnablePaperDec
    (aFn n₀Fn : ℕ → ℕ) (hn₀ : ∀ l, 1 ≤ n₀Fn l)
    (cfgFn : ∀ l, EncodingConfig (aFn l) (n₀Fn l)) (M : CompModel) : Prop :=
  let s := mkLeveledHEScheme aFn n₀Fn hn₀ cfgFn
  ∃ dL k l₀ : ℕ, ∀ l ≥ l₀,
    ∃ (L t : ℕ) (A : Learner (ValidPaperWord (n₀Fn l) (2 ^ (aFn l))) t),
      L ≤ l ^ dL ∧ t ≤ l ^ k ∧
      (∀ sk : FullSecKey (n₀Fn l) (2 ^ (aFn l)),
        pacSuccess A (paperDecTotal sk) (1 / (l : ℝ) ^ k)) ∧
      ∃ D : FinDist.Distinguisher (s.PK l L × s.EVK l L × s.CT0 l L),
        M.Admissible D ∧ D.time ≤ l ^ k ∧
        (D.acc = (fun z => score A (fun b => (s.enc z.1 b).map embedFreshWord) (embedFreshWord z.2.2)) ∨
         D.acc = (fun z => (s.eval z.2.1 (idCircuit L) (fun _ => z.2.2)).expect
           (fun ct => score A (fun b => (evalSingleBitDist s z.1 z.2.1 b).map embedEvalWord)
             (embedEvalWord ct))))

theorem no_weak_learner_paperDec
    {aFn n₀Fn : ℕ → ℕ} {hn₀ : ∀ l, 1 ≤ n₀Fn l}
    {cfgFn : ∀ l, EncodingConfig (aFn l) (n₀Fn l)} {M : CompModel}
    (hgt : ∀ l, 2 ^ (aFn l) < n₀Fn l)
    (hs : LeveledHESpec (mkLeveledHEScheme aFn n₀Fn hn₀ cfgFn) M) :
    ¬ WeaklyLearnablePaperDec aFn n₀Fn hn₀ cfgFn M := by
  let s := mkLeveledHEScheme aFn n₀Fn hn₀ cfgFn
  rintro ⟨dL, k, l₀, h⟩
  -- Use `no_weak_learner_relaxed` on the relaxed view of `LeveledHESpec`, or directly test the branch at `l`:
  -- Wait: at a concrete `l` above the thresholds for BOTH fresh and eval, either `D.acc` branch yields a contradiction!
  obtain ⟨adv, ha, hadv⟩ := hs.2.2.2 dL k
  obtain ⟨errF, errE, heF, heE, hf⟩ := hs.1 dL dL
  obtain ⟨l₁, h₁⟩ := ha (4 * k + 1)
  obtain ⟨l₂, h₂⟩ := heF (4 * k + 1)
  obtain ⟨l₃, h₃⟩ := heE (4 * k + 1)
  let l := max (max 6 l₀) (max l₁ (max l₂ l₃))
  have hl : 6 ≤ l := by unfold l; omega
  obtain ⟨L, t, A, hL, ht, hw, D, hd, htime, hacc⟩ := h l (by unfold l; omega)
  have h1 := (le_abs_self _).trans (h₁ l (by unfold l; omega))
  have h2F := (le_abs_self _).trans (h₂ l (by unfold l; omega))
  have h2E := (le_abs_self _).trans (h₃ l (by unfold l; omega))
  have hav := hadv l L hL D hd htime
  let keys := s.keygen l L
  let γ := 1 / (l : ℝ) ^ k
  have hγ : γ ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ l by omega) : (1 : ℝ) ≤ l) (n := k)) |>.trans (by norm_num)
  rcases hacc with haccF | haccE
  · have hnum := numerical_b2 hl ht h1 h2F
    let AF : Learner (s.CT0 l L) t := restrictLearnerToFresh A
    have hacc' : D.acc = fun z => score AF (s.enc z.1) z.2.2 := by
      funext z; rw [haccF]; exact (score_restrictLearnerToFresh A (s.enc z.1) z.2.2).symm
    rw [hacc', FinDist.adv, indCpaDist, indCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
    simp only [FinDist.expect_map] at hav
    have hloss : keys.expect (fun q => loss (s.enc q.1) (s.decFresh q.2.2)) ≤ errF l := by
      have hf' (b : F2) := (hf l L 1 le_rfl hL (idCircuit L)
        (by rw [idCircuit_size]; exact hL) (fun _ => b)).1
      simp only [FinDist.prob_bind, FinDist.prob_map] at hf'
      simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
      unfold keys; linarith only [hf' 0, hf' 1]
    have hbound := FinDist.expect_mono keys (fun q =>
      moment_bound AF (s.enc q.1) (s.decFresh q.2.2)
        (by unfold γ; positivity) hγ
        ((succeeds_iff_pac _ _ _).mpr (pacSuccess_restrictLearnerToFresh q.2.2 A (hw q.2.2))))
    simp only [score_identity_b2, FinDist.expect_add, FinDist.expect_smul,
      FinDist.expect_sub, FinDist.expect_const] at hbound
    have h' := (le_abs_self _).trans hav
    exact (not_lt_of_ge (hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left h' (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum
  · have hnum := numerical_b2 hl ht h1 h2E
    let AE : Learner (s.CTEval l L) t := restrictLearnerToEval A
    have hacc' : D.acc = fun z => evalPublicScore s AE z.1 z.2.1 z.2.2 := by
      funext z
      rw [haccE]
      unfold evalPublicScore
      refine FinDist.expect_congr _ fun ct _ => ?_
      exact (score_restrictLearnerToEval A (evalSingleBitDist s z.1 z.2.1) ct).symm
    rw [hacc', FinDist.adv, indCpaDist, indCpaDist, FinDist.expect_bind, FinDist.expect_bind] at hav
    simp only [FinDist.expect_map] at hav
    have hloss : keys.expect (fun q => loss (evalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)) ≤
        errE l := by
      have h1b : ∀ b : F2,
          keys.expect (fun q => (evalSingleBitDist s q.1 q.2.1 b).prob
            (fun x => s.decEval q.2.2 x ≠ b)) ≤ errE l := by
        intro b
        have hf' := (hf l L 1 le_rfl hL (idCircuit L)
          (by rw [idCircuit_size]; exact hL) (fun _ => b)).2
        rw [idCircuit_eval] at hf'
        refine le_trans (le_of_eq ?_) hf'
        dsimp [s, keys, evalSingleBitDist]
        simp only [FinDist.prob_bind, FinDist.prob_map]
        refine FinDist.expect_congr _ fun ⟨pk, evk, sk⟩ _ => ?_
        dsimp only
        exact (piFin_one_expect (s.enc pk b)
          (fun cts => (s.eval evk (idCircuit L) cts).prob (fun x => ¬s.decEval sk x = b))).symm
      simp only [balanced_b2, FinDist.expect_add, FinDist.expect_smul]
      linarith only [h1b 0, h1b 1]
    have hbound := FinDist.expect_mono keys (fun q =>
      moment_bound AE (evalSingleBitDist s q.1 q.2.1) (s.decEval q.2.2)
        (by unfold γ; positivity) hγ
        ((succeeds_iff_pac _ _ _).mpr
          (pacSuccess_restrictLearnerToEval (hgt l) q.2.2 A (hw q.2.2))))
    have hscore_id : ∀ (pk : s.PK l L) (evk : s.EVK l L),
        (hypotheses AE (evalSingleBitDist s pk evk)).expect
          (fun h => gap (evalSingleBitDist s pk evk) h ^ 2) =
        2 * ((s.enc pk 1).expect (evalPublicScore s AE pk evk) -
             (s.enc pk 0).expect (evalPublicScore s AE pk evk)) := by
      intro pk evk
      rw [score_identity_b2]
      dsimp [evalSingleBitDist, evalPublicScore]
      rw [FinDist.expect_bind, FinDist.expect_bind]
      rfl
    simp only [hscore_id, FinDist.expect_add, FinDist.expect_smul,
      FinDist.expect_sub, FinDist.expect_const] at hbound
    have h' := (le_abs_self _).trans hav
    exact (not_lt_of_ge (hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_left h' (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by positivity))))) hnum

/-- Concrete randomized layered circuit specialization of `no_weak_learner_paperDec`
(zero admissibility premise). -/
theorem no_pac_circuit_paperDec
    {aFn n₀Fn : ℕ → ℕ} {hn₀ : ∀ l, 1 ≤ n₀Fn l}
    {cfgFn : ∀ l, EncodingConfig (aFn l) (n₀Fn l)} {M : CompModel}
    (hgt : ∀ l, 2 ^ (aFn l) < n₀Fn l)
    (hs : LeveledHESpec (mkLeveledHEScheme aFn n₀Fn hn₀ cfgFn) M) :
    let s := mkLeveledHEScheme aFn n₀Fn hn₀ cfgFn
    ¬ ∃ dL k l₀ : ℕ, ∀ l ≥ l₀,
      ∃ (L t : ℕ) (A : Learner (ValidPaperWord (n₀Fn l) (2 ^ (aFn l))) t),
        L ≤ l ^ dL ∧ t ≤ l ^ k ∧
        (∀ sk : FullSecKey (n₀Fn l) (2 ^ (aFn l)),
          pacSuccess A (paperDecTotal sk) (1 / (l : ℝ) ^ k)) ∧
        ∃ (r Lc : ℕ) (C : LayeredCircuit
            (BitEncoding.bitLen (s.PK l L × s.EVK l L × s.CT0 l L) + r) Lc),
          1 + r + Lc + C.size ≤ l ^ k ∧
          ((∀ z : s.PK l L × s.EVK l L × s.CT0 l L,
              (FinDist.unifType (Fin r → F2)).prob
                (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
              score A (fun b => (s.enc z.1 b).map embedFreshWord) (embedFreshWord z.2.2)) ∨
           (∀ z : s.PK l L × s.EVK l L × s.CT0 l L,
              (FinDist.unifType (Fin r → F2)).prob
                (fun coins => C.eval (Fin.append (BitEncoding.equiv z) coins) = 1) =
              (s.eval z.2.1 (idCircuit L) (fun _ => z.2.2)).expect
                (fun ct => score A (fun b => (evalSingleBitDist s z.1 z.2.1 b).map embedEvalWord)
                  (embedEvalWord ct)))) := by
  dsimp only
  let s := mkLeveledHEScheme aFn n₀Fn hn₀ cfgFn
  rintro ⟨dL, k, l₀, h⟩
  apply no_weak_learner_paperDec hgt hs
  refine ⟨dL, k, l₀, fun l hl => ?_⟩
  obtain ⟨L, t, A, hL, ht, hw, r, Lc, C, htime, hacc⟩ := h l hl
  refine ⟨L, t, A, hL, ht, hw,
    distinguisherOfLayeredCircuit (α := s.PK l L × s.EVK l L × s.CT0 l L) C,
    M.of_randBoolCircuit _ (isRandBoolCircuit_distinguisherOfLayeredCircuit C),
    htime, ?_⟩
  rcases hacc with hF | hE
  · left
    funext z; rw [← hF z]; simp only [distinguisherOfLayeredCircuit, FinDist.prob]
    congr 1; funext coins; split_ifs <;> rfl
  · right
    funext z; rw [← hE z]; simp only [distinguisherOfLayeredCircuit, FinDist.prob]
    congr 1; funext coins; split_ifs <;> rfl

/-- **Full Remark 7.1 Calibrated Weak-PAC Impossibility Bundle** (`security.tex:12, 134-141`):
Instantiates distribution-free weak-PAC learning impossibility across:
1. Corollary 7.6(a) (`RelaxedLeveledHESpec`, for every `N : ℕ → ℕ` with `∀ l, 2^{aPartA l} < N l`
   and `N = Θ(λ²)`) under binary and two-block encodings;
2. Corollary 7.6(b)(i)–(ii) leveled schemes (`decFresh`, `decEval`, and untagged `paperDecTotal`);
3. Corollary 7.6(b)(i)–(ii) multi-hop FHE schemes (`SchemeFHE` and `SchemeBoot`, both `decFresh`
   and `decEval`). -/
theorem rem_brakerski_learning_full (M : CompModel) :
    -- (1) Corollary 7.6(a) for every `N = Θ(λ²)` with `2^{aPartA l} < N l`:
    (∀ {N : ℕ → ℕ} (hgt : ∀ l, 2 ^ aPartA l < N l),
      Asymptotics.IsTheta Filter.atTop (fun l => (N l : ℝ)) (fun l => (l : ℝ) ^ 2) →
      SubexpLowNoiseLPNAssumption M → QuasiPolyPRMLPNAssumption M →
      ∀ d₀ (hd₀ : d₀ = 4 ∨ d₀ = 8),
        let hpos : ∀ l, 1 ≤ N l := fun l => Nat.succ_le_of_lt
          (lt_of_le_of_lt (Nat.zero_le _) (hgt l))
        let binA := mkLeveledHEScheme aPartA N hpos
          (fun l => binCorCfgFamily (aPartA l) (N l))
        let twoA := mkLeveledHEScheme aPartA N hpos
          (fun l => twoBCorCfgFamilyOf d₀ hd₀ (aPartA l) (N l))
        ¬ WeaklyLearnableRelaxed binA M ∧ ¬ WeaklyLearnableRelaxed twoA M) ∧
    -- (2) Corollary 7.6(b)(i)–(ii) leveled schemes (`decFresh`, `decEval`, and untagged `paperDecTotal`):
    (∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      SubexpLowNoiseLPNAssumption M → QuasiPolyPRMLPNAssumption M →
      let bin := mkLeveledHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (hn₀PartB1_pos c₁)
        (fun l => binCorCfgFamily (aPartB1 c₁ l) (n₀PartB1 c₁ l))
      let two := mkLeveledHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (hn₀PartB2_pos c₂)
        (fun l => twoBCorCfgFamily (aPartB2 c₂ l) (n₀PartB2 c₂ l))
      ¬ WeaklyLearnable bin M ∧ ¬ WeaklyLearnableEval bin M ∧
      ¬ WeaklyLearnablePaperDec (aPartB1 c₁) (n₀PartB1 c₁) (hn₀PartB1_pos c₁)
          (fun l => binCorCfgFamily (aPartB1 c₁ l) (n₀PartB1 c₁ l)) M ∧
      ¬ WeaklyLearnable two M ∧ ¬ WeaklyLearnableEval two M ∧
      ¬ WeaklyLearnablePaperDec (aPartB2 c₂) (n₀PartB2 c₂) (hn₀PartB2_pos c₂)
          (fun l => twoBCorCfgFamily (aPartB2 c₂ l) (n₀PartB2 c₂ l)) M) ∧
    -- (3) Corollary 7.6(b)(i)–(ii) multi-hop FHE schemes (`SchemeFHE` and `SchemeBoot`):
    (∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      let cycBin := mkCyclicFHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (hn₀PartB1_pos c₁)
        (fun l => binCorCfgFamily (aPartB1 c₁ l) (n₀PartB1 c₁ l))
      let bootBin := mkBootFHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (haPartB1_pos c₁) (hn₀PartB1_pos c₁)
        (fun l => binCorCfgFamily (aPartB1 c₁ l) (n₀PartB1 c₁ l))
      let cycTwo := mkCyclicFHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (hn₀PartB2_pos c₂)
        (fun l => twoBCorCfgFamily (aPartB2 c₂ l) (n₀PartB2 c₂ l))
      let bootTwo := mkBootFHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (haPartB2_pos c₂) (hn₀PartB2_pos c₂)
        (fun l => twoBCorCfgFamily (aPartB2 c₂ l) (n₀PartB2 c₂ l))
      (SubexpLowNoiseLPNAssumption M → CircPRMAssumption1 binCorCfgFamily M →
        ¬ WeaklyLearnableFHEFresh cycBin M ∧ ¬ WeaklyLearnableFHEEval cycBin M) ∧
      (SubexpLowNoiseLPNAssumption M → CircPRMAssumption2 binCorCfgFamily M →
        ¬ WeaklyLearnableFHEFresh bootBin M ∧ ¬ WeaklyLearnableFHEEval bootBin M) ∧
      (SubexpLowNoiseLPNAssumption M → CircPRMAssumption1 twoBCorCfgFamily M →
        ¬ WeaklyLearnableFHEFresh cycTwo M ∧ ¬ WeaklyLearnableFHEEval cycTwo M) ∧
      (SubexpLowNoiseLPNAssumption M → CircPRMAssumption2 twoBCorCfgFamily M →
        ¬ WeaklyLearnableFHEFresh bootTwo M ∧ ¬ WeaklyLearnableFHEEval bootTwo M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hgt htheta hLPN hPRM d₀ hd₀
    obtain ⟨T, U, r, _, hA⟩ := cor_fhe_cpa_part_a_theta hgt htheta M hLPN hPRM
    obtain ⟨hconcl, _⟩ := hA d₀ hd₀
    dsimp only
    exact ⟨no_weak_learner_relaxed hconcl.1
             (fun lam L => (levelEvk_and_fullEvk_bitLen_bounds
               (aPartA lam) (N lam) L (binCorCfgFamily (aPartA lam) (N lam))).2.2.2),
           no_weak_learner_relaxed hconcl.2.1
             (fun lam L => (levelEvk_and_fullEvk_bitLen_bounds
               (aPartA lam) (N lam) L (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))).2.2.2)⟩
  · intro c₁ c₂ hc₁ hc₂ hLPN hPRM
    have hs1 := ((cor_fhe_cpa_part_b1 M hc₁).2.1 hLPN hPRM).1
    have hs2 := ((cor_fhe_cpa_part_b2 M hc₂).2.1 hLPN hPRM).1
    have hgt1 : ∀ l, 2 ^ aPartB1 c₁ l < n₀PartB1 c₁ l := fun l => by
      have ha : 1 ≤ aPartB1 c₁ l := haPartB1_pos c₁ l
      have hn : 2 ≤ 2 ^ aPartB1 c₁ l := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ aPartB1 c₁ l := Nat.pow_le_pow_right (by decide) ha
      change 2 ^ aPartB1 c₁ l < (2 ^ aPartB1 c₁ l) ^ 2
      nlinarith
    have hgt2 : ∀ l, 2 ^ aPartB2 c₂ l < n₀PartB2 c₂ l := fun l => by
      have ha : 1 ≤ aPartB2 c₂ l := haPartB2_pos c₂ l
      have hn : 2 ≤ 2 ^ aPartB2 c₂ l := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ aPartB2 c₂ l := Nat.pow_le_pow_right (by decide) ha
      change 2 ^ aPartB2 c₂ l < (2 ^ aPartB2 c₂ l) ^ 2
      nlinarith
    exact ⟨no_weak_learner hs1, no_weak_learner_eval hs1, no_weak_learner_paperDec hgt1 hs1,
           no_weak_learner hs2, no_weak_learner_eval hs2, no_weak_learner_paperDec hgt2 hs2⟩
  · intro c₁ c₂ hc₁ hc₂
    have hb1 := cor_fhe_cpa_part_b1 M hc₁
    have hb2 := cor_fhe_cpa_part_b2 M hc₂
    exact ⟨fun hLPN hC1 => no_weak_learner_fhe (hb1.2.2.1 hLPN hC1).1,
           fun hLPN hC2 => no_weak_learner_fhe (hb1.2.2.2 hLPN hC2).1,
           fun hLPN hC1 => no_weak_learner_fhe (hb2.2.2.1 hLPN hC1).1,
           fun hLPN hC2 => no_weak_learner_fhe (hb2.2.2.2 hLPN hC2).1⟩


end
end RMCompactHE.Learning

namespace RMCompactHE
noncomputable section

abbrev rem_brakerski_learning := @Learning.rem_brakerski_learning
abbrev no_pac_circuit := @Learning.no_pac_circuit
abbrev no_weak_learner_eval := @Learning.no_weak_learner_eval
abbrev no_pac_circuit_eval := @Learning.no_pac_circuit_eval
abbrev no_weak_learner_relaxed := @Learning.no_weak_learner_relaxed
abbrev no_pac_circuit_relaxed := @Learning.no_pac_circuit_relaxed
abbrev no_weak_learner_fhe := @Learning.no_weak_learner_fhe
abbrev no_pac_circuit_fhe := @Learning.no_pac_circuit_fhe
abbrev no_weak_learner_paperDec := @Learning.no_weak_learner_paperDec
abbrev no_pac_circuit_paperDec := @Learning.no_pac_circuit_paperDec
abbrev rem_brakerski_learning_full := @Learning.rem_brakerski_learning_full

end
end RMCompactHE
