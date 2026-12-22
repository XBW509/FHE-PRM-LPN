import RMCompactHE.Security

/-! # Adaptive observations in the multi-hop and entry experiments

The uniform bound on every converted-input strategy transfers to observations of
both raw and converted ciphertexts. The comparison uses no computational
assumption. The resulting scheme theorems retain their original assumptions.
-/
open scoped Classical
noncomputable section
namespace RMCompactHE.Observed

variable {K Raw CT : Type}

-- Integrate over the entire distribution of secret keys before selecting any
-- continuation. The nonnegative weight restricts the sum to a public key pair.
private def score (d : FinDist K) (w f : K → ℝ) := d.expect fun k => w k * f k

private lemma interchange {X : Type} (d : FinDist K) (w : K → ℝ)
    (x : FinDist X) (f : K → X → ℝ) :
    score d w (fun k => x.expect (f k)) = x.expect (fun y => score d w (fun k => f k y)) := by
  unfold score FinDist.expect Finsupp.sum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

-- Fill unused input slots at the very end. A failure already recorded on a
-- prefix remains a failure when more converted inputs are appended.
private def fill (CT : Type) (m : ℕ) : ∀ μ, AdaptiveMultiHop CT m μ 0 0
  | 0 => .done
  | μ + 1 => .encStep 0 (fun _ => fill CT (m + 1) μ)

private lemma fill_mono (input : F2 → FinDist CT)
    (hop : ∀ {n L : ℕ}, LayeredCircuit n L → (Fin n → CT) → FinDist CT)
    (dec : CT → F2) (μ : ℕ) {m : ℕ} (cs : Fin m → CT) (bs : Fin m → F2) :
    (FinDist.pure (decide (∀ i, dec (cs i) = bs i))).prob (· = false) ≤
    (execAdaptiveMultiHop input (@hop) dec cs bs (fill CT m μ)).prob (· = false) := by
  induction μ generalizing m with
  | zero => simp only [fill, execAdaptiveMultiHop, le_refl]
  | succ μ ih =>
    rw [fill, execAdaptiveMultiHop, FinDist.prob_bind]
    refine le_trans (FinDist.expect_const _ _).symm.le (FinDist.expect_mono _ fun x => ?_)
    refine le_trans ?_ (ih (Fin.snoc cs x) (Fin.snoc bs 0))
    simp only [FinDist.prob, FinDist.expect_pure]
    by_cases h : ∀ i, dec (cs i) = bs i
    · simp [h]; split <;> norm_num
    · have hn : ¬ ∀ i, dec ((Fin.snoc cs x : Fin (m+1) → CT) i) = (Fin.snoc bs 0 : Fin (m+1) → F2) i := by
        intro he
        exact h fun i => by simpa using he i.castSucc
      simp [h, hn]

-- Absorb any spare gate allowance into the last hop. With no hops the charged
-- gate count is zero. The input and hop exponents are preserved.
private def budget (t S : ℕ) := if t = 0 then 0 else S

private lemma compare [Fintype Raw] [Nonempty Raw]
    (d : FinDist K) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (enc : F2 → FinDist Raw) (convert : Raw → FinDist CT)
    (hop : ∀ {n L : ℕ}, LayeredCircuit n L → (Fin n → CT) → FinDist CT)
    (dec : K → CT → F2)
    {m μ t S : ℕ} (p : ObservedMultiHop Raw CT m μ t S)
    (cs : Fin m → CT) (bs : Fin m → F2) :
    ∃ q : AdaptiveMultiHop CT m μ t (budget t S),
    score d w (fun k => (execObservedMultiHop enc convert (@hop) (dec k) cs bs p).prob (· = false)) ≤
    score d w (fun k => (execAdaptiveMultiHop (fun b => (enc b).bind convert) (@hop)
      (dec k) cs bs q).prob (· = false)) := by
  induction p with
  | @done m μ S =>
    refine ⟨fill CT m μ, FinDist.expect_mono _ fun k => mul_le_mul_of_nonneg_left ?_ (hw k)⟩
    simp only [execObservedMultiHop]
    exact fill_mono _ (@hop) _ _ _ _
  | @encStep m μ t S b next ih =>
    choose q hq using fun raw ct => ih raw ct (Fin.snoc cs ct) (Fin.snoc bs b)
    let val := fun ct raw => score d w (fun k =>
      (execAdaptiveMultiHop (fun b => (enc b).bind convert) (@hop) (dec k)
        (Fin.snoc cs ct) (Fin.snoc bs b) (q raw ct)).prob (· = false))
    have hmax : ∀ ct, ∃ raw, ∀ r, val ct r ≤ val ct raw := by
      intro ct
      obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ (val ct) Finset.univ_nonempty
      exact ⟨r, fun x => hr x (Finset.mem_univ _)⟩
    choose pick hpick using hmax
    refine ⟨.encStep b (fun ct => q (pick ct) ct), ?_⟩
    simp only [execObservedMultiHop, execAdaptiveMultiHop, FinDist.prob_bind,
      observeInput, FinDist.expect_bind, FinDist.expect_map]
    rw [interchange, interchange]
    refine FinDist.expect_mono _ fun r => ?_
    rw [interchange, interchange]
    exact FinDist.expect_mono _ fun x => (hq r x).trans (hpick x r)
  | @hopStep m μ t n L s r C hs sel next ih =>
    choose q hq using fun ct => ih ct (Fin.snoc cs ct)
      (Fin.snoc bs (C.eval (fun i => bs (sel i))))
    cases t with
    | zero =>
      refine ⟨.hopStep (S_step := s+r) (S_rem := 0) C (by omega) sel q, ?_⟩
      simp only [execObservedMultiHop, execAdaptiveMultiHop, FinDist.prob_bind]
      rw [interchange, interchange]
      exact FinDist.expect_mono _ hq
    | succ t =>
      refine ⟨.hopStep (S_step := s) (S_rem := r) C hs sel q, ?_⟩
      simp only [execObservedMultiHop, execAdaptiveMultiHop, FinDist.prob_bind]
      rw [interchange, interchange]
      exact FinDist.expect_mono _ hq

private def pub {P E S : Type} (k : P × E × S) := (k.1, k.2.1)

private def weight {P E S : Type} (u : P × E) (k : P × E × S) : ℝ :=
  if pub k = u then 1 else 0

-- Reassemble the joint probability from its public-key contributions.
private lemma byPublic {P E S : Type} [Fintype P] [Fintype E]
    (d : FinDist (P × E × S)) (f : P × E → P × E × S → ℝ) :
    d.expect (fun k => f (pub k) k) = ∑ u, score d (weight u) (f u) := by
  unfold score
  rw [← FinDist.expect_finset_sum d Finset.univ (fun u k => weight u k * f u k)]
  refine FinDist.expect_congr _ fun k _ => ?_
  simp [weight, ite_mul]

private abbrev bitFintype (α : Type) [b : BitEncoding α] : Fintype α :=
  Fintype.ofEquiv _ b.equiv.symm

def AdaptiveClaim (sch : MultiHopFHEScheme) (M : CompModel) : Prop :=
  MultiHopFHESpec sch M ∧
  (∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l ≥ l₀, (sch.ctEvalBitLen l : ℝ) ≤ (l : ℝ)^ε) ∧
  (∀ dIn dHops dSize : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
    ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
      ∀ strat : sch.PK l → sch.EVK l → AdaptiveMultiHop (sch.CTEval l) 0 μ t S,
        ((sch.keygen l).bind fun ⟨pk, evk, sk⟩ =>
          execAdaptiveMultiHop
            (fun b => (sch.enc pk b).bind (sch.inConvert evk))
            (fun C xs => sch.evalHop evk C xs) (sch.decEval sk)
            Fin.elim0 Fin.elim0 (strat pk evk)).prob (fun ok => ok = false) ≤ err l)

/-- One negligible error bound applies to every strategy on raw and converted outputs. -/
def ObservedClaim (sch : MultiHopFHEScheme) (M : CompModel) : Prop :=
  MultiHopFHESpec sch M ∧
  (∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l ≥ l₀, (sch.ctEvalBitLen l : ℝ) ≤ (l : ℝ)^ε) ∧
  (∀ dIn dHops dSize : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
    ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
      ∀ strat : sch.PK l → sch.EVK l → ObservedMultiHop (sch.CT0 l) (sch.CTEval l) 0 μ t S,
        ((sch.keygen l).bind fun ⟨pk, evk, sk⟩ =>
          execObservedMultiHop
            (sch.enc pk) (sch.inConvert evk)
            (fun C xs => sch.evalHop evk C xs) (sch.decEval sk)
            Fin.elim0 Fin.elim0 (strat pk evk)).prob (fun ok => ok = false) ≤ err l)

/-- The published uniform bound on converted observations also bounds any strategy
that learns each raw ciphertext and its unique honest conversion. -/
theorem liftObservation {sch : MultiHopFHEScheme} {M : CompModel} (h : AdaptiveClaim sch M) :
    ObservedClaim sch M := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro dIn dHops dSize
  obtain ⟨err, hn, hb⟩ := h.2.2 dIn dHops dSize
  refine ⟨err, hn, ?_⟩
  intro l μ t S hμ ht hs strat
  let := bitFintype (sch.PK l)
  let := bitFintype (sch.EVK l)
  let := bitFintype (sch.CT0 l)
  let : Nonempty (sch.CT0 l) := ⟨(sch.bitCT0 l).equiv.symm 0⟩
  let d := sch.keygen l
  let dec := fun k : sch.PK l × sch.EVK l × sch.SK l => sch.decEval k.2.2
  let run (u : sch.PK l × sch.EVK l) (k : sch.PK l × sch.EVK l × sch.SK l) :=
    (execObservedMultiHop (sch.enc u.1) (sch.inConvert u.2)
      (fun C xs => sch.evalHop u.2 C xs) (dec k) Fin.elim0 Fin.elim0
      (strat u.1 u.2)).prob (· = false)
  choose q hq using fun u : sch.PK l × sch.EVK l =>
    compare d (weight u) (fun k => by unfold weight; split <;> norm_num)
      (sch.enc u.1) (sch.inConvert u.2) (fun C xs => sch.evalHop u.2 C xs)
      dec (strat u.1 u.2) Fin.elim0 Fin.elim0
  let run' (u : sch.PK l × sch.EVK l) (k : sch.PK l × sch.EVK l × sch.SK l) :=
    (execAdaptiveMultiHop (fun b => (sch.enc u.1 b).bind (sch.inConvert u.2))
      (fun C xs => sch.evalHop u.2 C xs) (dec k) Fin.elim0 Fin.elim0
      (q u)).prob (· = false)
  have hS : budget t S ≤ l ^ dSize := by unfold budget; split <;> omega
  have hbound := hb l μ t (budget t S) hμ ht hS (fun pk evk => q (pk, evk))
  rw [FinDist.prob_bind] at hbound ⊢
  change d.expect (fun k => run (pub k) k) ≤ err l
  change d.expect (fun k => run' (pub k) k) ≤ err l at hbound
  rw [byPublic] at hbound ⊢
  exact (Finset.sum_le_sum (fun u _ => hq u)).trans hbound

set_option maxHeartbeats 1000000 in
/-- The multi-hop conclusions of Informal Theorem 4 and Corollary 7.6(b) for all positive
scaling constants and the larger observation interface. -/
theorem observedBranches (M : CompModel) (h : SubexpLowNoiseLPNAssumption M)
    (c₁ c₂ : ℝ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    let cb := fun l => binCorCfgFamily (aPartB1 c₁ l) (n₀PartB1 c₁ l)
    let ct := fun l => twoBCorCfgFamily (aPartB2 c₂ l) (n₀PartB2 c₂ l)
    (CircPRMAssumption1 binCorCfgFamily M → ObservedClaim
       (mkCyclicFHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (hn₀PartB1_pos c₁) cb) M) ∧
    (CircPRMAssumption2 binCorCfgFamily M → ObservedClaim
       (mkBootFHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (haPartB1_pos c₁) (hn₀PartB1_pos c₁) cb) M) ∧
    (CircPRMAssumption1 twoBCorCfgFamily M → ObservedClaim
       (mkCyclicFHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (hn₀PartB2_pos c₂) ct) M) ∧
    (CircPRMAssumption2 twoBCorCfgFamily M → ObservedClaim
       (mkBootFHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (haPartB2_pos c₂) (hn₀PartB2_pos c₂) ct) M) :=
  let b := (cor_fhe_cpa M).2.1 c₁ h₁
  let t := (cor_fhe_cpa M).2.2 c₂ h₂
  ⟨fun hc => liftObservation (b.2.2.1 h hc), fun hc => liftObservation (b.2.2.2 h hc),
   fun hc => liftObservation (t.2.2.1 h hc), fun hc => liftObservation (t.2.2.2 h hc)⟩


/-- Private random tapes independent of setup can be sampled in advance.
The selected strategy is still a function of the public keys and all later observations. -/
theorem randomized {sch : MultiHopFHEScheme} {M : CompModel} (h : ObservedClaim sch M)
    (dIn dHops dSize : ℕ) :
    ∃ err : ℕ → ℝ, IsNegligible err ∧
    ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
      ∀ D : FinDist (sch.PK l → sch.EVK l → ObservedMultiHop (sch.CT0 l) (sch.CTEval l) 0 μ t S),
        (D.bind fun strat => (sch.keygen l).bind fun ⟨pk, evk, sk⟩ =>
          execObservedMultiHop
            (sch.enc pk) (sch.inConvert evk)
            (fun C xs => sch.evalHop evk C xs) (sch.decEval sk)
            Fin.elim0 Fin.elim0 (strat pk evk)).prob (fun ok => ok = false) ≤ err l := by
  obtain ⟨err, hn, hb⟩ := h.2.2 dIn dHops dSize
  refine ⟨err, hn, ?_⟩
  intro l μ t S hμ ht hs D
  rw [FinDist.prob_bind]
  exact (FinDist.expect_mono D (hb l μ t S hμ ht hs)).trans (FinDist.expect_const D _).le

/-- The explicit entry bound applies to the actual encryption and conversion
experiment for both bits on the same setup draw. The target key is arbitrary. -/
theorem entryExperiment {a : ℕ} (ha : 9 ≤ a) (hn₀ : 1 ≤ (2 ^ a) ^ 2) :
    let n : ℕ := 2 ^ a
    let κ := Nat.floor ((2 / 1000 : ℝ) * (n : ℝ))
    let cfg := twoBCorCfgFamily a (n ^ 2)
    ∀ S : Matrix (Fin n) (Fin n) F2,
      ((pkKeyGenDist (n ^ 2) n hn₀).bind fun ⟨pk, init⟩ =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          S (cfg.F_in init)).map fun key => (pk, key)).prob
        (fun q => ∃ b : F2, 6 * (2 : ℝ) ^ (-(2 / 1000 : ℝ) * n) <
          ((encDist hn₀ q.1 b).bind (evalRef cfg q.2)).prob
            (fun ct => ¬ ValidCt (3 / 16) S b ct)) ≤ (2 : ℝ) ^ (-(κ : ℝ)) := by
  intro n κ cfg S
  have h := cor_fhe_cpa_part_b2_entry ha hn₀
  have hkeys := h.2.1.2.2.1 S
  refine (FinDist.prob_mono _ ?_).trans hkeys
  rintro q ⟨b, hb⟩ good
  exact (not_lt_of_ge ((good b).trans h.2.2.2.2)) hb

end RMCompactHE.Observed
