import RMCompactHE.Security
import RMCompactHE.Sizes
import RMCompactHE.PaperAlgorithm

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

private lemma compare [Fintype Raw] [Nonempty Raw]
    (d : FinDist K) (w : K → ℝ)
    (enc : F2 → FinDist Raw) (convert : Raw → FinDist CT)
    (hop : ∀ {n L : ℕ}, LayeredCircuit n L → (Fin n → CT) → FinDist CT)
    (dec : K → CT → F2)
    {m μ t S : ℕ} (p : ObservedMultiHop Raw CT m μ t S)
    (cs : Fin m → CT) (bs : Fin m → F2) :
    ∃ q : AdaptiveMultiHop CT m μ t S,
    score d w (fun k => (execObservedMultiHop enc convert (@hop) (dec k) cs bs p).prob (· = false)) ≤
    score d w (fun k => (execAdaptiveMultiHop (fun b => (enc b).bind convert) (@hop)
      (dec k) cs bs q).prob (· = false)) := by
  induction p with
  | done => exact ⟨.done, le_rfl⟩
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
    compare d (weight u)
      (sch.enc u.1) (sch.inConvert u.2) (fun C xs => sch.evalHop u.2 C xs)
      dec (strat u.1 u.2) Fin.elim0 Fin.elim0
  let run' (u : sch.PK l × sch.EVK l) (k : sch.PK l × sch.EVK l × sch.SK l) :=
    (execAdaptiveMultiHop (fun b => (sch.enc u.1 b).bind (sch.inConvert u.2))
      (fun C xs => sch.evalHop u.2 C xs) (dec k) Fin.elim0 Fin.elim0
      (q u)).prob (· = false)
  have hbound := hb l μ t S hμ ht hs (fun pk evk => q (pk, evk))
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

namespace RMCompactHE
open scoped BigOperators
open Finset Filter

private lemma cyclic_fhe_of_paper_circ (𝓜 : CompModel)
    (aFn : ℕ → ℕ) (ha8 : ∀ lam, 8 ≤ aFn lam)
    (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
    (kmFn knFn : ℕ → ℕ)
    (specFn : ∀ lam : ℕ,
      EncodingCorrectnessSpec (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2))
        8 4 (kmFn lam) (knFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ))
    (sFn : ℕ → TableOp → ℕ) (κFn : ℕ → ℕ) (lam_u : ℕ)
    (ha_super : ∃ (c₀ : ℝ) (lam_a : ℕ), 0 < c₀ ∧
      ∀ lam ≥ lam_a, c₀ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ))
    (hM_poly : ∃ (C_M d_M lam_M : ℕ), 1 ≤ C_M ∧
      ∀ lam ≥ lam_M,
        2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
        rmDim ((cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).h_mask *
               (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).dStar)
          (cfgMaxVars (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2))) ≤ C_M * lam ^ d_M)
    (hct_subpoly : ∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ≤ (lam : ℝ) ^ ε)
    (hcfg_sq : ∀ a : ℕ, 8 ≤ a →
      let n₀ := (2 ^ a) ^ 2
      let cfg := cfgFamily a n₀
      (Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a) ∧
      cfg.h_mask = prmHMask a ∧ cfg.L_sum = prmLSum a ∧
      n₀ + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand ≤ (2 ^ a) ^ 3)
    (huniv_bnds : ReuseParameters aFn cfgFamily kmFn knFn specFn sFn κFn lam_u)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hCirc1 : CircPRMAssumption1Paper cfgFamily 𝓜) :
    let n₀Fn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) ^ 2
    let hn₀_pos : ∀ lam, 1 ≤ n₀Fn lam := fun lam =>
      Nat.one_le_pow 2 (2 ^ aFn lam) (Nat.one_le_pow _ 2 (by decide))
    let cfgFn (lam : ℕ) := cfgFamily (aFn lam) (n₀Fn lam)
    Observed.AdaptiveClaim (mkCyclicFHEScheme aFn n₀Fn hn₀_pos cfgFn) 𝓜 := by
  dsimp only
  let n₀Fn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) ^ 2
  let hn₀_pos : ∀ lam, 1 ≤ n₀Fn lam := fun lam =>
    Nat.one_le_pow 2 (2 ^ aFn lam) (Nat.one_le_pow _ 2 (by decide))
  let cfgFn (lam : ℕ) := cfgFamily (aFn lam) (n₀Fn lam)
  let schCyclic := mkCyclicFHEScheme aFn n₀Fn hn₀_pos cfgFn
  obtain ⟨c₀, lam_a, hc₀, ha_lb⟩ := ha_super
  obtain ⟨C_M, d_M, lam_M, hCM1, hM_bnds⟩ := hM_poly
  obtain ⟨C_base, hC_base1, hC_base⟩ := baseUnit_poly_b5 aFn ha8 cfgFamily
    (fun lam => (hcfg_sq (aFn lam) (ha8 lam)).2.2.1) hCM1 hM_bnds
  let d_pol := 8 * d_M
  let MFn (lam : ℕ) : ℕ := rmDim ((cfgFn lam).h_mask * (cfgFn lam).dStar) (cfgMaxVars (cfgFn lam))
  have hex_a_ge : ∀ N_a : ℕ, ∃ lam_thr : ℕ, ∀ lam ≥ lam_thr,
      N_a ≤ aFn lam ∧ N_a ≤ 2 ^ (aFn lam) := by
    intro N_a
    let R := ((N_a : ℝ) / c₀) ^ 2
    let mR := max 4 (Nat.ceil R + 1)
    refine ⟨max lam_a (2 ^ mR), fun lam hlam => ?_⟩
    have hla : lam_a ≤ lam := (le_max_left _ _).trans hlam
    have h2m : 2 ^ mR ≤ lam := (le_max_right _ _).trans hlam
    have hm_ℓ : (mR : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
      refine le_logb_two_of_rpow_le ?_
      rw [Real.rpow_natCast]; exact_mod_cast h2m
    have hR_ℓ : R ≤ Real.logb 2 (lam : ℝ) :=
      ((Nat.le_ceil R).trans (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 4 _)))).trans hm_ℓ
    have hNa_sq : (N_a : ℝ) / c₀ ≤ Real.sqrt (Real.logb 2 (lam : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N_a : ℝ) / c₀)]
      exact Real.sqrt_le_sqrt hR_ℓ
    have hNa_a : (N_a : ℝ) ≤ (aFn lam : ℝ) := by
      calc (N_a : ℝ) = c₀ * ((N_a : ℝ) / c₀) := by field_simp [hc₀.ne']
        _ ≤ c₀ * Real.sqrt (Real.logb 2 (lam : ℝ)) := mul_le_mul_of_nonneg_left hNa_sq hc₀.le
        _ ≤ (aFn lam : ℝ) := ha_lb lam hla
    have hnat : N_a ≤ aFn lam := by exact_mod_cast hNa_a
    exact ⟨hnat, hnat.trans Nat.lt_two_pow_self.le⟩
  have herrFresh_cube : ∀ lam ≥ lam_u,
      Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀Fn lam : ℝ)) +
        Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * ((2 ^ (aFn lam) : ℕ) : ℝ)) ≤
      2 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
    intro lam hlu
    have ha65 : 65537 ≤ aFn lam := (huniv_bnds lam hlu).1
    refine (errFresh_three_hundredths_le (aFn lam)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
    have ha4 : (aFn lam) ^ 4 ≤ 2 ^ (aFn lam) := pow_four_le_two_pow (by omega)
    have h400 : 400 * (aFn lam) ^ 3 ≤ 2 ^ (aFn lam) := by
      calc 400 * (aFn lam) ^ 3 ≤ (aFn lam) * (aFn lam) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (aFn lam) ^ 4 := by ring
        _ ≤ 2 ^ (aFn lam) := ha4
    have h400r : (400 : ℝ) * ((aFn lam : ℝ) ^ 3) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by
      have : ((400 * (aFn lam) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by exact_mod_cast h400
      exact (le_of_eq (by push_cast; ring)).trans this
    linarith only [h400r]
  have hadapt_cyc :
      ∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
              CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
              AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
            ((cyclicFHEKeyGen (hn₀_pos lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀_pos lam) pk b).bind (evalRef (cfgFn lam) evk.K_in))
                (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam := by
    intro dIn dHops dSize
    let dSum := dIn + dHops + dSize
    let errAd (lam : ℕ) : ℝ :=
      if lam < max 2 lam_u then 1
      else ((18 * lam ^ dSum : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
    refine ⟨errAd, neg_master_b5 hc₀ ha_lb 18 dSum lam_u 1 (by norm_num), ?_⟩
    intro lam μ t C_tot hμ ht hC strategy
    by_cases hlt : lam < max 2 lam_u
    · dsimp [errAd]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
    · dsimp [errAd]; rw [if_neg hlt, neg_one_mul]
      have hge := Nat.le_of_not_lt hlt
      have hlam1 : 1 ≤ lam := by omega
      have hlu : lam_u ≤ lam := (le_max_right _ _).trans hge
      obtain ⟨_, hs_pos, hs_k, hs_fl, hκ1, hκ_ge, _, hmaxU_le, heps_in_le⟩ := huniv_bnds lam hlu
      have hun := (thm_univ_closure (hn₀_pos lam) (specFn lam)
        (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
        (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl hκ1).2.2.2.1.2 strategy
      refine hun.trans ?_
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := Real.rpow_nonneg (by norm_num) _
      have hκ_pow : (2 : ℝ) ^ (-(κFn lam : ℝ)) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hκ_ge)
      have h18 : 7 + 6 * μ + (4 * C_tot + t) ≤ 18 * lam ^ dSum := by
        have h1 : 1 ≤ lam ^ dSum := Nat.one_le_pow dSum lam hlam1
        have h2 : μ ≤ lam ^ dSum := hμ.trans (Nat.pow_le_pow_right hlam1 (by dsimp [dSum]; omega))
        have h3 : t ≤ lam ^ dSum := ht.trans (Nat.pow_le_pow_right hlam1 (by dsimp [dSum]; omega))
        have h4 : C_tot ≤ lam ^ dSum := hC.trans (Nat.pow_le_pow_right hlam1 (by dsimp [dSum]; omega))
        omega
      calc
        (6 + 1 : ℝ) * (2 : ℝ) ^ (-(κFn lam : ℝ)) + (μ : ℝ) * _ + ((4 * C_tot + t : ℕ) : ℝ) * _
          ≤ 7 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) +
            (μ : ℝ) * (6 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3))) +
            ((4 * C_tot + t : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
            refine add_le_add (add_le_add ?_
              (mul_le_mul_of_nonneg_left heps_in_le (Nat.cast_nonneg _)))
              (mul_le_mul_of_nonneg_left hmaxU_le (Nat.cast_nonneg _))
            rw [show (6 + 1 : ℝ) = 7 by norm_num]
            exact mul_le_mul_of_nonneg_left hκ_pow (by norm_num)
        _ = (((7 + 6 * μ + (4 * C_tot + t) : ℕ) : ℝ)) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
            push_cast; ring
        _ ≤ ((18 * lam ^ dSum : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast h18) hpos2
  refine ⟨⟨?_, ?_, ?_⟩, hct_subpoly, hadapt_cyc⟩
  · -- Fresh & 2-hop correctness:
    let errFreshFHE (lam : ℕ) : ℝ :=
      if lam < max 2 lam_u then 1
      else ((2 * lam ^ 0 : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
    intro dSize
    obtain ⟨errAd, herrAd, hAd⟩ := hadapt_cyc (dSize + 2) 2 dSize
    refine ⟨errFreshFHE, fun lam => if lam < 3 then 1 else errAd lam,
      neg_master_b5 hc₀ ha_lb 2 0 lam_u 1 (by norm_num),
      isNegligible_ite_one 3 (fun lam _ =>
        (FinDist.prob_nonneg _ _).trans (hAd lam 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (fun _ _ => .done))) herrAd, ?_, ?_⟩
    · intro lam b₀
      have hfeq :
          ((schCyclic.keygen lam).bind fun ⟨pk, _evk, sk⟩ =>
            (schCyclic.enc pk b₀).map fun ct₀ => (sk, ct₀)).prob
            (fun p => schCyclic.decFresh p.1 p.2 ≠ b₀) =
          ((pkKeyGenDist (n₀Fn lam) (2 ^ (aFn lam)) (hn₀_pos lam)).bind fun ⟨pk, S_init⟩ =>
            (encDist (hn₀_pos lam) pk b₀).map fun ct₁ => (S_init, ct₁)).prob
            (fun q => decWithKey q.1 q.2 ≠ b₀) := by
        dsimp [schCyclic, mkCyclicFHEScheme]
        rw [← cyclicFHE_fresh_dist_eq (hn₀_pos lam) (cfgFn lam) b₀]
        unfold FinDist.prob; simp only [FinDist.expect_bind, FinDist.expect_map]
      rw [hfeq]
      by_cases hlt : lam < max 2 lam_u
      · dsimp [errFreshFHE]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
      · dsimp [errFreshFHE]; rw [if_neg hlt]
        have hlu : lam_u ≤ lam := (le_max_right 2 lam_u).trans (Nat.le_of_not_lt hlt)
        obtain ⟨_, hs_pos, hs_k, hs_fl, _, _, _, _, _⟩ := huniv_bnds lam hlu
        have htc := thm_correctness (hn₀_pos lam) (specFn lam)
          (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
          (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl
        refine ((FinDist.prob_mono _ fun q hne => Or.inr hne).trans (htc.1 b₀)).trans ?_
        exact (herrFresh_cube lam hlu).trans_eq (by simp only [neg_one_mul])
    · intro lam μ L₁ L₂ hμ C₁ C₂ hSz b
      dsimp only
      by_cases hlt3 : lam < 3
      · rw [if_pos hlt3]; exact FinDist.prob_le_one _ _
      · rw [if_neg hlt3]
        obtain ⟨μ', _hμ'1, hμ'le, emb, C₁', hsz1, _, hev1, _, hcyc1, _⟩ :=
          LayeredCircuit.exists_active_compaction hμ C₁
        let b' : Fin μ' → F2 := fun k => b (emb k)
        have hμ'_bnd : μ' ≤ lam ^ (dSize + 2) := by
          have h1 : 1 ≤ lam ^ dSize := Nat.one_le_pow dSize lam (by omega)
          have h3 : 3 ≤ lam ^ 2 := by
            calc 3 ≤ 3 * 3 := by decide
              _ ≤ lam * lam := Nat.mul_le_mul (by omega) (by omega)
              _ = lam ^ 2 := (sq lam).symm
          calc μ' ≤ 2 * C₁.size + 1 := hμ'le
            _ ≤ 3 * lam ^ dSize := by omega
            _ ≤ lam ^ 2 * lam ^ dSize := Nat.mul_le_mul_right _ h3
            _ = lam ^ (dSize + 2) := by rw [← pow_add, add_comm]
        have h2_bnd : 2 ≤ lam ^ 2 := by
          calc 2 ≤ 3 * 3 := by decide
            _ ≤ lam * lam := Nat.mul_le_mul (by omega) (by omega)
            _ = lam ^ 2 := (sq lam).symm
        have htot_bnd : C₁'.size + (C₂.size + 0) ≤ lam ^ dSize := by rw [hsz1]; omega
        obtain ⟨prog, hprog⟩ := twoHop_prob_le_execAdaptiveMultiHop
          (CTEval := Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) C₁' C₂ b'
        rw [FinDist.prob_bind]
        refine (le_trans ?_ (hAd lam μ' 2 (C₁'.size + (C₂.size + 0))
          hμ'_bnd h2_bnd htot_bnd (fun _ _ => prog)))
        rw [FinDist.prob_bind]
        dsimp [schCyclic, mkCyclicFHEScheme]
        refine FinDist.expect_mono _ fun q => ?_
        have hpt :
            (((FinDist.piFin fun i =>
                (encDist (hn₀_pos lam) q.1 (b i)).bind (evalRef (cfgFn lam) q.2.1.K_in)).bind fun cts =>
              (cyclicEvalHop (cfgFn lam) q.2.1 C₁ cts).bind fun ct₁ =>
                (cyclicEvalHop (cfgFn lam) q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (q.2.2, ct₁, ct₂)).prob
              (fun p => decWithKey p.1.2 p.2.1 ≠ C₁.eval b ∨
                        decWithKey p.1.2 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b))) =
            (((FinDist.piFin fun k =>
                (encDist (hn₀_pos lam) q.1 (b' k)).bind (evalRef (cfgFn lam) q.2.1.K_in)).bind fun cts' =>
              (cyclicEvalHop (cfgFn lam) q.2.1 C₁' cts').bind fun ct₁ =>
                (cyclicEvalHop (cfgFn lam) q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (ct₁, ct₂)).prob
              (fun p => decWithKey q.2.2.2 p.1 ≠ C₁'.eval b' ∨
                        decWithKey q.2.2.2 p.2 ≠ C₂.eval (fun _ => C₁'.eval b'))) := by
          simp_rw [hcyc1 (cfgFn lam) q.2.1]
          rw [← piFin_map_embedding
            (fun i => (encDist (hn₀_pos lam) q.1 (b i)).bind (evalRef (cfgFn lam) q.2.1.K_in)) emb,
            finDist_map_bind_b5, ← hev1 b]
          unfold FinDist.prob; simp only [FinDist.expect_bind, FinDist.expect_map]; rfl
        rw [hpt]
        exact hprog
          (fun bit => (encDist (hn₀_pos lam) q.1 bit).bind (evalRef (cfgFn lam) q.2.1.K_in))
          (fun {arity L} C inCts => cyclicEvalHop (cfgFn lam) q.2.1 C inCts)
          (decWithKey q.2.2.2)
  · -- Efficiency:
    refine ⟨C_base, d_pol, fun lam hlam1 => ?_⟩
    have hb := hC_base lam hlam1
    have h7 : 7 * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤
        (3 * (bootDepth (aFn lam) + 1) + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have h8 : 8 * 2 ^ (aFn lam) * MFn lam ≤
        (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    dsimp only [schCyclic, mkCyclicFHEScheme, MFn, cfgFn, n₀Fn, d_pol, cfgMaxVars] at hb h7 h8 ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · -- IND-CPA from `CircPRMAssumption1Paper`:
    intro dAdv
    obtain ⟨ε₀, η₀, hε₀, _, hη₀, hLpnB⟩ := hLPN
    obtain ⟨η, n_min, hη, _, hCircB⟩ := hCirc1 3 (by decide)
    obtain ⟨a₀, hrpow⟩ := rpow_eps_ge_cube hε₀
    obtain ⟨lam_thr, hthr⟩ := hex_a_ge (max 16 (max a₀ n_min))
    let lam₁ := max 2 lam_thr
    let C_P : ℕ := 4 + 32 * C_base
    let C_T : ℕ := 2 + 14 * C_base
    let d_tot : ℕ := dAdv + 2 * d_pol + 2
    let C_prod : ℕ := C_P * C_T
    let advFn (lam : ℕ) : ℝ :=
      if lam < max 2 lam₁ then 1
      else ((C_prod * lam ^ d_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-min η η₀ * ((aFn lam : ℝ) ^ 3))
    refine ⟨advFn, neg_master_b5 hc₀ ha_lb C_prod d_tot lam₁ (min η η₀) (lt_min hη hη₀), ?_⟩
    intro lam D hAdmD hDT
    by_cases hlt : lam < max 2 lam₁
    · dsimp [advFn]; rw [if_pos hlt]; exact adv_le_one_sec _ _ D
    · dsimp [advFn]; rw [if_neg hlt]
      have hge := Nat.le_of_not_lt hlt
      have hlam1 : 1 ≤ lam := by omega
      obtain ⟨ha_max, h2a_max⟩ := hthr lam
        ((le_max_right 2 lam_thr).trans ((le_max_right 2 lam₁).trans hge))
      have ha16 : 16 ≤ aFn lam := (le_max_left 16 _).trans ha_max
      have ha0_le : a₀ ≤ aFn lam := ((le_max_left a₀ n_min).trans (le_max_right 16 _)).trans ha_max
      have hnmin_2a : n_min ≤ 2 ^ (aFn lam) :=
        ((le_max_right a₀ n_min).trans (le_max_right 16 _)).trans h2a_max
      have hn_lt_n0 : 2 ^ (aFn lam) < n₀Fn lam := by
        dsimp [n₀Fn]
        have : 2 ≤ 2 ^ (aFn lam) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (aFn lam) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith only [this]
      obtain ⟨hd_p, hhm, hLs, hm_in, hm_xor, hm_nand⟩ := hcfg_sq (aFn lam) (ha8 lam)
      have hD_le_n :
          (cfgFamily (aFn lam) (n₀Fn lam)).h_mask * (cfgFamily (aFn lam) (n₀Fn lam)).dStar ≤
            2 ^ (aFn lam) := by
        dsimp only [n₀Fn]; rw [hhm]
        exact prmHMask_mul_le_two_pow (ha8 lam) hd_p.2.2
      have hdich_raw := (thm_ind_cpa (hn₀_pos lam) (cfgFn lam) 0 𝓜).2.2.2.1 D hAdmD
      have hdich_fhe :
          (FinDist.adv (fheIndCpaDist schCyclic lam 1) (fheIndCpaDist schCyclic lam 0) D.acc / 4 ≤
            (((D.time + indCpaSimOverhead (cfgFn lam) 2 : ℕ) : ℝ) + 1) *
              (2 : ℝ) ^ (-η * prmLambdaReal (aFn lam) (cfgFn lam).dStar)) ∨
          ExistsDLPNDistinguisher (hn₀_pos lam) (2 ^ (aFn lam)) 𝓜
            (D.time + indCpaSimOverhead (cfgFn lam) 2)
            (FinDist.adv (fheIndCpaDist schCyclic lam 1) (fheIndCpaDist schCyclic lam 0) D.acc) := by
        rcases hdich_raw with ⟨D_circ, hAdm_circ, hTc, hAc⟩ | hdlpn
        · left
          have hcirc_step := hCircB (aFn lam) (n₀Fn lam) hnmin_2a (ha8 lam) hn_lt_n0
            hhm hLs hd_p.1 hd_p.2.1 hd_p.2.2
            (by dsimp only [n₀Fn] at hn_lt_n0 hD_le_n ⊢; omega) hm_in
            (by dsimp only [n₀Fn] at hD_le_n ⊢; omega)
            (by dsimp only [n₀Fn] at hm_xor ⊢; omega)
            (by dsimp only [n₀Fn] at hD_le_n ⊢; omega) hm_xor
            (by dsimp only [n₀Fn] at hD_le_n ⊢; omega) hm_nand
            D_circ hAdm_circ
          refine hAc.trans (hcirc_step.trans ?_)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
          have hTr : (D_circ.time : ℝ) ≤ ((D.time + indCpaSimOverhead (cfgFn lam) 2 : ℕ) : ℝ) := by
            exact_mod_cast hTc
          linarith only [hTr]
        · exact Or.inr hdlpn
      have hbnd := fhe_dichotomy_bound (hn₀_pos lam) hη hη₀ ha16 ha0_le hn_lt_n0.le hrpow hd_p.2.1
        (fun N hN => hLpnB (n₀Fn lam) N (hn₀_pos lam) hN) hdich_fhe
      refine hbnd.trans ?_
      have hb_unit := hC_base lam hlam1
      dsimp only [d_pol] at hb_unit
      have hov_le : indCpaSimOverhead (cfgFn lam) 2 ≤ 14 * C_base * lam ^ d_pol := by
        unfold indCpaSimOverhead
        have h13 : (3 * 2 + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤
            2 * ((3 * (bootDepth (aFn lam) + 1) + 7) *
              2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) := by
          have hc13 : 3 * 2 + 7 ≤ 2 * (3 * (bootDepth (aFn lam) + 1) + 7) := by omega
          calc
            (3 * 2 + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2
              = (3 * 2 + 7) * (2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) := by ring
            _ ≤ (2 * (3 * (bootDepth (aFn lam) + 1) + 7)) *
                  (2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) :=
                Nat.mul_le_mul_right _ hc13
            _ = _ := by ring
        have h1 : (3 * 2 + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 +
            (2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3 ≤
            14 * (C_base * lam ^ d_pol) := by
          dsimp only [MFn, cfgFn, n₀Fn, d_pol] at hb_unit h13 ⊢; omega
        exact h1.trans_eq (by ring)
      have hP_le : 4 + 16 * (2 ^ (aFn lam) + 1) ≤ C_P * lam ^ d_pol := by
        have h2a_le : 2 ^ (aFn lam) ≤ C_base * lam ^ d_pol := by
          dsimp only [d_pol] at hb_unit ⊢; omega
        have h1pos : 1 ≤ lam ^ d_pol := Nat.one_le_pow d_pol lam hlam1
        have hCpos : 1 ≤ C_base * lam ^ d_pol := Nat.mul_pos hC_base1 h1pos
        calc 4 + 16 * (2 ^ (aFn lam) + 1) ≤ 4 * lam ^ d_pol + 32 * (C_base * lam ^ d_pol) := by omega
          _ = C_P * lam ^ d_pol := by dsimp [C_P]; ring
      have hT_le : D.time + indCpaSimOverhead (cfgFn lam) 2 + 1 ≤ C_T * lam ^ (dAdv + d_pol) := by
        have hd1 : lam ^ dAdv ≤ lam ^ (dAdv + d_pol) := Nat.pow_le_pow_right hlam1 (by omega)
        have hd2 : lam ^ d_pol ≤ lam ^ (dAdv + d_pol) := Nat.pow_le_pow_right hlam1 (by omega)
        have h1pos : 1 ≤ lam ^ (dAdv + d_pol) := Nat.one_le_pow _ lam hlam1
        calc
          D.time + indCpaSimOverhead (cfgFn lam) 2 + 1
            ≤ lam ^ (dAdv + d_pol) + 14 * C_base * lam ^ (dAdv + d_pol) + lam ^ (dAdv + d_pol) :=
              Nat.add_le_add (Nat.add_le_add (hDT.trans hd1)
                (hov_le.trans (Nat.mul_le_mul_left _ hd2))) h1pos
          _ = C_T * lam ^ (dAdv + d_pol) := by dsimp [C_T]; ring
      have hprod_nat :
          (4 + 16 * (2 ^ (aFn lam) + 1)) * (D.time + indCpaSimOverhead (cfgFn lam) 2 + 1) ≤
          C_prod * lam ^ d_tot := by
        calc
          _ ≤ (C_P * lam ^ d_pol) * (C_T * lam ^ (dAdv + d_pol)) := Nat.mul_le_mul hP_le hT_le
          _ = C_prod * lam ^ (d_pol + (dAdv + d_pol)) := by dsimp [C_prod]; rw [pow_add]; ring
          _ ≤ C_prod * lam ^ d_tot :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlam1 (by dsimp [d_tot]; omega))
      have hprod_r :
          (4 + 16 * ((2 ^ (aFn lam) + 1 : ℕ) : ℝ)) *
            (((D.time + indCpaSimOverhead (cfgFn lam) 2 : ℕ) : ℝ) + 1) ≤
          ((C_prod * lam ^ d_tot : ℕ) : ℝ) := by exact_mod_cast hprod_nat
      have hcast_cube : ((aFn lam ^ 3 : ℕ) : ℝ) = (aFn lam : ℝ) ^ 3 := by push_cast; rfl
      rw [hcast_cube]
      exact mul_le_mul_of_nonneg_right hprod_r (Real.rpow_nonneg (by norm_num) _)

private lemma boot_fhe_of_paper_circ (𝓜 : CompModel)
    (aFn : ℕ → ℕ) (ha8 : ∀ lam, 8 ≤ aFn lam)
    (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
    (kmFn knFn : ℕ → ℕ)
    (specFn : ∀ lam : ℕ,
      EncodingCorrectnessSpec (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2))
        8 4 (kmFn lam) (knFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ))
    (sFn : ℕ → TableOp → ℕ) (κFn : ℕ → ℕ) (lam_u : ℕ)
    (ha_super : ∃ (c₀ : ℝ) (lam_a : ℕ), 0 < c₀ ∧
      ∀ lam ≥ lam_a, c₀ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ))
    (hM_poly : ∃ (C_M d_M lam_M : ℕ), 1 ≤ C_M ∧
      ∀ lam ≥ lam_M,
        2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
        rmDim ((cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).h_mask *
               (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).dStar)
          (cfgMaxVars (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2))) ≤ C_M * lam ^ d_M)
    (hct_subpoly : ∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ≤ (lam : ℝ) ^ ε)
    (hcfg_sq : ∀ a : ℕ, 8 ≤ a →
      let n₀ := (2 ^ a) ^ 2
      let cfg := cfgFamily a n₀
      (Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a) ∧
      cfg.h_mask = prmHMask a ∧ cfg.L_sum = prmLSum a ∧
      n₀ + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand ≤ (2 ^ a) ^ 3)
    (huniv_bnds : ReuseParameters aFn cfgFamily kmFn knFn specFn sFn κFn lam_u)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hCirc2 : CircPRMAssumption2Paper cfgFamily 𝓜) :
    let n₀Fn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) ^ 2
    let ha1 : ∀ lam, 1 ≤ aFn lam := fun lam => Nat.le_trans (by decide) (ha8 lam)
    let hn₀_pos : ∀ lam, 1 ≤ n₀Fn lam := fun lam =>
      Nat.one_le_pow 2 (2 ^ aFn lam) (Nat.one_le_pow _ 2 (by decide))
    let cfgFn (lam : ℕ) := cfgFamily (aFn lam) (n₀Fn lam)
    Observed.AdaptiveClaim (mkBootFHEScheme aFn n₀Fn ha1 hn₀_pos cfgFn) 𝓜 := by
  dsimp only
  let n₀Fn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) ^ 2
  let ha1 : ∀ lam, 1 ≤ aFn lam := fun lam => Nat.le_trans (by decide) (ha8 lam)
  let hn₀_pos : ∀ lam, 1 ≤ n₀Fn lam := fun lam =>
    Nat.one_le_pow 2 (2 ^ aFn lam) (Nat.one_le_pow _ 2 (by decide))
  let cfgFn (lam : ℕ) := cfgFamily (aFn lam) (n₀Fn lam)
  let schBoot := mkBootFHEScheme aFn n₀Fn ha1 hn₀_pos cfgFn
  obtain ⟨c₀, lam_a, hc₀, ha_lb⟩ := ha_super
  obtain ⟨C_M, d_M, lam_M, hCM1, hM_bnds⟩ := hM_poly
  obtain ⟨C_base, hC_base1, hC_base⟩ := baseUnit_poly_b5 aFn ha8 cfgFamily
    (fun lam => (hcfg_sq (aFn lam) (ha8 lam)).2.2.1) hCM1 hM_bnds
  let d_pol := 8 * d_M
  let MFn (lam : ℕ) : ℕ := rmDim ((cfgFn lam).h_mask * (cfgFn lam).dStar) (cfgMaxVars (cfgFn lam))
  have hex_a_ge : ∀ N_a : ℕ, ∃ lam_thr : ℕ, ∀ lam ≥ lam_thr,
      N_a ≤ aFn lam ∧ N_a ≤ 2 ^ (aFn lam) := by
    intro N_a
    let R := ((N_a : ℝ) / c₀) ^ 2
    let mR := max 4 (Nat.ceil R + 1)
    refine ⟨max lam_a (2 ^ mR), fun lam hlam => ?_⟩
    have hla : lam_a ≤ lam := (le_max_left _ _).trans hlam
    have h2m : 2 ^ mR ≤ lam := (le_max_right _ _).trans hlam
    have hm_ℓ : (mR : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
      refine le_logb_two_of_rpow_le ?_
      rw [Real.rpow_natCast]; exact_mod_cast h2m
    have hR_ℓ : R ≤ Real.logb 2 (lam : ℝ) :=
      ((Nat.le_ceil R).trans (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 4 _)))).trans hm_ℓ
    have hNa_sq : (N_a : ℝ) / c₀ ≤ Real.sqrt (Real.logb 2 (lam : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N_a : ℝ) / c₀)]
      exact Real.sqrt_le_sqrt hR_ℓ
    have hNa_a : (N_a : ℝ) ≤ (aFn lam : ℝ) := by
      calc (N_a : ℝ) = c₀ * ((N_a : ℝ) / c₀) := by field_simp [hc₀.ne']
        _ ≤ c₀ * Real.sqrt (Real.logb 2 (lam : ℝ)) := mul_le_mul_of_nonneg_left hNa_sq hc₀.le
        _ ≤ (aFn lam : ℝ) := ha_lb lam hla
    have hnat : N_a ≤ aFn lam := by exact_mod_cast hNa_a
    exact ⟨hnat, hnat.trans Nat.lt_two_pow_self.le⟩
  have herrFresh_cube : ∀ lam ≥ lam_u,
      Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀Fn lam : ℝ)) +
        Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * ((2 ^ (aFn lam) : ℕ) : ℝ)) ≤
      2 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
    intro lam hlu
    have ha65 : 65537 ≤ aFn lam := (huniv_bnds lam hlu).1
    refine (errFresh_three_hundredths_le (aFn lam)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
    have ha4 : (aFn lam) ^ 4 ≤ 2 ^ (aFn lam) := pow_four_le_two_pow (by omega)
    have h400 : 400 * (aFn lam) ^ 3 ≤ 2 ^ (aFn lam) := by
      calc 400 * (aFn lam) ^ 3 ≤ (aFn lam) * (aFn lam) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (aFn lam) ^ 4 := by ring
        _ ≤ 2 ^ (aFn lam) := ha4
    have h400r : (400 : ℝ) * ((aFn lam : ℝ) ^ 3) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by
      have : ((400 * (aFn lam) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by exact_mod_cast h400
      exact (le_of_eq (by push_cast; ring)).trans this
    linarith only [h400r]
  have hadapt_boot :
      ∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
              BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
              AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
            ((bootFHEKeyGen (hn₀_pos lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀_pos lam) pk b).bind (bootInConvert (cfgFn lam) evk))
                (fun C inCts => bootEvalHop (ha1 lam) (cfgFn lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam := by
    intro dIn dHops dSize
    let lam_bu := max lam_u lam_M
    let dSum := 2 * d_M + dIn + dHops + dSize
    let C_ad := 300 * C_M ^ 2
    let errAd (lam : ℕ) : ℝ :=
      if lam < max 2 lam_bu then 1
      else ((C_ad * lam ^ dSum : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
    refine ⟨errAd, neg_master_b5 hc₀ ha_lb C_ad dSum lam_bu 1 (by norm_num), ?_⟩
    intro lam μ t C_tot hμ ht hC strategy
    by_cases hlt : lam < max 2 lam_bu
    · dsimp [errAd]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
    · dsimp [errAd]; rw [if_neg hlt, neg_one_mul]
      have hge := Nat.le_of_not_lt hlt
      have hlam1 : 1 ≤ lam := by omega
      have hlu : lam_u ≤ lam := (le_max_left _ _).trans ((le_max_right 2 lam_bu).trans hge)
      have hlM : lam_M ≤ lam := (le_max_right _ _).trans ((le_max_right 2 lam_bu).trans hge)
      obtain ⟨ha65, hs_pos, hs_k, hs_fl, hκ1, hκ_ge, _, hmaxU_le, heps_in_le⟩ := huniv_bnds lam hlu
      obtain ⟨hn_K, _⟩ := hM_bnds lam hlM
      obtain ⟨_, hhm, hLs, _, _, _⟩ := hcfg_sq (aFn lam) (ha8 lam)
      have hp_le_mid : ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum ≤ 3 / 16 := by
        dsimp [cfgFn, n₀Fn]; rw [hhm, hLs]
        linarith [ermRate_calib_lt (ha8 lam)]
      have hun := ((thm_univ_closure (hn₀_pos lam) (specFn lam)
        (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
        (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl hκ1).2.2.2.2
        (ha1 lam) hp_le_mid).2 strategy
      refine hun.trans ?_
      have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := Real.rpow_nonneg (by norm_num) _
      have hκ_pow : (2 : ℝ) ^ (-(κFn lam : ℝ)) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hκ_ge)
      have hbk_tail :
          (((2 ^ (aFn lam) * 2 ^ (aFn lam) : ℕ) : ℝ)) *
            Real.exp (-2 * ((3 / 16 : ℝ) - ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) ^ 2 *
              ((2 ^ (aFn lam) : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
        dsimp [cfgFn, n₀Fn]; rw [hhm, hLs]; exact bootKey_tail_le_cube ha65
      let n := 2 ^ (aFn lam)
      let Km := C_M * lam ^ d_M
      have hKm1 : 1 ≤ Km := Nat.mul_pos hCM1 (Nat.one_le_pow d_M lam hlam1)
      have hbd_K : bootDepth (aFn lam) ≤ Km := (bootDepth_le_pow (ha8 lam)).trans hn_K
      have hdec_K : maxDecCircuitSize (aFn lam) (ha1 lam) ≤ 90 * Km ^ 2 := by
        calc maxDecCircuitSize (aFn lam) (ha1 lam) ≤ 90 * (n * n) :=
            maxDecCircuitSize_le (aFn lam) (ha1 lam)
          _ ≤ 90 * (Km * Km) := Nat.mul_le_mul_left 90 (Nat.mul_le_mul hn_K hn_K)
          _ = 90 * Km ^ 2 := by ring
      have hpref_nat :
          (3 * (bootDepth (aFn lam) + 1) + 1) + 1 + 6 * μ +
            (3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot + μ * bootDepth (aFn lam)) ≤
          C_ad * lam ^ dSum := by
        have h1d : 1 ≤ lam ^ (dIn + dHops + dSize) := Nat.one_le_pow _ lam hlam1
        have hμ_d : μ ≤ lam ^ (dIn + dHops + dSize) :=
          hμ.trans (Nat.pow_le_pow_right hlam1 (by omega))
        have hC_d : C_tot ≤ lam ^ (dIn + dHops + dSize) :=
          hC.trans (Nat.pow_le_pow_right hlam1 (by omega))
        have hK_K2 : Km ≤ Km ^ 2 := by nlinarith only [hKm1]
        have h1_K2 : 1 ≤ Km ^ 2 := Nat.one_le_pow 2 Km hKm1
        have hstep1 : 3 * (bootDepth (aFn lam) + 1) + 2 ≤ 8 * Km ^ 2 * lam ^ (dIn + dHops + dSize) := by
          have : 3 * (bootDepth (aFn lam) + 1) + 2 ≤ 8 * Km ^ 2 := by omega
          calc 3 * (bootDepth (aFn lam) + 1) + 2 ≤ (8 * Km ^ 2) * 1 := by omega
            _ ≤ (8 * Km ^ 2) * lam ^ (dIn + dHops + dSize) := Nat.mul_le_mul_left _ h1d
        have hstep2 : 6 * μ ≤ 6 * Km ^ 2 * lam ^ (dIn + dHops + dSize) := by
          calc 6 * μ = 6 * 1 * μ := by ring
            _ ≤ 6 * Km ^ 2 * lam ^ (dIn + dHops + dSize) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1_K2) hμ_d
        have hstep3 : 3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot ≤
            273 * Km ^ 2 * lam ^ (dIn + dHops + dSize) :=
          Nat.mul_le_mul (by omega) hC_d
        have hstep4 : μ * bootDepth (aFn lam) ≤ Km ^ 2 * lam ^ (dIn + dHops + dSize) := by
          calc μ * bootDepth (aFn lam) = bootDepth (aFn lam) * μ := mul_comm _ _
            _ ≤ Km ^ 2 * lam ^ (dIn + dHops + dSize) := Nat.mul_le_mul (hbd_K.trans hK_K2) hμ_d
        have hK2_eq : Km ^ 2 * lam ^ (dIn + dHops + dSize) = C_M ^ 2 * lam ^ dSum := by
          dsimp [Km, dSum]
          rw [Nat.mul_pow, ← pow_mul, mul_comm d_M 2, mul_assoc, ← pow_add]
          congr 2; omega
        calc
          (3 * (bootDepth (aFn lam) + 1) + 1) + 1 + 6 * μ +
              (3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot + μ * bootDepth (aFn lam))
            ≤ (8 + 6 + 273 + 1) * (Km ^ 2 * lam ^ (dIn + dHops + dSize)) := by
              have hsum4 := Nat.add_le_add (Nat.add_le_add hstep1 hstep2) (Nat.add_le_add hstep3 hstep4)
              linarith only [hsum4]
          _ ≤ 300 * (C_M ^ 2 * lam ^ dSum) := by rw [hK2_eq]; omega
          _ = C_ad * lam ^ dSum := by dsimp [C_ad]; ring
      calc
        ((3 * (bootDepth (aFn lam) + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κFn lam : ℝ)) +
            (((n * n : ℕ) : ℝ)) * Real.exp (-2 * ((3 / 16 : ℝ) - _) ^ 2 * (n : ℝ)) +
            (μ : ℝ) * _ +
            ((3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot +
              μ * bootDepth (aFn lam) : ℕ) : ℝ) * _
          ≤ ((3 * (bootDepth (aFn lam) + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) +
            1 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) +
            (μ : ℝ) * (6 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3))) +
            ((3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot +
              μ * bootDepth (aFn lam) : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
            add_le_add
              (add_le_add
                (add_le_add (mul_le_mul_of_nonneg_left hκ_pow (Nat.cast_nonneg _))
                  (by rw [one_mul]; dsimp only [n]; exact hbk_tail))
                (mul_le_mul_of_nonneg_left heps_in_le (Nat.cast_nonneg _)))
              (mul_le_mul_of_nonneg_left hmaxU_le (Nat.cast_nonneg _))
        _ = ((((3 * (bootDepth (aFn lam) + 1) + 1) + 1 + 6 * μ +
              (3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot +
                μ * bootDepth (aFn lam)) : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by push_cast; ring
        _ ≤ ((C_ad * lam ^ dSum : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hpref_nat) hpos2
  refine ⟨⟨?_, ?_, ?_⟩, hct_subpoly, hadapt_boot⟩
  · -- Fresh & 2-hop correctness:
    let errFreshFHE (lam : ℕ) : ℝ :=
      if lam < max 2 lam_u then 1
      else ((2 * lam ^ 0 : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
    intro dSize
    obtain ⟨errAd, herrAd, hAd⟩ := hadapt_boot (dSize + 2) 2 dSize
    refine ⟨errFreshFHE, fun lam => if lam < 3 then 1 else errAd lam,
      neg_master_b5 hc₀ ha_lb 2 0 lam_u 1 (by norm_num),
      isNegligible_ite_one 3 (fun lam _ =>
        (FinDist.prob_nonneg _ _).trans (hAd lam 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (fun _ _ => .done))) herrAd, ?_, ?_⟩
    · intro lam b₀
      have hfeq :
          ((schBoot.keygen lam).bind fun ⟨pk, _evk, sk⟩ =>
            (schBoot.enc pk b₀).map fun ct₀ => (sk, ct₀)).prob
            (fun p => schBoot.decFresh p.1 p.2 ≠ b₀) =
          ((pkKeyGenDist (n₀Fn lam) (2 ^ (aFn lam)) (hn₀_pos lam)).bind fun ⟨pk, S_init⟩ =>
            (encDist (hn₀_pos lam) pk b₀).map fun ct₁ => (S_init, ct₁)).prob
            (fun q => decWithKey q.1 q.2 ≠ b₀) := by
        dsimp [schBoot, mkBootFHEScheme]
        rw [← bootFHE_fresh_dist_eq (hn₀_pos lam) (cfgFn lam) b₀]
        unfold FinDist.prob; simp only [FinDist.expect_bind, FinDist.expect_map]
      rw [hfeq]
      by_cases hlt : lam < max 2 lam_u
      · dsimp [errFreshFHE]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
      · dsimp [errFreshFHE]; rw [if_neg hlt]
        have hlu : lam_u ≤ lam := (le_max_right 2 lam_u).trans (Nat.le_of_not_lt hlt)
        obtain ⟨_, hs_pos, hs_k, hs_fl, _, _, _, _, _⟩ := huniv_bnds lam hlu
        have htc := thm_correctness (hn₀_pos lam) (specFn lam)
          (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
          (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl
        refine ((FinDist.prob_mono _ fun q hne => Or.inr hne).trans (htc.1 b₀)).trans ?_
        exact (herrFresh_cube lam hlu).trans_eq (by simp only [neg_one_mul])
    · intro lam μ L₁ L₂ hμ C₁ C₂ hSz b
      dsimp only
      by_cases hlt3 : lam < 3
      · rw [if_pos hlt3]; exact FinDist.prob_le_one _ _
      · rw [if_neg hlt3]
        obtain ⟨μ', _hμ'1, hμ'le, emb, C₁', hsz1, _, hev1, _, _, hboot1⟩ :=
          LayeredCircuit.exists_active_compaction hμ C₁
        let b' : Fin μ' → F2 := fun k => b (emb k)
        have hμ'_bnd : μ' ≤ lam ^ (dSize + 2) := by
          have h1 : 1 ≤ lam ^ dSize := Nat.one_le_pow dSize lam (by omega)
          have h3 : 3 ≤ lam ^ 2 := by
            calc 3 ≤ 3 * 3 := by decide
              _ ≤ lam * lam := Nat.mul_le_mul (by omega) (by omega)
              _ = lam ^ 2 := (sq lam).symm
          calc μ' ≤ 2 * C₁.size + 1 := hμ'le
            _ ≤ 3 * lam ^ dSize := by omega
            _ ≤ lam ^ 2 * lam ^ dSize := Nat.mul_le_mul_right _ h3
            _ = lam ^ (dSize + 2) := by rw [← pow_add, add_comm]
        have h2_bnd : 2 ≤ lam ^ 2 := by
          calc 2 ≤ 3 * 3 := by decide
            _ ≤ lam * lam := Nat.mul_le_mul (by omega) (by omega)
            _ = lam ^ 2 := (sq lam).symm
        have htot_bnd : C₁'.size + (C₂.size + 0) ≤ lam ^ dSize := by rw [hsz1]; omega
        obtain ⟨prog, hprog⟩ := twoHop_prob_le_execAdaptiveMultiHop
          (CTEval := Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) C₁' C₂ b'
        rw [FinDist.prob_bind]
        refine (le_trans ?_ (hAd lam μ' 2 (C₁'.size + (C₂.size + 0))
          hμ'_bnd h2_bnd htot_bnd (fun _ _ => prog)))
        rw [FinDist.prob_bind]
        dsimp [schBoot, mkBootFHEScheme]
        refine FinDist.expect_mono _ fun q => ?_
        have hpt :
            (((FinDist.piFin fun i =>
                (encDist (hn₀_pos lam) q.1 (b i)).bind (bootInConvert (cfgFn lam) q.2.1)).bind fun cts =>
              (bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C₁ cts).bind fun ct₁ =>
                (bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (q.2.2, ct₁, ct₂)).prob
              (fun p => decWithKey p.1.2 p.2.1 ≠ C₁.eval b ∨
                        decWithKey p.1.2 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b))) =
            (((FinDist.piFin fun k =>
                (encDist (hn₀_pos lam) q.1 (b' k)).bind (bootInConvert (cfgFn lam) q.2.1)).bind fun cts' =>
              (bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C₁' cts').bind fun ct₁ =>
                (bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (ct₁, ct₂)).prob
              (fun p => decWithKey q.2.2.2 p.1 ≠ C₁'.eval b' ∨
                        decWithKey q.2.2.2 p.2 ≠ C₂.eval (fun _ => C₁'.eval b'))) := by
          simp_rw [hboot1 (ha1 lam) (cfgFn lam) q.2.1]
          rw [← piFin_map_embedding
            (fun i => (encDist (hn₀_pos lam) q.1 (b i)).bind (bootInConvert (cfgFn lam) q.2.1)) emb,
            finDist_map_bind_b5, ← hev1 b]
          unfold FinDist.prob; simp only [FinDist.expect_bind, FinDist.expect_map]; rfl
        rw [hpt]
        exact hprog
          (fun bit => (encDist (hn₀_pos lam) q.1 bit).bind (bootInConvert (cfgFn lam) q.2.1))
          (fun {arity L} C inCts => bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C inCts)
          (decWithKey q.2.2.2)
  · -- Efficiency:
    refine ⟨C_base, d_pol, fun lam hlam1 => ?_⟩
    have hb := hC_base lam hlam1
    dsimp only at hb
    have hkg : (3 * (bootDepth (aFn lam) + 1) + 1) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤
        (3 * (bootDepth (aFn lam) + 1) + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have hge : (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 6 * 2 ^ (aFn lam) * MFn lam ≤
        (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide)))
    dsimp only [schBoot, mkBootFHEScheme, MFn, cfgFn, n₀Fn, d_pol, cfgMaxVars] at hb hkg hge ⊢
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · -- IND-CPA from `CircPRMAssumption2Paper`:
    intro dAdv
    obtain ⟨ε₀, η₀, hε₀, _, hη₀, hLpnB⟩ := hLPN
    obtain ⟨η, n_min, hη, _, hCircB⟩ := hCirc2 3 (by decide)
    obtain ⟨a₀, hrpow⟩ := rpow_eps_ge_cube hε₀
    obtain ⟨lam_thr, hthr⟩ := hex_a_ge (max 16 (max a₀ n_min))
    let lam₁ := max 2 lam_thr
    let C_P : ℕ := 4 + 32 * C_base
    let C_T : ℕ := 2 + C_base
    let d_tot : ℕ := dAdv + 2 * d_pol + 2
    let C_prod : ℕ := C_P * C_T
    let advFn (lam : ℕ) : ℝ :=
      if lam < max 2 lam₁ then 1
      else ((C_prod * lam ^ d_tot : ℕ) : ℝ) * (2 : ℝ) ^ (-min η η₀ * ((aFn lam : ℝ) ^ 3))
    refine ⟨advFn, neg_master_b5 hc₀ ha_lb C_prod d_tot lam₁ (min η η₀) (lt_min hη hη₀), ?_⟩
    intro lam D hAdmD hDT
    by_cases hlt : lam < max 2 lam₁
    · dsimp [advFn]; rw [if_pos hlt]; exact adv_le_one_sec _ _ D
    · dsimp [advFn]; rw [if_neg hlt]
      have hge := Nat.le_of_not_lt hlt
      have hlam1 : 1 ≤ lam := by omega
      obtain ⟨ha_max, h2a_max⟩ := hthr lam
        ((le_max_right 2 lam_thr).trans ((le_max_right 2 lam₁).trans hge))
      have ha16 : 16 ≤ aFn lam := (le_max_left 16 _).trans ha_max
      have ha0_le : a₀ ≤ aFn lam := ((le_max_left a₀ n_min).trans (le_max_right 16 _)).trans ha_max
      have hnmin_2a : n_min ≤ 2 ^ (aFn lam) :=
        ((le_max_right a₀ n_min).trans (le_max_right 16 _)).trans h2a_max
      have hn_lt_n0 : 2 ^ (aFn lam) < n₀Fn lam := by
        dsimp [n₀Fn]
        have : 2 ≤ 2 ^ (aFn lam) := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (aFn lam) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith only [this]
      obtain ⟨hd_p, hhm, hLs, hm_in, hm_xor, hm_nand⟩ := hcfg_sq (aFn lam) (ha8 lam)
      have hD_le_n :
          (cfgFamily (aFn lam) (n₀Fn lam)).h_mask * (cfgFamily (aFn lam) (n₀Fn lam)).dStar ≤
            2 ^ (aFn lam) := by
        dsimp only [n₀Fn]; rw [hhm]
        exact prmHMask_mul_le_two_pow (ha8 lam) hd_p.2.2
      let Lb1 := bootDepth (aFn lam) + 1
      have hdich_raw := (thm_ind_cpa (hn₀_pos lam) (cfgFn lam) 0 𝓜).2.2.2.2 D hAdmD
      have hdich_fhe :
          (FinDist.adv (fheIndCpaDist schBoot lam 1) (fheIndCpaDist schBoot lam 0) D.acc / 4 ≤
            (((D.time + indCpaSimOverhead (cfgFn lam) Lb1 : ℕ) : ℝ) + 1) *
              (2 : ℝ) ^ (-η * prmLambdaReal (aFn lam) (cfgFn lam).dStar)) ∨
          ExistsDLPNDistinguisher (hn₀_pos lam) (2 ^ (aFn lam)) 𝓜
            (D.time + indCpaSimOverhead (cfgFn lam) Lb1)
            (FinDist.adv (fheIndCpaDist schBoot lam 1) (fheIndCpaDist schBoot lam 0) D.acc) := by
        rcases hdich_raw with ⟨D_circ, hAdm_circ, hTc, hAc⟩ | hdlpn
        · left
          have hcirc_step := hCircB (aFn lam) (n₀Fn lam) hnmin_2a (ha8 lam) hn_lt_n0
            hhm hLs hd_p.1 hd_p.2.1 hd_p.2.2
            (by dsimp only [n₀Fn] at hn_lt_n0 hD_le_n ⊢; omega) hm_in
            (by dsimp only [n₀Fn] at hD_le_n ⊢; omega)
            (by dsimp only [n₀Fn] at hm_xor ⊢; omega)
            (by dsimp only [n₀Fn] at hD_le_n ⊢; omega) hm_xor
            (by dsimp only [n₀Fn] at hD_le_n ⊢; omega) hm_nand
            D_circ hAdm_circ
          refine hAc.trans (hcirc_step.trans ?_)
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
          have hTr : (D_circ.time : ℝ) ≤ ((D.time + indCpaSimOverhead (cfgFn lam) Lb1 : ℕ) : ℝ) := by
            exact_mod_cast hTc
          linarith only [hTr]
        · exact Or.inr hdlpn
      have hbnd := fhe_dichotomy_bound (hn₀_pos lam) hη hη₀ ha16 ha0_le hn_lt_n0.le hrpow hd_p.2.1
        (fun N hN => hLpnB (n₀Fn lam) N (hn₀_pos lam) hN) hdich_fhe
      refine hbnd.trans ?_
      have hb_unit := hC_base lam hlam1
      dsimp only [d_pol] at hb_unit
      have hov_le : indCpaSimOverhead (cfgFn lam) Lb1 ≤ C_base * lam ^ d_pol := by
        unfold indCpaSimOverhead
        dsimp only [MFn, cfgFn, n₀Fn, Lb1, d_pol] at hb_unit ⊢; omega
      have hP_le : 4 + 16 * (2 ^ (aFn lam) + 1) ≤ C_P * lam ^ d_pol := by
        have h2a_le : 2 ^ (aFn lam) ≤ C_base * lam ^ d_pol := by
          dsimp only [d_pol] at hb_unit ⊢; omega
        have h1pos : 1 ≤ lam ^ d_pol := Nat.one_le_pow d_pol lam hlam1
        have hCpos : 1 ≤ C_base * lam ^ d_pol := Nat.mul_pos hC_base1 h1pos
        calc 4 + 16 * (2 ^ (aFn lam) + 1) ≤ 4 * lam ^ d_pol + 32 * (C_base * lam ^ d_pol) := by omega
          _ = C_P * lam ^ d_pol := by dsimp [C_P]; ring
      have hT_le : D.time + indCpaSimOverhead (cfgFn lam) Lb1 + 1 ≤ C_T * lam ^ (dAdv + d_pol) := by
        have hd1 : lam ^ dAdv ≤ lam ^ (dAdv + d_pol) := Nat.pow_le_pow_right hlam1 (by omega)
        have hd2 : lam ^ d_pol ≤ lam ^ (dAdv + d_pol) := Nat.pow_le_pow_right hlam1 (by omega)
        have h1pos : 1 ≤ lam ^ (dAdv + d_pol) := Nat.one_le_pow _ lam hlam1
        calc
          D.time + indCpaSimOverhead (cfgFn lam) Lb1 + 1
            ≤ lam ^ (dAdv + d_pol) + C_base * lam ^ (dAdv + d_pol) + lam ^ (dAdv + d_pol) :=
              Nat.add_le_add (Nat.add_le_add (hDT.trans hd1)
                (hov_le.trans (Nat.mul_le_mul_left _ hd2))) h1pos
          _ = C_T * lam ^ (dAdv + d_pol) := by dsimp [C_T]; ring
      have hprod_nat :
          (4 + 16 * (2 ^ (aFn lam) + 1)) * (D.time + indCpaSimOverhead (cfgFn lam) Lb1 + 1) ≤
          C_prod * lam ^ d_tot := by
        calc
          _ ≤ (C_P * lam ^ d_pol) * (C_T * lam ^ (dAdv + d_pol)) := Nat.mul_le_mul hP_le hT_le
          _ = C_prod * lam ^ (d_pol + (dAdv + d_pol)) := by dsimp [C_prod]; rw [pow_add]; ring
          _ ≤ C_prod * lam ^ d_tot :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlam1 (by dsimp [d_tot]; omega))
      have hprod_r :
          (4 + 16 * ((2 ^ (aFn lam) + 1 : ℕ) : ℝ)) *
            (((D.time + indCpaSimOverhead (cfgFn lam) Lb1 : ℕ) : ℝ) + 1) ≤
          ((C_prod * lam ^ d_tot : ℕ) : ℝ) := by exact_mod_cast hprod_nat
      have hcast_cube : ((aFn lam ^ 3 : ℕ) : ℝ) = (aFn lam : ℝ) ^ 3 := by push_cast; rfl
      rw [hcast_cube]
      exact mul_le_mul_of_nonneg_right hprod_r (Real.rpow_nonneg (by norm_num) _)


/-- **Corollary 7.6(b) Multi-Hop FHE Under Weaker Paper-Domain Circular Assumptions**
(`construction.tex:212-220`, `security.tex:127-129`):
Establishes `Observed.AdaptiveClaim` (hence `MultiHopFHESpec`, `λ^{o(1)}` ciphertexts, and
`AdaptiveMultiHop` correctness) for all four multi-hop FHE instantiations (`SchemeFHE` and
`SchemeBoot`, binary for every `c₁ > 0` and two-block for every `c₂ > 0`) under
`SubexpLowNoiseLPNAssumption 𝓜` and `CircPRMAssumption1Paper` / `CircPRMAssumption2Paper`. -/
theorem cor_fhe_cpa_fhe_paper_domain (𝓜 : CompModel)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜) :
    let cb (lam : ℕ) := binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)
    let ct (lam : ℕ) := twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)
    (CircPRMAssumption1Paper binCorCfgFamily 𝓜 →
      Observed.AdaptiveClaim
        (mkCyclicFHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (hn₀PartB1_pos c₁) cb) 𝓜) ∧
    (CircPRMAssumption2Paper binCorCfgFamily 𝓜 →
      Observed.AdaptiveClaim
        (mkBootFHEScheme (aPartB1 c₁) (n₀PartB1 c₁) (haPartB1_pos c₁) (hn₀PartB1_pos c₁) cb) 𝓜) ∧
    (CircPRMAssumption1Paper twoBCorCfgFamily 𝓜 →
      Observed.AdaptiveClaim
        (mkCyclicFHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (hn₀PartB2_pos c₂) ct) 𝓜) ∧
    (CircPRMAssumption2Paper twoBCorCfgFamily 𝓜 →
      Observed.AdaptiveClaim
        (mkBootFHEScheme (aPartB2 c₂) (n₀PartB2 c₂) (haPartB2_pos c₂) (hn₀PartB2_pos c₂) ct) 𝓜) := by
  dsimp only
  obtain ⟨⟨lam_a1, ha_lb1⟩, lam_u1, huniv1⟩ := partB1_reuse_parameters hc₁
  obtain ⟨⟨lam_a2, ha_lb2⟩, lam_u2, huniv2⟩ := partB2_reuse_parameters hc₂
  have hsub1 : ∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      ((2 * 2 ^ (aPartB1 c₁ lam) : ℕ) : ℝ) ≤ (lam : ℝ) ^ ε := fun ε hε => by
    obtain ⟨lam₀, h₀⟩ := (cor_fhe_cpa_part_b1 𝓜 hc₁).1.2 ε hε
    exact ⟨lam₀, fun lam hlam => h₀ lam hlam 0⟩
  have hsub2 : ∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      ((2 * 2 ^ (aPartB2 c₂ lam) : ℕ) : ℝ) ≤ (lam : ℝ) ^ ε := fun ε hε => by
    obtain ⟨lam₀, h₀⟩ := (cor_fhe_cpa_part_b2 𝓜 hc₂).1.2.2 ε hε
    exact ⟨lam₀, fun lam hlam => h₀ lam hlam 0⟩
  have hcfg_bin_sq : ∀ a : ℕ, 8 ≤ a →
      let n₀ := (2 ^ a) ^ 2
      let cfg := binCorCfgFamily a n₀
      (Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a) ∧
      cfg.h_mask = prmHMask a ∧ cfg.L_sum = prmLSum a ∧
      n₀ + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand ≤ (2 ^ a) ^ 3 := fun a ha => by
    have hd := binCorCfgFamily_dStar_props (a := a) (n₀ := (2 ^ a) ^ 2) ha
    have hv := cfgTableVars_bounds_bin (a := a) (n₀ := (2 ^ a) ^ 2) ha le_rfl
    have hhm : (binCorCfgFamily a ((2 ^ a) ^ 2)).h_mask = prmHMask a := by
      rw [binCorCfgFamily_of_ge_eight ha]; rfl
    have hLs : (binCorCfgFamily a ((2 ^ a) ^ 2)).L_sum = prmLSum a := by
      rw [binCorCfgFamily_of_ge_eight ha]; rfl
    exact ⟨⟨hd.1, by omega, hd.2.2.1⟩, hhm, hLs, hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2⟩
  have hcfg_twoB_sq : ∀ a : ℕ, 8 ≤ a →
      let n₀ := (2 ^ a) ^ 2
      let cfg := twoBCorCfgFamily a n₀
      (Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a) ∧
      cfg.h_mask = prmHMask a ∧ cfg.L_sum = prmLSum a ∧
      n₀ + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj ≤ (2 ^ a) ^ 3 ∧
      (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand ≤ (2 ^ a) ^ 3 := fun a ha => by
    have hd := twoBCorCfgFamily_dStar_props (a := a) (n₀ := (2 ^ a) ^ 2) ha
    have hv := cfgTableVars_bounds_twoB (a := a) (n₀ := (2 ^ a) ^ 2) ha le_rfl
    exact ⟨⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩, rfl, rfl, hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hC1
    exact cyclic_fhe_of_paper_circ 𝓜 (aPartB1 c₁) (haPartB1_ge8 c₁) binCorCfgFamily
      (fun lam => kMajCalib (aPartB1 c₁ lam)) (fun lam => kNandCalib (aPartB1 c₁ lam))
      (fun lam => binCorSpec (n₀ := n₀PartB1 c₁ lam) (haPartB1_ge8 c₁ lam))
      (fun lam _ => (2 ^ (aPartB1 c₁ lam)) / (8 * aPartB1 c₁ lam))
      (fun lam => (2 ^ (aPartB1 c₁ lam)) / ((aPartB1 c₁ lam) ^ 2))
      lam_u1 ⟨c₁, lam_a1, hc₁, ha_lb1⟩ (partB1_M_poly hc₁) hsub1 hcfg_bin_sq huniv1 hLPN hC1
  · intro hC2
    exact boot_fhe_of_paper_circ 𝓜 (aPartB1 c₁) (haPartB1_ge8 c₁) binCorCfgFamily
      (fun lam => kMajCalib (aPartB1 c₁ lam)) (fun lam => kNandCalib (aPartB1 c₁ lam))
      (fun lam => binCorSpec (n₀ := n₀PartB1 c₁ lam) (haPartB1_ge8 c₁ lam))
      (fun lam _ => (2 ^ (aPartB1 c₁ lam)) / (8 * aPartB1 c₁ lam))
      (fun lam => (2 ^ (aPartB1 c₁ lam)) / ((aPartB1 c₁ lam) ^ 2))
      lam_u1 ⟨c₁, lam_a1, hc₁, ha_lb1⟩ (partB1_M_poly hc₁) hsub1 hcfg_bin_sq huniv1 hLPN hC2
  · intro hC1
    exact cyclic_fhe_of_paper_circ 𝓜 (aPartB2 c₂) (haPartB2_ge8 c₂) twoBCorCfgFamily
      (fun lam => 2 ^ (aPartB2 c₂ lam)) (fun lam => 2 ^ (aPartB2 c₂ lam))
      (fun lam => twoBCorSpec (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))
      (fun lam _ => 3 * (2 ^ (aPartB2 c₂ lam - 5)))
      (fun lam => Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aPartB2 c₂ lam) : ℕ) : ℝ)))
      lam_u2 ⟨c₂, lam_a2, hc₂, ha_lb2⟩ (partB2_M_poly hc₂) hsub2 hcfg_twoB_sq huniv2 hLPN hC1
  · intro hC2
    exact boot_fhe_of_paper_circ 𝓜 (aPartB2 c₂) (haPartB2_ge8 c₂) twoBCorCfgFamily
      (fun lam => 2 ^ (aPartB2 c₂ lam)) (fun lam => 2 ^ (aPartB2 c₂ lam))
      (fun lam => twoBCorSpec (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))
      (fun lam _ => 3 * (2 ^ (aPartB2 c₂ lam - 5)))
      (fun lam => Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aPartB2 c₂ lam) : ℕ) : ℝ)))
      lam_u2 ⟨c₂, lam_a2, hc₂, ha_lb2⟩ (partB2_M_poly hc₂) hsub2 hcfg_twoB_sq huniv2 hLPN hC2


/-- **Full Informal Theorem 4 Bundle** (`intro.tex:73-77`, `Observed.lean`):
For every `c₁ > 0` and `c₂ > 0`, under `SubexpLowNoiseLPNAssumption 𝓜` and the **weaker
paper-domain** circular security assumptions `CircPRMAssumption1Paper` / `CircPRMAssumption2Paper`:
1. All four multi-hop FHE schemes (`cycBin`, `bootBin`, `cycTwoB`, `bootTwoB`) satisfy
   `Observed.ObservedClaim` (hence `MultiHopFHESpec`, `λ^{o(1)}` ciphertexts, and `ObservedMultiHop`
   adaptive multi-hop joint correctness) AND randomized-strategy `ObservedMultiHop` correctness;
2. Actual `BitEncoding.bitLen` of `PK`, `EVK`, `SK`, and `CT0` are `poly(λ)` (`Sizes.basicSizes`
   & `Sizes.actualKeys`), and evaluated ciphertexts satisfy two-sided `2^{Θ(√(log₂ λ))} = λ^{o(1)}`
   and `2^{Θ(log₂ λ / log₂ log₂ λ)} = λ^{o(1)}` bounds independent of circuit size and depth;
3. Untagged Algorithm 1 `paperDec` agrees identically with `decFresh` and `decEval` (`2^a < n²`). -/
theorem ithm_fhe_full (𝓜 : CompModel)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜) :
    let aBin := aPartB1 c₁
    let n₀Bin := n₀PartB1 c₁
    let cb (lam : ℕ) := binCorCfgFamily (aBin lam) (n₀Bin lam)
    let cycBin := mkCyclicFHEScheme aBin n₀Bin (hn₀PartB1_pos c₁) cb
    let bootBin := mkBootFHEScheme aBin n₀Bin (haPartB1_pos c₁) (hn₀PartB1_pos c₁) cb
    let aTwoB := aPartB2 c₂
    let n₀TwoB := n₀PartB2 c₂
    let ct (lam : ℕ) := twoBCorCfgFamily (aTwoB lam) (n₀TwoB lam)
    let cycTwoB := mkCyclicFHEScheme aTwoB n₀TwoB (hn₀PartB2_pos c₂) ct
    let bootTwoB := mkBootFHEScheme aTwoB n₀TwoB (haPartB2_pos c₂) (hn₀PartB2_pos c₂) ct
    -- (1) `ObservedClaim` and randomized `ObservedMultiHop` under paper-domain circular assumptions:
    (CircPRMAssumption1Paper binCorCfgFamily 𝓜 →
      Observed.ObservedClaim cycBin 𝓜 ∧
      ∀ dIn dHops dSize : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
        ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
          ∀ D : FinDist (cycBin.PK l → cycBin.EVK l →
              ObservedMultiHop (cycBin.CT0 l) (cycBin.CTEval l) 0 μ t S),
            (D.bind fun strat => (cycBin.keygen l).bind fun ⟨pk, evk, sk⟩ =>
              execObservedMultiHop (cycBin.enc pk) (cycBin.inConvert evk)
                (fun C xs => cycBin.evalHop evk C xs) (cycBin.decEval sk)
                Fin.elim0 Fin.elim0 (strat pk evk)).prob (· = false) ≤ err l) ∧
    (CircPRMAssumption2Paper binCorCfgFamily 𝓜 →
      Observed.ObservedClaim bootBin 𝓜 ∧
      ∀ dIn dHops dSize : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
        ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
          ∀ D : FinDist (bootBin.PK l → bootBin.EVK l →
              ObservedMultiHop (bootBin.CT0 l) (bootBin.CTEval l) 0 μ t S),
            (D.bind fun strat => (bootBin.keygen l).bind fun ⟨pk, evk, sk⟩ =>
              execObservedMultiHop (bootBin.enc pk) (bootBin.inConvert evk)
                (fun C xs => bootBin.evalHop evk C xs) (bootBin.decEval sk)
                Fin.elim0 Fin.elim0 (strat pk evk)).prob (· = false) ≤ err l) ∧
    (CircPRMAssumption1Paper twoBCorCfgFamily 𝓜 →
      Observed.ObservedClaim cycTwoB 𝓜 ∧
      ∀ dIn dHops dSize : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
        ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
          ∀ D : FinDist (cycTwoB.PK l → cycTwoB.EVK l →
              ObservedMultiHop (cycTwoB.CT0 l) (cycTwoB.CTEval l) 0 μ t S),
            (D.bind fun strat => (cycTwoB.keygen l).bind fun ⟨pk, evk, sk⟩ =>
              execObservedMultiHop (cycTwoB.enc pk) (cycTwoB.inConvert evk)
                (fun C xs => cycTwoB.evalHop evk C xs) (cycTwoB.decEval sk)
                Fin.elim0 Fin.elim0 (strat pk evk)).prob (· = false) ≤ err l) ∧
    (CircPRMAssumption2Paper twoBCorCfgFamily 𝓜 →
      Observed.ObservedClaim bootTwoB 𝓜 ∧
      ∀ dIn dHops dSize : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
        ∀ (l μ t S : ℕ), μ ≤ l ^ dIn → t ≤ l ^ dHops → S ≤ l ^ dSize →
          ∀ D : FinDist (bootTwoB.PK l → bootTwoB.EVK l →
              ObservedMultiHop (bootTwoB.CT0 l) (bootTwoB.CTEval l) 0 μ t S),
            (D.bind fun strat => (bootTwoB.keygen l).bind fun ⟨pk, evk, sk⟩ =>
              execObservedMultiHop (bootTwoB.enc pk) (bootTwoB.inConvert evk)
                (fun C xs => bootTwoB.evalHop evk C xs) (bootTwoB.decEval sk)
                Fin.elim0 Fin.elim0 (strat pk evk)).prob (· = false) ≤ err l) ∧
    -- (2) Actual `BitEncoding.bitLen` polynomial bounds (`|pk|, |evk|, |sk|, |ct₀| = poly(λ)`):
    (∃ C_sz d_sz : ℕ, ∀ lam : ℕ, 1 ≤ lam →
      (cycBin.bitPK lam).bitLen ≤ C_sz * lam ^ d_sz ∧
      (cycBin.bitEVK lam).bitLen ≤ C_sz * lam ^ d_sz ∧
      (bootBin.bitEVK lam).bitLen ≤ C_sz * lam ^ d_sz ∧
      (cycTwoB.bitPK lam).bitLen ≤ C_sz * lam ^ d_sz ∧
      (cycTwoB.bitEVK lam).bitLen ≤ C_sz * lam ^ d_sz ∧
      (bootTwoB.bitEVK lam).bitLen ≤ C_sz * lam ^ d_sz ∧
      (inferInstance : BitEncoding (FullSecKey (n₀Bin lam) (2 ^ (aBin lam)))).bitLen ≤
        C_sz * lam ^ d_sz ∧
      (inferInstance : BitEncoding (FullSecKey (n₀TwoB lam) (2 ^ (aTwoB lam)))).bitLen ≤
        C_sz * lam ^ d_sz) ∧
    -- (3) Two-sided sub-polynomial ciphertext bounds & untagged `paperDec` transport:
    (∀ lam : ℕ, 2 ^ 64 ≤ lam →
      (2 : ℝ) ^ (c₁ * Real.sqrt (Real.logb 2 (lam : ℝ))) ≤ (cycBin.ctEvalBitLen lam : ℝ) ∧
      (cycBin.ctEvalBitLen lam : ℝ) ≤
        (2 : ℝ) ^ ((c₁ + 10) * Real.sqrt (Real.logb 2 (lam : ℝ))) ∧
      bootBin.ctEvalBitLen lam = cycBin.ctEvalBitLen lam ∧
      (2 : ℝ) ^ (c₂ * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ≤
        (cycTwoB.ctEvalBitLen lam : ℝ) ∧
      (cycTwoB.ctEvalBitLen lam : ℝ) ≤
        (2 : ℝ) ^ ((c₂ + 11) * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ∧
      bootTwoB.ctEvalBitLen lam = cycTwoB.ctEvalBitLen lam) ∧
    (∀ (lam : ℕ),
      (∀ (fresh : FinDist (FullSecKey (n₀Bin lam) (2 ^ (aBin lam)) × Ct (n₀Bin lam) (2 ^ (aBin lam))))
         (evaluated : FinDist (FullSecKey (n₀Bin lam) (2 ^ (aBin lam)) × Ct (2 ^ (aBin lam)) (2 ^ (aBin lam))))
         (b : F2),
        (fresh.map (fun x => (x.1, packPaperCt x.2))).prob (fun x => paperDec x.1 x.2 ≠ some b) =
          fresh.prob (fun x => decWithKey x.1.1 x.2 ≠ b) ∧
        (evaluated.map (fun x => (x.1, packPaperCt x.2))).prob (fun x => paperDec x.1 x.2 ≠ some b) =
          evaluated.prob (fun x => decWithKey x.1.2 x.2 ≠ b)) ∧
      (∀ (fresh : FinDist (FullSecKey (n₀TwoB lam) (2 ^ (aTwoB lam)) × Ct (n₀TwoB lam) (2 ^ (aTwoB lam))))
         (evaluated : FinDist (FullSecKey (n₀TwoB lam) (2 ^ (aTwoB lam)) × Ct (2 ^ (aTwoB lam)) (2 ^ (aTwoB lam))))
         (b : F2),
        (fresh.map (fun x => (x.1, packPaperCt x.2))).prob (fun x => paperDec x.1 x.2 ≠ some b) =
          fresh.prob (fun x => decWithKey x.1.1 x.2 ≠ b) ∧
        (evaluated.map (fun x => (x.1, packPaperCt x.2))).prob (fun x => paperDec x.1 x.2 ≠ some b) =
          evaluated.prob (fun x => decWithKey x.1.2 x.2 ≠ b))) := by
  dsimp only
  have hpd := cor_fhe_cpa_fhe_paper_domain 𝓜 hc₁ hc₂ hLPN
  dsimp only at hpd
  have hb1 := cor_fhe_cpa_part_b1 𝓜 hc₁
  have hb2 := cor_fhe_cpa_part_b2 𝓜 hc₂
  refine ⟨fun h => let ho := Observed.liftObservation (hpd.1 h); ⟨ho, Observed.randomized ho⟩,
          fun h => let ho := Observed.liftObservation (hpd.2.1 h); ⟨ho, Observed.randomized ho⟩,
          fun h => let ho := Observed.liftObservation (hpd.2.2.1 h); ⟨ho, Observed.randomized ho⟩,
          fun h => let ho := Observed.liftObservation (hpd.2.2.2 h); ⟨ho, Observed.randomized ho⟩,
          ?_, ?_, ?_⟩
  · obtain ⟨C_M1, d_M1, lam_M1, hCM1, hM1⟩ := partB1_M_poly hc₁
    obtain ⟨C_M2, d_M2, lam_M2, hCM2, hM2⟩ := partB2_M_poly hc₂
    obtain ⟨Cb1, _, hCb1⟩ := baseUnit_poly_b5 (aPartB1 c₁) (haPartB1_ge8 c₁) binCorCfgFamily
      (fun lam => by rw [binCorCfgFamily_of_ge_eight (haPartB1_ge8 c₁ lam)]; rfl) hCM1 hM1
    obtain ⟨Cb2, _, hCb2⟩ := baseUnit_poly_b5 (aPartB2 c₂) (haPartB2_ge8 c₂) twoBCorCfgFamily
      (fun _ => rfl) hCM2 hM2
    refine ⟨8 * (Cb1 + Cb2), 8 * d_M1 + 8 * d_M2, fun lam hlam1 => ?_⟩
    have hu1 := hCb1 lam hlam1
    have hu2 := hCb2 lam hlam1
    dsimp only at hu1 hu2
    have hpow1 : lam ^ (8 * d_M1) ≤ lam ^ (8 * d_M1 + 8 * d_M2) :=
      Nat.pow_le_pow_right hlam1 (by omega)
    have hpow2 : lam ^ (8 * d_M2) ≤ lam ^ (8 * d_M1 + 8 * d_M2) :=
      Nat.pow_le_pow_right hlam1 (by omega)
    have hbs1 := Sizes.basicSizes (n₀PartB1 c₁ lam) (2 ^ aPartB1 c₁ lam)
    have hbs2 := Sizes.basicSizes (n₀PartB2 c₂ lam) (2 ^ aPartB2 c₂ lam)
    have hak1 := Sizes.actualKeys (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) 0
      (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))
    have hak2 := Sizes.actualKeys (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) 0
      (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))
    have hlev1 := (levelEvk_and_fullEvk_bitLen_bounds (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) 0
      (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))).2.1
    have hlev2 := (levelEvk_and_fullEvk_bitLen_bounds (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) 0
      (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))).2.1
    have hin1 : rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
                       (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
        (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam +
          (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).r_maj) ≤
        rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
               (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
          (cfgMaxVars (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))) :=
      rmDim_mono_m _ (le_max_left _ _)
    have hin2 : rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
                       (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
        (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam +
          (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).r_maj) ≤
        rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
               (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
          (cfgMaxVars (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))) :=
      rmDim_mono_m _ (le_max_left _ _)
    -- Note: `(3 * (bootDepth a + 1) + 7) * n * (L_sum + 1) * M^2 + 4 * (n₀ + n + 1)^3 ≤ Cb * lam^(8*d_M)`:
    have hM1_pos : 1 ≤ rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
                              (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
        (cfgMaxVars (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))) := by
      unfold rmDim
      split_ifs with h
      · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
      · exact Nat.one_le_pow _ 2 (by decide)
    have hM2_pos : 1 ≤ rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
                              (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
        (cfgMaxVars (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))) := by
      unfold rmDim
      split_ifs with h
      · exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
      · exact Nat.one_le_pow _ 2 (by decide)
    let M1 := rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
                     (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
        (cfgMaxVars (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)))
    let M2 := rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
                     (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
        (cfgMaxVars (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)))
    have hM1_sq : M1 ≤ M1 ^ 2 := by nlinarith only [hM1_pos]
    have hM2_sq : M2 ≤ M2 ^ 2 := by nlinarith only [hM2_pos]
    have hnM1_le : (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam * M1 ≤
        (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam *
          ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).L_sum + 1) * M1 ^ 2 := by
      calc (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam * M1
          = (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam * 1 * M1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hM1_sq
    have hnM2_le : (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam * M2 ≤
        (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam *
          ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).L_sum + 1) * M2 ^ 2 := by
      calc (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam * M2
          = (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam * 1 * M2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hM2_sq
    have hn3_1 : 2 * (2 ^ aPartB1 c₁ lam) ^ 3 ≤ 4 * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + 1) ^ 3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by omega) 3)
    have hn3_2 : 2 * (2 ^ aPartB2 c₂ lam) ^ 3 ≤ 4 * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + 1) ^ 3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by omega) 3)
    let cfg1 := binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)
    let cfg2 := twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)
    have hterm1 :
        (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam *
          (cfg1.L_sum + 1) * M1 ^ 2 +
        4 * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + 1) ^ 3 ≤
        Cb1 * lam ^ (8 * d_M1) := by
      dsimp only [M1, cfg1, n₀PartB1] at hu1 ⊢
      omega
    have hterm2 :
        (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam *
          (cfg2.L_sum + 1) * M2 ^ 2 +
        4 * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + 1) ^ 3 ≤
        Cb2 * lam ^ (8 * d_M2) := by
      dsimp only [M2, cfg2, n₀PartB2] at hu2 ⊢
      omega
    have hcyc_evk1 :
        (instBitEncodingCyclicFHEEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1).bitLen ≤
          2 * Cb1 * lam ^ (8 * d_M1) := by
      rw [hak1.2.1]
      have h_in :
          2 * 2 ^ aPartB1 c₁ lam *
            rmDim (cfg1.h_mask * cfg1.dStar)
              (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + cfg1.r_maj) ≤
          2 * 2 ^ aPartB1 c₁ lam * M1 :=
        Nat.mul_le_mul_left _ hin1
      have h_lv :
          2 * BitEncoding.bitLen (LevelEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1) ≤
          12 * 2 ^ aPartB1 c₁ lam * M1 :=
        (Nat.mul_le_mul_left 2 hlev1).trans_eq (by dsimp only [M1]; ring)
      have h1 :
          2 * 2 ^ aPartB1 c₁ lam *
            rmDim (cfg1.h_mask * cfg1.dStar)
              (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + cfg1.r_maj) +
          2 * BitEncoding.bitLen (LevelEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1) ≤
          14 * 2 ^ aPartB1 c₁ lam * M1 :=
        (Nat.add_le_add h_in h_lv).trans_eq (by ring)
      have h2 : 14 * 2 ^ aPartB1 c₁ lam * M1 ≤
          2 * ((3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam * M1) := by
        have hc : 14 ≤ 2 * (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) := by omega
        calc 14 * 2 ^ aPartB1 c₁ lam * M1 = 14 * (2 ^ aPartB1 c₁ lam * M1) := by ring
          _ ≤ (2 * (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7)) * (2 ^ aPartB1 c₁ lam * M1) :=
            Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      calc
        _ ≤ 2 * ((3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam *
              (cfg1.L_sum + 1) * M1 ^ 2) :=
          (h1.trans h2).trans (Nat.mul_le_mul_left 2 hnM1_le)
        _ ≤ 2 * ((3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam *
              (cfg1.L_sum + 1) * M1 ^ 2 +
            4 * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + 1) ^ 3) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
        _ ≤ 2 * (Cb1 * lam ^ (8 * d_M1)) := Nat.mul_le_mul_left 2 hterm1
        _ = 2 * Cb1 * lam ^ (8 * d_M1) := by ring
    have hboot_evk1 :
        (instBitEncodingBootFHEEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1).bitLen ≤
          2 * Cb1 * lam ^ (8 * d_M1) := by
      rw [hak1.2.2]
      have h_in :
          2 * 2 ^ aPartB1 c₁ lam *
            rmDim (cfg1.h_mask * cfg1.dStar)
              (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + cfg1.r_maj) ≤
          2 * 2 ^ aPartB1 c₁ lam * M1 :=
        Nat.mul_le_mul_left _ hin1
      have h_lv :
          (bootDepth (aPartB1 c₁ lam) + 1) *
            BitEncoding.bitLen (LevelEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1) ≤
          6 * (bootDepth (aPartB1 c₁ lam) + 1) * 2 ^ aPartB1 c₁ lam * M1 :=
        (Nat.mul_le_mul_left _ hlev1).trans_eq (by dsimp only [M1]; ring)
      have h1 :
          2 * 2 ^ aPartB1 c₁ lam *
            rmDim (cfg1.h_mask * cfg1.dStar)
              (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + cfg1.r_maj) +
          (bootDepth (aPartB1 c₁ lam) + 1) *
            BitEncoding.bitLen (LevelEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1) ≤
          2 * ((3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam * M1) := by
        refine (Nat.add_le_add h_in h_lv).trans ?_
        have hc : 2 + 6 * (bootDepth (aPartB1 c₁ lam) + 1) ≤
            2 * (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) := by omega
        calc
          2 * 2 ^ aPartB1 c₁ lam * M1 +
              6 * (bootDepth (aPartB1 c₁ lam) + 1) * 2 ^ aPartB1 c₁ lam * M1
            = (2 + 6 * (bootDepth (aPartB1 c₁ lam) + 1)) * (2 ^ aPartB1 c₁ lam * M1) := by ring
          _ ≤ (2 * (3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7)) * (2 ^ aPartB1 c₁ lam * M1) :=
            Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      calc
        _ ≤ 2 * ((3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam *
              (cfg1.L_sum + 1) * M1 ^ 2) +
            4 * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + 1) ^ 3 :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul_left 2 hnM1_le)) hn3_1
        _ ≤ 2 * ((3 * (bootDepth (aPartB1 c₁ lam) + 1) + 7) * 2 ^ aPartB1 c₁ lam *
              (cfg1.L_sum + 1) * M1 ^ 2 +
            4 * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam + 1) ^ 3) := by omega
        _ ≤ 2 * (Cb1 * lam ^ (8 * d_M1)) := Nat.mul_le_mul_left 2 hterm1
        _ = 2 * Cb1 * lam ^ (8 * d_M1) := by ring
    have hcyc_evk2 :
        (instBitEncodingCyclicFHEEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2).bitLen ≤
          2 * Cb2 * lam ^ (8 * d_M2) := by
      rw [hak2.2.1]
      have h_in :
          2 * 2 ^ aPartB2 c₂ lam *
            rmDim (cfg2.h_mask * cfg2.dStar)
              (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + cfg2.r_maj) ≤
          2 * 2 ^ aPartB2 c₂ lam * M2 :=
        Nat.mul_le_mul_left _ hin2
      have h_lv :
          2 * BitEncoding.bitLen (LevelEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2) ≤
          12 * 2 ^ aPartB2 c₂ lam * M2 :=
        (Nat.mul_le_mul_left 2 hlev2).trans_eq (by dsimp only [M2]; ring)
      have h1 :
          2 * 2 ^ aPartB2 c₂ lam *
            rmDim (cfg2.h_mask * cfg2.dStar)
              (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + cfg2.r_maj) +
          2 * BitEncoding.bitLen (LevelEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2) ≤
          14 * 2 ^ aPartB2 c₂ lam * M2 :=
        (Nat.add_le_add h_in h_lv).trans_eq (by ring)
      have h2 : 14 * 2 ^ aPartB2 c₂ lam * M2 ≤
          2 * ((3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam * M2) := by
        have hc : 14 ≤ 2 * (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) := by omega
        calc 14 * 2 ^ aPartB2 c₂ lam * M2 = 14 * (2 ^ aPartB2 c₂ lam * M2) := by ring
          _ ≤ (2 * (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7)) * (2 ^ aPartB2 c₂ lam * M2) :=
            Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      calc
        _ ≤ 2 * ((3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam *
              (cfg2.L_sum + 1) * M2 ^ 2) :=
          (h1.trans h2).trans (Nat.mul_le_mul_left 2 hnM2_le)
        _ ≤ 2 * ((3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam *
              (cfg2.L_sum + 1) * M2 ^ 2 +
            4 * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + 1) ^ 3) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
        _ ≤ 2 * (Cb2 * lam ^ (8 * d_M2)) := Nat.mul_le_mul_left 2 hterm2
        _ = 2 * Cb2 * lam ^ (8 * d_M2) := by ring
    have hboot_evk2 :
        (instBitEncodingBootFHEEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2).bitLen ≤
          2 * Cb2 * lam ^ (8 * d_M2) := by
      rw [hak2.2.2]
      have h_in :
          2 * 2 ^ aPartB2 c₂ lam *
            rmDim (cfg2.h_mask * cfg2.dStar)
              (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + cfg2.r_maj) ≤
          2 * 2 ^ aPartB2 c₂ lam * M2 :=
        Nat.mul_le_mul_left _ hin2
      have h_lv :
          (bootDepth (aPartB2 c₂ lam) + 1) *
            BitEncoding.bitLen (LevelEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2) ≤
          6 * (bootDepth (aPartB2 c₂ lam) + 1) * 2 ^ aPartB2 c₂ lam * M2 :=
        (Nat.mul_le_mul_left _ hlev2).trans_eq (by dsimp only [M2]; ring)
      have h1 :
          2 * 2 ^ aPartB2 c₂ lam *
            rmDim (cfg2.h_mask * cfg2.dStar)
              (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + cfg2.r_maj) +
          (bootDepth (aPartB2 c₂ lam) + 1) *
            BitEncoding.bitLen (LevelEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2) ≤
          2 * ((3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam * M2) := by
        refine (Nat.add_le_add h_in h_lv).trans ?_
        have hc : 2 + 6 * (bootDepth (aPartB2 c₂ lam) + 1) ≤
            2 * (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) := by omega
        calc
          2 * 2 ^ aPartB2 c₂ lam * M2 +
              6 * (bootDepth (aPartB2 c₂ lam) + 1) * 2 ^ aPartB2 c₂ lam * M2
            = (2 + 6 * (bootDepth (aPartB2 c₂ lam) + 1)) * (2 ^ aPartB2 c₂ lam * M2) := by ring
          _ ≤ (2 * (3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7)) * (2 ^ aPartB2 c₂ lam * M2) :=
            Nat.mul_le_mul_right _ hc
          _ = _ := by ring
      calc
        _ ≤ 2 * ((3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam *
              (cfg2.L_sum + 1) * M2 ^ 2) +
            4 * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + 1) ^ 3 :=
          Nat.add_le_add (h1.trans (Nat.mul_le_mul_left 2 hnM2_le)) hn3_2
        _ ≤ 2 * ((3 * (bootDepth (aPartB2 c₂ lam) + 1) + 7) * 2 ^ aPartB2 c₂ lam *
              (cfg2.L_sum + 1) * M2 ^ 2 +
            4 * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam + 1) ^ 3) := by omega
        _ ≤ 2 * (Cb2 * lam ^ (8 * d_M2)) := Nat.mul_le_mul_left 2 hterm2
        _ = 2 * Cb2 * lam ^ (8 * d_M2) := by ring
    change (inferInstance : BitEncoding (PubKey (n₀PartB1 c₁ lam) (2 ^ aPartB1 c₁ lam))).bitLen ≤ _ ∧
      (instBitEncodingCyclicFHEEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1).bitLen ≤ _ ∧
      (instBitEncodingBootFHEEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) cfg1).bitLen ≤ _ ∧
      (inferInstance : BitEncoding (PubKey (n₀PartB2 c₂ lam) (2 ^ aPartB2 c₂ lam))).bitLen ≤ _ ∧
      (instBitEncodingCyclicFHEEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2).bitLen ≤ _ ∧
      (instBitEncodingBootFHEEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) cfg2).bitLen ≤ _ ∧ _ ∧ _
    rw [hbs1.1, hbs2.1, hbs1.2.1, hbs2.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc n₀PartB1 c₁ lam * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam)
          ≤ Cb1 * lam ^ (8 * d_M1) := by dsimp [n₀PartB1]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) := Nat.mul_le_mul (by omega) hpow1
    · exact hcyc_evk1.trans (by
        calc 2 * Cb1 * lam ^ (8 * d_M1) ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) :=
          Nat.mul_le_mul (by omega) hpow1)
    · exact hboot_evk1.trans (by
        calc 2 * Cb1 * lam ^ (8 * d_M1) ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) :=
          Nat.mul_le_mul (by omega) hpow1)
    · calc n₀PartB2 c₂ lam * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam)
          ≤ Cb2 * lam ^ (8 * d_M2) := by dsimp [n₀PartB2]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) := Nat.mul_le_mul (by omega) hpow2
    · exact hcyc_evk2.trans (by
        calc 2 * Cb2 * lam ^ (8 * d_M2) ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) :=
          Nat.mul_le_mul (by omega) hpow2)
    · exact hboot_evk2.trans (by
        calc 2 * Cb2 * lam ^ (8 * d_M2) ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) :=
          Nat.mul_le_mul (by omega) hpow2)
    · calc n₀PartB1 c₁ lam * 2 ^ aPartB1 c₁ lam + (2 ^ aPartB1 c₁ lam) ^ 2
          ≤ Cb1 * lam ^ (8 * d_M1) := by dsimp [n₀PartB1]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) := Nat.mul_le_mul (by omega) hpow1
    · calc n₀PartB2 c₂ lam * 2 ^ aPartB2 c₂ lam + (2 ^ aPartB2 c₂ lam) ^ 2
          ≤ Cb2 * lam ^ (8 * d_M2) := by dsimp [n₀PartB2]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2) := Nat.mul_le_mul (by omega) hpow2
  · intro lam h64
    exact ⟨(hb1.1.1 lam h64 0).1, (hb1.1.1 lam h64 0).2, rfl,
           (hb2.1.2.1 lam h64 0).1, (hb2.1.2.1 lam h64 0).2, rfl⟩
  · intro lam
    have hgt1 : 2 ^ aPartB1 c₁ lam < n₀PartB1 c₁ lam := by
      dsimp [n₀PartB1]
      have : 2 ≤ 2 ^ aPartB1 c₁ lam :=
        (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) (haPartB1_pos c₁ lam))
      nlinarith only [this]
    have hgt2 : 2 ^ aPartB2 c₂ lam < n₀PartB2 c₂ lam := by
      dsimp [n₀PartB2]
      have : 2 ≤ 2 ^ aPartB2 c₂ lam :=
        (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) (haPartB2_pos c₂ lam))
      nlinarith only [this]
    exact ⟨fun fresh evaluated b => paper_algorithm_one hgt1 fresh evaluated b,
           fun fresh evaluated b => paper_algorithm_one hgt2 fresh evaluated b⟩


end RMCompactHE
