import RMCompactHE.Security
import RMCompactHE.Sizes
import RMCompactHE.PaperAlgorithm

/-! # Informal Theorem 3. Adaptive use of a single leveled evaluation key

A strategy can choose each fresh bit after observing the previous raw ciphertexts,
their honest conversions and earlier evaluation results. Evaluations use selected
level-zero inputs. Their outputs are observable but never silently reintroduced
at level zero. The two indices bound fresh encryptions and total gates on each path.
-/

namespace RMCompactHE
open scoped Classical
noncomputable section

inductive LeveledRun (Raw CT : Type) (L : ℕ) : ℕ → ℕ → ℕ → Type
  | done {m μ S : ℕ} : LeveledRun Raw CT L m μ S
  | input {m μ S : ℕ} (b : F2) (next : Raw → CT → LeveledRun Raw CT L (m+1) μ S) :
      LeveledRun Raw CT L m (μ+1) S
  | call {m μ arity S : ℕ} (C : LayeredCircuit arity L) (sel : Fin arity → Fin m)
      (next : CT → LeveledRun Raw CT L m μ S) : LeveledRun Raw CT L m μ (C.size + S)

variable {a n₀ L : ℕ} {cfg : EncodingConfig a n₀}

abbrev LeveledProgram (a n₀ L : ℕ) :=
  LeveledRun (Ct n₀ (2^a)) (Ct (2^a) (2^a)) L

def evalConverted (evk : FullLeveledEvk a n₀ cfg L) {m : ℕ} (C : LayeredCircuit m L)
    (xs : Fin m → Ct (2^a) (2^a)) :=
  (evalLayersHom cfg evk.levels C xs (Fin.last L)).map fun z => z C.outWire

theorem leveledEval_split (evk : FullLeveledEvk a n₀ cfg L) {m : ℕ}
    (C : LayeredCircuit m L) (xs : Fin m → Ct n₀ (2^a)) :
    leveledEval cfg evk C xs =
      (FinDist.piFin fun i => evalRef cfg evk.K_in (xs i)).bind (evalConverted evk C) := rfl

/-- The event returned is true precisely when every call decrypted correctly. -/
def execLeveledRun (hn₀ : 1 ≤ n₀) (pk : PubKey n₀ (2^a)) (evk : FullLeveledEvk a n₀ cfg L)
    (sk : FullSecKey n₀ (2^a)) :
    ∀ {m μ S : ℕ}, (Fin m → Ct (2^a) (2^a)) → (Fin m → F2) →
      LeveledProgram a n₀ L m μ S → FinDist Bool
  | _, _, _, _, _, .done => FinDist.pure true
  | _, _, _, xs, bs, .input b next =>
    (observeInput (encDist hn₀ pk) (evalRef cfg evk.K_in) b).bind fun y =>
      execLeveledRun hn₀ pk evk sk (Fin.snoc xs y.2) (Fin.snoc bs b) (next y.1 y.2)
  | _, _, _, xs, bs, .call C sel next =>
    (evalConverted evk C (xs ∘ sel)).bind fun y =>
      (execLeveledRun hn₀ pk evk sk xs bs (next y)).map fun ok =>
        decide (decWithKey sk.2 y = C.eval (bs ∘ sel)) && ok

theorem leveledRun_of_closed {hn₀ : 1 ≤ n₀}
    {q : PubKey n₀ (2^a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2^a)}
    {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u)
    (keys : Fin (L+1) → Matrix (Fin (2^a)) (Fin (2^a)) F2)
    (mid : Fin L → Matrix (Fin (2^a)) (Fin (2^a)) F2)
    (hsk : q.2.2.2 = keys (Fin.last L))
    (hin : FreshInClosed cfg hn₀ (3/16) e q.1 (keys 0) q.2.1.K_in)
    (hl : ∀ τ : Fin L, LevelEvkClosed cfg (3/16) (15/64) u u u
      (keys τ.castSucc) (mid τ) (keys τ.succ) (q.2.1.levels τ))
    {m μ S : ℕ} (p : LeveledProgram a n₀ L m μ S)
    (xs : Fin m → Ct (2^a) (2^a)) (bs : Fin m → F2)
    (valid : ∀ i, ValidCt (15/64) (keys 0) (bs i) (xs i)) :
    (execLeveledRun hn₀ q.1 q.2.1 q.2.2 xs bs p).prob (· = false) ≤
      μ * e + 3 * (S : ℝ) * u := by
  induction p with
  | done =>
    simp only [execLeveledRun, FinDist.prob, FinDist.expect_pure]
    simp
    positivity
  | @input m μ S b next ih =>
    simp only [execLeveledRun]
    have hentry :
        (observeInput (encDist hn₀ q.1) (evalRef cfg q.2.1.K_in) b).prob
          (fun y => ¬ ValidCt (3/16) (keys 0) b y.2) ≤ e := by
      simpa only [observeInput, FinDist.prob_bind, FinDist.prob_map] using hin b
    refine (prob_bind_le_prob_not_add (fun y => ValidCt (3/16) (keys 0) b y.2)
      (μ * e + 3 * (S : ℝ) * u) (by positivity) ?_).trans ?_
    · intro y hy
      apply ih
      intro i
      cases i using Fin.lastCases with
      | cast j => simpa using valid j
      | last =>
        simp only [Fin.snoc_last]
        exact hy.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    · push_cast; linarith
  | @call m μ arity S C sel next ih =>
    simp only [execLeveledRun]
    have hout : (evalConverted q.2.1 C (xs ∘ sel)).prob
        (fun y => ¬ decWithKey q.2.2.2 y = C.eval (bs ∘ sel)) ≤ 3 * (C.size : ℝ) * u := by
      rw [evalConverted, FinDist.prob_map, hsk]
      refine (FinDist.prob_mono _ ?_).trans
        (evalLayersHom_of_closed cfg (by norm_num) le_rfl le_rfl le_rfl hu hu
          keys mid _ hl C (bs ∘ sel) (xs ∘ sel) (fun i => valid (sel i)))
      intro z hbad hz
      exact hbad (decWithKey_of_validCt (by norm_num) (Nat.one_le_pow _ _ (by decide)) _ _ hz)
    refine (prob_bind_le_prob_not_add (fun y => decWithKey q.2.2.2 y = C.eval (bs ∘ sel))
      (μ * e + 3 * (S : ℝ) * u) (by positivity) ?_).trans ?_
    · intro y hy
      rw [FinDist.prob_map]
      simpa [hy] using ih y xs bs valid
    · push_cast; linarith

/-- All calls on one setup draw. Bad setup is charged once. -/
theorem leveledRun_joint {hn₀ : 1 ≤ n₀} {K e r x z u : ℝ} (hu : 0 ≤ u)
    (hr : r ≤ u) (hx : x ≤ u) (hz : z ≤ u)
    (hg : (leveledKeyGen hn₀ cfg L).prob
      (fun q => ¬ LeveledKeyGood hn₀ cfg (3/16) (15/64) e r x z q) ≤ K)
    {μ S : ℕ} (p : PubKey n₀ (2^a) → FullLeveledEvk a n₀ cfg L →
      LeveledProgram a n₀ L 0 μ S) :
    ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
      execLeveledRun hn₀ pk evk sk Fin.elim0 Fin.elim0 (p pk evk)).prob (· = false) ≤
      K + (μ * max e 0 + 3 * (S : ℝ) * u) := by
  refine le_trans (prob_bind_le_prob_not_add (LeveledKeyGood hn₀ cfg (3/16) (15/64) e r x z)
    _ (by positivity) ?_) (add_le_add hg le_rfl)
  rintro q ⟨keys, mid, hsk, hin, hl⟩
  refine leveledRun_of_closed (q := q) (le_max_right _ _) hu keys mid hsk
    (fun b => (hin b).trans (le_max_left _ _)) ?_ (p q.1 q.2.1) _ _ (fun i => Fin.elim0 i)
  intro τ
  obtain ⟨hr', hx', hz'⟩ := hl τ
  exact ⟨fun b ct h => (hr' b ct h).trans hr,
    fun b b' ct ct' h h' => (hx' b b' ct ct' h h').trans hx,
    fun b b' ct ct' h h' => (hz' b b' ct ct' h h').trans hz⟩

/-- A common polynomial bound on depth, input count and cumulative size
suffices, since one may take the maximum of any three fixed exponents. -/
def JointLeveledReuse (A : ℕ → ℕ) (family : ∀ a n₀ : ℕ, EncodingConfig a n₀) : Prop :=
  ∀ d : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
    ∀ l L μ S : ℕ, L ≤ l^d → μ ≤ l^d → S ≤ l^d →
      let n := 2 ^ A l
      let hn₀ : 1 ≤ n^2 := Nat.one_le_pow 2 n (Nat.one_le_pow _ _ (by decide))
      let cfg := family (A l) (n^2)
      ∀ p : PubKey (n^2) n → FullLeveledEvk (A l) (n^2) cfg L →
        LeveledProgram (A l) (n^2) L 0 μ S,
      ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
        execLeveledRun hn₀ pk evk sk Fin.elim0 Fin.elim0 (p pk evk)).prob (· = false) ≤ err l

theorem ReuseParameters.joint {A : ℕ → ℕ} {family : ∀ a n₀ : ℕ, EncodingConfig a n₀}
    {km kn : ℕ → ℕ} {spec : ∀ l, EncodingCorrectnessSpec (family (A l) ((2 ^ A l) ^ 2))
      8 4 (km l) (kn l) (3/16) (15/64)}
    {s : ℕ → TableOp → ℕ} {κ : ℕ → ℕ} {l₀ : ℕ}
    (h : ReuseParameters A family km kn spec s κ l₀)
    {c : ℝ} (hc : 0 < c)
    (growth : ∃ l₁ : ℕ, ∀ l ≥ l₁, c * Real.sqrt (Real.logb 2 (l : ℝ)) ≤ (A l : ℝ)) :
    JointLeveledReuse A family := by
  obtain ⟨l₁, h₁⟩ := growth
  intro d
  let U := fun l => (2 : ℝ) ^ (-((A l : ℝ)^3))
  let B := fun l : ℕ => (l : ℝ)^(d+1) * U l
  have hn : IsNegligible B := by
    apply isNegligible_of_superlog_exp (d+1) 0 (fun l => 1 * ((A l : ℝ)^3))
    · intro l _
      simp only [one_mul, B, U]
      exact ⟨by positivity, le_rfl⟩
    · exact superlog_of_sqrt_log_lb hc h₁ (by norm_num)
  refine ⟨_, isNegligible_ite_one (max 13 l₀) (fun l _ => by unfold B U; positivity) hn, ?_⟩
  intro l L μ S hL hμ hS n hn₀ cfg p
  split
  · exact FinDist.prob_le_one _ _
  obtain ⟨ha, hp, hk, hf, hκ, hκ', _, hU, he⟩ := h l (by omega)
  have hg := leveledKeyGood_prob_not_le (L := L) hn₀ (spec l)
    (by norm_num : (0 : ℝ) < 3/100) (fresh_margin_three_hundredths (by omega))
    (by norm_num) (by norm_num) (s l) hp hk hf hκ
  have hu : 0 ≤ U l := by unfold U; positivity
  refine (leveledRun_joint hu ((le_max_left _ _).trans hU)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hU)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hU) hg p).trans ?_
  have hkey : (2 : ℝ) ^ (-(κ l : ℝ)) ≤ U l :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hκ')
  have h13 : 13 ≤ l := by omega
  have h1 : 1 ≤ l^d := Nat.one_le_pow _ _ (by omega)
  have hcnt : 3*L+1 + 6*μ + 3*S ≤ l^(d+1) := by
    rw [pow_succ]
    exact le_trans (by omega : 3*L+1 + 6*μ + 3*S ≤ l^d * 13) (Nat.mul_le_mul_left _ h13)
  refine (add_le_add (mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg _))
    (add_le_add (mul_le_mul_of_nonneg_left (max_le he (by unfold U at hu; positivity))
      (Nat.cast_nonneg _)) le_rfl)).trans ?_
  have hc' := mul_le_mul_of_nonneg_right
    (show ((3*L+1 + 6*μ + 3*S : ℕ) : ℝ) ≤ ((l^(d+1) : ℕ) : ℝ) by exact_mod_cast hcnt) hu
  unfold B U at *
  push_cast at hc' ⊢
  linarith only [hc']

/-- Informal Theorem 3(i), joint correctness for adaptive leveled use under
both schedules. No computational hypothesis is needed for correctness. -/
theorem ithm_lhe_joint {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    JointLeveledReuse (aPartB1 c₁) binCorCfgFamily ∧
    JointLeveledReuse (aPartB2 c₂) twoBCorCfgFamily := by
  obtain ⟨g, _, h⟩ := partB1_reuse_parameters h₁
  obtain ⟨g', _, h'⟩ := partB2_reuse_parameters h₂
  exact ⟨h.joint h₁ g, h'.joint h₂ g'⟩


open scoped BigOperators
open Finset Filter

/-! ### 6. Full Informal Theorem 3 (`LeveledReuse.lean`) & Informal Theorem 4 (`Observed.lean`) -/

/-- Randomized adaptive leveled reuse: private random tapes `D : FinDist (...)` independent of
setup may select any adaptive `LeveledProgram` observing raw ciphertexts, honest conversions, and
earlier circuit outputs (`Informal Theorem 3(i)`). -/
def RandomizedLeveledReuse (A : ℕ → ℕ) (family : ∀ a n₀ : ℕ, EncodingConfig a n₀) : Prop :=
  ∀ d : ℕ, ∃ err : ℕ → ℝ, IsNegligible err ∧
    ∀ l L μ S : ℕ, L ≤ l ^ d → μ ≤ l ^ d → S ≤ l ^ d →
      let n := 2 ^ A l
      let hn₀ : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (Nat.one_le_pow _ _ (by decide))
      let cfg := family (A l) (n ^ 2)
      ∀ D : FinDist (PubKey (n ^ 2) n → FullLeveledEvk (A l) (n ^ 2) cfg L →
        LeveledProgram (A l) (n ^ 2) L 0 μ S),
      (D.bind fun p => (leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
        execLeveledRun hn₀ pk evk sk Fin.elim0 Fin.elim0 (p pk evk)).prob (· = false) ≤ err l

lemma randomized_of_jointLeveledReuse {A : ℕ → ℕ} {family : ∀ a n₀ : ℕ, EncodingConfig a n₀}
    (h : JointLeveledReuse A family) : RandomizedLeveledReuse A family := by
  intro d
  obtain ⟨err, herr, hb⟩ := h d
  refine ⟨err, herr, fun l L μ S hL hμ hS => ?_⟩
  dsimp only
  intro D
  rw [FinDist.prob_bind]
  exact (FinDist.expect_mono D (hb l L μ S hL hμ hS)).trans (FinDist.expect_const D _).le

/-- **Full Informal Theorem 3 Bundle** (`intro.tex:57-66`, `LeveledReuse.lean`):
For every `c₁ > 0` and `c₂ > 0`, under `SubexpLowNoiseLPNAssumption 𝓜` and
`QuasiPolyPRMLPNAssumption 𝓜` (without circular security), `schBin` and `schTwoB` satisfy:
1. `LeveledHESpec`, plus depth `L' ≤ L` circuit padding (`padToDepth`) and `poly(λ, L, μ, |C|)`
   `circuitEvalTime`;
2. Randomized adaptive `LeveledProgram` reuse (`RandomizedLeveledReuse`) observing raw & converted
   ciphertexts, plus `LeveledReusedKeySpec`;
3. Actual `BitEncoding.bitLen` polynomial bounds: `|pk|, |sk|, |ct₀| = poly(λ)` independent of `L`
   and `|evk| = poly(λ, L)`, plus two-sided `2^{Θ(√(log₂ λ))} = λ^{o(1)}` and
   `2^{Θ(log₂ λ / log₂ log₂ λ)} = λ^{o(1)}` evaluated ciphertext bit lengths;
4. Untagged Algorithm 1 `paperDec` fresh and evaluated decryption agreement (`2^a < n²`). -/
theorem ithm_lhe_full (𝓜 : CompModel)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜) :
    let aBin := aPartB1 c₁
    let n₀Bin := n₀PartB1 c₁
    let cfgBin (lam : ℕ) := binCorCfgFamily (aBin lam) (n₀Bin lam)
    let schBin := mkLeveledHEScheme aBin n₀Bin (hn₀PartB1_pos c₁) cfgBin
    let aTwoB := aPartB2 c₂
    let n₀TwoB := n₀PartB2 c₂
    let cfgTwoB (lam : ℕ) := twoBCorCfgFamily (aTwoB lam) (n₀TwoB lam)
    let schTwoB := mkLeveledHEScheme aTwoB n₀TwoB (hn₀PartB2_pos c₂) cfgTwoB
    LeveledHESpec schBin 𝓜 ∧
    LeveledHESpec schTwoB 𝓜 ∧
    -- Depth `L' ≤ L` padding correctness & `poly(λ, L, μ, |C|)` `circuitEvalTime`:
    ((∀ (dL dS : ℕ), ∃ errEval : ℕ → ℝ, IsNegligible errEval ∧
        ∀ (lam L L' μ : ℕ) (_hμ : 1 ≤ μ) (hL' : L' ≤ L), L ≤ lam ^ dL →
          ∀ (C : LayeredCircuit μ L'), C.size ≤ lam ^ dS → ∀ (b : Fin μ → F2),
            ((schBin.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => schBin.enc pk (b i)).bind fun cts =>
                (schBin.eval evk (C.padToDepth hL') cts).map fun ctC => (sk, ctC)).prob
              (fun p => schBin.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam ∧
            ((schTwoB.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => schTwoB.enc pk (b i)).bind fun cts =>
                (schTwoB.eval evk (C.padToDepth hL') cts).map fun ctC => (sk, ctC)).prob
              (fun p => schTwoB.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
     (∃ (C_tot d_tot : ℕ), ∀ (lam L L' μ : ℕ) (hL' : L' ≤ L) (C : LayeredCircuit μ L'), 1 ≤ lam →
        schBin.circuitEvalTime lam L μ (C.padToDepth hL').size ≤
          C_tot * (lam + L + μ + C.size + 1) ^ d_tot ∧
        schTwoB.circuitEvalTime lam L μ (C.padToDepth hL').size ≤
          C_tot * (lam + L + μ + C.size + 1) ^ d_tot)) ∧
    -- Randomized adaptive `LeveledProgram` reuse (`Informal Theorem 3(i)`):
    RandomizedLeveledReuse aBin binCorCfgFamily ∧
    RandomizedLeveledReuse aTwoB twoBCorCfgFamily ∧
    -- Actual `BitEncoding.bitLen` polynomial bounds (`|pk|, |sk|, |ct₀| = poly(λ)`, `|evk| = poly(λ, L)`):
    (∃ C_sz d_sz : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ L : ℕ,
      (schBin.bitPK lam L).bitLen ≤ C_sz * lam ^ d_sz ∧
      (schTwoB.bitPK lam L).bitLen ≤ C_sz * lam ^ d_sz ∧
      (inferInstance : BitEncoding (FullSecKey (n₀Bin lam) (2 ^ (aBin lam)))).bitLen ≤
        C_sz * lam ^ d_sz ∧
      (inferInstance : BitEncoding (FullSecKey (n₀TwoB lam) (2 ^ (aTwoB lam)))).bitLen ≤
        C_sz * lam ^ d_sz ∧
      (schBin.bitCT0 lam L).bitLen ≤ C_sz * lam ^ d_sz ∧
      (schTwoB.bitCT0 lam L).bitLen ≤ C_sz * lam ^ d_sz ∧
      (schBin.bitEVK lam L).bitLen ≤ C_sz * (lam + L + 1) ^ d_sz ∧
      (schTwoB.bitEVK lam L).bitLen ≤ C_sz * (lam + L + 1) ^ d_sz) ∧
    -- Two-sided sub-polynomial evaluated ciphertext bounds:
    (∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
      (2 : ℝ) ^ (c₁ * Real.sqrt (Real.logb 2 (lam : ℝ))) ≤ (schBin.ctEvalBitLen lam L : ℝ) ∧
      (schBin.ctEvalBitLen lam L : ℝ) ≤
        (2 : ℝ) ^ ((c₁ + 10) * Real.sqrt (Real.logb 2 (lam : ℝ))) ∧
      (2 : ℝ) ^ (c₂ * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ≤
        (schTwoB.ctEvalBitLen lam L : ℝ) ∧
      (schTwoB.ctEvalBitLen lam L : ℝ) ≤
        (2 : ℝ) ^ ((c₂ + 11) * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ))))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
      (schBin.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε ∧
      (schTwoB.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε) ∧
    -- Untagged Algorithm 1 `paperDec` fresh and evaluated transport (`2^a < n²`):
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
  have hb1 := cor_fhe_cpa_part_b1 𝓜 hc₁
  have hb2 := cor_fhe_cpa_part_b2 𝓜 hc₂
  obtain ⟨hlev1, _, _, _⟩ := hb1.2.1 hLPN hPRM
  obtain ⟨hlev2, _, _, _⟩ := hb2.2.1 hLPN hPRM
  obtain ⟨hpad1, htime1⟩ := leveledHESpec_pad_and_circuitEvalTime hlev1
  obtain ⟨hpad2, htime2⟩ := leveledHESpec_pad_and_circuitEvalTime hlev2
  obtain ⟨hj1, hj2⟩ := ithm_lhe_joint hc₁ hc₂
  refine ⟨hlev1, hlev2, ⟨?_, ?_⟩,
    randomized_of_jointLeveledReuse hj1, randomized_of_jointLeveledReuse hj2,
    ?_, ?_, ?_, ?_⟩
  · intro dL dS
    obtain ⟨e₁, he₁, h₁⟩ := hpad1 dL dS
    obtain ⟨e₂, he₂, h₂⟩ := hpad2 dL dS
    refine ⟨fun lam => e₁ lam + e₂ lam, isNegligible_add he₁ he₂,
      fun lam L L' μ hμ hL' hL C hS b => ?_⟩
    have hp1 := h₁ lam L L' μ hμ hL' hL C hS b
    have hp2 := h₂ lam L L' μ hμ hL' hL C hS b
    have he1_nn : 0 ≤ e₁ lam := (FinDist.prob_nonneg _ _).trans hp1
    have he2_nn : 0 ≤ e₂ lam := (FinDist.prob_nonneg _ _).trans hp2
    exact ⟨hp1.trans (by linarith only [he2_nn]), hp2.trans (by linarith only [he1_nn])⟩
  · obtain ⟨C₁, d₁, ht₁⟩ := htime1
    obtain ⟨C₂, d₂, ht₂⟩ := htime2
    refine ⟨C₁ + C₂, d₁ + d₂, fun lam L L' μ hL' C hlam1 => ?_⟩
    let B := lam + L + μ + C.size + 1
    have hB1 : 1 ≤ B := by dsimp [B]; omega
    have hd1 : B ^ d₁ ≤ B ^ (d₁ + d₂) := Nat.pow_le_pow_right hB1 (by omega)
    have hd2 : B ^ d₂ ≤ B ^ (d₁ + d₂) := Nat.pow_le_pow_right hB1 (by omega)
    exact ⟨(ht₁ lam L L' μ hL' C hlam1).trans (Nat.mul_le_mul (by omega) hd1),
           (ht₂ lam L L' μ hL' C hlam1).trans (Nat.mul_le_mul (by omega) hd2)⟩
  · -- Actual `BitEncoding.bitLen` polynomial bounds for `PK`, `SK`, `CT0`, `EVK`:
    obtain ⟨C_M1, d_M1, lam_M1, hCM1, hM1⟩ := partB1_M_poly hc₁
    obtain ⟨C_M2, d_M2, lam_M2, hCM2, hM2⟩ := partB2_M_poly hc₂
    obtain ⟨Cb1, hCb1_pos, hCb1⟩ := baseUnit_poly_b5 (aPartB1 c₁) (haPartB1_ge8 c₁) binCorCfgFamily
      (fun lam => by rw [binCorCfgFamily_of_ge_eight (haPartB1_ge8 c₁ lam)]; rfl) hCM1 hM1
    obtain ⟨Cb2, hCb2_pos, hCb2⟩ := baseUnit_poly_b5 (aPartB2 c₂) (haPartB2_ge8 c₂) twoBCorCfgFamily
      (fun _ => rfl) hCM2 hM2
    refine ⟨8 * (Cb1 + Cb2), 8 * d_M1 + 8 * d_M2 + 1, fun lam hlam1 L => ?_⟩
    let B := lam + L + 1
    have hB1 : 1 ≤ B := by dsimp [B]; omega
    have hu1 := hCb1 lam hlam1
    have hu2 := hCb2 lam hlam1
    dsimp only at hu1 hu2
    have hpow1_lam : lam ^ (8 * d_M1) ≤ lam ^ (8 * d_M1 + 8 * d_M2 + 1) :=
      Nat.pow_le_pow_right hlam1 (by omega)
    have hpow2_lam : lam ^ (8 * d_M2) ≤ lam ^ (8 * d_M1 + 8 * d_M2 + 1) :=
      Nat.pow_le_pow_right hlam1 (by omega)
    have hpow1_B : lam ^ (8 * d_M1) ≤ B ^ (8 * d_M1 + 8 * d_M2) :=
      (Nat.pow_le_pow_left (by dsimp [B]; omega) _).trans
        (Nat.pow_le_pow_right hB1 (by omega))
    have hpow2_B : lam ^ (8 * d_M2) ≤ B ^ (8 * d_M1 + 8 * d_M2) :=
      (Nat.pow_le_pow_left (by dsimp [B]; omega) _).trans
        (Nat.pow_le_pow_right hB1 (by omega))
    have hbs1 := Sizes.basicSizes (n₀PartB1 c₁ lam) (2 ^ aPartB1 c₁ lam)
    have hbs2 := Sizes.basicSizes (n₀PartB2 c₂ lam) (2 ^ aPartB2 c₂ lam)
    have hevk1 := (levelEvk_and_fullEvk_bitLen_bounds (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) L
      (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))).2.2.2
    have hevk2 := (levelEvk_and_fullEvk_bitLen_bounds (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) L
      (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))).2.2.2
    have h2nM1 : 2 * 2 ^ aPartB1 c₁ lam *
        rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
               (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
          (cfgMaxVars (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))) ≤
        Cb1 * lam ^ (8 * d_M1) := by
      have hle8 : 2 * 2 ^ aPartB1 c₁ lam *
          rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
                 (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
            (cfgMaxVars (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))) ≤
          (90 * (2 ^ aPartB1 c₁ lam) ^ 2 + 1) * 8 * 2 ^ aPartB1 c₁ lam *
            rmDim ((binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).h_mask *
                   (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
              (cfgMaxVars (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam))) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      dsimp [n₀PartB1] at hle8 ⊢; omega
    have h2nM2 : 2 * 2 ^ aPartB2 c₂ lam *
        rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
               (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
          (cfgMaxVars (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))) ≤
        Cb2 * lam ^ (8 * d_M2) := by
      have hle8 : 2 * 2 ^ aPartB2 c₂ lam *
          rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
                 (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
            (cfgMaxVars (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))) ≤
          (90 * (2 ^ aPartB2 c₂ lam) ^ 2 + 1) * 8 * 2 ^ aPartB2 c₂ lam *
            rmDim ((twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).h_mask *
                   (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
              (cfgMaxVars (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam))) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      dsimp [n₀PartB2] at hle8 ⊢; omega
    have hct0_1 : n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam ≤ Cb1 * lam ^ (8 * d_M1) := by
      have : n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam ≤
          n₀PartB1 c₁ lam * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam) :=
        Nat.le_mul_of_pos_left _ (hn₀PartB1_pos c₁ lam)
      dsimp [n₀PartB1] at this ⊢; omega
    have hct0_2 : n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam ≤ Cb2 * lam ^ (8 * d_M2) := by
      have : n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam ≤
          n₀PartB2 c₂ lam * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam) :=
        Nat.le_mul_of_pos_left _ (hn₀PartB2_pos c₂ lam)
      dsimp [n₀PartB2] at this ⊢; omega
    change (inferInstance : BitEncoding (PubKey (n₀PartB1 c₁ lam) (2 ^ aPartB1 c₁ lam))).bitLen ≤ _ ∧
      (inferInstance : BitEncoding (PubKey (n₀PartB2 c₂ lam) (2 ^ aPartB2 c₂ lam))).bitLen ≤ _ ∧
      _ ∧ _ ∧
      (inferInstance : BitEncoding (Ct (n₀PartB1 c₁ lam) (2 ^ aPartB1 c₁ lam))).bitLen ≤ _ ∧
      (inferInstance : BitEncoding (Ct (n₀PartB2 c₂ lam) (2 ^ aPartB2 c₂ lam))).bitLen ≤ _ ∧
      (instBitEncodingFullLeveledEvk (aPartB1 c₁ lam) (n₀PartB1 c₁ lam) _ L).bitLen ≤ _ ∧
      (instBitEncodingFullLeveledEvk (aPartB2 c₂ lam) (n₀PartB2 c₂ lam) _ L).bitLen ≤ _
    rw [hbs1.1, hbs2.1, hbs1.2.1, hbs2.2.1, hbs1.2.2.1, hbs2.2.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc n₀PartB1 c₁ lam * (n₀PartB1 c₁ lam + 2 ^ aPartB1 c₁ lam)
          ≤ Cb1 * lam ^ (8 * d_M1) := by dsimp [n₀PartB1]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2 + 1) :=
          Nat.mul_le_mul (by omega) hpow1_lam
    · calc n₀PartB2 c₂ lam * (n₀PartB2 c₂ lam + 2 ^ aPartB2 c₂ lam)
          ≤ Cb2 * lam ^ (8 * d_M2) := by dsimp [n₀PartB2]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2 + 1) :=
          Nat.mul_le_mul (by omega) hpow2_lam
    · calc n₀PartB1 c₁ lam * 2 ^ aPartB1 c₁ lam + (2 ^ aPartB1 c₁ lam) ^ 2
          ≤ Cb1 * lam ^ (8 * d_M1) := by dsimp [n₀PartB1]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2 + 1) :=
          Nat.mul_le_mul (by omega) hpow1_lam
    · calc n₀PartB2 c₂ lam * 2 ^ aPartB2 c₂ lam + (2 ^ aPartB2 c₂ lam) ^ 2
          ≤ Cb2 * lam ^ (8 * d_M2) := by dsimp [n₀PartB2]; omega
        _ ≤ 8 * (Cb1 + Cb2) * lam ^ (8 * d_M1 + 8 * d_M2 + 1) :=
          Nat.mul_le_mul (by omega) hpow2_lam
    · exact hct0_1.trans (Nat.mul_le_mul (by omega) hpow1_lam)
    · exact hct0_2.trans (Nat.mul_le_mul (by omega) hpow2_lam)
    · calc (instBitEncodingFullLeveledEvk _ _ _ L).bitLen
          ≤ (3 * L + 1) * (2 * 2 ^ aPartB1 c₁ lam * _) := by
            have := hevk1; linarith only [this]
        _ ≤ (3 * B) * (Cb1 * B ^ (8 * d_M1 + 8 * d_M2)) :=
            Nat.mul_le_mul (by dsimp [B]; omega) (h2nM1.trans (Nat.mul_le_mul_left Cb1 hpow1_B))
        _ = (3 * Cb1) * B ^ (8 * d_M1 + 8 * d_M2 + 1) := by rw [pow_succ']; ring
        _ ≤ 8 * (Cb1 + Cb2) * B ^ (8 * d_M1 + 8 * d_M2 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
    · calc (instBitEncodingFullLeveledEvk _ _ _ L).bitLen
          ≤ (3 * L + 1) * (2 * 2 ^ aPartB2 c₂ lam * _) := by
            have := hevk2; linarith only [this]
        _ ≤ (3 * B) * (Cb2 * B ^ (8 * d_M1 + 8 * d_M2)) :=
            Nat.mul_le_mul (by dsimp [B]; omega) (h2nM2.trans (Nat.mul_le_mul_left Cb2 hpow2_B))
        _ = (3 * Cb2) * B ^ (8 * d_M1 + 8 * d_M2 + 1) := by rw [pow_succ']; ring
        _ ≤ 8 * (Cb1 + Cb2) * B ^ (8 * d_M1 + 8 * d_M2 + 1) :=
            Nat.mul_le_mul_right _ (by omega)
  · intro lam h64 L
    exact ⟨(hb1.1.1 lam h64 L).1, (hb1.1.1 lam h64 L).2,
           (hb2.1.2.1 lam h64 L).1, (hb2.1.2.1 lam h64 L).2⟩
  · intro ε hε
    obtain ⟨l₁, hl₁⟩ := hb1.1.2 ε hε
    obtain ⟨l₂, hl₂⟩ := hb2.1.2.2 ε hε
    exact ⟨max l₁ l₂, fun lam hlam L =>
      ⟨hl₁ lam ((le_max_left _ _).trans hlam) L,
       hl₂ lam ((le_max_right _ _).trans hlam) L⟩⟩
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


end
end RMCompactHE
