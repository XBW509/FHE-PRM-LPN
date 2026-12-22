import RMCompactHE.Security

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

end
end RMCompactHE
