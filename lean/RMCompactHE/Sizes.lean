import RMCompactHE.Security
/-! Exact encoding sizes and concrete instantiations of the decryption circuit. -/

namespace RMCompactHE.Sizes
noncomputable section

-- Actual bit encodings, separately from the cost fields.
theorem basicSizes (n₀ n : ℕ) :
    (inferInstance : BitEncoding (PubKey n₀ n)).bitLen = n₀ * (n₀ + n) ∧
    (inferInstance : BitEncoding (FullSecKey n₀ n)).bitLen = n₀ * n + n ^ 2 ∧
    (inferInstance : BitEncoding (Ct n₀ n)).bitLen = n₀ + n ∧
    (inferInstance : BitEncoding (Ct n n)).bitLen = 2 * n := by
  change n₀*n₀+n₀*n = _ ∧ n₀*n+n*n = _ ∧ n₀+n = _ ∧ n+n = _
  exact ⟨by ring, by ring, rfl, by ring⟩

theorem actualKeys (a n₀ L : ℕ) (cfg : EncodingConfig a n₀) :
    let n := 2 ^ a
    let entry := 2 * n * rmDim (cfg.h_mask * cfg.dStar) (n₀ + n + cfg.r_maj)
    let level := (instBitEncodingLevelEvk a n₀ cfg).bitLen
    (instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen = entry + L * level ∧
    (instBitEncodingCyclicFHEEvk a n₀ cfg).bitLen = entry + 2 * level ∧
    (instBitEncodingBootFHEEvk a n₀ cfg).bitLen =
        entry + (bootDepth a + 1) * level + 2 * n ^ 3 := by
  let n := 2 ^ a
  let level := (instBitEncodingLevelEvk a n₀ cfg).bitLen
  let bits := (inferInstance : BitEncoding
    (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + n + cfg.r_maj) n)).bitLen
  dsimp only
  change bits + (∑ _ : Fin L, level) = _ ∧ bits + (level + level) = _ ∧
    bits + ((∑ _ : Fin (bootDepth a + 1), level) + (∑ _ : Fin (n*n), (n+n))) = _
  simp only [bits, keySwitchKey_bitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, n, level]
  exact ⟨True.intro, by ring, by ring⟩

-- Padded implementation size and the four concrete depths in the evaluation section.
theorem firstGridSize (a : ℕ) :
    (csInitStep a).size = (a + 2) * (2 ^ a + 1) + 2 := by
  simp only [csInitStep, MultiCircuit.size_oneStep]

private theorem stages (a k : ℕ) (hk : k ≠ 0)
    (lo : (3/2 : ℝ) ^ (k-1) < (2:ℝ)^a)
    (hi : (2:ℝ)^a < (3/2 : ℝ) ^ k) : csNumStages a = k+1 := by
  have logpw (b : ℝ) (hb : 0 < b) (m : ℕ) :
      Real.logb 2 (b ^ m) = (m:ℝ) * Real.logb 2 b := by
    rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hb]
  have p := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) lo
  have q := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hi
  rw [logpw _ (by norm_num), logpw _ (by norm_num), Real.logb_self_eq_one (by norm_num), mul_one] at p q
  unfold csNumStages
  exact congrArg (· + 1) ((Nat.ceil_eq_iff hk).mpr
    ⟨(lt_div_iff₀ logb_two_three_halves_pos).mpr p, (div_le_iff₀ logb_two_three_halves_pos).mpr q.le⟩)

theorem fourDepths :
    bootDepth 6 = 59 ∧ bootDepth 8 = 73 ∧ bootDepth 10 = 87 ∧ bootDepth 11 = 91 := by
  unfold bootDepth
  rw [stages 6 11 (by decide) (by norm_num) (by norm_num),
      stages 8 14 (by decide) (by norm_num) (by norm_num),
      stages 10 18 (by decide) (by norm_num) (by norm_num),
      stages 11 19 (by decide) (by norm_num) (by norm_num)]
  decide

-- Definitional equality between the exact setup rate and the assumption's rate.
theorem sameRate (n₀ : ℕ) : freshNoiseRate n₀ = lowNoiseRate n₀ := rfl

-- The linear-only scheme charges its largest table width even when it stores
-- narrower tables. Relate the actual encoding to the declared upper bound.
theorem linearKeySize (a n₀ : ℕ → ℕ) (hn₀ : ∀ l, 1 ≤ n₀ l)
    (cfg : ∀ l, EncodingConfig (a l) (n₀ l)) (l L : ℕ) :
    let sch := mkLinearLeveledHEScheme a n₀ hn₀ cfg
    let n := 2 ^ a l
    let D := (cfg l).h_mask * (cfg l).dStar
    let i := n₀ l + n + (cfg l).r_maj
    let x := (n+n)+(n+n)+(cfg l).r_maj
    (sch.bitEVK l L).bitLen = 2*n*rmDim D i + L*(2*n*rmDim D x) ∧
      (sch.bitEVK l L).bitLen ≤ sch.evkBitLen l L := by
  intro sch n D i x
  have h : (sch.bitEVK l L).bitLen = 2*n*rmDim D i + L*(2*n*rmDim D x) := by
    change (inferInstance : BitEncoding (KeySwitchKey D i n)).bitLen +
      (∑ _ : Fin L, (inferInstance : BitEncoding (KeySwitchKey D x n)).bitLen) = _
    simp only [keySwitchKey_bitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨h, ?_⟩
  rw [h]
  calc
    _ ≤ 2*n*rmDim D (max i x) + L*(2*n*rmDim D (max i x)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (rmDim_mono_m D (le_max_left i x)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rmDim_mono_m D (le_max_right i x))))
    _ = (L+1)*2*n*rmDim D (max i x) := by ring
    _ = _ := rfl


/-! The paper also counts the sparse carry-save schedule separately. Here h j
counts *live* wires in column j. There is no padding between stages. A triple
uses three, three and two outputs on the three layers. Each unpaired wire is
passed three times. Include the two constant wires on every layer. -/

def incoming (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => h j / 3

def sparseNext (h : ℕ → ℕ) (j : ℕ) := h j / 3 + h j % 3 + incoming h j
def live (W : ℕ) (h : ℕ → ℕ) := ∑ j ∈ Finset.range W, h j

def sparseCost (W : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | s+1, h => 6 + live W (fun j => 8 * (h j / 3) + 3 * (h j % 3)) +
      sparseCost W s (sparseNext h)

private theorem incoming_bound (h : ℕ → ℕ) (W : ℕ) :
    live W (incoming h) ≤ live W (fun j => h j / 3) := by
  cases W with
  | zero => simp [live]
  | succ W =>
    unfold live
    rw [Finset.sum_range_succ' (incoming h), Finset.sum_range_succ]
    simp only [incoming, Nat.add_zero]
    exact Nat.le_add_right _ _

theorem sparse_cost_bound (W s : ℕ) (h : ℕ → ℕ) :
    sparseCost W s h ≤ 8 * live W h + s * (6 + 6*W) := by
  induction s generalizing h with
  | zero => simp [sparseCost]
  | succ s ih =>
    have hh : live W (fun j => 8 * (h j / 3) + 3 * (h j % 3)) +
        8 * live W (sparseNext h) ≤ 8 * live W h + 6*W := by
      have hi := incoming_bound h W
      unfold live sparseNext at *
      rw [Finset.sum_add_distrib (f := fun j => h j / 3 + h j % 3)]
      apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.add_le_add_left hi _)) _)
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum, show 6*W = ∑ _ ∈ Finset.range W, 6 by simp [Nat.mul_comm],
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => by omega)
    rw [sparseCost, Nat.succ_mul s]
    specialize ih (sparseNext h)
    omega

/-- Linear subtotal for the unpadded schedule of Proposition 6.5, including
pass gates, with n input bits and at most a+1 bias bits. The actual padded
circuit has its own overall size proof in WallaceBoot. -/
theorem sparse_subtotal {a : ℕ} (ha : 1 ≤ a) (h : ℕ → ℕ)
    (hi : live (a+2) h ≤ 2^a + a+1) :
    sparseCost (a+2) (csNumStages a + (a+1)) h ≤ 124 * 2^a := by
  have hq : (a+1)*(a+2) ≤ 3*2^a := by
    clear hi
    induction a with
    | zero => decide
    | succ k ih =>
      by_cases hk : k = 0
      · subst k; decide
      rw [pow_succ]
      have hpos : 1 ≤ k := by omega
      specialize ih hpos
      nlinarith
  have h1 := Nat.lt_two_pow_self (n := a)
  have h2 : (csNumStages a + (a+1)) * (6 + 6*(a+2)) ≤ 108 * 2^a := by
    have hb := csNumStages_le a
    apply le_trans (Nat.mul_le_mul (show csNumStages a + (a+1) ≤ 3*(a+1) by omega)
      (show 6 + 6*(a+2) ≤ 12*(a+2) by omega))
    linarith
  apply (sparse_cost_bound _ _ _).trans
  omega

end
end RMCompactHE.Sizes
