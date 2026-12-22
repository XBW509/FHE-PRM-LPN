import RMCompactHE.Security

/-! Width bounds for the explicit key-switching tables of Propositions 6.3 and 6.4.
The parameter a is log₂ n. All cutoffs and constants are explicit. -/
noncomputable section
namespace RMCompactHE

private lemma rmDim_mono_degree_paper {d D m : ℕ} (hd : d ≤ D) :
    rmDim d m ≤ rmDim D m := by
  by_cases hm : D ≤ m
  · rw [rmDim_eq_sum_of_le (hd.trans hm), rmDim_eq_sum_of_le hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Nat.zero_le _)
  · unfold rmDim
    rw [if_neg hm]
    split_ifs with h
    · rw [← Nat.sum_range_choose m]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => Nat.zero_le _)
    · exact le_rfl

private lemma half_pow_paper {a : ℕ} (ha : 16 ≤ a) :
    2 ^ (a / 2) * a ^ 2 ≤ 2 ^ a := by
  have hs : (2 ^ (a / 2) * a ^ 2) ^ 2 ≤ (2 ^ a) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, pow_two (2 ^ a)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (pow_four_le_two_pow ha)
  exact (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hs

private lemma logDim_lower_paper {a d D m : ℕ} (hd : 1 ≤ d) (hdD : d ≤ D)
    (hm : 2 ^ (a / 2) * d ≤ m) :
    ((a / 2 : ℕ) : ℝ) * d ≤ Real.logb 2 (rmDim D m : ℝ) := by
  have hdm : d ≤ m := by
    have := Nat.mul_le_mul_right d (Nat.one_le_pow (a/2) 2 (by decide))
    omega
  have hbase : (2 : ℝ) ^ (a / 2) ≤ (m : ℝ) / d := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < d)).mpr
    exact_mod_cast hm
  apply le_logb_two_of_rpow_le
  rw [← Nat.cast_mul, Real.rpow_natCast, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hbase d).trans
    ((div_pow_le_rmDim hd hdm).trans (by exact_mod_cast rmDim_mono_degree_paper (m := m) hdD))

/-- Proposition 6.3, storage conclusion. Any constant multiplicative loss
in m = Ω(n) can be absorbed into a positive integer C. -/
theorem prop_maj_table_bound {a m D C : ℕ} {δ : ℝ}
    (ha : 16 ≤ a) (hc : 1 ≤ C) (hca : C ≤ a) (hm : 2 ^ a ≤ C * m)
    (hδ : 2 * (Real.logb 2 (1 / δ) + 1) ≤ a)
    (hdeg : (a : ℝ) - Real.logb 2 (1 / δ) - 1 ≤ D) :
    (a : ℝ) ^ 2 ≤ 9 * Real.logb 2 (rmDim D m : ℝ) := by
  have hf : 2 * (a / 2) ≤ a := by omega
  have hf' : (2 : ℝ) * ((a / 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast hf
  have hD : a / 2 ≤ D := by
    have h : ((a / 2 : ℕ) : ℝ) ≤ D := by linarith
    exact_mod_cast h
  have hw : 2 ^ (a / 2) * (a / 2) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < C)
    calc
      C * (2 ^ (a / 2) * (a / 2)) = 2 ^ (a / 2) * (C * (a / 2)) := by ring
      _ ≤ 2 ^ (a / 2) * a ^ 2 :=
        Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul hca (by omega))
      _ ≤ C * m := (half_pow_paper ha).trans hm
  have hb := logDim_lower_paper (a := a) (by omega : 1 ≤ a/2) hD hw
  have h3 : (a : ℝ) ≤ 3 * ((a / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show a ≤ 3 * (a / 2) by omega)
  nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ a) h3 2]

private lemma clog_bounds_paper {a : ℕ} (ha : 8 ≤ a) :
    Real.logb 2 a ≤ (Nat.clog 2 a : ℝ) ∧
    (Nat.clog 2 a : ℝ) ≤ 2 * Real.logb 2 a := by
  constructor
  · apply logb_two_le_of_le_rpow (by positivity)
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a
  · have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < a by omega)
    have h1 : ((Nat.clog 2 a - 1 : ℕ) : ℝ) ≤ Real.logb 2 a := by
      apply le_logb_two_of_rpow_le
      rw [Real.rpow_natCast]
      exact_mod_cast hp.le
    have h2 : (1 : ℝ) ≤ Real.logb 2 a := by
      apply le_logb_two_of_rpow_le
      rw [Real.rpow_one]
      exact_mod_cast (show 2 ≤ a by omega)
    have h3 : (Nat.clog 2 a : ℝ) ≤ ((Nat.clog 2 a - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show Nat.clog 2 a ≤ Nat.clog 2 a - 1 + 1 by omega)
    linarith

/-- The common width estimate for arbitrary polynomially many variables.
It applies to each table independently and the exponent K is arbitrary. -/
theorem two_block_width {a m D K : ℕ} (ha : 32 ≤ a)
    (hm : 2 ^ a ≤ m) (hM : m ≤ (2 ^ a) ^ K)
    (hd : Nat.clog 2 a ≤ D) (hu : D ≤ 32 * Nat.clog 2 a) :
    Real.logb 2 a ≤ (D : ℝ) ∧ (D : ℝ) ≤ 64 * Real.logb 2 a ∧
    (a : ℝ) * Real.logb 2 a ≤ 3 * Real.logb 2 (rmDim D m : ℝ) ∧
    Real.logb 2 (rmDim D m : ℝ) ≤ 64 * (K + 1 : ℝ) * a * Real.logb 2 a := by
  obtain ⟨hl,hh⟩ := clog_bounds_paper (a := a) (by omega)
  have hdl := hl.trans (Nat.cast_le.mpr hd)
  have hdu : (D : ℝ) ≤ 64 * Real.logb 2 a := by
    have : (D : ℝ) ≤ 32 * (Nat.clog 2 a : ℝ) := by exact_mod_cast hu
    linarith
  have h1 : 1 ≤ D := by
    have hpos := Nat.le_pow_clog (by decide : 1 < 2) a
    by_contra! h
    rw [show Nat.clog 2 a = 0 by omega, pow_zero] at hpos
    omega
  have hca : Nat.clog 2 a ≤ a :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hsmall : D ≤ a ^ 2 := by nlinarith
  have hprod := (Nat.mul_le_mul_left (2 ^ (a / 2)) hsmall).trans
    ((half_pow_paper (a := a) (by omega)).trans hm)
  have hlow := logDim_lower_paper (a := a) h1 le_rfl hprod
  refine ⟨hdl,hdu,?_,?_⟩
  · have h3 : (a : ℝ) ≤ 3 * ((a / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show a ≤ 3 * (a / 2) by omega)
    nlinarith [mul_le_mul_of_nonneg_left hdl (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg D)]
  · have hbase : 2 * m ≤ 2 ^ ((K+1)*a) := by
      calc
        2 * m ≤ 2 ^ a * (2 ^ a) ^ K :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
            (show 1 ≤ a by omega) |>.trans' (by simp)) hM
        _ = 2 ^ ((K+1)*a) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hm1 := (Nat.one_le_pow a 2 (by decide)).trans hm
    have hdim : 0 < rmDim D m := by
      have : D ≤ m := (by
        have := Nat.mul_le_mul_right D (Nat.one_le_pow (a/2) 2 (by decide))
        omega)
      have := div_pow_le_rmDim h1 this
      have : (0 : ℝ) < rmDim D m := lt_of_lt_of_le (by positivity) this
      exact_mod_cast this
    have hpow := (rmDim_le_two_mul_pow D hm1).trans (Nat.pow_le_pow_left hbase D)
    rw [← pow_mul] at hpow
    have hlog : Real.logb 2 (rmDim D m : ℝ) ≤ (((K+1)*a*D : ℕ) : ℝ) := by
      apply logb_two_le_of_le_rpow (by positivity)
      rw [Real.rpow_natCast]
      exact_mod_cast hpow
    push_cast at hlog
    nlinarith [mul_le_mul_of_nonneg_left hdu (show 0 ≤ ((K : ℝ)+1)*a by positivity)]

end RMCompactHE
