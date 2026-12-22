import RMCompactHE.Security

/-! # Table sizes for Propositions 6.3 and 6.4
The dimension parameter is n = 2^a. A fixed multiplicative constant in the
lower bound on m and an arbitrary fixed polynomial upper bound are allowed.
-/

namespace RMCompactHE
open Filter

/-- The calibrated binary samplers use a linear number of random bits, including
all 15 or 7 sampled indices. -/
theorem binary_seed_bounds {a : ℕ} (ha : 8 ≤ a) :
    15 * (kMajCalib a * a) ≤ 23 * 2 ^ a ∧
    7 * (kNandCalib a * a) ≤ 15 * 2 ^ a := by
  obtain ⟨⟨_, hm⟩, ⟨_, hn⟩⟩ := kMajCalib_kNandCalib_bounds ha
  have := Nat.lt_two_pow_self (n := a)
  omega

lemma rmDim_mono_degree {d D : ℕ} (hd : d ≤ D) (m : ℕ) :
    rmDim d m ≤ rmDim D m := by
  unfold rmDim
  split_ifs with h k
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => Nat.zero_le _
  · rw [← Nat.sum_range_choose m]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => Nat.zero_le _
  · omega
  · exact le_rfl

/-- Only d of the allowed degrees are needed for the lower bound. -/
theorem table_log_lower {a m c d D : ℕ} (ha : 16 ≤ a)
    (hc : c ≤ a) (hm : 2 ^ a ≤ c * m) (hd : 1 ≤ d) (hda : d ≤ a) (hD : d ≤ D) :
    (a : ℝ) * d / 2 ≤ Real.logb 2 (rmDim D m : ℝ) := by
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h => by
    subst c; simp at hm
  have hcd : c * d^2 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ hc0
    calc c * (c * d^2) = c^2 * d^2 := by ring
      _ ≤ a^2 * a^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hc _) (Nat.pow_le_pow_left hda _)
      _ = a^4 := by ring
      _ ≤ _ := (pow_four_le_two_pow ha).trans hm
  have hdm : d ≤ m :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans ((Nat.le_mul_of_pos_left _ hc0).trans hcd)
  have hl : 2^a * d^2 ≤ m^2 := by
    calc 2^a * d^2 ≤ c * m * d^2 := Nat.mul_le_mul_right _ hm
      _ = m * (c * d^2) := by ring
      _ ≤ m^2 := by rw [sq m]; exact Nat.mul_le_mul_left _ hcd
  have hs : (2 : ℝ)^a ≤ ((m : ℝ)/d)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity : 0 < (d:ℝ)^2)]
    exact_mod_cast hl
  have hr : ((2 : ℝ)^a)^d ≤ (rmDim D m : ℝ)^2 := by
    refine (pow_le_pow_left₀ (by positivity) hs d).trans ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((div_pow_le_rmDim hd hdm).trans (by exact_mod_cast rmDim_mono_degree hD m)) _
  have h := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at h
  unfold Real.logb
  rw [le_div_iff₀ log_two_pos_sec]
  push_cast at h
  nlinarith only [h]

/-- Proposition 6.3. With any fixed loss B in the degree and any m = Ω(2^a),
log₂ M is Ω(a²). Take B = log₂(1/δ) + 1 in `prop_maj_deg_lb`. -/
theorem prop_maj_table_growth (B : ℝ) (c : ℕ) (m D : ℕ → ℕ)
    (hm : ∀ᶠ (a : ℕ) in atTop, 2 ^ a ≤ c * m a)
    (hd : ∀ᶠ (a : ℕ) in atTop, (a : ℝ) - B ≤ D a) :
    ∀ᶠ (a : ℕ) in atTop, (a : ℝ)^2 / 6 ≤ Real.logb 2 (rmDim (D a) (m a) : ℝ) := by
  filter_upwards [hm, hd, eventually_ge_atTop 16, eventually_ge_atTop c,
    eventually_ge_atTop (Nat.ceil (2 * B))] with a hma hda ha hc hb
  have hb' : 2 * B ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  have h₁ : (↑(a / 2 : ℕ) : ℝ) * 2 ≤ a := by exact_mod_cast (show a / 2 * 2 ≤ a by omega)
  have h₂ : (a : ℝ) ≤ (↑(a / 2 : ℕ) : ℝ) * 3 := by exact_mod_cast (show a ≤ a / 2 * 3 by omega)
  have hD : a / 2 ≤ D a := by
    exact_mod_cast (show (↑(a / 2 : ℕ) : ℝ) ≤ D a by linarith)
  refine le_trans ?_ (table_log_lower ha hc hma (by omega) (by omega) hD)
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) a)]

/-- With fixed error tolerance the success hypothesis of Proposition 6.3
itself forces the asymptotic table-size lower bound. -/
theorem prop_maj_growth_of_success {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (c : ℕ) (m D : ℕ → ℕ) (hm : ∀ᶠ (a : ℕ) in atTop, 2 ^ a ≤ c * m a)
    (hs : ∀ᶠ (a : ℕ) in atTop, ∃ h r : ℕ, ∃ S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2,
      ∃ w : Fin (2 * h - 1) → (Fin r → F2) → Fin (2 ^ a),
        2 ≤ h ∧ (∀ ct : Ct (2 ^ a) (2 ^ a), ValidCt δ S 1 ct →
          (1 / 2 : ℝ) < (FinDist.unifType (Fin r → F2)).prob
            (fun ρ => majBool (fun t : Fin (2 * h - 1) => ctPhase S ct (w t ρ)) = 1)) ∧
        (BoolPoly.ofEval (fun x : Fin (2 ^ a + 2 ^ a + r) → F2 =>
          let p := unpackRefVars x
          majBool (fun t : Fin (2 * h - 1) => ctPhase S p.1 (w t p.2)))).algDeg ≤ D a) :
    ∀ᶠ (a : ℕ) in atTop, (a : ℝ)^2 / 6 ≤ Real.logb 2 (rmDim (D a) (m a) : ℝ) := by
  apply prop_maj_table_growth (Real.logb 2 (1 / δ) + 1) c m D hm
  filter_upwards [hs] with a ha
  obtain ⟨h, r, S, w, hh, hcorr, hD⟩ := ha
  rw [← sub_sub]
  exact (prop_maj_deg_lb hh hδ hδ' S w hcorr).trans (Nat.cast_le.mpr hD)

private lemma clog_compare {a : ℕ} (ha : 16 ≤ a) :
    1 ≤ Nat.clog 2 a ∧ Nat.clog 2 a ≤ a ∧ Nat.clog 2 a ≤ prmHMask a ∧
    Real.logb 2 a ≤ (Nat.clog 2 a : ℝ) ∧ (Nat.clog 2 a : ℝ) ≤ 2 * Real.logb 2 a := by
  have hc := Nat.le_pow_clog (by decide : 1 < 2) a
  have hpos : 1 ≤ Nat.clog 2 a := by
    by_contra! h
    rw [show Nat.clog 2 a = 0 by omega] at hc
    simp at hc; omega
  have hbase : a ≤ prmLSum a := by
    unfold prmLSum
    have h : 4 * a ≤ a^3 := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (by nlinarith)
    omega
  have hlo : 2^(Nat.clog 2 a - 1) ≤ a := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h.le
    omega
  have hl : ((Nat.clog 2 a - 1 : ℕ) : ℝ) ≤ Real.logb 2 a := by
    apply le_logb_two_of_rpow_le
    rw [Real.rpow_natCast]; exact_mod_cast hlo
  have h1 : (1 : ℝ) ≤ Real.logb 2 a := by
    apply le_logb_two_of_rpow_le
    rw [Real.rpow_one]; exact_mod_cast (by omega : 2 ≤ a)
  refine ⟨hpos, (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le,
    ?_, ?_, ?_⟩
  · unfold prmHMask
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    exact hbase.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · apply logb_two_le_of_le_rpow (by positivity)
    rw [Real.rpow_natCast]; exact_mod_cast hc
  · rw [Nat.cast_sub hpos, Nat.cast_one] at hl
    linarith

/-- Proposition 6.4 for arbitrary fixed majority thresholds, either base degree
and any polynomial table width. The two pairs of inequalities are explicit
Θ(log log n) and Θ(log n · log log n) bounds, respectively. -/
theorem prop_two_block_growth (d₀ h h' C : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) (m : ℕ → ℕ)
    (hm : ∀ᶠ (a : ℕ) in atTop, 2 ^ a ≤ m a ∧ m a ≤ (2 ^ a) ^ C) :
    ∀ᶠ (a : ℕ) in atTop,
      let D := prmHMask a * dStarTwoBCalib d₀ h h' (prmHMask a)
      Real.logb 2 a ≤ (D : ℝ) ∧ (D : ℝ) ≤ 64 * Real.logb 2 a ∧
      (a : ℝ) * Real.logb 2 a / 2 ≤ Real.logb 2 (rmDim D (m a) : ℝ) ∧
      Real.logb 2 (rmDim D (m a) : ℝ) ≤
        64 * (C + 1 : ℝ) * a * Real.logb 2 a := by
  filter_upwards [hm, eventually_ge_atTop 16, eventually_ge_atTop (2 ^ max (3*h) (6*h'))]
    with a hm ha hbig
  obtain ⟨hc, hca, hcm, hl, hu⟩ := clog_compare ha
  have ht : max (3*h) (6*h') ≤ prmHMask a :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp
      (hbig.trans (Nat.le_pow_clog (by decide) a))).trans hcm
  have heq : dStarTwoBCalib d₀ h h' (prmHMask a) = d₀ := by
    have hdiv : (max (3*h) (6*h') + (2 * prmHMask a - 1)) / (2 * prmHMask a) ≤ 1 := by
      rw [Nat.div_le_iff_le_mul (by omega)]; omega
    unfold dStarTwoBCalib
    rcases hd₀ with rfl | rfl <;> omega
  dsimp only
  rw [heq]
  let D := prmHMask a * d₀
  have hd : Nat.clog 2 a ≤ D :=
    hcm.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd' : D ≤ 32 * Nat.clog 2 a := by
    have := prmHMask_le_four_clog (show 8 ≤ a by omega)
    unfold D
    rcases hd₀ with rfl | rfl <;> omega
  have hu' : (D : ℝ) ≤ 64 * Real.logb 2 a := by
    have : (D : ℝ) ≤ 32 * (Nat.clog 2 a : ℝ) := by exact_mod_cast hd'
    linarith
  refine ⟨hl.trans (by exact_mod_cast hd), hu', ?_, ?_⟩
  · have hb := table_log_lower ha (show 1 ≤ a by omega) (by simpa using hm.1 : 2^a ≤ 1 * m a)
      hc hca hd
    exact le_trans (by gcongr) hb
  · have h1 : 1 ≤ m a := (Nat.one_le_pow _ _ (by decide)).trans hm.1
    have hb : rmDim D (m a) ≤ 2 ^ ((1 + a * C) * D) := by
      rw [pow_mul, pow_add, pow_one, pow_mul 2 a C]
      exact (rmDim_le_two_mul_pow D h1).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hm.2) _)
    have hlog : Real.logb 2 (rmDim D (m a) : ℝ) ≤ ((1 + a*C) * D : ℕ) := by
      apply logb_two_le_of_le_rpow (Nat.cast_pos.mpr (rmDim_pos _ _))
      rw [Real.rpow_natCast]
      exact_mod_cast hb
    refine hlog.trans ?_
    push_cast
    calc
      _ ≤ ((C:ℝ) + 1) * a * (64 * Real.logb 2 a) := by
        have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
        exact mul_le_mul (by nlinarith) hu' (by positivity) (by positivity)
      _ = _ := by ring


/-- Proposition 6.4. The squared width of each evaluated table lies between
constant multiples of n³. The offset b is n for refresh and 3n for XOR/NAND. -/
theorem two_block_evaluated_width {a b ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hb : b ≤ 3*2^a) :
    let n := 2^a
    let m := b + n + twoBlockRandLen ℓ a
    n^3 ≤ m^2 ∧ m^2 ≤ (4 + 3*ℓ)^2 * n^3 := by
  let u := twoBlockN1 a
  let v := twoBlockN2 a
  let n := 2^a
  have hu : u ≤ 2*v := by
    unfold u v twoBlockN1 twoBlockN2
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv : v ≤ u := Nat.pow_le_pow_right (by decide) (by omega)
  have hv1 : 1 ≤ v := Nat.one_le_pow _ _ (by decide)
  have huv : u*v = n := twoBlock_mul_eq a
  have hlo : n ≤ (u+v)^2 := by nlinarith
  have hhi : v^2 ≤ n := by nlinarith
  change n^3 ≤ (b+n+ℓ*n*(u+v))^2 ∧ (b+n+ℓ*n*(u+v))^2 ≤ (4+3*ℓ)^2*n^3
  constructor
  · calc
      _ = n^2*n := by ring
      _ ≤ n^2*(u+v)^2 := Nat.mul_le_mul_left _ hlo
      _ ≤ _ := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n hℓ)).trans
          (Nat.le_add_left _ _)) _
  · calc
      _ ≤ ((4+3*ℓ)*n*v)^2 := by
        apply Nat.pow_le_pow_left
        have h1 : b+n ≤ 4*n*v := by
          change b ≤ 3*n at hb
          exact (show b+n ≤ 4*n by omega).trans (Nat.le_mul_of_pos_right _ hv1)
        have h2 := Nat.mul_le_mul_left (ℓ*n) (show u+v ≤ 3*v by omega)
        linarith
      _ = (4+3*ℓ)^2*n^2*v^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hhi).trans_eq (by ring)

/-- The offset is n₀ for the entry table. Any polynomial in n suffices.
The same formula applies to the evaluated widths with offset n or 3n. -/
theorem prop_two_block_widths (d₀ h h' C ℓ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8)
    (b : ℕ → ℕ) (hb : ∀ᶠ a in atTop, b a ≤ (2^a)^C) :
    ∀ᶠ (a : ℕ) in atTop,
      let D := prmHMask a * dStarTwoBCalib d₀ h h' (prmHMask a)
      let m := b a + 2^a + twoBlockRandLen ℓ a
      Real.logb 2 a ≤ (D : ℝ) ∧ (D : ℝ) ≤ 64 * Real.logb 2 a ∧
      (a : ℝ) * Real.logb 2 a / 2 ≤ Real.logb 2 (rmDim D m : ℝ) ∧
      Real.logb 2 (rmDim D m : ℝ) ≤ 64 * (↑(C+5 : ℕ) + 1 : ℝ) * a * Real.logb 2 a := by
  apply prop_two_block_growth d₀ h h' (C+5) hd₀ (fun a => b a + 2^a + twoBlockRandLen ℓ a)
  filter_upwards [hb, eventually_ge_atTop ℓ, eventually_ge_atTop 2] with a hb ha ha2
  let n := 2^a
  have hn : 4 ≤ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha2
  have hu : twoBlockN1 a ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : twoBlockN2 a ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hℓ : ℓ ≤ n := ha.trans (Nat.lt_two_pow_self.le)
  have hr : twoBlockRandLen ℓ a ≤ 2*n^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right n hℓ) (Nat.add_le_add hu hv)).trans_eq (by ring)
  have hc : n^C ≤ n^(C+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n^3 ≤ n^(C+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have h4 : 4*n^(C+3) ≤ n^(C+5) := by
    rw [show C+5 = 2+(C+3) by omega, pow_add n 2 (C+3)]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  change n ≤ b a + n + twoBlockRandLen ℓ a ∧ b a + n + twoBlockRandLen ℓ a ≤ n^(C+5)
  change b a ≤ n^C at hb
  omega
end RMCompactHE
