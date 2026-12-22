import RMCompactHE.PaperSize

/-! Consequences of the finite degree theorems for the tables actually stored.
All logs are base two, n = 2^a. No upper bound on m in Proposition 6.3. -/
noncomputable section
namespace RMCompactHE

/-- Proposition 6.3 including its asymptotic conclusion. For fixed positive δ
the displayed cutoff is constant. C absorbs any constant in m = Ω(n). -/
theorem prop_maj_deg_lb_paper {a h r_rand D m C : ℕ} (hh : 2 ≤ h)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (w : Fin (2 * h - 1) → (Fin r_rand → F2) → Fin (2 ^ a))
    (hcorr : ∀ ct : Ct (2 ^ a) (2 ^ a), ValidCt δ S 1 ct →
      (1 / 2 : ℝ) < (FinDist.unifType (Fin r_rand → F2)).prob
        (fun ρ => majBool (fun t : Fin (2 * h - 1) => ctPhase S ct (w t ρ)) = 1)) :
    let F : BoolPoly (2 ^ a + 2 ^ a + r_rand) :=
      BoolPoly.ofEval (fun x =>
        let p := unpackRefVars x
        majBool (fun t : Fin (2 * h - 1) => ctPhase S p.1 (w t p.2)))
    (a : ℝ) - Real.logb 2 (1 / δ) - 1 ≤ (F.algDeg : ℝ) ∧
    (1 ≤ C → C ≤ a → 16 ≤ a → 2 * (Real.logb 2 (1 / δ) + 1) ≤ a →
      2 ^ a ≤ C * m → F.algDeg ≤ D →
      (a : ℝ) ^ 2 ≤ 9 * Real.logb 2 (rmDim D m : ℝ)) := by
  have hf := prop_maj_deg_lb hh hδ0 hδ1 S w hcorr
  refine ⟨hf, ?_⟩
  intro hc hca ha hd hm hD
  exact prop_maj_table_bound ha hc hca hm hd (hf.trans (Nat.cast_le.mpr hD))

open Filter

/-- The threshold is uniform in both the table width and the degree. -/
theorem prop_maj_table_eventually (δ : ℝ) (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ a : ℕ in atTop, ∀ (m D : ℕ), 2^a ≤ C*m →
      (a : ℝ) - Real.logb 2 (1 / δ) - 1 ≤ D →
      (a : ℝ)^2 ≤ 9 * Real.logb 2 (rmDim D m : ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * (Real.logb 2 (1 / δ) + 1))
  filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop C, eventually_ge_atTop k]
    with a ha hca hka
  intro m D hm hD
  exact prop_maj_table_bound ha hC hca hm (hk.le.trans (Nat.cast_le.mpr hka)) hD

/-- The two physical one-hot widths have sum between 2√n and √(5n).
Use squares to state the bounds exactly, also when a is odd. -/
theorem two_block_index_width (a : ℕ) :
    4 * 2^a ≤ (twoBlockN1 a + twoBlockN2 a)^2 ∧
    (twoBlockN1 a + twoBlockN2 a)^2 ≤ 5 * 2^a := by
  have h := (prop_two_block a).1
  have he : twoBlockN1 a = twoBlockN2 a ∨ twoBlockN1 a = 2 * twoBlockN2 a := by
    unfold twoBlockN1 twoBlockN2
    rcases (show (a+1)/2 = a/2 ∨ (a+1)/2 = a/2+1 by omega) with h' | h'
    · exact Or.inl (by rw [h'])
    · exact Or.inr (by rw [h', pow_succ'])
  rw [← h]
  rcases he with he | he <;> rw [he] <;> constructor <;> nlinarith

/-- For fixed selector count ℓ ≥ 1 and payload size from n to 4n this
is m = Θ(n^(3/2)). The statement covers refresh, XOR and NAND. -/
theorem two_block_internal_vars (a ℓ b : ℕ) (hl : 1 ≤ ℓ) (hb : b ≤ 4 * 2^a) :
    let m := b + twoBlockRandLen ℓ a
    (2^a)^3 ≤ m^2 ∧ m^2 ≤ 5 * (ℓ+4)^2 * (2^a)^3 := by
  let n := 2 ^ a
  let z := twoBlockN1 a + twoBlockN2 a
  have hz : 1 ≤ z := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans
    (Nat.le_add_right (twoBlockN1 a) (twoBlockN2 a))
  have hw : n ≤ z^2 ∧ z^2 ≤ 5*n := by
    obtain ⟨h1,h2⟩ := two_block_index_width a
    exact ⟨(by omega : 2^a ≤ 4*2^a).trans h1,h2⟩
  change n^3 ≤ (b + ℓ*n*z)^2 ∧ (b + ℓ*n*z)^2 ≤ 5 * (ℓ+4)^2 * n^3
  have h1 : n*z ≤ b + ℓ*n*z := by
    have := Nat.mul_le_mul_right (n*z) hl
    rw [mul_assoc]; omega
  have h2 : b + ℓ*n*z ≤ (ℓ+4)*n*z := by
    have hb' : b ≤ 4*n*z := hb.trans (by simpa using Nat.mul_le_mul_left (4*n) hz)
    rw [add_mul, add_mul]; omega
  constructor
  · calc
      n^3 = n^2*n := by ring
      _ ≤ n^2*z^2 := Nat.mul_le_mul_left _ hw.1
      _ = (n*z)^2 := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left h1 2
  · calc
      _ ≤ ((ℓ+4)*n*z)^2 := Nat.pow_le_pow_left h2 2
      _ = ((ℓ+4)*n)^2*z^2 := mul_pow _ _ _
      _ ≤ ((ℓ+4)*n)^2*(5*n) := Nat.mul_le_mul_left _ hw.2
      _ = _ := by ring

/-- Proposition 6.4, general size clause. With fixed h₁,h₂ and ℓ the
cutoffs below are constants. b is the non-selector width. One may take
b = n₀+n with n₀ ≤ n^C for any C, or b = 2n or 4n at internal levels. -/
theorem prop_two_block_size {a ℓ b C d₀ h₁ h₂ : ℕ}
    (ha : 32 ≤ a) (hl : ℓ ≤ a)
    (hb : 2^a ≤ b) (hu : b ≤ (2^a)^C + 4*2^a)
    (hd : d₀ = 4 ∨ d₀ = 8)
    (hcut : max (3*h₁) (6*h₂) ≤ 2 * prmHMask a) :
    let m := b + twoBlockRandLen ℓ a
    let D := prmHMask a * dStarTwoBCalib d₀ h₁ h₂ (prmHMask a)
    Real.logb 2 a ≤ (D : ℝ) ∧ (D : ℝ) ≤ 64 * Real.logb 2 a ∧
    (a : ℝ) * Real.logb 2 a ≤ 3 * Real.logb 2 (rmDim D m : ℝ) ∧
    Real.logb 2 (rmDim D m : ℝ) ≤ 64 * (C + 6 : ℝ) * a * Real.logb 2 a := by
  let n := 2 ^ a
  have hn : 8 ≤ n := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
  have hln : ℓ ≤ n := hl.trans Nat.lt_two_pow_self.le
  have hz : twoBlockN1 a + twoBlockN2 a ≤ 2*n := by
    have h1 : twoBlockN1 a ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : twoBlockN2 a ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [n]; omega
  have hwidth : b + twoBlockRandLen ℓ a ≤ n^(C+5) := by
    change b + ℓ*n*(twoBlockN1 a + twoBlockN2 a) ≤ _
    have hr := Nat.mul_le_mul (Nat.mul_le_mul_right n hln) hz
    have h1 : 1 ≤ n^C := Nat.one_le_pow _ _ (by omega)
    have h3 : n ≤ n^3 := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 3)
    have h8 : 8 ≤ n^2 := hn.trans (by nlinarith)
    have hm : 4*n + n*n*(2*n) ≤ 7*n^3 := by nlinarith
    have h5 : 1 + 7*n^3 ≤ n^5 := by
      have := Nat.mul_le_mul_left (n^3) h8
      nlinarith
    have hub : b ≤ n^C + 4*n := hu
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (n^C) h5, Nat.mul_le_mul_right (n^3) h1]
  have hal : a ≤ prmLSum a := by
    unfold prmLSum
    have : 4*a ≤ a^3 := by nlinarith [Nat.mul_le_mul_left a (show 4 ≤ a^2 by nlinarith)]
    omega
  have hmask : Nat.clog 2 a ≤ prmHMask a :=
    (Nat.clog_mono_right 2 hal).trans (Nat.le_add_right _ 3)
  have hh : 1 ≤ prmHMask a := by unfold prmHMask; omega
  have he : dStarTwoBCalib d₀ h₁ h₂ (prmHMask a) = d₀ := by
    unfold dStarTwoBCalib
    have hdiv : (max (3*h₁) (6*h₂) + (2*prmHMask a-1)) / (2*prmHMask a) < 2 := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      omega
    omega
  dsimp only
  rw [he]
  have hdeg : Nat.clog 2 a ≤ prmHMask a * d₀ ∧
      prmHMask a * d₀ ≤ 32 * Nat.clog 2 a := by
    have := prmHMask_le_four_clog (a := a) (by omega)
    rcases hd with rfl | rfl <;> constructor <;> omega
  have hbase := two_block_width (K := C+5) ha
    (hb.trans (Nat.le_add_right b (twoBlockRandLen ℓ a))) hwidth hdeg.1 hdeg.2
  simpa only [Nat.cast_add, Nat.cast_ofNat, show (C : ℝ)+5+1 = (C : ℝ)+6 by ring] using hbase

/-- Simultaneous bounds for the four actual table shapes, with arbitrary
fixed majority exponents. The threshold is independent of n₀, m and C. -/
theorem prop_two_block_tables (r r' d₀ : ℕ) (hd : d₀ = 4 ∨ d₀ = 8) :
    ∀ᶠ a : ℕ in atTop, ∀ (C n₀ m : ℕ), n₀ ≤ (2^a)^C →
      let cfg := twoBlockEncodingConfig (a := a) (r := r) (r' := r') n₀ d₀ hd
      IsCfgTableVarCount cfg m →
      let D := cfg.h_mask * cfg.dStar
      Real.logb 2 a ≤ (D : ℝ) ∧ (D : ℝ) ≤ 64 * Real.logb 2 a ∧
      (a : ℝ) * Real.logb 2 a ≤ 3 * Real.logb 2 (rmDim D m : ℝ) ∧
      Real.logb 2 (rmDim D m : ℝ) ≤ 64 * (C + 6 : ℝ) * a * Real.logb 2 a := by
  let h₁ := 2^(r-1)
  let h₂ := 2^(r'-1)
  let M := max (3*h₁) (6*h₂)
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop (2^r),
    eventually_ge_atTop (2^r'), eventually_ge_atTop (2^M)] with a ha hr hr' hM
  have hal : a ≤ prmLSum a := by
    unfold prmLSum
    have : 4*a ≤ a^3 := by nlinarith [Nat.mul_le_mul_left a (show 4 ≤ a^2 by nlinarith)]
    omega
  have hmask : Nat.clog 2 a ≤ prmHMask a :=
    (Nat.clog_mono_right 2 hal).trans (Nat.le_add_right _ 3)
  have ht := (Nat.clog_mono_right 2 hM).trans hmask
  rw [Nat.clog_pow _ _ (by decide)] at ht
  have hcut : max (3*h₁) (6*h₂) ≤ 2 * prmHMask a := ht.trans (by omega)
  intro C n₀ m hn₀ cfg hm
  have hn : 1 ≤ (2 : ℕ)^a := Nat.one_le_pow _ _ (by decide)
  unfold IsCfgTableVarCount at hm
  dsimp only at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact prop_two_block_size (b := n₀+2^a) (C := C) (ℓ := 2^r-1) ha
      (by omega) (by omega) (by omega) hd hcut
  · exact prop_two_block_size (b := 2^a+2^a) (C := C) (ℓ := 2^r-1) ha
      (by omega) (by omega) (by omega) hd hcut
  · exact prop_two_block_size (b := (2^a+2^a)+(2^a+2^a)) (C := C) (ℓ := 2^r-1) ha
      (by omega) (by omega) (by omega) hd hcut
  · exact prop_two_block_size (b := (2^a+2^a)+(2^a+2^a)) (C := C) (ℓ := 2^r'-1) ha
      (by omega) (by omega) (by omega) hd hcut

end RMCompactHE
