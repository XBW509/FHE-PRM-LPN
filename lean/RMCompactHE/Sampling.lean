import RMCompactHE.Security
import RMCompactHE.Sizes
import RMCompactHE.PaperAlgorithm

/-! # Algorithm 1 and the dyadic witness of Corollary 7.6(a)
Sampling a bit tests whether an entire uniform word is zero. All products
below use independent words. The length decoder handles both ciphertext types.
-/

namespace RMCompactHE
noncomputable section
open scoped Classical

def dyadicExponent (l : ℕ) := max 5 (Nat.clog 2 l)
def dyadicDim (l : ℕ) := 4 ^ dyadicExponent l

lemma dyadicDim_pos (l : ℕ) : 1 ≤ dyadicDim l := Nat.one_le_pow _ _ (by decide)

theorem dyadicDim_bounds (l : ℕ) :
    2 ^ aPartA l < dyadicDim l ∧ l^2 ≤ dyadicDim l ∧ dyadicDim l ≤ max 1024 (4*l^2) := by
  let k := dyadicExponent l
  have hk : 5 ≤ k := le_max_left _ _
  have hl : l ≤ 2^k := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have ha : aPartA l ≤ 2*k - 1 := by
    unfold aPartA
    apply max_le (by omega)
    split
    · omega
    next h =>
      have hl4 : 4 ≤ l := by omega
      have hlog : Real.logb 2 l ≤ k := by
        apply logb_two_le_of_le_rpow (by positivity)
        rw [Real.rpow_natCast]; exact_mod_cast hl
      have hk' : k ≤ 2^(k-1) := by
        have := Nat.lt_two_pow_self (n := k-1)
        omega
      have h1 : (1:ℝ) ≤ Real.logb 2 l := by
        apply le_logb_two_of_rpow_le
        rw [Real.rpow_one]; exact_mod_cast (show 2 ≤ l by omega)
      apply Nat.ceil_le.mpr
      apply logb_two_le_of_le_rpow (by positivity)
      rw [Real.rpow_natCast, show 2*k-1 = k+(k-1) by omega, pow_add]
      exact mul_le_mul (by exact_mod_cast hl) (hlog.trans (by exact_mod_cast hk'))
        (by linarith) (by positivity)
  have hd : dyadicDim l = (2^k)^2 := by
    change 4^k = (2^k)^2
    rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl
  rw [hd]
  refine ⟨?_, Nat.pow_le_pow_left hl _, ?_⟩
  · rw [← pow_mul]; apply Nat.pow_lt_pow_right (by decide); omega
  by_cases h : k = 5
  · rw [h]; omega
  have hlt : 2^(k-1) < l := by
    by_contra! hn
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
    unfold k dyadicExponent at *; omega
  have : 2^k ≤ 2*l := by
    calc 2^k = 2^(k-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by omega
  exact (Nat.pow_le_pow_left this 2).trans (by rw [mul_pow]; exact le_max_right _ _)

theorem dyadicDimensionBounds : PartADimensionBounds dyadicDim := by
  constructor
  · intro l
    have h : 4^5 ≤ dyadicDim l := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    omega
  · intro l hl
    obtain ⟨_, hlo, hhi⟩ := dyadicDim_bounds l
    exact ⟨hlo, hhi.trans (max_le (by nlinarith) le_rfl)⟩

/-- Full conditional security, sizes, and correctness with the paper's sampler. -/
theorem cor_fhe_cpa_part_a_dyadic (M : CompModel)
    (hl : SubexpLowNoiseLPNAssumption M) (hp : QuasiPolyPRMLPNAssumption M)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartAConclusion dyadicDim dyadicDim_pos M d₀ hd₀ :=
  cor_fhe_cpa_part_a_of_bounds dyadicDimensionBounds dyadicDim_pos M hl hp d₀ hd₀

theorem cor_fhe_cpa_part_a_dyadic_error (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartACircuitError dyadicDim dyadicDim_pos d₀ hd₀ :=
  cor_fhe_cpa_part_a_error_of_bounds dyadicDimensionBounds dyadicDim_pos d₀ hd₀

lemma freshNoiseRate_dyadic (l : ℕ) :
    freshNoiseRate (dyadicDim l) = ((2:ℝ)^(dyadicExponent l + 2))⁻¹ := by
  unfold freshNoiseRate dyadicDim
  rw [Nat.cast_pow, show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num, ← pow_mul, Nat.mul_comm,
    pow_mul, Real.sqrt_sq (by positivity), pow_add]
  ring

/-- One independent word of k+2 fair bits per noise coordinate. -/
def sampleNoiseBit (l : ℕ) : FinDist F2 :=
  (FinDist.unifType (Fin (dyadicExponent l + 2) → F2)).map
    (fun w => if w = 0 then 1 else 0)

theorem sampleNoiseBit_law (l : ℕ) :
    sampleNoiseBit l = FinDist.ber (freshNoiseRate (dyadicDim l))
      (freshNoiseRate_nonneg _) (freshNoiseRate_le_one (dyadicDim_pos l)) := by
  let d := FinDist.unifType (Fin (dyadicExponent l + 2) → F2)
  have h : d.prob (· = 0) = freshNoiseRate (dyadicDim l) := by
    rw [freshNoiseRate_dyadic, FinDist.prob_eq_pmf]
    simp [d, FinDist.pmf_unifType, F2, ZMod.card]
  ext b
  rw [← FinDist.prob_eq_pmf, sampleNoiseBit, FinDist.prob_map]
  rcases f2_eq_zero_or_one b with rfl | rfl
  · rw [FinDist.pmf_ber_zero, ← h, ← FinDist.prob_compl]
    simp [d]
  · rw [FinDist.pmf_ber_one, ← h]
    simp [d]

def sampleNoiseVec (l n : ℕ) := FinDist.piFintype (fun _ : Fin n => sampleNoiseBit l)

def sampleNoiseMat (l n : ℕ) : FinDist (Matrix (Fin (dyadicDim l)) (Fin n) F2) :=
  (FinDist.piFintype (fun _ : Fin (dyadicDim l) × Fin n => sampleNoiseBit l)).map
    (fun f i j => f (i, j))

theorem dyadic_pk_law (l n : ℕ) :
    ((sampleNoiseMat l n).bind fun s =>
      (FinDist.unifType (Matrix (Fin (dyadicDim l)) (Fin (dyadicDim l)) F2)).bind fun A =>
      (sampleNoiseMat l n).map fun e => ((A, A * s + e), s)) =
    pkKeyGenDist (dyadicDim l) n (dyadicDim_pos l) := by
  simp only [sampleNoiseMat, sampleNoiseBit_law, pkKeyGenDist, FinDist.berMat]

theorem dyadic_enc_law (l n : ℕ) (pk : PubKey (dyadicDim l) n) (b : F2) :
    ((sampleNoiseVec l (dyadicDim l)).bind fun ξ =>
      (sampleNoiseVec l (dyadicDim l)).bind fun u =>
      (sampleNoiseVec l n).map fun v =>
        (pk.1.transpose.mulVec ξ + u, fun j => (pk.2.transpose.mulVec ξ) j + v j + b)) =
    encDist (dyadicDim_pos l) pk b := by
  simp only [sampleNoiseVec, sampleNoiseBit_law, encDist, FinDist.berVec]

/-- The untagged pair has length m+n. Compare this length to the two expected lengths. -/
def decByLength {n₀ n m : ℕ} (sk : FullSecKey n₀ n) (ct : Ct m n) : Option F2 :=
  if h : m+n = n₀+n then some (decWithKey sk.1 ((Nat.add_right_cancel h) ▸ ct))
  else if h : m+n = n+n then some (decWithKey sk.2 ((Nat.add_right_cancel h) ▸ ct))
  else none

theorem decByLength_correct {n₀ n : ℕ} (hn : n < n₀) (sk : FullSecKey n₀ n) :
    (∀ ct : Ct n₀ n, decByLength sk ct = some (decWithKey sk.1 ct)) ∧
    (∀ ct : Ct n n, decByLength sk ct = some (decWithKey sk.2 ct)) := by
  constructor <;> intro ct <;> simp [decByLength, Nat.ne_of_lt hn]

theorem dyadic_dec (l : ℕ) (sk : FullSecKey (dyadicDim l) (2 ^ aPartA l)) :
    (∀ ct : Ct (dyadicDim l) (2 ^ aPartA l), decByLength sk ct = some (decWithKey sk.1 ct)) ∧
    (∀ ct : Ct (2 ^ aPartA l) (2 ^ aPartA l), decByLength sk ct = some (decWithKey sk.2 ct)) :=
  decByLength_correct (dyadicDim_bounds l).1 sk

/-- Worst-case random bits for the two noise matrices plus A in public-key
generation, and for the three independent vectors in one encryption. -/
theorem dyadic_coin_bounds (l : ℕ) (hl : 256 ≤ l) :
    let N := dyadicDim l
    let n := 2 ^ aPartA l
    let w := dyadicExponent l + 2
    w ≤ Nat.clog 2 l + 2 ∧
    2*N*n*w + N*N ≤ 48*l^4*(Nat.clog 2 l + 2) ∧
    (2*N+n)*w ≤ 12*l^2*(Nat.clog 2 l + 2) := by
  have hc : 5 ≤ Nat.clog 2 l := by
    by_contra! h
    have := (Nat.le_pow_clog (by decide : 1 < 2) l).trans
      (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 l ≤ 4 by omega))
    omega
  have hN := (dyadicDimensionBounds.quad l hl).2
  have hn := (dyadicDim_bounds l).1.le.trans hN
  simp only [dyadicExponent, max_eq_right hc]
  refine ⟨le_rfl, ?_, ?_⟩
  · have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN) hn
    have h₂ := Nat.mul_le_mul hN hN
    have h₃ := Nat.mul_le_mul_right (Nat.clog 2 l + 2) h₁
    nlinarith [Nat.zero_le (l^4 * (Nat.clog 2 l))]
  · exact (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hN) hn)).trans_eq
      (by ring)


open scoped BigOperators
open Finset Filter

/-! ### 3. Corollary 7.6(a) Untagged Algorithm 1 & Table 1 Key Sizes (`Security.lean`, `security.tex:124`) -/

/-- **Corollary 7.6(a) Full Paper Bundle** (`security.tex:124, 134-136`, `intro.tex:79, 122` Table 1):
Extends `cor_fhe_cpa_part_a_theta` for every `N : ℕ → ℕ` with `∀ l, 2 ^ aPartA l < N l` and
`N = Θ(λ²)` with:
1. `PartAConclusionAt` and `PartACircuitErrorAt` (`(5|C| + 1) · 2^{-Ω(λ)}` circuit error);
2. Untagged Algorithm 1 `paperDec` fresh (`paperEnc`) and evaluated (`packPaperCt`) correctness;
3. Actual `BitEncoding.bitLen` polynomial client sizes (`|pk|, |sk| = O(λ⁴)`, `|ct₀| = O(λ²)`);
4. Table 1 exact `L = 0` (`|evk| = |K_in|`) vs `L ≥ 1` (`L · 2^{Θ(log² λ)}` binary and
   `L · 2^{Θ(log λ loglog λ)}` two-block) evaluation-key bit-length bounds. -/
theorem cor_fhe_cpa_part_a_paper {N : ℕ → ℕ}
    (hgt : ∀ l, 2 ^ aPartA l < N l)
    (htheta : Asymptotics.IsTheta Filter.atTop (fun l => (N l : ℝ)) (fun l => (l : ℝ) ^ 2))
    (𝓜 : CompModel) (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜) :
    let hpos : ∀ l, 1 ≤ N l := fun l =>
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hgt l))
    ∃ (T U C_cl : ℕ) (r : ℝ), 0 < r ∧ ∀ d₀ (hd₀ : d₀ = 4 ∨ d₀ = 8),
      let cfgBin (lam : ℕ) := binCorCfgFamily (aPartA lam) (N lam)
      let cfgTwoB (lam : ℕ) := twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam)
      let schemeBin := mkLeveledHEScheme aPartA N hpos cfgBin
      let schemeTwoB := mkLeveledHEScheme aPartA N hpos cfgTwoB
      PartAConclusionAt N hpos 𝓜 d₀ hd₀ T U (fun l => r * l) ∧
      PartACircuitErrorAt N hpos d₀ hd₀ T (fun l => r * l) ∧
      -- Untagged Algorithm 1 `paperDec` fresh & evaluated correctness:
      (∀ (lam : ℕ) (pk : PubKey (N lam) (2 ^ aPartA lam))
          (sk : FullSecKey (N lam) (2 ^ aPartA lam)) (b₀ : F2),
        (paperEnc (hgt lam) pk b₀).prob (fun w => paperDec sk w ≠ some b₀) =
          (encDist (hpos lam) pk b₀).prob (fun c => decWithKey sk.1 c ≠ b₀)) ∧
      (∀ lam ≥ T, ∀ (L μ : ℕ) (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2),
        ((paperKeyGen (hgt lam) (cfgBin lam) L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => encDist (hpos lam) pk (b i)).bind fun cts =>
            (leveledEval (cfgBin lam) evk C cts).map fun ctC => (sk, packPaperCt ctC)).prob
          (fun p => paperDec p.1 p.2 ≠ some (C.eval b)) ≤
          ((5 * C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 4096)) ∧
        ((paperKeyGen (hgt lam) (cfgTwoB lam) L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => encDist (hpos lam) pk (b i)).bind fun cts =>
            (leveledEval (cfgTwoB lam) evk C cts).map fun ctC => (sk, packPaperCt ctC)).prob
          (fun p => paperDec p.1 p.2 ≠ some (C.eval b)) ≤
          ((5 * C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 4096))) ∧
      -- Actual `BitEncoding.bitLen` polynomial bounds on `PK`, `CT0`, and `FullSecKey`:
      (∀ (lam L : ℕ), 1 ≤ lam →
        (schemeBin.bitPK lam L).bitLen ≤ C_cl * lam ^ 4 ∧
        (schemeTwoB.bitPK lam L).bitLen ≤ C_cl * lam ^ 4 ∧
        (schemeBin.bitCT0 lam L).bitLen ≤ C_cl * lam ^ 2 ∧
        (schemeTwoB.bitCT0 lam L).bitLen ≤ C_cl * lam ^ 2 ∧
        (inferInstance : BitEncoding (FullSecKey (N lam) (2 ^ aPartA lam))).bitLen ≤
          C_cl * lam ^ 4) ∧
      -- Table 1 exact `L = 0` (`|evk| = |K_in|`) vs `L ≥ 1` (`L · 2^{Θ(...)}`) structure:
      (∀ lam : ℕ,
        (schemeBin.bitEVK lam 0).bitLen =
          2 * 2 ^ aPartA lam *
            rmDim ((cfgBin lam).h_mask * (cfgBin lam).dStar)
              (N lam + 2 ^ aPartA lam + (cfgBin lam).r_maj) ∧
        (schemeTwoB.bitEVK lam 0).bitLen =
          2 * 2 ^ aPartA lam *
            rmDim ((cfgTwoB lam).h_mask * (cfgTwoB lam).dStar)
              (N lam + 2 ^ aPartA lam + (cfgTwoB lam).r_maj)) ∧
      (∀ lam ≥ T, ∀ L : ℕ, 1 ≤ L →
        (L : ℝ) * (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2) ≤
          ((schemeBin.bitEVK lam L).bitLen : ℝ) ∧
        ((schemeBin.bitEVK lam L).bitLen : ℝ) ≤
          2 * (L : ℝ) * (2 : ℝ) ^ ((900 : ℝ) * (Real.logb 2 (lam : ℝ)) ^ 2)) ∧
      (∀ lam ≥ U, ∀ L : ℕ, 1 ≤ L →
        (L : ℝ) * (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) ≤
          ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ∧
        ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ≤
          2 * (L : ℝ) *
            (2 : ℝ) ^ ((3200 : ℝ) * (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))))) := by
  dsimp only
  let hpos : ∀ l, 1 ≤ N l := fun l =>
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hgt l))
  obtain ⟨T, U, r, hr, hA⟩ := cor_fhe_cpa_part_a_theta hgt htheta 𝓜 hLPN hPRM
  -- Polynomial upper bounds `N l ≤ K * l^2` eventually -> global `C_cl`:
  obtain ⟨C_hi, _, hChi⟩ := htheta.1.exists_pos
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp hChi.bound
  let K : ℕ := Nat.ceil C_hi + 1
  have hN_eventually : ∀ l ≥ max 256 l₀, N l ≤ K * l ^ 2 := by
    intro l hl
    have hx := hl₀ l ((le_max_right 256 l₀).trans hl)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hx
    have hK : C_hi ≤ (K : ℝ) := (Nat.le_ceil C_hi).trans (by dsimp [K]; push_cast; linarith)
    exact_mod_cast (hx.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))
  obtain ⟨C_N, hCN1, hCN⟩ := eventually_poly_to_all hN_eventually
  let C_cl : ℕ := 4 * C_N * C_N
  refine ⟨T, U, C_cl, r, hr, fun d₀ hd₀ => ?_⟩
  obtain ⟨hconcl, herr⟩ := hA d₀ hd₀
  refine ⟨hconcl, herr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam pk sk b₀
    exact paperDec_on_encryption (hgt lam) pk sk b₀
  · intro lam hlam L μ hμ C b
    obtain ⟨hb, ht⟩ := herr lam hlam L μ hμ C b
    rw [paperDec_on_evaluation (hgt lam) (binCorCfgFamily (aPartA lam) (N lam)) C b,
        paperDec_on_evaluation (hgt lam) (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam)) C b]
    exact ⟨hb, ht⟩
  · intro lam L hlam1
    have hN_le : N lam ≤ C_N * lam ^ 2 := hCN lam hlam1
    have hn_le : 2 ^ aPartA lam ≤ C_N * lam ^ 2 := (hgt lam).le.trans hN_le
    have hbasic := Sizes.basicSizes (N lam) (2 ^ aPartA lam)
    have h1 : N lam * (N lam + 2 ^ aPartA lam) ≤ C_cl * lam ^ 4 := by
      calc
        N lam * (N lam + 2 ^ aPartA lam)
          ≤ (C_N * lam ^ 2) * (C_N * lam ^ 2 + C_N * lam ^ 2) :=
            Nat.mul_le_mul hN_le (Nat.add_le_add hN_le hn_le)
        _ = 2 * C_N * C_N * lam ^ 4 := by ring
        _ ≤ C_cl * lam ^ 4 := Nat.mul_le_mul_right _ (by dsimp [C_cl]; nlinarith only [hCN1])
    have h2 : N lam + 2 ^ aPartA lam ≤ C_cl * lam ^ 2 := by
      calc
        N lam + 2 ^ aPartA lam ≤ C_N * lam ^ 2 + C_N * lam ^ 2 := Nat.add_le_add hN_le hn_le
        _ = (2 * C_N) * lam ^ 2 := by ring
        _ ≤ C_cl * lam ^ 2 := Nat.mul_le_mul_right _ (by dsimp [C_cl]; nlinarith only [hCN1])
    have h3 : N lam * 2 ^ aPartA lam + (2 ^ aPartA lam) ^ 2 ≤ C_cl * lam ^ 4 := by
      calc
        N lam * 2 ^ aPartA lam + (2 ^ aPartA lam) ^ 2
          ≤ (C_N * lam ^ 2) * (C_N * lam ^ 2) + (C_N * lam ^ 2) ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul hN_le hn_le) (Nat.pow_le_pow_left hn_le 2)
        _ = 2 * C_N * C_N * lam ^ 4 := by ring
        _ ≤ C_cl * lam ^ 4 := Nat.mul_le_mul_right _ (by dsimp [C_cl]; nlinarith only [hCN1])
    change (inferInstance : BitEncoding (PubKey (N lam) (2 ^ aPartA lam))).bitLen ≤ _ ∧
      (inferInstance : BitEncoding (PubKey (N lam) (2 ^ aPartA lam))).bitLen ≤ _ ∧
      (inferInstance : BitEncoding (Ct (N lam) (2 ^ aPartA lam))).bitLen ≤ _ ∧
      (inferInstance : BitEncoding (Ct (N lam) (2 ^ aPartA lam))).bitLen ≤ _ ∧ _
    rw [hbasic.1, hbasic.2.2.1, hbasic.2.1]
    exact ⟨h1, h1, h2, h2, h3⟩
  · intro lam
    have hk1 := (Sizes.actualKeys (aPartA lam) (N lam) 0 (binCorCfgFamily (aPartA lam) (N lam))).1
    have hk2 := (Sizes.actualKeys (aPartA lam) (N lam) 0
      (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))).1
    simp only [zero_mul, add_zero] at hk1 hk2
    exact ⟨hk1, hk2⟩
  · intro lam hlam L hL1
    have hb := hconcl.2.2.2.1 lam hlam L
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    refine ⟨?_, ?_⟩
    · calc
        (L : ℝ) * (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2)
          ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hL_r]) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ _ := hb.2.2.1
    · refine hb.2.2.2.1.trans (hb.2.2.2.2.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hL_r]) (Real.rpow_nonneg (by norm_num) _)
  · intro lam hlam L hL1
    have ht := hconcl.2.2.2.2.1 lam hlam L
    have hL_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    refine ⟨?_, ?_⟩
    · calc
        (L : ℝ) * (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ)))
          ≤ ((L : ℝ) + 1) *
              (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith only [hL_r]) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ _ := ht.2.2.1
    · refine ht.2.2.2.1.trans (ht.2.2.2.2.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [hL_r]) (Real.rpow_nonneg (by norm_num) _)


end
end RMCompactHE
