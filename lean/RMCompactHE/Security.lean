import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import RMCompactHE.IndCpa

/-!
# Section 7.2–7.3 & Section 1.1: Asymptotic Parameter Regimes and Headline Theorems

This file completes the formalization of Section 7 and Section 1.1 of the paper:
- Concrete `𝔽_{2^a}` (`GaloisField 2 a`) Vandermonde instantiation and the calibrated configuration
  families for `SchemeLevel`, `SchemeLevelTwoB`, `SchemeLHE`, `SchemeFHE`, and `SchemeBoot` at
  `(h_maj, h', δ_mid, δ_inv) = (8, 4, 3/16, 15/64)`;
- Concrete noise bounds `p < 0.1108`, `p_ref < 0.1225`, `p_xor < 0.1341`, `p_nand < 0.1642` for all
  `a ≥ 8`, and the universal two-block closure bound `ε_univ ≤ 2^{-0.014 n}` for all `a ≥ 9`;
- **Corollary 7.6 (`cor_fhe_cpa`, `cor:fhe-cpa`)**:
  - Part (a): Polynomial dimension (`a = max(8, ⌈log₂(λ log₂ λ)⌉)`, `n₀ = Θ(λ²)`) satisfying
    `RelaxedLeveledHESpec` with `Θ(λ log λ)`-bit evaluated ciphertexts, `2^{-Ω(λ)}` decryption
    error, and `2^{Θ(log² λ)}` / `2^{Θ(log λ log log λ)}` evaluation time;
  - Part (b)(i): Sub-polynomial binary index encoding (`a = max(8, ⌈c₁ √(log₂ λ)⌉)`, `n₀ = n²`)
    satisfying `LeveledHESpec` (and `LinearLeveledHESpec` for `SchemeLHE`) with
    `2^{Θ(√(log λ))} = λ^{o(1)}` ciphertexts, plus `MultiHopFHESpec` and adaptive multi-hop
    correctness for `SchemeFHE` and `SchemeBoot`;
  - Part (b)(ii): Sub-polynomial two-block index encoding (`a = max(9, ⌈c₂ log₂ λ / log₂ log₂ λ⌉)`,
    `d*_{2blk} = 8`, `n₀ = n²`) satisfying `LeveledHESpec` (and `LinearLeveledHESpec`) with
    `2^{Θ(log λ / log log λ)} = λ^{o(1)}` ciphertexts, plus `MultiHopFHESpec` and adaptive
    multi-hop correctness for two-block `SchemeFHE` and `SchemeBoot`. The explicit entry rate
    is proved in `cor_fhe_cpa_part_b2_entry` and `cor_fhe_cpa_part_b2_entry_bigO`;
- **Informal Theorem 3 (`ithm_lhe`, `ithm:lhe`)** and **Informal Theorem 4 (`ithm_fhe`, `ithm:fhe`)**.
-/

namespace RMCompactHE

/-! ## Concrete `𝔽_{2^a}` Field Instantiation and Calibrated Configurations -/

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Finite-type instance on `GaloisField 2 a`. -/
noncomputable instance gfTwoFintype (a : ℕ) : Fintype (GaloisField 2 a) :=
  Fintype.ofFinite (GaloisField 2 a)

/-- Bijection `θ : Fin (2^a) ≃ 𝔽_{2^a}` for `a ≥ 1`. -/
def gfTheta (a : ℕ) (ha : 1 ≤ a) : Fin (2 ^ a) ≃ GaloisField 2 a :=
  (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 a (by omega))).symm

/-- Additive `𝔽₂`-vector-space isomorphism `φ : 𝔽_{2^a} ≃+ 𝔽₂^a` for `a ≥ 1`. -/
def gfPhi (a : ℕ) (ha : 1 ≤ a) : GaloisField 2 a ≃+ (Fin a → F2) :=
  (LinearEquiv.ofFinrankEq (GaloisField 2 a) (Fin a → F2) (by
    rw [GaloisField.finrank 2 (by omega : a ≠ 0), Module.finrank_fin_fun])).toAddEquiv

/-- Standard coordinate bijection `Fin (2^a) ≃ (Fin a → 𝔽₂)`. -/
def finPowTwoEquiv (a : ℕ) : Fin (2 ^ a) ≃ (Fin a → F2) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_fin])).symm

/-- Paper's calibrated majority sample count `k_maj = ⌈8 · 2^a / (15 · a)⌉` (`c_ind = 8`,
`ℓ = 2h_maj - 1 = 15`, `construction.tex`). -/
def kMajCalib (a : ℕ) : ℕ :=
  (8 * (2 ^ a) + 15 * a - 1) / (15 * a)

/-- Paper's calibrated NAND sample count `k_nand = ⌈8 · 2^a / (7 · a)⌉` (`c_ind = 8`,
`ℓ' = 2h' - 1 = 7`, `construction.tex`). -/
def kNandCalib (a : ℕ) : ℕ :=
  (8 * (2 ^ a) + 7 * a - 1) / (7 * a)

lemma kMajCalib_kNandCalib_bounds {a : ℕ} (ha : 8 ≤ a) :
    (8 * (2 ^ a) ≤ 15 * (kMajCalib a * a) ∧ 15 * (kMajCalib a * a) < 8 * (2 ^ a) + 15 * a) ∧
    (8 * (2 ^ a) ≤ 7 * (kNandCalib a * a) ∧ 7 * (kNandCalib a * a) < 8 * (2 ^ a) + 7 * a) := by
  have h15_pos : 0 < 15 * a := by omega
  have h7_pos : 0 < 7 * a := by omega
  have hn_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hd_maj := Nat.div_add_mod (8 * (2 ^ a) + 15 * a - 1) (15 * a)
  have hm_maj := Nat.mod_lt (8 * (2 ^ a) + 15 * a - 1) h15_pos
  have hd_nand := Nat.div_add_mod (8 * (2 ^ a) + 7 * a - 1) (7 * a)
  have hm_nand := Nat.mod_lt (8 * (2 ^ a) + 7 * a - 1) h7_pos
  change (15 * a) * kMajCalib a + (8 * (2 ^ a) + 15 * a - 1) % (15 * a) =
    8 * (2 ^ a) + 15 * a - 1 at hd_maj
  change (7 * a) * kNandCalib a + (8 * (2 ^ a) + 7 * a - 1) % (7 * a) =
    8 * (2 ^ a) + 7 * a - 1 at hd_nand
  have heq_maj : (15 * a) * kMajCalib a = 15 * (kMajCalib a * a) := by ring
  have heq_nand : (7 * a) * kNandCalib a = 7 * (kNandCalib a * a) := by ring
  rw [heq_maj] at hd_maj
  rw [heq_nand] at hd_nand
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Calibrated binary index-encoding configuration family (`(h_maj, h') = (8, 4)`, i.e.,
`(r, r') = (4, 3)`, `k_maj = ⌈8 · 2^a / (15 · a)⌉`, `k_nand = ⌈8 · 2^a / (7 · a)⌉`) defined for
all `(a, n₀ : ℕ)`, matching `binaryEncodingConfig` whenever `8 ≤ a` (`construction.tex`). -/
def binCorCfgFamily (a n₀ : ℕ) : EncodingConfig a n₀ :=
  if ha : 8 ≤ a then
    binaryEncodingConfig (r := 4) (r' := 3) (k_maj := kMajCalib a) (k_nand := kNandCalib a)
      n₀ (by decide) (by decide) (by decide) (by omega)
      (gfPhi a (by omega)) (gfTheta a (by omega)) (finPowTwoEquiv a)
  else
    twoBlockEncodingConfig (r := 4) (r' := 3) n₀ 8 (Or.inr rfl)

lemma binCorCfgFamily_of_ge_eight {a n₀ : ℕ} (ha : 8 ≤ a) :
    binCorCfgFamily a n₀ =
      binaryEncodingConfig (r := 4) (r' := 3) (k_maj := kMajCalib a) (k_nand := kNandCalib a)
        n₀ (by decide) (by decide) (by decide) (by omega)
        (gfPhi a (by omega)) (gfTheta a (by omega)) (finPowTwoEquiv a) :=
  dif_pos ha

/-- Calibrated two-block one-hot configuration family at `(h_maj, h') = (8, 4)` (`(r, r') = (4, 3)`)
parameterized over base factor degree `d₀ ∈ {4, 8}` (`d*_{2blk} = d₀` for all `a ≥ 8`). -/
def twoBCorCfgFamilyOf (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) (a n₀ : ℕ) : EncodingConfig a n₀ :=
  twoBlockEncodingConfig (a := a) (r := 4) (r' := 3) n₀ d₀ hd₀

/-- Calibrated two-block one-hot configuration family at `d₀ = 8` (`d*_{2blk} = 8` for all `a ≥ 8`). -/
abbrev twoBCorCfgFamily (a n₀ : ℕ) : EncodingConfig a n₀ :=
  twoBCorCfgFamilyOf 8 (Or.inr rfl) a n₀

/-- Correctness specification witness for `binCorCfgFamily a n₀` (`a ≥ 8`) at
`(h_maj, h', δ_mid, δ_inv) = (8, 4, 3/16, 15/64)`. -/
def binCorSpec {a n₀ : ℕ} (ha : 8 ≤ a) :
    EncodingCorrectnessSpec (binCorCfgFamily a n₀) 8 4 (kMajCalib a) (kNandCalib a)
      (3 / 16 : ℝ) (15 / 64 : ℝ) :=
  (binCorCfgFamily_of_ge_eight ha).symm ▸
    binaryEncodingCorrectnessSpec (r := 4) (r' := 3)
      (k_maj := kMajCalib a) (k_nand := kNandCalib a)
      n₀ (by decide) (by decide) (by decide) (by omega)
      (gfPhi a (by omega)) (gfTheta a (by omega)) (finPowTwoEquiv a)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma spec_cast_N_op_k_op {a n₀ h_maj h' km kn : ℕ} {δ₁ δ₂ : ℝ}
    {c₁ c₂ : EncodingConfig a n₀} (hEq : c₂ = c₁)
    (sp : EncodingCorrectnessSpec c₂ h_maj h' km kn δ₁ δ₂) (op : TableOp) :
    (hEq ▸ sp).N_op op = sp.N_op op ∧ (hEq ▸ sp).k_op op = sp.k_op op := by
  subst hEq; exact ⟨rfl, rfl⟩

/-- Correctness specification witness for `twoBCorCfgFamilyOf d₀ hd₀ a n₀` (`d₀ ∈ {4, 8}`) at
`(h_maj, h', δ_mid, δ_inv) = (8, 4, 3/16, 15/64)`. -/
def twoBCorSpecOf (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) (a n₀ : ℕ) :
    EncodingCorrectnessSpec (twoBCorCfgFamilyOf d₀ hd₀ a n₀) 8 4 (2 ^ a) (2 ^ a)
      (3 / 16 : ℝ) (15 / 64 : ℝ) :=
  twoBlockEncodingCorrectnessSpec (a := a) (r := 4) (r' := 3) n₀ d₀
    (by decide) (by decide) hd₀
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Correctness specification witness for `twoBCorCfgFamily a n₀` at
`(h_maj, h', δ_mid, δ_inv) = (8, 4, 3/16, 15/64)`. -/
abbrev twoBCorSpec (a n₀ : ℕ) :
    EncodingCorrectnessSpec (twoBCorCfgFamily a n₀) 8 4 (2 ^ a) (2 ^ a)
      (3 / 16 : ℝ) (15 / 64 : ℝ) :=
  twoBCorSpecOf 8 (Or.inr rfl) a n₀

/-! ## Parameter & Variable-Count Bounds for `a ≥ 8` -/

lemma prmLSum_ge_128 {a : ℕ} (ha : 8 ≤ a) : 128 ≤ prmLSum a := by
  unfold prmLSum
  have hpow : 512 ≤ a ^ 3 := by
    calc 512 = 8 ^ 3 := by norm_num
      _ ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
  omega

lemma prmLSum_le_cube {a : ℕ} (ha : 2 ≤ a) : prmLSum a ≤ a ^ 3 := by
  unfold prmLSum
  have hpow : 8 ≤ a ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
  omega

lemma prmHMask_ge_ten {a : ℕ} (ha : 8 ≤ a) : 10 ≤ prmHMask a := by
  unfold prmHMask
  have hL : 128 ≤ prmLSum a := prmLSum_ge_128 ha
  have h7 : 7 ≤ Nat.clog 2 (prmLSum a) := by
    have hlt : 2 ^ 6 < prmLSum a := by norm_num; omega
    by_contra hnot
    have hle : Nat.clog 2 (prmLSum a) ≤ 6 := by omega
    have hpow := (Nat.le_pow_clog (by decide : 1 < 2) (prmLSum a)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    omega
  omega

lemma prmHMask_le_four_clog {a : ℕ} (ha : 8 ≤ a) : prmHMask a ≤ 4 * Nat.clog 2 a := by
  unfold prmHMask
  have hL : prmLSum a ≤ a ^ 3 := prmLSum_le_cube (by omega)
  have hc_ge : 3 ≤ Nat.clog 2 a := by
    by_contra hnot
    have hle : Nat.clog 2 a ≤ 2 := by omega
    have hpow := (Nat.le_pow_clog (by decide : 1 < 2) a).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    omega
  have hc3 : Nat.clog 2 (prmLSum a) ≤ 3 * Nat.clog 2 a := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    calc
      prmLSum a ≤ a ^ 3 := hL
      _ ≤ (2 ^ Nat.clog 2 a) ^ 3 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) 3
      _ = 2 ^ (3 * Nat.clog 2 a) := by rw [← pow_mul, mul_comm]
  omega

lemma dStarCalib_eight_le_a {a : ℕ} (ha : 8 ≤ a) :
    dStarCalib 8 a (prmHMask a) ≤ a := by
  unfold dStarCalib
  have hh10 : 10 ≤ prmHMask a := prmHMask_ge_ten ha
  refine max_le ha ?_
  by_cases ha9 : a = 8 ∨ a = 9
  · rcases ha9 with rfl | rfl
    · have : 20 ≤ 2 * prmHMask 8 := by omega
      have hq : (8 * 8 + 1 + (2 * prmHMask 8 - 1)) / (2 * prmHMask 8) ≤ 4 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * prmHMask 8)]
        omega
      omega
    · have hL9 : 129 ≤ prmLSum 9 := by unfold prmLSum; decide
      have hh11 : 11 ≤ prmHMask 9 := by
        unfold prmHMask
        have : 8 ≤ Nat.clog 2 (prmLSum 9) := by
          by_contra hnot
          have hle : Nat.clog 2 (prmLSum 9) ≤ 7 := by omega
          have hp := (Nat.le_pow_clog (by decide : 1 < 2) (prmLSum 9)).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
          omega
        omega
      have hq : (8 * 9 + 1 + (2 * prmHMask 9 - 1)) / (2 * prmHMask 9) ≤ 4 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * prmHMask 9)]
        omega
      omega
  · have ha10 : 10 ≤ a := by omega
    -- For `a ≥ 10` and `h_mask ≥ 10`, `2 * q ≤ a` because `q ≤ a / 2`:
    have hq : (8 * a + 1 + (2 * prmHMask a - 1)) / (2 * prmHMask a) ≤ a / 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * prmHMask a)]
      have h2 : a / 2 ≥ 5 := by omega
      have hm : 20 * (a / 2) ≤ (2 * prmHMask a) * (a / 2) :=
        Nat.mul_le_mul_right (a / 2) (by omega)
      omega
    omega

lemma dStarTwoBCalib_of_eq {d₀ a : ℕ} (hd₀ : d₀ = 4 ∨ d₀ = 8) (ha : 8 ≤ a) :
    dStarTwoBCalib d₀ 8 4 (prmHMask a) = d₀ := by
  unfold dStarTwoBCalib
  have hh10 : 10 ≤ prmHMask a := prmHMask_ge_ten ha
  have hq2 : (max (3 * 8) (6 * 4) + (2 * prmHMask a - 1)) / (2 * prmHMask a) ≤ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * prmHMask a)]
    have : max (3 * 8) (6 * 4) = 24 := by decide
    omega
  rcases hd₀ with rfl | rfl
  · rw [max_eq_left (by omega)]
  · rw [max_eq_left (by omega)]

lemma dStarTwoBCalib_eight_eq {a : ℕ} (ha : 8 ≤ a) :
    dStarTwoBCalib 8 8 4 (prmHMask a) = 8 :=
  dStarTwoBCalib_of_eq (Or.inr rfl) ha

lemma twoBCorCfgFamilyOf_dStar {d₀ a n₀ : ℕ} (hd₀ : d₀ = 4 ∨ d₀ = 8) (ha : 8 ≤ a) :
    (twoBCorCfgFamilyOf d₀ hd₀ a n₀).dStar = d₀ := by
  dsimp [twoBCorCfgFamilyOf, twoBlockEncodingConfig]
  exact dStarTwoBCalib_of_eq hd₀ ha

lemma twoBCorCfgFamily_dStar {a n₀ : ℕ} (ha : 8 ≤ a) :
    (twoBCorCfgFamily a n₀).dStar = 8 :=
  twoBCorCfgFamilyOf_dStar (Or.inr rfl) ha

lemma binCorCfgFamily_dStar_props {a n₀ : ℕ} (ha : 8 ≤ a) :
    let cfg := binCorCfgFamily a n₀
    Even cfg.dStar ∧ 8 ≤ cfg.dStar ∧ cfg.dStar ≤ a ∧
    cfg.h_mask * cfg.dStar ≤ 12 * a ∧ cfg.h_mask * cfg.dStar ≤ 2 ^ a := by
  have hc_le_third : Nat.clog 2 a ≤ (a + 1) / 3 + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    let k := (a + 1) / 3
    have hk3 : 3 ≤ k := by dsimp [k]; omega
    have h3k : ∀ j : ℕ, 3 * (3 + j) + 1 ≤ 2 ^ ((3 + j) + 1) := by
      intro j
      induction j with
      | zero => decide
      | succ t iht =>
          rw [show 3 + (t + 1) = (3 + t) + 1 by omega, pow_succ' 2 ((3 + t) + 1)]
          calc
            3 * ((3 + t) + 1) + 1 ≤ 2 * (3 * (3 + t) + 1) := by omega
            _ ≤ 2 * 2 ^ ((3 + t) + 1) := Nat.mul_le_mul_left 2 iht
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk3
    have hkj := h3k j
    rw [← hj] at hkj
    have hle_3k : a ≤ 3 * k + 1 := by dsimp [k]; omega
    exact hle_3k.trans hkj
  rw [binCorCfgFamily_of_ge_eight ha]
  dsimp [binaryEncodingConfig]
  have hev := dStarCalib_even 8 a (prmHMask a)
  have hge8 := dStarCalib_ge_eight 8 a (prmHMask a)
  have hlea := dStarCalib_eight_le_a ha
  have hh10 := prmHMask_ge_ten ha
  have hh_le_a7 : prmHMask a ≤ a + 7 := by
    unfold prmHMask
    have hL : prmLSum a ≤ a ^ 3 := prmLSum_le_cube (by omega)
    have hc3 : Nat.clog 2 (prmLSum a) ≤ 3 * Nat.clog 2 a := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      calc
        prmLSum a ≤ a ^ 3 := hL
        _ ≤ (2 ^ Nat.clog 2 a) ^ 3 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) a) 3
        _ = 2 ^ (3 * Nat.clog 2 a) := by rw [← pow_mul, mul_comm]
    have hmul3 : 3 * ((a + 1) / 3 + 1) ≤ a + 4 := by omega
    omega
  have hh_le_2a : prmHMask a ≤ 2 * a := by omega
  have hD_le : prmHMask a * dStarCalib 8 a (prmHMask a) ≤ 12 * a := by
    unfold dStarCalib
    let q := (8 * a + 1 + (2 * prmHMask a - 1)) / (2 * prmHMask a)
    rcases le_total 8 (2 * q) with hle | hgt
    · rw [max_eq_right hle]
      have hq_mul : (2 * prmHMask a) * q ≤ 8 * a + 2 * prmHMask a := by
        have h1 := Nat.mul_div_le (8 * a + 1 + (2 * prmHMask a - 1)) (2 * prmHMask a)
        dsimp [q]; omega
      calc
        prmHMask a * (2 * q) = (2 * prmHMask a) * q := by ring
        _ ≤ 8 * a + 2 * prmHMask a := hq_mul
        _ ≤ 8 * a + 2 * (2 * a) := by omega
        _ = 12 * a := by ring
    · rw [max_eq_left hgt]
      by_cases ha13 : a ≤ 13
      · interval_cases a
        · have h1 : prmHMask 8 = 10 := by decide
          rw [h1]; decide
        · have h1 : prmHMask 9 = 11 := by decide
          rw [h1]; decide
        · have h1 : prmHMask 10 = 11 := by decide
          rw [h1]; decide
        · have h1 : prmHMask 11 = 12 := by decide
          rw [h1]; decide
        · have h1 : prmHMask 12 = 12 := by decide
          rw [h1]; decide
        · have h1 : prmHMask 13 = 13 := by decide
          rw [h1]; decide
      · omega
  have h12a_le_pow : 12 * a ≤ 2 ^ a := by
    have hind : ∀ d : ℕ, 12 * (8 + d) ≤ 2 ^ (8 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d ih =>
          rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ']
          omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
    exact hind d
  exact ⟨hev, hge8, hlea, hD_le, hD_le.trans h12a_le_pow⟩

lemma twoBCorCfgFamilyOf_dStar_props {d₀ a n₀ : ℕ} (hd₀ : d₀ = 4 ∨ d₀ = 8) (ha : 8 ≤ a) :
    let cfg := twoBCorCfgFamilyOf d₀ hd₀ a n₀
    cfg.dStar = d₀ ∧ Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a ∧
    cfg.h_mask * cfg.dStar ≤ 32 * Nat.clog 2 a ∧ cfg.h_mask * cfg.dStar ≤ 2 ^ a := by
  have hd : (twoBCorCfgFamilyOf d₀ hd₀ a n₀).dStar = d₀ := twoBCorCfgFamilyOf_dStar hd₀ ha
  have hh_eq : (twoBCorCfgFamilyOf d₀ hd₀ a n₀).h_mask = prmHMask a := rfl
  have hh_le := prmHMask_le_four_clog ha
  have h32_le : 32 * Nat.clog 2 a ≤ 2 ^ a := by
    have hc_le : Nat.clog 2 a ≤ a := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      exact Nat.lt_two_pow_self.le
    have h32a : ∀ d : ℕ, 32 * (8 + d) ≤ 2 ^ (8 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d ih =>
          rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ']
          omega
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le ha
    refine (Nat.mul_le_mul_left 32 hc_le).trans ?_
    rw [hd_eq]
    exact h32a d
  have hd48 : 4 ≤ d₀ ∧ d₀ ≤ 8 := by rcases hd₀ with rfl | rfl <;> omega
  refine ⟨hd, ?_, by omega, by omega, ?_, ?_⟩
  · rw [hd]; rcases hd₀ with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  · rw [hh_eq, hd]
    exact (Nat.mul_le_mul_left _ hd48.2).trans (by omega)
  · rw [hh_eq, hd]
    exact (Nat.mul_le_mul_left _ hd48.2).trans
      ((show prmHMask a * 8 ≤ 32 * Nat.clog 2 a by omega).trans h32_le)

lemma twoBCorCfgFamily_dStar_props {a n₀ : ℕ} (ha : 8 ≤ a) :
    let cfg := twoBCorCfgFamily a n₀
    cfg.dStar = 8 ∧ Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a ∧
    cfg.h_mask * cfg.dStar ≤ 32 * Nat.clog 2 a ∧ cfg.h_mask * cfg.dStar ≤ 2 ^ a :=
  twoBCorCfgFamilyOf_dStar_props (Or.inr rfl) ha

/-- All four key-switching variable counts `{m_in, m_ref, m_xor, m_nand}` of `binCorCfgFamily a n₀`
and `twoBCorCfgFamily a n₀` (`a ≥ 8`, `n₀ ≤ (2^a)^2`) lie in `[2^a + D*, (2^a)^3]`. -/
lemma cfgTableVars_bounds_bin {a n₀ : ℕ} (ha : 8 ≤ a) (hn₀ : n₀ ≤ (2 ^ a) ^ 2) :
    let cfg := binCorCfgFamily a n₀
    let n := 2 ^ a
    (n ≤ cfg.r_maj ∧ cfg.r_maj ≤ 15 * n ∧ cfg.r_nand ≤ 9 * n) ∧
    (n₀ + n + cfg.r_maj ≤ n ^ 3 ∧
     (n + n) + (n + n) + cfg.r_maj ≤ n ^ 3 ∧
     (n + n) + (n + n) + cfg.r_nand ≤ n ^ 3) ∧
    (∀ m, IsCfgTableVarCount cfg m →
      n + prmHMask a * cfg.dStar ≤ m ∧ m ≤ n ^ 3) := by
  dsimp only
  have hcfg := binCorCfgFamily_of_ge_eight (n₀ := n₀) ha
  have hr_maj_eq : (binCorCfgFamily a n₀).r_maj = 15 * (kMajCalib a * a) := by
    rw [hcfg]; rfl
  have hr_nand_eq : (binCorCfgFamily a n₀).r_nand = 7 * (kNandCalib a * a) := by
    rw [hcfg]; rfl
  have hn_ge : 256 ≤ 2 ^ a := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have ha12_le : 12 * a ≤ 2 ^ a := by
    have hind : ∀ d : ℕ, 12 * (8 + d) ≤ 2 ^ (8 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d ih =>
          rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ']
          omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
    exact hind d
  obtain ⟨⟨hm_lo, hm_hi⟩, ⟨_, hn_hi⟩⟩ := kMajCalib_kNandCalib_bounds ha
  have hrmaj_ge : 2 ^ a ≤ (binCorCfgFamily a n₀).r_maj := by rw [hr_maj_eq]; omega
  have hrmaj_le : (binCorCfgFamily a n₀).r_maj ≤ 15 * (2 ^ a) := by rw [hr_maj_eq]; omega
  have hrnand_le : (binCorCfgFamily a n₀).r_nand ≤ 9 * (2 ^ a) := by rw [hr_nand_eq]; omega
  have hcube : (2 ^ a) ^ 2 + 19 * (2 ^ a) ≤ (2 ^ a) ^ 3 := by
    have h1 : 1 + 19 ≤ 2 ^ a := by omega
    nlinarith
  have hD_le_n : prmHMask a * (binCorCfgFamily a n₀).dStar ≤ 2 ^ a := by
    have hp := (binCorCfgFamily_dStar_props (n₀ := n₀) ha).2.2.2.2
    have hh_eq : (binCorCfgFamily a n₀).h_mask = prmHMask a := by rw [hcfg]; rfl
    rwa [← hh_eq]
  refine ⟨⟨hrmaj_ge, hrmaj_le, hrnand_le⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  intro m hm
  unfold IsCfgTableVarCount at hm
  dsimp only at hm
  rcases hm with rfl | rfl | rfl | rfl <;> omega

lemma cfgTableVars_bounds_twoBOf {d₀ a n₀ : ℕ} (hd₀ : d₀ = 4 ∨ d₀ = 8)
    (ha : 8 ≤ a) (hn₀ : n₀ ≤ (2 ^ a) ^ 2) :
    let cfg := twoBCorCfgFamilyOf d₀ hd₀ a n₀
    let n := 2 ^ a
    (n ≤ cfg.r_maj ∧ cfg.r_maj ≤ 30 * n ^ 2 ∧ cfg.r_nand ≤ 14 * n ^ 2) ∧
    (n₀ + n + cfg.r_maj ≤ n ^ 3 ∧
     (n + n) + (n + n) + cfg.r_maj ≤ n ^ 3 ∧
     (n + n) + (n + n) + cfg.r_nand ≤ n ^ 3) ∧
    (∀ m, IsCfgTableVarCount cfg m →
      n + prmHMask a * cfg.dStar ≤ m ∧ m ≤ n ^ 3) := by
  dsimp only
  have hn_ge : 256 ≤ 2 ^ a := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hn1_le : twoBlockN1 a ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hn2_le : twoBlockN2 a ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hn1_pos : 1 ≤ twoBlockN1 a := Nat.one_le_pow _ _ (by decide)
  have hrmaj_eq : (twoBCorCfgFamilyOf d₀ hd₀ a n₀).r_maj = (15 * 2 ^ a) * (twoBlockN1 a + twoBlockN2 a) := rfl
  have hrnand_eq : (twoBCorCfgFamilyOf d₀ hd₀ a n₀).r_nand = (7 * 2 ^ a) * (twoBlockN1 a + twoBlockN2 a) := rfl
  have hrmaj_ge : 2 ^ a ≤ (twoBCorCfgFamilyOf d₀ hd₀ a n₀).r_maj := by
    rw [hrmaj_eq]; nlinarith
  have hrmaj_le : (twoBCorCfgFamilyOf d₀ hd₀ a n₀).r_maj ≤ 30 * (2 ^ a) ^ 2 := by
    rw [hrmaj_eq]; nlinarith
  have hrnand_le : (twoBCorCfgFamilyOf d₀ hd₀ a n₀).r_nand ≤ 14 * (2 ^ a) ^ 2 := by
    rw [hrnand_eq]; nlinarith
  have hcube : 35 * (2 ^ a) ^ 2 ≤ (2 ^ a) ^ 3 := by nlinarith
  have hn_le_sq : 2 ^ a ≤ (2 ^ a) ^ 2 := by nlinarith
  have hD_le_n : prmHMask a * (twoBCorCfgFamilyOf d₀ hd₀ a n₀).dStar ≤ 2 ^ a :=
    (twoBCorCfgFamilyOf_dStar_props (n₀ := n₀) hd₀ ha).2.2.2.2.2
  refine ⟨⟨hrmaj_ge, hrmaj_le, hrnand_le⟩, ⟨by omega, by omega, by omega⟩, ?_⟩
  intro m hm
  unfold IsCfgTableVarCount at hm
  dsimp only at hm
  rcases hm with rfl | rfl | rfl | rfl <;> omega

lemma cfgTableVars_bounds_twoB {a n₀ : ℕ} (ha : 8 ≤ a) (hn₀ : n₀ ≤ (2 ^ a) ^ 2) :
    let cfg := twoBCorCfgFamily a n₀
    let n := 2 ^ a
    (n ≤ cfg.r_maj ∧ cfg.r_maj ≤ 30 * n ^ 2 ∧ cfg.r_nand ≤ 14 * n ^ 2) ∧
    (n₀ + n + cfg.r_maj ≤ n ^ 3 ∧
     (n + n) + (n + n) + cfg.r_maj ≤ n ^ 3 ∧
     (n + n) + (n + n) + cfg.r_nand ≤ n ^ 3) ∧
    (∀ m, IsCfgTableVarCount cfg m →
      n + prmHMask a * cfg.dStar ≤ m ∧ m ≤ n ^ 3) :=
  cfgTableVars_bounds_twoBOf (Or.inr rfl) ha hn₀

/-! ## Elementary `rmDim D m` Upper and Lower Bounds -/

/-- Upper bound `rmDim D m ≤ (2 * m) ^ D` for `m ≥ 1`. -/
lemma rmDim_le_two_mul_pow (D : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rmDim D m ≤ (2 * m) ^ D := by
  unfold rmDim
  split_ifs with hDm
  · have hchoose_pow : ∀ j : ℕ, m.choose j ≤ m ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hmul := Nat.choose_succ_right_eq m j
          have hle1 : m.choose (j + 1) ≤ m.choose (j + 1) * (j + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hle2 : m.choose j * (m - j) ≤ m ^ j * m :=
            Nat.mul_le_mul ih (Nat.sub_le m j)
          rw [← pow_succ] at hle2
          omega
    have hsum_le : ∑ j ∈ Finset.range (D + 1), m.choose j ≤ (D + 1) * m ^ D := by
      calc
        ∑ j ∈ Finset.range (D + 1), m.choose j
          ≤ ∑ _j ∈ Finset.range (D + 1), m ^ D := by
              refine Finset.sum_le_sum fun j hj => ?_
              exact (hchoose_pow j).trans
                (Nat.pow_le_pow_right hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        _ = (D + 1) * m ^ D := by simp
    have hD1_le : D + 1 ≤ 2 ^ D := Nat.lt_two_pow_self
    calc
      ∑ j ∈ Finset.range (D + 1), m.choose j
        ≤ (D + 1) * m ^ D := hsum_le
      _ ≤ 2 ^ D * m ^ D := Nat.mul_le_mul_right _ hD1_le
      _ = (2 * m) ^ D := (Nat.mul_pow 2 m D).symm
  · have hm_lt : m ≤ D := by omega
    calc
      2 ^ m ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hm_lt
      _ ≤ (2 * m) ^ D := Nat.pow_le_pow_left (by omega) D

/-- Lower bound `((m : ℝ) / (D : ℝ)) ^ D ≤ (rmDim D m : ℝ)` for `1 ≤ D ≤ m`. -/
lemma div_pow_le_rmDim {D m : ℕ} (hD : 1 ≤ D) (hDm : D ≤ m) :
    ((m : ℝ) / (D : ℝ)) ^ D ≤ (rmDim D m : ℝ) := by
  have hmul_choose : ∀ n k : ℕ, (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
    intro n k
    by_cases hkn : k ≤ n
    · rw [Nat.choose_succ_succ n k, add_mul, Nat.choose_succ_right_eq n k, ← mul_add,
          show (k + 1) + (n - k) = n + 1 by omega, mul_comm]
    · have h1 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, h2]; simp
  have hchoose_ge : ∀ (r k : ℕ), 1 ≤ k →
      (((r + k : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ (((r + k).choose k : ℕ) : ℝ) := by
    intro r k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
        let j := 1 + d
        have ih' := ih (by omega)
        have hsucc_eq : r + (1 + (d + 1)) = (r + j) + 1 := by dsimp [j]; omega
        have hj_eq : 1 + (d + 1) = j + 1 := by dsimp [j]; omega
        rw [hsucc_eq, hj_eq]
        have hid_nat : (r + j + 1) * (r + j).choose j = (r + j + 1).choose (j + 1) * (j + 1) :=
          (hmul_choose (r + j) j).symm
        have hid_real :
            (((r + j + 1).choose (j + 1) : ℕ) : ℝ) =
              (((r + j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) * (((r + j).choose j : ℕ) : ℝ) := by
          have h1 : (((r + j + 1 : ℕ) : ℝ)) * (((r + j).choose j : ℕ) : ℝ) =
              (((r + j + 1).choose (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ)) := by
            exact_mod_cast hid_nat
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          rw [div_mul_eq_mul_div, eq_div_iff hj1_pos.ne']
          exact h1.symm
        rw [hid_real, pow_succ']
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hfrac_le :
            (((r + j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
              (((r + j : ℕ) : ℝ) / (j : ℝ)) := by
          have hj_pos : (0 : ℝ) < (j : ℝ) := by dsimp [j]; positivity
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hj1_pos hj_pos]
          push_cast
          nlinarith
        exact (pow_le_pow_left₀ (by positivity) hfrac_le j).trans ih'
  have h1 : ((m : ℝ) / (D : ℝ)) ^ D ≤ (m.choose D : ℝ) := by
    have hm_eq : m - D + D = m := Nat.sub_add_cancel hDm
    simpa [hm_eq] using hchoose_ge (m - D) D hD
  have h2 : m.choose D ≤ rmDim D m := by
    unfold rmDim
    rw [if_pos hDm]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self D))
  exact h1.trans (by exact_mod_cast h2)

/-! ## Concrete Noise Calibration (`a ≥ 8`) and Universal Two-Block Bound (`a ≥ 9`) -/

/-- For every `a ≥ 8` (`L_sum ≥ 128`, `h_mask = ⌈log₂ L_sum⌉ + 3`),
`p = ermRate (prmHMask a) (prmLSum a) < 11075 / 100000 < 0.1108` (`security.tex`). -/
lemma ermRate_calib_lt {a : ℕ} (ha : 8 ≤ a) :
    ermRate (prmHMask a) (prmLSum a) < 11075 / 100000 := by
  by_cases ha8 : a = 8
  · subst ha8
    have hL8 : prmLSum 8 = 128 := by unfold prmLSum; decide
    have hh8 : prmHMask 8 = 10 := by
      unfold prmHMask; rw [hL8]
      have : Nat.clog 2 128 = 7 := by
        refine le_antisymm ?_ ?_
        · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
        · by_contra hlt
          have hle : Nat.clog 2 128 ≤ 6 := by omega
          have := (Nat.le_pow_clog (by decide : 1 < 2) 128).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
          omega
      omega
    unfold ermRate
    rw [hh8, hL8]
    norm_num
  · have ha9 : 9 ≤ a := by omega
    let L := prmLSum a
    let h := prmHMask a
    have hL183 : 183 ≤ L := by
      dsimp [L, prmLSum]
      have : 9 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha9 3
      omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hpow_ge : 8 * L ≤ 2 ^ h := by
      dsimp [h, prmHMask, L]
      rw [pow_add, mul_comm _ (2 ^ 3)]
      have hc := Nat.le_pow_clog (by decide : 1 < 2) (prmLSum a)
      have h8 : 2 ^ 3 = 8 := by norm_num
      rw [h8]
      exact Nat.mul_le_mul_left 8 hc
    have hh11 : 11 ≤ h := by
      by_contra hlt
      have hle : h ≤ 10 := by omega
      have : 8 * L ≤ 2 ^ 10 := hpow_ge.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
      omega
    let x : ℝ := 2 * ((1 / 2 : ℝ) ^ h)
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / (4 * (L : ℝ)) := by
      dsimp [x]
      rw [one_div, inv_pow]
      have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
      have h8L : (8 : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast hpow_ge
      rw [show 2 * ((2 : ℝ) ^ h)⁻¹ = 2 / (2 : ℝ) ^ h from div_eq_mul_inv 2 _,
          div_le_div_iff₀ h2h_pos (by positivity)]
      linarith
    have hx_1024 : x ≤ 1 / 1024 := by
      dsimp [x]
      rw [one_div, inv_pow]
      have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
      have h2048 : (2048 : ℝ) ≤ (2 : ℝ) ^ h := by
        have : 2 ^ 11 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 0 < 2) hh11
        exact_mod_cast this
      rw [show 2 * ((2 : ℝ) ^ h)⁻¹ = 2 / (2 : ℝ) ^ h from div_eq_mul_inv 2 _,
          div_le_div_iff₀ h2h_pos (by norm_num)]
      linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have hexp_lb : Real.exp (-x / (1 - x)) ≤ 1 - x := by
      have h1 := Real.add_one_le_exp (x / (1 - x))
      have hid : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp [h1x_pos.ne']; ring
      rw [hid] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x / (1 - x))).le
      have hexp0 : Real.exp (-x / (1 - x)) * Real.exp (x / (1 - x)) = 1 := by
        rw [← Real.exp_add]
        have : -x / (1 - x) + x / (1 - x) = 0 := by ring
        rw [this, Real.exp_zero]
      rw [hexp0] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul h1x_pos.le
      have hcancel : Real.exp (-x / (1 - x)) * (1 / (1 - x)) * (1 - x) =
          Real.exp (-x / (1 - x)) := by field_simp [h1x_pos.ne']
      linarith
    have harg_ge : -(256 / (1023 * (L : ℝ))) ≤ -x / (1 - x) := by
      have h1x_ge : (1023 / 1024 : ℝ) ≤ 1 - x := by linarith
      have hdiv_le : x / (1 - x) ≤ (1 / (4 * (L : ℝ))) / (1023 / 1024 : ℝ) := by
        calc
          x / (1 - x) ≤ x / (1023 / 1024 : ℝ) :=
            div_le_div_of_nonneg_left hx_pos.le (by norm_num) h1x_ge
          _ ≤ (1 / (4 * (L : ℝ))) / (1023 / 1024 : ℝ) :=
            div_le_div_of_nonneg_right hx_le (by norm_num)
      have hsimpl : (1 / (4 * (L : ℝ))) / (1023 / 1024 : ℝ) = 256 / (1023 * (L : ℝ)) := by
        field_simp [hL_pos.ne']; ring
      rw [hsimpl] at hdiv_le
      rw [neg_div]
      linarith
    have hpow_lb : ((1022 / 1023 : ℝ) ^ 256) ≤ (1 - x) ^ L := by
      calc
        ((1022 / 1023 : ℝ) ^ 256)
          ≤ (Real.exp (-1 / 1023 : ℝ)) ^ 256 := by
              refine pow_le_pow_left₀ (by norm_num) ?_ 256
              have h := Real.add_one_le_exp (-1 / 1023 : ℝ)
              linarith
        _ = Real.exp (-256 / 1023 : ℝ) := by
              rw [← Real.exp_nat_mul]
              congr 1; norm_num
        _ = (Real.exp (-(256 / (1023 * (L : ℝ))))) ^ L := by
              rw [← Real.exp_nat_mul]
              congr 1
              field_simp [hL_pos.ne']
        _ ≤ (Real.exp (-x / (1 - x))) ^ L :=
              pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr harg_ge) L
        _ ≤ (1 - x) ^ L :=
              pow_le_pow_left₀ (Real.exp_pos _).le hexp_lb L
    unfold ermRate
    calc
      (1 - (1 - 2 * ((1 / 2 : ℝ) ^ prmHMask a)) ^ prmLSum a) / 2
        = (1 - (1 - x) ^ L) / 2 := rfl
      _ ≤ (1 - (1022 / 1023 : ℝ) ^ 256) / 2 :=
            div_le_div_of_nonneg_right (sub_le_sub_left hpow_lb 1) (by norm_num)
      _ < 11075 / 100000 := by norm_num

/-- Exact rational upper bounds on `majFailProb 8 (15/64)` and `majFailProb 4 (3/16)`. -/
lemma majFailProb_calib_bounds :
    majFailProb 8 (15 / 64 : ℝ) < 11645 / 1000000 ∧
    majFailProb 4 (3 / 16 : ℝ) < 2668 / 100000 := by
  constructor
  · unfold majFailProb
    have hIcc : Finset.Icc 8 (2 * 8 - 1) = {8, 9, 10, 11, 12, 13, 14, 15} := by decide
    rw [hIcc]
    norm_num [Nat.choose]
  · unfold majFailProb
    have hIcc : Finset.Icc 4 (2 * 4 - 1) = {4, 5, 6, 7} := by decide
    rw [hIcc]
    norm_num [Nat.choose]

/-- Concrete per-coordinate noise rate bounds `p < 0.1108`, `p_ref < 0.12245 < 0.1225`,
`p_xor < 0.13405 < 0.1341`, `p_nand < 0.16415 < 0.1642` for all `a ≥ 8` (`security.tex`). -/
lemma calibrated_rates_lt {a : ℕ} (ha : 8 ≤ a) :
    let p := ermRate (prmHMask a) (prmLSum a)
    p < 1108 / 10000 ∧
    pRefRate p 8 (15 / 64 : ℝ) < 12245 / 100000 ∧
    pXorRate p 8 (15 / 64 : ℝ) < 13405 / 100000 ∧
    pNandRate p 4 (3 / 16 : ℝ) < 16415 / 100000 := by
  dsimp only
  have hp := ermRate_calib_lt ha
  obtain ⟨hm8, hm4⟩ := majFailProb_calib_bounds
  unfold pRefRate pXorRate pNandRate
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Superadditivity of powers on nonnegatives: `A^s + B^s ≤ (A + B)^s` for `s ≥ 1` and `A, B ≥ 0`. -/
private lemma add_pow_ge_pow_add_pow {s : ℕ} (hs : 1 ≤ s) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ s + B ^ s ≤ (A + B) ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simp
  | succ k ih =>
      have hk1 : 1 ≤ 1 + k := by omega
      have ih' := ih hk1
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, pow_succ' (A + B), pow_succ' A, pow_succ' B]
      have hmul := mul_le_mul_of_nonneg_left ih' (add_nonneg hA hB)
      have hcross : 0 ≤ A * B ^ (1 + k) + B * A ^ (1 + k) := by positivity
      linarith

/-- Binomial ratio identity `((n.choose s : ℝ)) / ((M.choose s : ℝ)) = ∏_{u < s} (n - u) / (M - u)`
for `s ≤ M`. -/
private lemma choose_div_choose_eq_prod {n M : ℕ} :
    ∀ (s : ℕ), s ≤ M →
      ((n.choose s : ℝ)) / ((M.choose s : ℝ)) =
        ∏ u ∈ Finset.range s, (((n - u : ℕ) : ℝ) / ((M - u : ℕ) : ℝ))
  | 0, _ => by simp
  | s + 1, hs1 => by
      have hs : s ≤ M := by omega
      rw [Finset.prod_range_succ, ← choose_div_choose_eq_prod s hs]
      -- Use `(k.choose (s + 1)) * (s + 1) = (k - s) * k.choose s` (`Nat.choose_succ_right_eq`):
      have hn_id : (n.choose (s + 1) : ℝ) =
          (((n - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (n.choose s : ℝ) := by
        have hnat := Nat.choose_succ_right_eq n s
        have hreal : ((n.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
            ((n.choose s : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) := by exact_mod_cast hnat
        have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hs_pos.ne']
        linarith
      have hM_id : (M.choose (s + 1) : ℝ) =
          (((M - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (M.choose s : ℝ) := by
        have hnat := Nat.choose_succ_right_eq M s
        have hreal : ((M.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
            ((M.choose s : ℕ) : ℝ) * ((M - s : ℕ) : ℝ) := by exact_mod_cast hnat
        have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hs_pos.ne']
        linarith
      have hMs_pos : (0 : ℝ) < ((M - s : ℕ) : ℝ) := by
        have : 0 < M - s := by omega
        exact_mod_cast this
      have hMc_pos : (0 : ℝ) < (M.choose s : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hs)
      have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      rw [hn_id, hM_id]
      field_simp [hMs_pos.ne', hMc_pos.ne', hs_pos.ne']

/-- Coarse single-lookup binomial bound for `s_bin a = 2^a / (8 * a)` (`a ≥ 8`):
for any `q ∈ [0, 1643 / 10000]` and `δ ∈ {3/16, 15/64}` (`δ ≥ 3/16`),
`(n.choose s) * q ^ s / ((⌊δ n⌋ + 1).choose s) ≤ (24 / 25) ^ s`. -/
lemma bin_choose_ratio_pow_le {a : ℕ} (ha : 8 ≤ a)
    {δ q : ℝ} (hδ : (3 / 16 : ℝ) ≤ δ) (hq0 : 0 ≤ q) (hq : q ≤ 1643 / 10000) :
    let n := 2 ^ a
    let s := n / (8 * a)
    ((n.choose s : ℝ) * q ^ s) / (((Nat.floor (δ * (n : ℝ)) + 1).choose s : ℝ)) ≤
      (24 / 25 : ℝ) ^ s := by
  dsimp only
  let n := 2 ^ a
  let s := n / (8 * a)
  let M := Nat.floor (δ * (n : ℝ)) + 1
  -- Since `a ≥ 8`, `64 ∣ n = 2^a` (`n = 64 * 2^(a - 6)`), so `(3/16) * n = 12 * 2^(a - 6) ≤ M`,
  -- while `s = n / (8 * a) ≤ n / 64 = 2^(a - 6)`!
  let m64 := 2 ^ (a - 6)
  have hn_eq : n = 64 * m64 := by
    dsimp [n, m64]
    have hsplit : a = 6 + (a - 6) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hm64_pos : 1 ≤ m64 := Nat.one_le_pow _ _ (by decide)
  have hs_le_m64 : s ≤ m64 := by
    dsimp [s]
    rw [hn_eq, Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 8 * a)]
    have h64 : 64 ≤ 8 * a := by omega
    have := Nat.mul_le_mul_right m64 h64
    omega
  have hM_ge : 12 * m64 ≤ M := by
    have h12 : ((12 * m64 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
      rw [hn_eq]
      push_cast
      nlinarith
    have hfl : 12 * m64 ≤ Nat.floor (δ * (n : ℝ)) :=
      Nat.le_floor h12
    dsimp [M]; omega
  have hs_le_M : s ≤ M := hs_le_m64.trans (by omega)
  rw [mul_div_right_comm, choose_div_choose_eq_prod s hs_le_M]
  have hpow_prod : q ^ s = ∏ _u ∈ Finset.range s, q := by simp
  rw [hpow_prod, ← Finset.prod_mul_distrib]
  have h24_prod : (24 / 25 : ℝ) ^ s = ∏ _u ∈ Finset.range s, (24 / 25 : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h24_prod]
  refine Finset.prod_le_prod (fun u _ => by positivity) fun u hu => ?_
  have hu_lt : u < s := Finset.mem_range.mp hu
  have hu_m : u < m64 := lt_of_lt_of_le hu_lt hs_le_m64
  have hMu_ge : 11 * m64 < M - u := by omega
  have hnu_le : n - u ≤ 64 * m64 := by omega
  have hfac_le : (((n - u : ℕ) : ℝ) / ((M - u : ℕ) : ℝ)) ≤ 64 / 11 := by
    have hden_pos : (0 : ℝ) < ((M - u : ℕ) : ℝ) := by
      have : 0 < M - u := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have h1 : ((n - u : ℕ) : ℝ) ≤ 64 * (m64 : ℝ) := by exact_mod_cast hnu_le
    have h2 : 11 * (m64 : ℝ) ≤ ((M - u : ℕ) : ℝ) := by exact_mod_cast hMu_ge.le
    linarith
  calc
    (((n - u : ℕ) : ℝ) / ((M - u : ℕ) : ℝ)) * q
      ≤ (64 / 11 : ℝ) * (1643 / 10000 : ℝ) :=
        mul_le_mul hfac_le hq hq0 (by norm_num)
    _ ≤ 24 / 25 := by norm_num

/-- Partition a product over `Finset.range (B * m)` into `B` blocks of length `m`. -/
private lemma prod_range_mul_blocks (f : ℕ → ℝ) (m : ℕ) :
    ∀ B : ℕ,
      (∏ u ∈ Finset.range (B * m), f u) =
        ∏ b ∈ Finset.range B, ∏ r ∈ Finset.range m, f (b * m + r)
  | 0 => by simp
  | B + 1 => by
      rw [Nat.succ_mul, Finset.prod_range_add, prod_range_mul_blocks f m B,
        Finset.prod_range_succ]

/-- **48-Block Two-Block Universal Closure Bound (`Corollary 7.6(b)(ii)`, `security.tex`):**
For every `a ≥ 9` (`n = 2^a ≥ 512`), `d*_{2blk} = 8` (`T_ev = 511`), `s_op = 3n / 32`, and
`κ = ⌊0.002 n⌋ ≥ 1`, we have
`maxUnivTableErr n 511 κ (twoBCorSpec a n₀).N_op (fun _ => 3 * (2^(a-5))) p 8 4 (3/16) (15/64)`
`≤ 2^{-0.014 n}`! -/
lemma twoB_maxUnivTableErr_le {a n₀ : ℕ} (ha : 9 ≤ a) :
    let n : ℕ := 2 ^ a
    let κ : ℕ := Nat.floor ((2 / 1000 : ℝ) * (n : ℝ))
    let s_op : TableOp → ℕ := fun _ => 3 * (2 ^ (a - 5))
    let p := ermRate (prmHMask a) (prmLSum a)
    maxUnivTableErr n 511 κ (twoBCorSpec a n₀).N_op s_op p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
      (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) := by
  dsimp only
  let m := 2 ^ (a - 9)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have hn_eq : 2 ^ a = 512 * m := by
    dsimp [m]
    have hsplit : a = 9 + (a - 9) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hs_eq : 3 * (2 ^ (a - 5)) = 48 * m := by
    dsimp [m]
    have hsplit : a - 5 = 4 + (a - 9) := by omega
    rw [hsplit, pow_add]
    ring
  have hs_pos : 1 ≤ 48 * m := by omega
  have hrates := calibrated_rates_lt (a := a) (by omega)
  have hp_nn : 0 ≤ ermRate (prmHMask a) (prmLSum a) :=
    ermRate_nonneg (by have := prmHMask_ge_ten (a := a) (by omega); omega) (prmLSum a)
  -- Bound `511 * (N_op op)⁻¹ ≤ (1 / 20000) ^ (48 * m)` for every `op : TableOp`:
  have hN_tail : ∀ op : TableOp,
      (511 : ℝ) * (((twoBCorSpec a n₀).N_op op : ℕ) : ℝ)⁻¹ ≤
        ((5 / 100000 : ℝ)) ^ (48 * m) := by
    intro op
    have hcard_ge : (2 ^ 20) ^ (48 * m) ≤ (twoBCorSpec a n₀).N_op op := by
      have hN_eq : (twoBCorSpec a n₀).N_op op =
          (2 ^ a) ^ ((if op = .nand then 7 else 15) * 2 ^ a) := by
        cases op <;>
        · dsimp [EncodingCorrectnessSpec.N_op, twoBCorSpec, twoBCorSpecOf, twoBlockEncodingCorrectnessSpec]
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      rw [hN_eq]
      have hbase : 2 ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
      have hexp : 7 * (512 * m) ≤ (if op = .nand then 7 else 15) * 2 ^ a := by
        rw [hn_eq]; split_ifs <;> omega
      calc
        (2 ^ 20) ^ (48 * m) = 2 ^ (960 * m) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (9 * (7 * (512 * m))) :=
            Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2 ^ 9) ^ (7 * (512 * m)) := by rw [pow_mul]
        _ ≤ (2 ^ a) ^ (7 * (512 * m)) := Nat.pow_le_pow_left hbase _
        _ ≤ (2 ^ a) ^ ((if op = .nand then 7 else 15) * 2 ^ a) :=
            Nat.pow_le_pow_right (by positivity) hexp
    have hN_real : ((2 ^ 20 : ℕ) : ℝ) ^ (48 * m) ≤ (((twoBCorSpec a n₀).N_op op : ℕ) : ℝ) := by
      exact_mod_cast hcard_ge
    have h511 : (511 : ℝ) * (20000 : ℝ) ^ (48 * m) ≤ ((2 ^ 20 : ℕ) : ℝ) ^ (48 * m) := by
      calc
        (511 : ℝ) * (20000 : ℝ) ^ (48 * m)
          ≤ (512 : ℝ) * ((32768 : ℝ) ^ (48 * m)) := by
              refine mul_le_mul (by norm_num) ?_ (by positivity) (by norm_num)
              exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ (32 : ℝ) ^ (48 * m) * ((32768 : ℝ) ^ (48 * m)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc
                (512 : ℝ) ≤ (32 : ℝ) ^ 2 := by norm_num
                _ ≤ (32 : ℝ) ^ (48 * m) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 ^ 20 : ℕ) : ℝ) ^ (48 * m) := by
              rw [← mul_pow]
              congr 1; norm_num
    have hposN : (0 : ℝ) < (((twoBCorSpec a n₀).N_op op : ℕ) : ℝ) :=
      lt_of_lt_of_le (by positivity) hN_real
    have hpos20 : (0 : ℝ) < (20000 : ℝ) ^ (48 * m) := by positivity
    have hmul : (511 : ℝ) * (20000 : ℝ) ^ (48 * m) ≤ (((twoBCorSpec a n₀).N_op op : ℕ) : ℝ) :=
      h511.trans hN_real
    calc
      (511 : ℝ) * (((twoBCorSpec a n₀).N_op op : ℕ) : ℝ)⁻¹
        = (511 : ℝ) / (((twoBCorSpec a n₀).N_op op : ℕ) : ℝ) := (div_eq_mul_inv _ _).symm
      _ ≤ 1 / ((20000 : ℝ) ^ (48 * m)) := by
          rw [div_le_div_iff₀ hposN hpos20]
          linarith
      _ = ((5 / 100000 : ℝ)) ^ (48 * m) := by
          rw [one_div, ← inv_pow]
          congr 1; norm_num
  -- Master 48-block lemma for a single operator `(D_op, q, twoExp)` where `M ≥ D_op * m`:
  have hblock_bound :
      ∀ (D_op M twoExp : ℕ) (q : ℝ),
        48 < D_op → D_op ≤ 512 → D_op * m ≤ M → 0 ≤ q →
        (∏ b ∈ Finset.range 48,
          (((512 - (b + 1) : ℕ) : ℝ) / ((D_op - (b + 1) : ℕ) : ℝ) * q)) ^ 2 ≤
          ((1 / 2 : ℝ)) ^ twoExp →
        (((512 * m).choose (48 * m) : ℝ) * q ^ (48 * m)) / ((M.choose (48 * m) : ℝ)) ≤
          (2 : ℝ) ^ (-((twoExp : ℝ) / 1024) * ((512 * m : ℕ) : ℝ)) := by
    intro D_op M twoExp q h48 hD512 hDM hq0 hrat_sq
    have hsM : 48 * m ≤ M := (Nat.mul_le_mul_right m (le_of_lt h48)).trans hDM
    rw [mul_div_right_comm, choose_div_choose_eq_prod (48 * m) hsM]
    have hq_prod : q ^ (48 * m) = ∏ _u ∈ Finset.range (48 * m), q := by simp
    rw [hq_prod, ← Finset.prod_mul_distrib, prod_range_mul_blocks _ m 48]
    let R (b : ℕ) : ℝ := (((512 - (b + 1) : ℕ) : ℝ) / ((D_op - (b + 1) : ℕ) : ℝ)) * q
    have hstep_b : ∀ b ∈ Finset.range 48,
        (∏ r ∈ Finset.range m,
          ((((512 * m - (b * m + r) : ℕ) : ℝ) / ((M - (b * m + r) : ℕ) : ℝ)) * q)) ≤
        (R b) ^ m := by
      intro b hb
      have hb48 : b < 48 := Finset.mem_range.mp hb
      have hRb_pow : (R b) ^ m = ∏ _r ∈ Finset.range m, R b := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hRb_pow]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun r hr => ?_
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hu_lt_b1 : b * m + r < (b + 1) * m := by
        calc b * m + r < b * m + m := Nat.add_lt_add_left hr_lt (b * m)
          _ = (b + 1) * m := by ring
      have hb1_le_Dm : (b + 1) * m ≤ D_op * m := Nat.mul_le_mul_right m (by omega)
      have hu_lt_M : b * m + r < M := lt_of_lt_of_le hu_lt_b1 (hb1_le_Dm.trans hDM)
      have hu_le_512m : b * m + r ≤ 512 * m :=
        (le_of_lt hu_lt_b1).trans (Nat.mul_le_mul_right m (by omega))
      have hMu_pos : (0 : ℝ) < ((M - (b * m + r) : ℕ) : ℝ) := by
        have : 0 < M - (b * m + r) := Nat.sub_pos_of_lt hu_lt_M
        exact_mod_cast this
      have hDb_pos : (0 : ℝ) < ((D_op - (b + 1) : ℕ) : ℝ) := by
        have : 0 < D_op - (b + 1) := by omega
        exact_mod_cast this
      rw [div_le_div_iff₀ hMu_pos hDb_pos]
      rw [Nat.cast_sub hu_le_512m, Nat.cast_sub (by omega : b + 1 ≤ D_op),
          Nat.cast_sub (by omega : b + 1 ≤ 512), Nat.cast_sub (le_of_lt hu_lt_M)]
      have hDM_r : (D_op : ℝ) * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hDM
      have hu_r : ((b * m + r : ℕ) : ℝ) ≤ ((b : ℝ) + 1) * (m : ℝ) := by
        exact_mod_cast (le_of_lt hu_lt_b1)
      have hD512_r : (D_op : ℝ) ≤ 512 := by exact_mod_cast hD512
      push_cast
      let u_r : ℝ := (b : ℝ) * (m : ℝ) + (r : ℝ)
      have hu_r' : u_r ≤ ((b : ℝ) + 1) * (m : ℝ) := by simpa [u_r] using hu_r
      have hid :
          (512 - ((b : ℝ) + 1)) * ((D_op : ℝ) * (m : ℝ) - u_r) -
            (512 * (m : ℝ) - u_r) * ((D_op : ℝ) - ((b : ℝ) + 1)) =
          (512 - (D_op : ℝ)) * (((b : ℝ) + 1) * (m : ℝ) - u_r) := by ring
      have hdiff_nn :
          0 ≤ (512 - (D_op : ℝ)) * (((b : ℝ) + 1) * (m : ℝ) - u_r) :=
        mul_nonneg (by linarith) (by linarith)
      have hstep1 :
          (512 * (m : ℝ) - u_r) * ((D_op : ℝ) - ((b : ℝ) + 1)) ≤
            (512 - ((b : ℝ) + 1)) * ((D_op : ℝ) * (m : ℝ) - u_r) := by linarith
      have hb512 : (0 : ℝ) ≤ 512 - ((b : ℝ) + 1) := by
        have : (b : ℝ) + 1 ≤ 48 := by exact_mod_cast hb48
        linarith
      exact hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) hb512)
    have hprod_le :
        (∏ b ∈ Finset.range 48,
          ∏ r ∈ Finset.range m,
            ((((512 * m - (b * m + r) : ℕ) : ℝ) / ((M - (b * m + r) : ℕ) : ℝ)) * q)) ≤
        (∏ b ∈ Finset.range 48, R b) ^ m := by
      calc
        _ ≤ ∏ b ∈ Finset.range 48, (R b) ^ m :=
            Finset.prod_le_prod
              (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
              hstep_b
        _ = (∏ b ∈ Finset.range 48, R b) ^ m := Finset.prod_pow _ _ _
    refine hprod_le.trans ?_
    let P := ∏ b ∈ Finset.range 48, R b
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
    have hrpow_sq : ((2 : ℝ) ^ (-((twoExp : ℝ) / 2))) ^ 2 = ((1 / 2 : ℝ)) ^ twoExp := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((twoExp : ℝ) / 2))) 2, ← Real.rpow_mul (by norm_num)]
      have hexp_eq : -((twoExp : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(twoExp : ℝ) := by ring
      rw [hexp_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hP_le : P ≤ (2 : ℝ) ^ (-((twoExp : ℝ) / 2)) := by
      by_contra hgt
      push Not at hgt
      have hsq_gt : ((2 : ℝ) ^ (-((twoExp : ℝ) / 2))) ^ 2 < P ^ 2 :=
        pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by norm_num) _) (by decide)
      rw [hrpow_sq] at hsq_gt
      linarith
    calc
      P ^ m ≤ ((2 : ℝ) ^ (-((twoExp : ℝ) / 2))) ^ m := pow_le_pow_left₀ hP_nn hP_le m
      _ = (2 : ℝ) ^ (-((twoExp : ℝ) / 1024) * ((512 * m : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1
            push_cast; ring
  -- Verify the three 48-factor rational square inequalities by `Finset.prod_range_succ` + `norm_num`:
  have hrat_ref :
      (∏ b ∈ Finset.range 48,
        (((512 - (b + 1) : ℕ) : ℝ) / ((96 - (b + 1) : ℕ) : ℝ) * (1225 / 10000 : ℝ))) ^ 2 ≤
        ((1 / 2 : ℝ)) ^ 22 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hrat_xor :
      (∏ b ∈ Finset.range 48,
        (((512 - (b + 1) : ℕ) : ℝ) / ((120 - (b + 1) : ℕ) : ℝ) * (1341 / 10000 : ℝ))) ^ 2 ≤
        ((1 / 2 : ℝ)) ^ 50 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hrat_nand :
      (∏ b ∈ Finset.range 48,
        (((512 - (b + 1) : ℕ) : ℝ) / ((120 - (b + 1) : ℕ) : ℝ) * (1642 / 10000 : ℝ))) ^ 2 ≤
        ((1 / 2 : ℝ)) ^ 23 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  -- Combine front factor `2 ^ ((d_op * n + κ) / 511)` with the block bound for each operator:
  let n := 2 ^ a
  let κ := Nat.floor ((2 / 1000 : ℝ) * (n : ℝ))
  have hκ_le : (κ : ℝ) ≤ (2 / 1000 : ℝ) * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM96 : 96 * m ≤ Nat.floor ((3 / 16 : ℝ) * (n : ℝ)) + 1 := by
    have h1 : ((96 * m : ℕ) : ℝ) ≤ (3 / 16 : ℝ) * (n : ℝ) := by
      dsimp [n]; rw [hn_eq]; push_cast; linarith
    exact Nat.le_succ_of_le (Nat.le_floor h1)
  have hM120 : 120 * m ≤ Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1 := by
    have h1 : ((120 * m : ℕ) : ℝ) ≤ (15 / 64 : ℝ) * (n : ℝ) := by
      dsimp [n]; rw [hn_eq]; push_cast; linarith
    exact Nat.le_succ_of_le (Nat.le_floor h1)
  have hop_each : ∀ op : TableOp,
      univTableErr n 511 κ (twoBCorSpec a n₀).N_op (fun _ => 3 * (2 ^ (a - 5)))
        (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤
      (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) := by
    intro op
    unfold univTableErr
    dsimp only
    rw [hs_eq]
    cases op with
    | ref =>
        dsimp only [tableOpDim, tableOpDelta, tableOpRate]
        have hp_le : pRefRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ) ≤
            12245 / 100000 := hrates.2.1.le
        have hp0 : 0 ≤ pRefRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ) :=
          add_nonneg hp_nn (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))
        have hsum_pow :
            (pRefRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ)) ^ (48 * m) +
              (511 : ℝ) * (((twoBCorSpec a n₀).N_op .ref : ℕ) : ℝ)⁻¹ ≤
            (1225 / 10000 : ℝ) ^ (48 * m) := by
          calc
            _ ≤ (12245 / 100000 : ℝ) ^ (48 * m) + (5 / 100000 : ℝ) ^ (48 * m) :=
                add_le_add (pow_le_pow_left₀ hp0 hp_le _) (hN_tail .ref)
            _ ≤ (12245 / 100000 + 5 / 100000 : ℝ) ^ (48 * m) :=
                add_pow_ge_pow_add_pow hs_pos (by norm_num) (by norm_num)
            _ = (1225 / 10000 : ℝ) ^ (48 * m) := by norm_num
        have hden_pos : (0 : ℝ) < (((Nat.floor ((3 / 16 : ℝ) * (n : ℝ)) + 1).choose (48 * m) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos ((Nat.mul_le_mul_right m (by decide : 48 ≤ 96)).trans hM96))
        have hmid :
            (((n.choose (48 * m) : ℝ) *
              ((pRefRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ)) ^ (48 * m) +
                (511 : ℝ) * (((twoBCorSpec a n₀).N_op .ref : ℕ) : ℝ)⁻¹)) /
              (((Nat.floor ((3 / 16 : ℝ) * (n : ℝ)) + 1).choose (48 * m) : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-((22 : ℕ) : ℝ) / 1024 * (n : ℝ)) := by
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_pow (Nat.cast_nonneg _)) hden_pos.le).trans ?_
          have hb := hblock_bound 96 (Nat.floor ((3 / 16 : ℝ) * (n : ℝ)) + 1) 22 (1225 / 10000 : ℝ)
            (by decide) (by decide) hM96 (by norm_num) hrat_ref
          have hn_rew : (512 * m : ℕ) = n := hn_eq.symm
          simpa [hn_rew, neg_div] using hb
        calc
          (2 : ℝ) ^ (((2 * n + κ : ℕ) : ℝ) / (511 : ℝ)) * _
            ≤ (2 : ℝ) ^ (((2 * n + κ : ℕ) : ℝ) / (511 : ℝ)) *
                (2 : ℝ) ^ (-((22 : ℕ) : ℝ) / 1024 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((((2 * n + κ : ℕ) : ℝ) / (511 : ℝ)) +
                (-((22 : ℕ) : ℝ) / 1024 * (n : ℝ))) :=
              (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              push_cast
              linarith
    | xor =>
        dsimp only [tableOpDim, tableOpDelta, tableOpRate]
        have hp_le : pXorRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ) ≤
            13405 / 100000 := hrates.2.2.1.le
        have hp0 : 0 ≤ pXorRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ) :=
          add_nonneg hp_nn (mul_nonneg (by norm_num)
            (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)))
        have hsum_pow :
            (pXorRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ)) ^ (48 * m) +
              (511 : ℝ) * (((twoBCorSpec a n₀).N_op .xor : ℕ) : ℝ)⁻¹ ≤
            (1341 / 10000 : ℝ) ^ (48 * m) := by
          calc
            _ ≤ (13405 / 100000 : ℝ) ^ (48 * m) + (5 / 100000 : ℝ) ^ (48 * m) :=
                add_le_add (pow_le_pow_left₀ hp0 hp_le _) (hN_tail .xor)
            _ ≤ (13405 / 100000 + 5 / 100000 : ℝ) ^ (48 * m) :=
                add_pow_ge_pow_add_pow hs_pos (by norm_num) (by norm_num)
            _ = (1341 / 10000 : ℝ) ^ (48 * m) := by norm_num
        have hden_pos : (0 : ℝ) < (((Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1).choose (48 * m) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos ((Nat.mul_le_mul_right m (by decide : 48 ≤ 120)).trans hM120))
        have hmid :
            (((n.choose (48 * m) : ℝ) *
              ((pXorRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ)) ^ (48 * m) +
                (511 : ℝ) * (((twoBCorSpec a n₀).N_op .xor : ℕ) : ℝ)⁻¹)) /
              (((Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1).choose (48 * m) : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-((50 : ℕ) : ℝ) / 1024 * (n : ℝ)) := by
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_pow (Nat.cast_nonneg _)) hden_pos.le).trans ?_
          have hb := hblock_bound 120 (Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1) 50 (1341 / 10000 : ℝ)
            (by decide) (by decide) hM120 (by norm_num) hrat_xor
          have hn_rew : (512 * m : ℕ) = n := hn_eq.symm
          simpa [hn_rew, neg_div] using hb
        calc
          (2 : ℝ) ^ (((4 * n + κ : ℕ) : ℝ) / (511 : ℝ)) * _
            ≤ (2 : ℝ) ^ (((4 * n + κ : ℕ) : ℝ) / (511 : ℝ)) *
                (2 : ℝ) ^ (-((50 : ℕ) : ℝ) / 1024 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((((4 * n + κ : ℕ) : ℝ) / (511 : ℝ)) +
                (-((50 : ℕ) : ℝ) / 1024 * (n : ℝ))) :=
              (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              push_cast
              linarith
    | nand =>
        dsimp only [tableOpDim, tableOpDelta, tableOpRate]
        have hp_le : pNandRate (ermRate (prmHMask a) (prmLSum a)) 4 (3 / 16 : ℝ) ≤
            16415 / 100000 := hrates.2.2.2.le
        have hp0 : 0 ≤ pNandRate (ermRate (prmHMask a) (prmLSum a)) 4 (3 / 16 : ℝ) :=
          add_nonneg hp_nn (mul_nonneg (by norm_num)
            (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)))
        have hsum_pow :
            (pNandRate (ermRate (prmHMask a) (prmLSum a)) 4 (3 / 16 : ℝ)) ^ (48 * m) +
              (511 : ℝ) * (((twoBCorSpec a n₀).N_op .nand : ℕ) : ℝ)⁻¹ ≤
            (1642 / 10000 : ℝ) ^ (48 * m) := by
          calc
            _ ≤ (16415 / 100000 : ℝ) ^ (48 * m) + (5 / 100000 : ℝ) ^ (48 * m) :=
                add_le_add (pow_le_pow_left₀ hp0 hp_le _) (hN_tail .nand)
            _ ≤ (16415 / 100000 + 5 / 100000 : ℝ) ^ (48 * m) :=
                add_pow_ge_pow_add_pow hs_pos (by norm_num) (by norm_num)
            _ = (1642 / 10000 : ℝ) ^ (48 * m) := by norm_num
        have hden_pos : (0 : ℝ) < (((Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1).choose (48 * m) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos ((Nat.mul_le_mul_right m (by decide : 48 ≤ 120)).trans hM120))
        have hmid :
            (((n.choose (48 * m) : ℝ) *
              ((pNandRate (ermRate (prmHMask a) (prmLSum a)) 4 (3 / 16 : ℝ)) ^ (48 * m) +
                (511 : ℝ) * (((twoBCorSpec a n₀).N_op .nand : ℕ) : ℝ)⁻¹)) /
              (((Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1).choose (48 * m) : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-((23 : ℕ) : ℝ) / 1024 * (n : ℝ)) := by
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_pow (Nat.cast_nonneg _)) hden_pos.le).trans ?_
          have hb := hblock_bound 120 (Nat.floor ((15 / 64 : ℝ) * (n : ℝ)) + 1) 23 (1642 / 10000 : ℝ)
            (by decide) (by decide) hM120 (by norm_num) hrat_nand
          have hn_rew : (512 * m : ℕ) = n := hn_eq.symm
          simpa [hn_rew, neg_div] using hb
        calc
          (2 : ℝ) ^ (((4 * n + κ : ℕ) : ℝ) / (511 : ℝ)) * _
            ≤ (2 : ℝ) ^ (((4 * n + κ : ℕ) : ℝ) / (511 : ℝ)) *
                (2 : ℝ) ^ (-((23 : ℕ) : ℝ) / 1024 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((((4 * n + κ : ℕ) : ℝ) / (511 : ℝ)) +
                (-((23 : ℕ) : ℝ) / 1024 * (n : ℝ))) :=
              (Real.rpow_add (by norm_num) _ _).symm
          _ ≤ (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              push_cast
              linarith
  unfold maxUnivTableErr
  exact max_le (hop_each .ref) (max_le (hop_each .xor) (hop_each .nand))

/-! ## Master Negligibility Combinators -/

lemma isNegligible_add {f g : ℕ → ℝ} (hf : IsNegligible f) (hg : IsNegligible g) :
    IsNegligible (fun lam => f lam + g lam) := by
  intro c
  obtain ⟨N₁, hN₁⟩ := hf (c + 1)
  obtain ⟨N₂, hN₂⟩ := hg (c + 1)
  refine ⟨max 2 (max N₁ N₂), fun lam hlam => ?_⟩
  have h2 : 2 ≤ lam := (le_max_left 2 _).trans hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
  have h1 : |f lam| ≤ 1 / ((lam : ℝ) ^ (c + 1)) :=
    hN₁ lam (((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hlam)
  have h2' : |g lam| ≤ 1 / ((lam : ℝ) ^ (c + 1)) :=
    hN₂ lam (((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hlam)
  calc
    |f lam + g lam| ≤ |f lam| + |g lam| := abs_add_le _ _
    _ ≤ 1 / ((lam : ℝ) ^ (c + 1)) + 1 / ((lam : ℝ) ^ (c + 1)) := add_le_add h1 h2'
    _ = 2 / ((lam : ℝ) * (lam : ℝ) ^ c) := by rw [pow_succ']; ring
    _ ≤ (lam : ℝ) / ((lam : ℝ) * (lam : ℝ) ^ c) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast h2
    _ = 1 / ((lam : ℝ) ^ c) := by field_simp [hlam_pos.ne']

lemma isNegligible_of_le_nonneg {f g : ℕ → ℝ} (hg : IsNegligible g) (lam₁ : ℕ)
    (hle : ∀ lam ≥ lam₁, 0 ≤ f lam ∧ f lam ≤ g lam) :
    IsNegligible f := by
  intro c
  obtain ⟨N₀, hN₀⟩ := hg c
  refine ⟨max lam₁ N₀, fun lam hlam => ?_⟩
  obtain ⟨h0, hfg⟩ := hle lam ((le_max_left _ _).trans hlam)
  rw [abs_of_nonneg h0]
  exact hfg.trans ((le_abs_self _).trans (hN₀ lam ((le_max_right _ _).trans hlam)))

/-- Master super-logarithmic negligibility lemma: if `0 ≤ f(λ) ≤ λ^B · 2^{-E(λ)}` for large `λ`
and `E(λ) = ω(log₂ λ)`, then `IsNegligible f`. -/
lemma isNegligible_of_superlog_exp {f : ℕ → ℝ} (B lam₁ : ℕ) (E : ℕ → ℝ)
    (hbnd : ∀ lam ≥ lam₁, 0 ≤ f lam ∧ f lam ≤ (lam : ℝ) ^ B * (2 : ℝ) ^ (-E lam))
    (hsuper : ∀ K : ℝ, 0 < K → ∃ lam₂ : ℕ, ∀ lam ≥ lam₂, K * Real.logb 2 (lam : ℝ) ≤ E lam) :
    IsNegligible f := by
  intro c
  obtain ⟨lam₂, hlam₂⟩ := hsuper ((B + c + 1 : ℕ) : ℝ) (by positivity)
  refine ⟨max 2 (max lam₁ lam₂), fun lam hlam => ?_⟩
  have h2 : 2 ≤ lam := (le_max_left 2 _).trans hlam
  have hl1 : lam₁ ≤ lam := ((le_max_left lam₁ lam₂).trans (le_max_right 2 _)).trans hlam
  have hl2 : lam₂ ≤ lam := ((le_max_right lam₁ lam₂).trans (le_max_right 2 _)).trans hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
  obtain ⟨hf0, hfle⟩ := hbnd lam hl1
  rw [abs_of_nonneg hf0]
  have hE_ge : (((B + c : ℕ) : ℝ)) * Real.logb 2 (lam : ℝ) ≤ E lam := by
    have hlog_nn : 0 ≤ Real.logb 2 (lam : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ lam by omega))
    have h1 : (((B + c : ℕ) : ℝ)) * Real.logb 2 (lam : ℝ) ≤
        (((B + c + 1 : ℕ) : ℝ)) * Real.logb 2 (lam : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hlog_nn
      push_cast; linarith
    exact h1.trans (hlam₂ lam hl2)
  have hpow2 : (2 : ℝ) ^ (-E lam) ≤ ((lam : ℝ) ^ (B + c))⁻¹ := by
    calc
      (2 : ℝ) ^ (-E lam)
        ≤ (2 : ℝ) ^ (-((((B + c : ℕ) : ℝ)) * Real.logb 2 (lam : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hE_ge)
      _ = ((2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * (((B + c : ℕ) : ℝ))))⁻¹ := by
            rw [Real.rpow_neg (by norm_num)]
            congr 2; ring
      _ = ((lam : ℝ) ^ (B + c))⁻¹ := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos,
                Real.rpow_natCast]
  calc
    f lam ≤ (lam : ℝ) ^ B * (2 : ℝ) ^ (-E lam) := hfle
    _ ≤ (lam : ℝ) ^ B * ((lam : ℝ) ^ (B + c))⁻¹ :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = 1 / ((lam : ℝ) ^ c) := by
        rw [pow_add]
        field_simp [hlam_pos.ne']

/-- Since `e ≥ 2`, `Real.exp (-u) ≤ (2 : ℝ) ^ (-u)` for every `u ≥ 0`. -/
lemma exp_neg_le_two_rpow_neg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (2 : ℝ) ^ (-u) := by
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp 1
      linarith
    have := Real.log_le_log (by norm_num) h2_le_e
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-! ## Asymptotic Growth, Circuit Compaction, `SchemeLHE`, and Calibrated Closure Bounds -/

open scoped Classical

lemma pow_four_le_two_pow {a : ℕ} (ha : 16 ≤ a) : a ^ 4 ≤ 2 ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => decide
  | succ d ih =>
      let m := 16 + d
      have hm16 : 16 ≤ m := by dsimp [m]; omega
      have h0 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
      have h1 : m ≤ m ^ 3 := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have htail : 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ m ^ 4 := by
        calc
          4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 ≤ 15 * m ^ 3 := by omega
          _ ≤ m * m ^ 3 := Nat.mul_le_mul_right (m ^ 3) (by omega)
          _ = m ^ 4 := by ring
      calc
        (16 + (d + 1)) ^ 4 = (m + 1) ^ 4 := by dsimp [m]; ring
        _ = m ^ 4 + (4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) := by ring
        _ ≤ m ^ 4 + m ^ 4 := Nat.add_le_add_left htail _
        _ = 2 * m ^ 4 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (16 + (d + 1)) := by rw [← pow_succ']; dsimp [m]; rw [Nat.add_assoc]

lemma pow_five_le_two_pow {a : ℕ} (ha : 32 ≤ a) : a ^ 5 ≤ 2 ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero => decide
  | succ d ih =>
      let m := 32 + d
      have hm32 : 32 ≤ m := by dsimp [m]; omega
      have h0 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
      have h1 : m ≤ m ^ 4 := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h2 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h3 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have htail : 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 ≤ m ^ 5 := by
        calc
          5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 ≤ 31 * m ^ 4 := by omega
          _ ≤ m * m ^ 4 := Nat.mul_le_mul_right (m ^ 4) (by omega)
          _ = m ^ 5 := by ring
      calc
        (32 + (d + 1)) ^ 5 = (m + 1) ^ 5 := by dsimp [m]; ring
        _ = m ^ 5 + (5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1) := by ring
        _ ≤ m ^ 5 + m ^ 5 := Nat.add_le_add_left htail _
        _ = 2 * m ^ 5 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (32 + (d + 1)) := by rw [← pow_succ']; dsimp [m]; rw [Nat.add_assoc]

lemma log_two_pos_sec : (0 : ℝ) < Real.log 2 := by
  by_contra hle
  push Not at hle
  have h1 : (2 : ℝ) ^ ((1 : ℕ) : ℝ) = (2 : ℝ) := by
    rw [Real.rpow_natCast]; norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have hexp : Real.exp (Real.log 2 * ((1 : ℕ) : ℝ)) ≤ Real.exp 0 :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  rw [Real.exp_zero, h1] at hexp
  norm_num at hexp

lemma logb_two_le_of_le_rpow {x y : ℝ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ y) :
    Real.logb 2 x ≤ y := by
  unfold Real.logb
  have hlog2 : 0 < Real.log 2 := log_two_pos_sec
  rw [div_le_iff₀ hlog2]
  have h1 := Real.log_le_log hx h
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at h1
  linarith

lemma le_rpow_of_logb_two_le {x y : ℝ} (hx : 0 < x) (h : Real.logb 2 x ≤ y) :
    x ≤ (2 : ℝ) ^ y := by
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma rpow_le_of_le_logb_two {x y : ℝ} (hx : 0 < x) (h : y ≤ Real.logb 2 x) :
    (2 : ℝ) ^ y ≤ x := by
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma rpow_mono_base_sec {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : 0 ≤ e) :
    x ^ e ≤ y ^ e := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Real.log_le_log hx hxy) he)

lemma logb_two_le_sqrt {x : ℝ} (hx : 64 ≤ x) : Real.logb 2 x ≤ Real.sqrt x := by
  have h2q : ∀ j : ℕ, 2 * (4 + j) + 2 ≤ 2 ^ (4 + j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
        rw [show 4 + (j + 1) = (4 + j) + 1 by omega, pow_succ']
        have : 2 * ((4 + j) + 1) + 2 ≤ 2 * (2 * (4 + j) + 2) := by omega
        exact this.trans (Nat.mul_le_mul_left 2 ih)
  let u := Real.sqrt x
  have hu8 : (8 : ℝ) ≤ u := by
    have h64 : (8 : ℝ) = Real.sqrt 64 := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h64]
    exact Real.sqrt_le_sqrt hx
  let k := Nat.floor u
  have hk8 : 8 ≤ k := Nat.le_floor (by exact_mod_cast hu8)
  have hku : (k : ℝ) ≤ u := Nat.floor_le (by linarith)
  have huk1 : u ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one u).le
  have hk_pow : k + 1 ≤ 2 ^ (k / 2) := by
    have hq4 : 4 ≤ k / 2 := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hq4
    have hj_ineq := h2q j
    rw [← hj] at hj_ineq
    exact (show k + 1 ≤ 2 * (k / 2) + 2 by omega).trans hj_ineq
  have hx_le : x ≤ (2 : ℝ) ^ u := by
    have hx_sq : x = u ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hnat : (k + 1) ^ 2 ≤ 2 ^ k := by
      calc
        (k + 1) ^ 2 ≤ (2 ^ (k / 2)) ^ 2 := Nat.pow_le_pow_left hk_pow 2
        _ = 2 ^ ((k / 2) * 2) := (pow_mul 2 (k / 2) 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    calc
      x = u ^ 2 := hx_sq
      _ ≤ (((k + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) huk1 2
      _ = (((k + 1) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hku
  exact logb_two_le_of_le_rpow (by linarith) hx_le

lemma prmLambda_ge_cube {a dStar : ℕ} (ha : 16 ≤ a) (hd4 : 4 ≤ dStar) :
    a ^ 3 ≤ prmLambda a dStar := by
  unfold prmLambda
  refine le_min ?_ ?_
  · calc
      a ^ 3 ≤ 4 * prmLSum a := by unfold prmLSum; omega
      _ = prmLSum a * 4 := by ring
      _ ≤ prmLSum a * dStar := Nat.mul_le_mul_left _ hd4
  · have h4 : a ^ 4 ≤ 2 ^ a := pow_four_le_two_pow ha
    rw [Nat.le_div_iff_mul_le (by omega : 0 < a)]
    calc a ^ 3 * a = a ^ 4 := by ring
      _ ≤ 2 ^ a := h4

lemma rpow_eps_ge_cube {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ n₀ : ℕ, 2 ^ a ≤ n₀ → ((a ^ 3 : ℕ) : ℝ) ≤ (n₀ : ℝ) ^ ε₀ := by
  refine ⟨Nat.ceil (32 / ε₀ + 16 / (ε₀ ^ 4)) + 1, fun a ha n₀ hn₀ => ?_⟩
  have ha_real : 32 / ε₀ + 16 / (ε₀ ^ 4) ≤ (a : ℝ) := by
    have h1 : Nat.ceil (32 / ε₀ + 16 / (ε₀ ^ 4)) ≤ a := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have ha1 : 32 / ε₀ ≤ (a : ℝ) := by
    have : 0 ≤ 16 / (ε₀ ^ 4) := by positivity
    linarith
  have ha2 : 16 / (ε₀ ^ 4) ≤ (a : ℝ) := by
    have : 0 ≤ 32 / ε₀ := by positivity
    linarith
  have haε_32 : (32 : ℝ) ≤ (a : ℝ) * ε₀ := (div_le_iff₀ hε).mp ha1
  let b := Nat.floor ((a : ℝ) * ε₀)
  have hb32 : 32 ≤ b := Nat.le_floor (by exact_mod_cast haε_32)
  have hb_le : (b : ℝ) ≤ (a : ℝ) * ε₀ := Nat.floor_le (by linarith)
  have hb_ge : ((a : ℝ) * ε₀) / 2 ≤ (b : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((a : ℝ) * ε₀)
    have : (a : ℝ) * ε₀ - 1 ≤ (b : ℝ) := by linarith
    linarith
  have hb4_2b : ((b ^ 4 : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast pow_four_le_two_pow (by omega : 16 ≤ b)
  have h2a_pos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by positivity
  calc
    ((a ^ 3 : ℕ) : ℝ)
      = (a : ℝ) ^ 3 := by push_cast; rfl
    _ ≤ ((ε₀ ^ 4) / 16) * (a : ℝ) ^ 4 := by
          have h16 : (16 : ℝ) ≤ (a : ℝ) * ε₀ ^ 4 := (div_le_iff₀ (by positivity)).mp ha2
          have ha_nn : (0 : ℝ) ≤ (a : ℝ) ^ 3 := by positivity
          nlinarith
    _ = (((a : ℝ) * ε₀) / 2) ^ 4 := by ring
    _ ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hb_ge 4
    _ = ((b ^ 4 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 ^ b : ℕ) : ℝ) := hb4_2b
    _ = (2 : ℝ) ^ (b : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ ((a : ℝ) * ε₀) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_le
    _ = (((2 ^ a : ℕ) : ℝ)) ^ ε₀ := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
          push_cast; rfl
    _ ≤ (n₀ : ℝ) ^ ε₀ := rpow_mono_base_sec h2a_pos (by exact_mod_cast hn₀) hε.le

lemma eventually_poly_to_all {f : ℕ → ℕ} {C₀ d lam₁ : ℕ}
    (h : ∀ lam ≥ lam₁, f lam ≤ C₀ * lam ^ d) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ lam : ℕ, 1 ≤ lam → f lam ≤ C * lam ^ d := by
  let M_fin := ∑ j ∈ Finset.range lam₁, f j
  refine ⟨M_fin + C₀ + 1, by omega, fun lam hlam1 => ?_⟩
  have hpow1 : 1 ≤ lam ^ d := Nat.one_le_pow d lam hlam1
  by_cases hlt : lam < lam₁
  · have hle_sum : f lam ≤ M_fin :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
    calc
      f lam ≤ M_fin * 1 := by omega
      _ ≤ M_fin * lam ^ d := Nat.mul_le_mul_left M_fin hpow1
      _ ≤ (M_fin + C₀ + 1) * lam ^ d := Nat.mul_le_mul_right _ (by omega)
  · calc
      f lam ≤ C₀ * lam ^ d := h lam (Nat.le_of_not_lt hlt)
      _ ≤ (M_fin + C₀ + 1) * lam ^ d := Nat.mul_le_mul_right _ (by omega)

lemma isNegligible_ite_one {g : ℕ → ℝ} (lam₁ : ℕ)
    (hg_nn : ∀ lam ≥ lam₁, 0 ≤ g lam) (hg : IsNegligible g) :
    IsNegligible (fun lam => if lam < lam₁ then (1 : ℝ) else g lam) := by
  refine isNegligible_of_le_nonneg hg lam₁ fun lam hlam => ?_
  rw [if_neg (by omega)]
  exact ⟨hg_nn lam hlam, le_rfl⟩

lemma adv_le_one_sec {α : Type*} (d₁ d₀ : FinDist α) (D : FinDist.Distinguisher α) :
    FinDist.adv d₁ d₀ D.acc ≤ 1 := by
  unfold FinDist.adv
  have h1_0 : 0 ≤ d₁.expect D.acc := FinDist.expect_nonneg d₁ D.acc_nonneg
  have h1_1 : d₁.expect D.acc ≤ 1 :=
    (FinDist.expect_mono d₁ D.acc_le_one).trans (by rw [FinDist.expect_const])
  have h0_0 : 0 ≤ d₀.expect D.acc := FinDist.expect_nonneg d₀ D.acc_nonneg
  have h0_1 : d₀.expect D.acc ≤ 1 :=
    (FinDist.expect_mono d₀ D.acc_le_one).trans (by rw [FinDist.expect_const])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Active-Input Circuit Compaction, 2-Hop Adapter, and `SchemeLHE` -/

private lemma piFin_eq_piFintype_sec : ∀ {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ds : Fin m → FinDist α),
    FinDist.piFin ds = FinDist.piFintype ds
  | 0, α, _, _, ds => by
      ext f
      unfold FinDist.piFin
      have hf : f = Fin.elim0 := by ext i; exact Fin.elim0 i
      subst hf
      rw [← FinDist.prob_eq_pmf, FinDist.prob, FinDist.expect_pure, if_pos rfl,
        FinDist.pmf_piFintype]
      simp
  | m + 1, α, _, _, ds => by
      ext f
      unfold FinDist.piFin
      rw [FinDist.pmf_bind, piFin_eq_piFintype_sec (fun i => ds i.succ),
        FinDist.pmf_piFintype, Fin.prod_univ_succ, FinDist.expect_fintype]
      rw [Finset.sum_eq_single (f 0)]
      · congr 1
        rw [FinDist.pmf_map_fintype]
        have hfilt :
            Finset.univ.filter (fun xs : Fin m → α => Fin.cons (f 0) xs = f) = {Fin.tail f} := by
          ext xs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; ext i; have := congrFun h i.succ; simpa [Fin.tail] using this
          · intro h; subst h; exact Fin.cons_self_tail f
        rw [hfilt, Finset.sum_singleton, FinDist.pmf_piFintype]
        rfl
      · intro x₀ _ hne
        rw [FinDist.pmf_map_fintype]
        have hemp :
            Finset.univ.filter (fun xs : Fin m → α => Fin.cons x₀ xs = f) = ∅ := by
          ext xs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hne (congrFun h 0)
        rw [hemp, Finset.sum_empty, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Marginalizing an independent product `FinDist.piFin ds` along any injection `emb : Fin μ' ↪ Fin μ`
yields `FinDist.piFin (fun k => ds (emb k))`. -/
lemma piFin_map_embedding {μ μ' : ℕ} {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (ds : Fin μ → FinDist α) (emb : Fin μ' ↪ Fin μ) :
    (FinDist.piFin ds).map (fun f (k : Fin μ') => f (emb k)) =
      FinDist.piFin (fun k => ds (emb k)) := by
  rw [piFin_eq_piFintype_sec ds, piFin_eq_piFintype_sec (fun k => ds (emb k))]
  ext sub
  rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype]
  let S_img : Finset (Fin μ) := Finset.univ.image emb
  let S_rest : Finset (Fin μ) := Finset.univ \ S_img
  have hdisj : Disjoint S_img S_rest := Finset.disjoint_sdiff
  have hunion : S_img ∪ S_rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  -- Bijection between `{f : Fin μ → α // (fun k => f (emb k)) = sub}` and `(S_rest → α)`:
  let buildF (rest : {i // i ∈ S_rest} → α) : Fin μ → α :=
    fun i =>
      if hi : i ∈ S_img then
        sub (Classical.choose (Finset.mem_image.mp hi))
      else
        rest ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hbuild_emb : ∀ (rest : {i // i ∈ S_rest} → α) (k : Fin μ'), buildF rest (emb k) = sub k := by
    intro rest k
    dsimp [buildF]
    have hmem : emb k ∈ S_img := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    rw [dif_pos hmem]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
    exact congrArg sub (emb.injective hspec)
  have hbij :
      (∑ f ∈ Finset.univ.filter (fun f : Fin μ → α => (fun k => f (emb k)) = sub),
        (FinDist.piFintype ds).pmf f) =
      ∑ rest : {i // i ∈ S_rest} → α, (FinDist.piFintype ds).pmf (buildF rest) := by
    let F_sub : Finset (Fin μ → α) :=
      (Finset.univ : Finset (Fin μ → α)).filter (fun f => (fun k => f (emb k)) = sub)
    let U_rest : Finset ({i // i ∈ S_rest} → α) := Finset.univ
    have h1 :
        (∑ rest ∈ U_rest, (FinDist.piFintype ds).pmf (buildF rest)) =
          ∑ f ∈ F_sub, (FinDist.piFintype ds).pmf f :=
      Finset.sum_bij (s := U_rest) (t := F_sub)
        (fun rest _ => buildF rest)
        (fun rest _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext (hbuild_emb rest)⟩)
        (fun r₁ _ r₂ _ hEq => by
          ext ⟨i, hi⟩
          have hnot : i ∉ S_img := (Finset.mem_sdiff.mp hi).2
          have := congrFun hEq i
          simpa [buildF, hnot] using this)
        (fun f hf => by
          have hf_eq : (fun k => f (emb k)) = sub := (Finset.mem_filter.mp hf).2
          refine ⟨fun i => f i.1, Finset.mem_univ _, ?_⟩
          ext i
          dsimp [buildF]
          split_ifs with hi
          · have hspec := (Classical.choose_spec (Finset.mem_image.mp hi)).2
            have hf_sub : ∀ k, f (emb k) = sub k := congrFun hf_eq
            rw [← hf_sub, hspec]
          · rfl)
        (fun _ _ => rfl)
    exact h1.symm
  rw [hbij]
  have hfactor : ∀ rest : {i // i ∈ S_rest} → α,
      (FinDist.piFintype ds).pmf (buildF rest) =
      (∏ k : Fin μ', (ds (emb k)).pmf (sub k)) *
      (∏ i : {i // i ∈ S_rest}, (ds i.1).pmf (rest i)) := by
    intro rest
    rw [FinDist.pmf_piFintype, ← hunion, Finset.prod_union hdisj]
    congr 1
    · dsimp [S_img]
      rw [Finset.prod_image (fun x _ y _ h => emb.injective h)]
      refine Finset.prod_congr rfl fun k _ => by rw [hbuild_emb]
    · rw [← Finset.prod_coe_sort S_rest]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hnot : i ∉ S_img := (Finset.mem_sdiff.mp hi).2
      dsimp [buildF]
      rw [dif_neg hnot]
  simp_rw [hfactor, ← Finset.mul_sum]
  have hrest_one :
      (∑ rest : {i // i ∈ S_rest} → α,
        ∏ i : {i // i ∈ S_rest}, (ds i.1).pmf (rest i)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 := (ds i.1).expect_const 1
    unfold FinDist.expect Finsupp.sum at h1
    simp only [mul_one] at h1
    rw [← h1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    exact Finsupp.notMem_support_iff.mp hx
  rw [hrest_one, mul_one]

/-- Predicate that a `GateOp` uses only `.pass` and `.xorGate` (`𝔽₂`-linear gate). -/
def GateOp.IsLinear {w : ℕ} : GateOp w → Prop
  | .pass _ => True
  | .xorGate _ _ => True
  | .nandGate _ _ => False

/-- Predicate that a `LayeredCircuit` is `𝔽₂`-linear (`SchemeLHE`, `Corollary 7.6(b)`). -/
def LayeredCircuit.IsLinear {μ L : ℕ} (C : LayeredCircuit μ L) : Prop :=
  ∀ (τ : Fin L) (j : Fin (C.width τ.succ)), (C.gates τ j).IsLinear

private def gateOpSupport {w : ℕ} : GateOp w → Finset (Fin w)
  | .pass i => {i}
  | .xorGate i₀ i₁ => {i₀, i₁}
  | .nandGate i₀ i₁ => {i₀, i₁}

private lemma card_gateOpSupport_le_two {w : ℕ} (op : GateOp w) :
    (gateOpSupport op).card ≤ 2 := by
  cases op with
  | pass i => simp [gateOpSupport]
  | xorGate i₀ i₁ =>
      dsimp [gateOpSupport]
      exact (Finset.card_insert_le _ _).trans (by simp)
  | nandGate i₀ i₁ =>
      dsimp [gateOpSupport]
      exact (Finset.card_insert_le _ _).trans (by simp)

private def remapGateOp {w w' : ℕ} (f : Fin w → Fin w') : GateOp w → GateOp w'
  | .pass i => .pass (f i)
  | .xorGate i₀ i₁ => .xorGate (f i₀) (f i₁)
  | .nandGate i₀ i₁ => .nandGate (f i₀) (f i₁)

private lemma hpure_map_sec {α β : Type*} (x : α) (g : α → β) :
    (FinDist.pure x).map g = FinDist.pure (g x) := by
  ext y
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
  unfold FinDist.prob
  rw [FinDist.expect_pure, FinDist.expect_pure]

private lemma hpure_bind_sec {α β : Type*} (x : α) (g : α → FinDist β) :
    (FinDist.pure x).bind g = g x := by
  ext y
  rw [FinDist.pmf_bind, FinDist.expect_pure]

private lemma finDist_bind_assoc_sec {α β γ : Type*} (d : FinDist α)
    (f : α → FinDist β) (g : β → FinDist γ) :
    (d.bind f).bind g = d.bind (fun a => (f a).bind g) := by
  ext c
  simp only [FinDist.pmf_bind, FinDist.expect_bind]

/-- Active-input compaction: every `C : LayeredCircuit μ L` (`1 ≤ μ`) reads at most
`μ' ≤ 2 * C.size + 1` input wires, and restricts along an injection `emb : Fin μ' ↪ Fin μ` to
`C' : LayeredCircuit μ' L` with identical size, linearity, plaintext semantics, and homomorphic
evaluation distributions under `leveledEval`, `cyclicEvalHop`, and `bootEvalHop`. -/
lemma LayeredCircuit.exists_active_compaction {μ L : ℕ} (hμ : 1 ≤ μ) (C : LayeredCircuit μ L) :
    ∃ (μ' : ℕ) (_hμ'1 : 1 ≤ μ') (_hμ'le : μ' ≤ 2 * C.size + 1)
      (emb : Fin μ' ↪ Fin μ) (C' : LayeredCircuit μ' L),
      C'.size = C.size ∧
      (C.IsLinear → C'.IsLinear) ∧
      (∀ b : Fin μ → F2, C'.eval (fun k => b (emb k)) = C.eval b) ∧
      (∀ {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (evk : FullLeveledEvk a n₀ cfg L)
        (cts : Fin μ → Ct n₀ (2 ^ a)),
        leveledEval cfg evk C cts = leveledEval cfg evk C' (fun k => cts (emb k))) ∧
      (∀ {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (evk : CyclicFHEEvk a n₀ cfg)
        (cts : Fin μ → Ct (2 ^ a) (2 ^ a)),
        cyclicEvalHop cfg evk C cts = cyclicEvalHop cfg evk C' (fun k => cts (emb k))) ∧
      (∀ {a n₀ : ℕ} (ha : 1 ≤ a) (cfg : EncodingConfig a n₀) (evk : BootFHEEvk a n₀ cfg)
        (cts : Fin μ → Ct (2 ^ a) (2 ^ a)),
        bootEvalHop ha cfg evk C cts = bootEvalHop ha cfg evk C' (fun k => cts (emb k))) := by
  cases L with
  | zero =>
      let i_out : Fin μ := Fin.cast C.width_zero C.outWire
      let emb : Fin 1 ↪ Fin μ :=
        ⟨fun _ => i_out, fun x y _ => Subsingleton.elim x y⟩
      let C' : LayeredCircuit 1 0 :=
        { width := fun _ => 1
          width_zero := rfl
          width_last_pos := by decide
          gates := fun τ => Fin.elim0 τ
          outWire := ⟨0, by decide⟩ }
      refine ⟨1, le_rfl, by omega, emb, C', rfl, fun _ τ => Fin.elim0 τ, ?_, ?_, ?_, ?_⟩
      · intro b
        unfold LayeredCircuit.eval
        change C'.layerVals (fun k => b (emb k)) ⟨0, Nat.zero_lt_succ 0⟩ C'.outWire =
          C.layerVals b ⟨0, Nat.zero_lt_succ 0⟩ C.outWire
        rw [LayeredCircuit.layerVals, LayeredCircuit.layerVals]
        rfl
      · intro a n₀ cfg evk cts
        unfold leveledEval
        have hlhs : ∀ cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a),
            (evalLayersHom cfg evk.levels C cts₀ (Fin.last 0)).map (fun f => f C.outWire) =
              FinDist.pure (cts₀ i_out) := by
          intro cts₀
          change (evalLayersHom cfg evk.levels C cts₀ ⟨0, Nat.zero_lt_succ 0⟩).map
            (fun f => f C.outWire) = FinDist.pure (cts₀ i_out)
          rw [evalLayersHom, hpure_map_sec]
        have hrhs : ∀ cts₀ : Fin 1 → Ct (2 ^ a) (2 ^ a),
            (evalLayersHom cfg evk.levels C' cts₀ (Fin.last 0)).map (fun f => f C'.outWire) =
              FinDist.pure (cts₀ ⟨0, by decide⟩) := by
          intro cts₀
          change (evalLayersHom cfg evk.levels C' cts₀ ⟨0, Nat.zero_lt_succ 0⟩).map
            (fun f => f C'.outWire) = FinDist.pure (cts₀ ⟨0, by decide⟩)
          rw [evalLayersHom, hpure_map_sec]
          rfl
        simp_rw [hlhs, hrhs]
        have hmap_lhs :
            ((FinDist.piFin fun i : Fin μ => evalRef cfg evk.K_in (cts i)).bind fun cts₀ =>
              FinDist.pure (cts₀ i_out)) =
            ((FinDist.piFin fun i : Fin μ => evalRef cfg evk.K_in (cts i)).map
              (fun cts₀ (k : Fin 1) => cts₀ (emb k))).map (fun sub => sub ⟨0, by decide⟩) := by
          ext ct_y
          rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_bind,
            FinDist.prob_map, FinDist.prob_map]
          unfold FinDist.prob
          refine FinDist.expect_congr _ fun cts₀ _ => ?_
          rw [FinDist.expect_pure]; rfl
        have hmap_rhs :
            ((FinDist.piFin fun k : Fin 1 => evalRef cfg evk.K_in (cts (emb k))).bind fun cts₀ =>
              FinDist.pure (cts₀ ⟨0, by decide⟩)) =
            (FinDist.piFin fun k : Fin 1 => evalRef cfg evk.K_in (cts (emb k))).map
              (fun sub => sub ⟨0, by decide⟩) := by
          ext ct_y
          rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_bind, FinDist.prob_map]
          unfold FinDist.prob
          refine FinDist.expect_congr _ fun cts₀ _ => ?_
          rw [FinDist.expect_pure]
        rw [hmap_lhs, hmap_rhs, piFin_map_embedding]
      · intro a n₀ cfg evk cts
        unfold cyclicEvalHop
        change (evalLayersHom cfg _ C cts ⟨0, Nat.zero_lt_succ 0⟩).bind _ =
          (evalLayersHom cfg _ C' (fun k => cts (emb k)) ⟨0, Nat.zero_lt_succ 0⟩).bind _
        rw [evalLayersHom, evalLayersHom, hpure_bind_sec, hpure_bind_sec]
        rfl
      · intro a n₀ ha cfg evk cts
        unfold bootEvalHop
        change (bootEvalLayers ha cfg evk C cts ⟨0, Nat.zero_lt_succ 0⟩).map _ =
          (bootEvalLayers ha cfg evk C' (fun k => cts (emb k)) ⟨0, Nat.zero_lt_succ 0⟩).map _
        rw [bootEvalLayers, bootEvalLayers, hpure_map_sec, hpure_map_sec]
        rfl
  | succ L' =>
      let τ₀ : Fin (L' + 1) := ⟨0, Nat.zero_lt_succ L'⟩
      let S : Finset (Fin μ) :=
        insert ⟨0, by omega⟩
          ((Finset.univ : Finset (Fin (C.width τ₀.succ))).biUnion fun j =>
            (gateOpSupport (C.gates τ₀ j)).image (Fin.cast C.width_zero))
      let μ' := S.card
      have h0_mem : (⟨0, by omega⟩ : Fin μ) ∈ S := Finset.mem_insert_self _ _
      have hμ'1 : 1 ≤ μ' := Finset.card_pos.mpr ⟨_, h0_mem⟩
      have hμ'le : μ' ≤ 2 * C.size + 1 := by
        have hc1 : S.card ≤ 1 +
            ((Finset.univ : Finset (Fin (C.width τ₀.succ))).biUnion fun j =>
              (gateOpSupport (C.gates τ₀ j)).image (Fin.cast C.width_zero)).card :=
          (Finset.card_insert_le _ _).trans (by omega)
        have hc2 :
            ((Finset.univ : Finset (Fin (C.width τ₀.succ))).biUnion fun j =>
              (gateOpSupport (C.gates τ₀ j)).image (Fin.cast C.width_zero)).card ≤
            ∑ _j : Fin (C.width τ₀.succ), 2 := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
          exact Finset.card_image_le.trans (card_gateOpSupport_le_two _)
        have hc2' :
            ((Finset.univ : Finset (Fin (C.width τ₀.succ))).biUnion fun j =>
              (gateOpSupport (C.gates τ₀ j)).image (Fin.cast C.width_zero)).card ≤
            C.width τ₀.succ * 2 := by
          simpa using hc2
        have hw1_le : C.width τ₀.succ ≤ C.size := by
          unfold LayeredCircuit.size
          exact Finset.single_le_sum (f := fun τ : Fin (L' + 1) => C.width τ.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ₀)
        dsimp [μ']
        omega
      let eS : {x // x ∈ S} ≃ Fin μ' := Finset.equivFin S
      let emb : Fin μ' ↪ Fin μ :=
        ⟨fun k => (eS.symm k).1,
         fun k₁ k₂ h => eS.symm.injective (Subtype.ext h)⟩
      let liftIdx (i : Fin (C.width τ₀.castSucc)) : Fin μ' :=
        if hi : Fin.cast C.width_zero i ∈ S then
          eS ⟨Fin.cast C.width_zero i, hi⟩
        else
          ⟨0, by omega⟩
      have hemb_lift : ∀ (i : Fin (C.width τ₀.castSucc)),
          Fin.cast C.width_zero i ∈ S →
          emb (liftIdx i) = Fin.cast C.width_zero i := by
        intro i hi
        dsimp [liftIdx]
        rw [dif_pos hi]
        change (eS.symm (eS ⟨Fin.cast C.width_zero i, hi⟩)).1 = Fin.cast C.width_zero i
        rw [Equiv.symm_apply_apply]
      have hmem_supp : ∀ (j : Fin (C.width τ₀.succ)) (i : Fin (C.width τ₀.castSucc)),
          i ∈ gateOpSupport (C.gates τ₀ j) → Fin.cast C.width_zero i ∈ S := by
        intro j i hi
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hi⟩)
      let remapGate0 (j : Fin (C.width τ₀.succ)) : GateOp μ' :=
        remapGateOp liftIdx (C.gates τ₀ j)
      let width' : Fin ((L' + 1) + 1) → ℕ
        | ⟨0, _⟩ => μ'
        | ⟨t + 1, ht⟩ => C.width ⟨t + 1, ht⟩
      let C' : LayeredCircuit μ' (L' + 1) :=
        { width := width'
          width_zero := rfl
          width_last_pos := C.width_last_pos
          gates := fun ⟨r, hr⟩ =>
            match r with
            | 0 => remapGate0
            | r' + 1 => C.gates ⟨r' + 1, hr⟩
          outWire := C.outWire }
      have hgate0_val : ∀ (b : Fin μ → F2) (j : Fin (C.width τ₀.succ)),
          LayeredCircuit.evalGate (fun k : Fin μ' => b (emb k)) (remapGate0 j) =
            LayeredCircuit.evalGate
              (fun i : Fin (C.width ⟨0, Nat.zero_lt_succ (L' + 1)⟩) => b (Fin.cast C.width_zero i))
              (C.gates τ₀ j) := by
        intro b j
        have hm := hmem_supp j
        dsimp [remapGate0]
        cases hg : C.gates τ₀ j with
        | pass i =>
            rw [hg] at hm
            dsimp [remapGateOp, LayeredCircuit.evalGate]
            rw [hemb_lift i (hm i (by simp [gateOpSupport]))]
        | xorGate i₀ i₁ =>
            rw [hg] at hm
            dsimp [remapGateOp, LayeredCircuit.evalGate]
            rw [hemb_lift i₀ (hm i₀ (by simp [gateOpSupport])),
                hemb_lift i₁ (hm i₁ (by simp [gateOpSupport]))]
        | nandGate i₀ i₁ =>
            rw [hg] at hm
            dsimp [remapGateOp, LayeredCircuit.evalGate]
            rw [hemb_lift i₀ (hm i₀ (by simp [gateOpSupport])),
                hemb_lift i₁ (hm i₁ (by simp [gateOpSupport]))]
      have hlayer_vals : ∀ (b : Fin μ → F2) (r : ℕ) (hr : r ≤ L'),
          C'.layerVals (fun k => b (emb k)) ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ =
            C.layerVals b ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ := by
        intro b r
        induction r with
        | zero =>
            intro _
            rw [LayeredCircuit.layerVals, LayeredCircuit.layerVals,
                LayeredCircuit.layerVals, LayeredCircuit.layerVals]
            ext j
            exact hgate0_val b j
        | succ r ihr =>
            intro hr
            conv_lhs => rw [LayeredCircuit.layerVals]
            conv_rhs => rw [LayeredCircuit.layerVals]
            rw [ihr (le_of_lt hr)]
      have hgate0_hom : ∀ {a n₀ : ℕ} (cfg : EncodingConfig a n₀) (evk₀ : LevelEvk a n₀ cfg)
          (cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a)) (j : Fin (C.width τ₀.succ)),
          evalGateHom cfg evk₀ (fun k : Fin μ' => cts₀ (emb k)) (remapGate0 j) =
            evalGateHom cfg evk₀
              (fun i : Fin (C.width ⟨0, Nat.zero_lt_succ (L' + 1)⟩) =>
                cts₀ (Fin.cast C.width_zero i))
              (C.gates τ₀ j) := by
        intro a n₀ cfg evk₀ cts₀ j
        have hm := hmem_supp j
        dsimp [remapGate0]
        cases hg : C.gates τ₀ j with
        | pass i =>
            rw [hg] at hm
            dsimp [remapGateOp, evalGateHom]
            rw [hemb_lift i (hm i (by simp [gateOpSupport]))]
        | xorGate i₀ i₁ =>
            rw [hg] at hm
            dsimp [remapGateOp, evalGateHom]
            rw [hemb_lift i₀ (hm i₀ (by simp [gateOpSupport])),
                hemb_lift i₁ (hm i₁ (by simp [gateOpSupport]))]
        | nandGate i₀ i₁ =>
            rw [hg] at hm
            dsimp [remapGateOp, evalGateHom]
            rw [hemb_lift i₀ (hm i₀ (by simp [gateOpSupport])),
                hemb_lift i₁ (hm i₁ (by simp [gateOpSupport]))]
      have hlayers_hom : ∀ {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
          (lvls : Fin (L' + 1) → LevelEvk a n₀ cfg)
          (cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a)) (r : ℕ) (hr : r ≤ L'),
          evalLayersHom cfg lvls C' (fun k => cts₀ (emb k))
              ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ =
            evalLayersHom cfg lvls C cts₀
              ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ := by
        intro a n₀ cfg lvls cts₀ r
        induction r with
        | zero =>
            intro _
            rw [evalLayersHom, evalLayersHom, evalLayersHom, evalLayersHom,
                hpure_bind_sec, hpure_bind_sec]
            exact congrArg FinDist.piFin (funext fun j => hgate0_hom cfg (lvls τ₀) cts₀ j)
        | succ r ihr =>
            intro hr
            conv_lhs => rw [evalLayersHom]
            conv_rhs => rw [evalLayersHom]
            rw [ihr (le_of_lt hr)]
      have hgate0_boot : ∀ {a n₀ : ℕ} (ha : 1 ≤ a) (cfg : EncodingConfig a n₀)
          (evk : BootFHEEvk a n₀ cfg)
          (cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a)) (j : Fin (C.width τ₀.succ)),
          bootEvalGateAndRefresh ha cfg evk (fun k : Fin μ' => cts₀ (emb k)) (remapGate0 j) =
            bootEvalGateAndRefresh ha cfg evk
              (fun i : Fin (C.width ⟨0, Nat.zero_lt_succ (L' + 1)⟩) =>
                cts₀ (Fin.cast C.width_zero i))
              (C.gates τ₀ j) := by
        intro a n₀ ha cfg evk cts₀ j
        dsimp only [bootEvalGateAndRefresh]
        rw [hgate0_hom]
      have hlayers_boot : ∀ {a n₀ : ℕ} (ha : 1 ≤ a) (cfg : EncodingConfig a n₀)
          (evk : BootFHEEvk a n₀ cfg)
          (cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a)) (r : ℕ) (hr : r ≤ L'),
          bootEvalLayers ha cfg evk C' (fun k => cts₀ (emb k))
              ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ =
            bootEvalLayers ha cfg evk C cts₀
              ⟨r + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le hr)⟩ := by
        intro a n₀ ha cfg evk cts₀ r
        induction r with
        | zero =>
            intro _
            rw [bootEvalLayers, bootEvalLayers, bootEvalLayers, bootEvalLayers,
                hpure_bind_sec, hpure_bind_sec]
            exact congrArg FinDist.piFin (funext fun j => hgate0_boot ha cfg evk cts₀ j)
        | succ r ihr =>
            intro hr
            conv_lhs => rw [bootEvalLayers]
            conv_rhs => rw [bootEvalLayers]
            rw [ihr (le_of_lt hr)]
      refine ⟨μ', hμ'1, hμ'le, emb, C', rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro hLin ⟨r, hr⟩ j
        cases r with
        | zero =>
            have h0 := hLin τ₀ j
            dsimp [C', remapGate0]
            cases hg : C.gates τ₀ j <;> simp [hg, remapGateOp, GateOp.IsLinear] at h0 ⊢
        | succ r' =>
            exact hLin ⟨r' + 1, hr⟩ j
      · intro b
        unfold LayeredCircuit.eval
        change C'.layerVals (fun k => b (emb k)) ⟨L' + 1, _⟩ C.outWire =
          C.layerVals b ⟨L' + 1, _⟩ C.outWire
        rw [hlayer_vals b L' le_rfl]
      · intro a n₀ cfg evk cts
        unfold leveledEval
        have h1 : ∀ cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a),
            (evalLayersHom cfg evk.levels C cts₀ (Fin.last (L' + 1))).map (fun f => f C.outWire) =
            (evalLayersHom cfg evk.levels C' (fun k => cts₀ (emb k)) (Fin.last (L' + 1))).map
              (fun f => f C'.outWire) := by
          intro cts₀
          change (evalLayersHom cfg evk.levels C cts₀ ⟨L' + 1, _⟩).map (fun f => f C.outWire) =
            (evalLayersHom cfg evk.levels C' (fun k => cts₀ (emb k)) ⟨L' + 1, _⟩).map
              (fun f => f C.outWire)
          rw [hlayers_hom cfg evk.levels cts₀ L' le_rfl]
        simp_rw [h1]
        have hpull :
            ((FinDist.piFin fun i : Fin μ => evalRef cfg evk.K_in (cts i)).bind fun cts₀ =>
              (evalLayersHom cfg evk.levels C' (fun k => cts₀ (emb k)) (Fin.last (L' + 1))).map
                fun f => f C'.outWire) =
            (((FinDist.piFin fun i : Fin μ => evalRef cfg evk.K_in (cts i)).map
              fun cts₀ k => cts₀ (emb k)).bind fun sub =>
              (evalLayersHom cfg evk.levels C' sub (Fin.last (L' + 1))).map
                fun f => f C'.outWire) := by
          ext y; simp only [FinDist.pmf_bind, FinDist.expect_map]
        rw [hpull, piFin_map_embedding]
      · intro a n₀ cfg evk cts
        unfold cyclicEvalHop
        change (evalLayersHom cfg _ C cts ⟨L' + 1, _⟩).bind _ =
          (evalLayersHom cfg _ C' (fun k => cts (emb k)) ⟨L' + 1, _⟩).bind _
        rw [← hlayers_hom cfg _ cts L' le_rfl]
        rfl
      · intro a n₀ ha cfg evk cts
        unfold bootEvalHop
        change (bootEvalLayers ha cfg evk C cts ⟨L' + 1, _⟩).map (fun f => f C.outWire) =
          (bootEvalLayers ha cfg evk C' (fun k => cts (emb k)) ⟨L' + 1, _⟩).map
            (fun f => f C.outWire)
        rw [← hlayers_boot ha cfg evk cts L' le_rfl]

/-- Build an `AdaptiveMultiHop` program that encrypts `r` fresh inputs `b : Fin r → F2` and passes
the accumulated context length `m'` (`m + r ≤ m'`) to a continuation. -/
private def encInputsProg {CTEval : Type} {t S_tot : ℕ} :
    ∀ (r m : ℕ), (Fin r → F2) →
      (∀ (m' : ℕ), m + r ≤ m' → AdaptiveMultiHop CTEval m' 0 t S_tot) →
      AdaptiveMultiHop CTEval m r t S_tot
  | 0, m, _b, cont => cont m (by omega)
  | r + 1, m, b, cont =>
      .encStep (b 0) fun _ct =>
        encInputsProg r (m + 1) (fun i => b i.succ) fun m' hm' =>
          cont m' (by omega)

private def appendCtxSec {α : Type} :
    ∀ {m r : ℕ}, (Fin m → α) → (Fin r → α) → Fin (m + r) → α
  | _m, 0, u, _v => fun idx => u ⟨idx.1, by have := idx.isLt; omega⟩
  | m, r + 1, u, v => fun idx =>
      appendCtxSec (m := m + 1) (r := r) (Fin.snoc u (v 0)) (fun i => v i.succ)
        ⟨idx.1, by have := idx.isLt; omega⟩

private lemma appendCtxSec_left {α : Type} :
    ∀ {r m : ℕ} (u : Fin m → α) (v : Fin r → α) (j : Fin m),
      appendCtxSec u v ⟨j.1, by have := j.isLt; omega⟩ = u j
  | 0, _m, u, _v, j => by simp [appendCtxSec]
  | r + 1, m, u, v, j => by
      simp only [appendCtxSec]
      have h := appendCtxSec_left (r := r) (m := m + 1)
        (Fin.snoc u (v 0)) (fun t => v t.succ) j.castSucc
      simpa using h

private lemma appendCtxSec_right {α : Type} :
    ∀ {r m : ℕ} (u : Fin m → α) (v : Fin r → α) (i : Fin r),
      appendCtxSec u v ⟨m + i.1, by have := i.isLt; omega⟩ = v i
  | 0, _m, _u, _v, i => Fin.elim0 i
  | r + 1, m, u, v, i => by
      refine Fin.cases ?_ ?_ i
      · simp only [appendCtxSec]
        have h := appendCtxSec_left (r := r) (m := m + 1)
          (Fin.snoc u (v 0)) (fun t => v t.succ) (Fin.last m)
        simpa using h
      · intro i'
        simp only [appendCtxSec]
        have h := appendCtxSec_right (r := r) (m := m + 1)
          (Fin.snoc u (v 0)) (fun t => v t.succ) i'
        have hidx :
            (⟨m + (i'.succ).1, by have := i'.isLt; simp; omega⟩ : Fin ((m + 1) + r)) =
            ⟨(m + 1) + i'.1, by have := i'.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hidx]
        exact h

/-- Any 2-hop non-adaptive evaluation experiment (`MultiHopFHESpec`) is bounded above by the
failure probability of a single `AdaptiveMultiHop` program (`μ'` inputs, `2` hops, size `|C₁| + |C₂|`). -/
lemma twoHop_prob_le_execAdaptiveMultiHop {CTEval : Type}
    {μ' L₁ L₂ : ℕ} (C₁ : LayeredCircuit μ' L₁) (C₂ : LayeredCircuit 1 L₂)
    (b' : Fin μ' → F2) :
    ∃ prog : AdaptiveMultiHop CTEval 0 μ' 2 (C₁.size + (C₂.size + 0)),
      ∀ (encConv : F2 → FinDist CTEval)
        (evalH : ∀ {arity L : ℕ}, LayeredCircuit arity L → (Fin arity → CTEval) → FinDist CTEval)
        (dec : CTEval → F2),
        (((FinDist.piFin fun i => encConv (b' i)).bind fun cts =>
          (evalH C₁ cts).bind fun ct₁ =>
            (evalH C₂ (fun _ => ct₁)).map fun ct₂ => (ct₁, ct₂)).prob
          (fun p => dec p.1 ≠ C₁.eval b' ∨ dec p.2 ≠ C₂.eval (fun _ => C₁.eval b'))) ≤
        (execAdaptiveMultiHop encConv (@evalH) dec Fin.elim0 Fin.elim0 prog).prob
          (fun ok => ok = false) := by
  let tailCont : ∀ (m' : ℕ), 0 + μ' ≤ m' →
      AdaptiveMultiHop CTEval m' 0 2 (C₁.size + (C₂.size + 0)) :=
    fun m' hm' =>
      .hopStep C₁ le_rfl (fun i => ⟨i.1, by have := i.isLt; omega⟩) fun _ct₁ =>
        .hopStep C₂ (by omega : C₂.size ≤ C₂.size + 0)
          (fun _ : Fin 1 => ⟨m', Nat.lt_succ_self m'⟩) fun _ct₂ =>
          .done
  refine ⟨encInputsProg μ' 0 b' tailCont, fun encConv evalH dec => ?_⟩
  have hexec_eq :
      ∀ (r m : ℕ) (f : Fin r → F2) (ctxCt : Fin m → CTEval) (ctxBit : Fin m → F2)
        (cont : ∀ (m' : ℕ), m + r ≤ m' →
          AdaptiveMultiHop CTEval m' 0 2 (C₁.size + (C₂.size + 0))),
        execAdaptiveMultiHop encConv (@evalH) dec ctxCt ctxBit (encInputsProg r m f cont) =
          (FinDist.piFin fun i => encConv (f i)).bind fun cts =>
            execAdaptiveMultiHop encConv (@evalH) dec
              (appendCtxSec ctxCt cts) (appendCtxSec ctxBit f) (cont (m + r) le_rfl) := by
    intro r
    induction r with
    | zero =>
        intro m f ctxCt ctxBit cont
        unfold encInputsProg FinDist.piFin
        ext ok
        rw [FinDist.pmf_bind, FinDist.expect_pure]
        have hm0 : m + 0 = m := Nat.add_zero m
        have hgen0 : ∀ (m₁ m₂ : ℕ) (hEq : m₁ = m₂)
            (c₁ : Fin m₁ → CTEval) (c₂ : Fin m₂ → CTEval)
            (b₁ : Fin m₁ → F2) (b₂ : Fin m₂ → F2)
            (hm₁ : m + 0 ≤ m₁) (hm₂ : m + 0 ≤ m₂),
            (∀ k (hk₁ : k < m₁) (hk₂ : k < m₂), c₁ ⟨k, hk₁⟩ = c₂ ⟨k, hk₂⟩ ∧
              b₁ ⟨k, hk₁⟩ = b₂ ⟨k, hk₂⟩) →
            execAdaptiveMultiHop encConv (@evalH) dec c₁ b₁ (cont m₁ hm₁) =
              execAdaptiveMultiHop encConv (@evalH) dec c₂ b₂ (cont m₂ hm₂) := by
          intro m₁ m₂ hEq c₁ c₂ b₁ b₂ hm₁ hm₂ hpt
          subst hEq
          have hc : c₁ = c₂ := funext fun ⟨k, hk⟩ => (hpt k hk hk).1
          have hb : b₁ = b₂ := funext fun ⟨k, hk⟩ => (hpt k hk hk).2
          subst hc; subst hb; rfl
        rw [hgen0 m (m + 0) hm0.symm ctxCt (appendCtxSec ctxCt Fin.elim0)
          ctxBit (appendCtxSec ctxBit f) (by omega) le_rfl]
        intro k hk1 hk2
        exact ⟨by simp [appendCtxSec], by simp [appendCtxSec]⟩
    | succ r ihr =>
        intro m f ctxCt ctxBit cont
        simp only [encInputsProg, execAdaptiveMultiHop, FinDist.piFin]
        ext ok
        simp only [FinDist.pmf_bind, FinDist.expect_bind, FinDist.expect_map]
        refine FinDist.expect_congr _ fun ct₀ _ => ?_
        have hsub := congrArg (fun d => d.pmf ok)
          (ihr (m + 1) (fun i => f i.succ) (Fin.snoc ctxCt ct₀) (Fin.snoc ctxBit (f 0))
            (fun m' hm' => cont m' (by omega)))
        rw [hsub, FinDist.pmf_bind]
        refine FinDist.expect_congr _ fun cts_tail _ => ?_
        have hadd : (m + 1) + r = m + (r + 1) := by omega
        have hgen : ∀ (m₁ m₂ : ℕ) (hEq : m₁ = m₂)
            (c₁ : Fin m₁ → CTEval) (c₂ : Fin m₂ → CTEval)
            (b₁ : Fin m₁ → F2) (b₂ : Fin m₂ → F2)
            (hm₁ : m + (r + 1) ≤ m₁) (hm₂ : m + (r + 1) ≤ m₂),
            (∀ k (hk₁ : k < m₁) (hk₂ : k < m₂), c₁ ⟨k, hk₁⟩ = c₂ ⟨k, hk₂⟩ ∧
              b₁ ⟨k, hk₁⟩ = b₂ ⟨k, hk₂⟩) →
            execAdaptiveMultiHop encConv (@evalH) dec c₁ b₁ (cont m₁ hm₁) =
              execAdaptiveMultiHop encConv (@evalH) dec c₂ b₂ (cont m₂ hm₂) := by
          intro m₁ m₂ hEq c₁ c₂ b₁ b₂ hm₁ hm₂ hpt
          subst hEq
          have hc : c₁ = c₂ := funext fun ⟨k, hk⟩ => (hpt k hk hk).1
          have hb : b₁ = b₂ := funext fun ⟨k, hk⟩ => (hpt k hk hk).2
          subst hc; subst hb; rfl
        rw [hgen ((m + 1) + r) (m + (r + 1)) hadd _ _ _ _ (by omega) le_rfl]
        intro k hk1 hk2
        simp only [appendCtxSec, Fin.cons_zero, Fin.cons_succ]
        trivial
  rw [hexec_eq μ' 0 b' Fin.elim0 Fin.elim0 tailCont]
  rw [FinDist.prob_bind, FinDist.prob_bind]
  refine FinDist.expect_mono _ fun cts => ?_
  dsimp [tailCont, execAdaptiveMultiHop]
  have hinCts :
      (fun i : Fin μ' => appendCtxSec (Fin.elim0 : Fin 0 → CTEval) cts
        ⟨i.1, by have := i.isLt; omega⟩) = cts := by
    ext i
    have := appendCtxSec_right (Fin.elim0 : Fin 0 → CTEval) cts i
    simpa using this
  have hinBits :
      (fun i : Fin μ' => appendCtxSec (Fin.elim0 : Fin 0 → F2) b'
        ⟨i.1, by have := i.isLt; omega⟩) = b' := by
    ext i
    have := appendCtxSec_right (Fin.elim0 : Fin 0 → F2) b' i
    simpa using this
  rw [hinCts, hinBits, FinDist.prob_bind, FinDist.prob_bind]
  refine FinDist.expect_mono _ fun ct₁ => ?_
  have hsel2 : (fun _ : Fin 1 =>
      Fin.snoc (α := fun _ => CTEval) (appendCtxSec (Fin.elim0 : Fin 0 → CTEval) cts) ct₁
        ⟨0 + μ', Nat.lt_succ_self _⟩) = (fun _ : Fin 1 => ct₁) := by
    ext _; exact Fin.snoc_last (α := fun _ => CTEval) _ _
  have hbit2 : (fun _ : Fin 1 =>
      Fin.snoc (α := fun _ => F2) (appendCtxSec (Fin.elim0 : Fin 0 → F2) b') (C₁.eval b')
        ⟨0 + μ', Nat.lt_succ_self _⟩) = (fun _ : Fin 1 => C₁.eval b') := by
    ext _; exact Fin.snoc_last (α := fun _ => F2) _ _
  rw [hsel2, hbit2, FinDist.prob_map, FinDist.prob_bind]
  unfold FinDist.prob
  refine FinDist.expect_mono _ fun ct₂ => ?_
  rw [FinDist.expect_pure]
  by_cases hbad : dec ct₁ ≠ C₁.eval b' ∨ dec ct₂ ≠ C₂.eval (fun _ => C₁.eval b')
  · rw [if_pos hbad]
    have hfalse :
        decide (∀ idx : Fin ((0 + μ') + 2),
          dec (Fin.snoc (α := fun _ => CTEval)
                (Fin.snoc (α := fun _ => CTEval) (appendCtxSec (Fin.elim0 : Fin 0 → CTEval) cts) ct₁) ct₂ idx) =
            Fin.snoc (α := fun _ => F2)
              (Fin.snoc (α := fun _ => F2) (appendCtxSec (Fin.elim0 : Fin 0 → F2) b') (C₁.eval b'))
              (C₂.eval (fun _ => C₁.eval b')) idx) = false := by
      refine decide_eq_false fun hall => ?_
      rcases hbad with h1 | h2
      · have hslot1 := hall (Fin.last (0 + μ')).castSucc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hslot1
        exact h1 hslot1
      · have hslot2 := hall (Fin.last (0 + μ' + 1))
        simp only [Fin.snoc_last] at hslot2
        exact h2 hslot2
    rw [hfalse]; simp
  · rw [if_neg hbad]
    split_ifs <;> norm_num

/-- Embed a `LinearLeveledEvk` into `FullLeveledEvk` with zero dummy `K_ref` and `K_nand` tables. -/
def linearToFullEvk {a n₀ L : ℕ} (cfg : EncodingConfig a n₀)
    (evk : LinearLeveledEvk a n₀ cfg L) : FullLeveledEvk a n₀ cfg L :=
  { K_in := evk.K_in
    levels := fun τ => { K_xor := evk.xorLevels τ, K_ref := (0, 0), K_nand := (0, 0) } }

/-- Homomorphic evaluation for `SchemeLHE` (`LinearLeveledEvk`) on `𝔽₂`-linear circuits. -/
def linearLeveledEval {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    (evk : LinearLeveledEvk a n₀ cfg L)
    (C : LayeredCircuit μ L)
    (freshCts : Fin μ → Ct n₀ (2 ^ a)) :
    FinDist (Ct (2 ^ a) (2 ^ a)) :=
  leveledEval cfg (linearToFullEvk cfg evk) C freshCts

/-- Package `SchemeLHE` into a `LeveledHEScheme` (`construction.tex`). -/
def mkLinearLeveledHEScheme
    (aFn n₀Fn : ℕ → ℕ) (hn₀ : ∀ lam, 1 ≤ n₀Fn lam)
    (cfgFn : ∀ lam, EncodingConfig (aFn lam) (n₀Fn lam)) :
    LeveledHEScheme :=
  let DFn (lam : ℕ) := (cfgFn lam).h_mask * (cfgFn lam).dStar
  let mMaxFn (lam : ℕ) :=
    max (n₀Fn lam + 2 ^ (aFn lam) + (cfgFn lam).r_maj)
      ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_maj)
  let MFn (lam : ℕ) := rmDim (DFn lam) (mMaxFn lam)
  { PK := fun lam _L => PubKey (n₀Fn lam) (2 ^ (aFn lam))
    EVK := fun lam L => LinearLeveledEvk (aFn lam) (n₀Fn lam) (cfgFn lam) L
    SK := fun lam _L => FullSecKey (n₀Fn lam) (2 ^ (aFn lam))
    CT0 := fun lam _L => Ct (n₀Fn lam) (2 ^ (aFn lam))
    CTEval := fun lam _L => Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))
    keygen := fun lam L => linearLeveledKeyGen (hn₀ lam) (cfgFn lam) L
    enc := fun {lam _L} pk b => encDist (hn₀ lam) pk b
    eval := fun {_lam _L _μ} evk C cts => linearLeveledEval (cfgFn _) evk C cts
    decFresh := fun sk ct => decWithKey sk.1 ct
    decEval := fun sk ct => decWithKey sk.2 ct
    ctEvalBitLen := fun lam _L => 2 * (2 ^ (aFn lam))
    pkBitLen := fun lam _L => n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam))
    evkBitLen := fun lam L => (L + 1) * 2 * (2 ^ (aFn lam)) * MFn lam
    keygenTime := fun lam L =>
      n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
        (L + 1) * (2 ^ (aFn lam)) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2
    encTime := fun lam _L => n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam))
    decFreshTime := fun lam _L => n₀Fn lam * 2 ^ (aFn lam)
    decTime := fun lam _L => (2 ^ (aFn lam)) ^ 2
    gateEvalTime := fun lam _L => 2 * (2 ^ (aFn lam)) * MFn lam }

/-- Specification of linearly homomorphic leveled encryption (`SchemeLHE`, `Corollary 7.6(b)`):
Definition 3.5 (`LeveledHESpec`) specialized to `𝔽₂`-linear layered circuits `C.IsLinear`. -/
def LinearLeveledHESpec (scheme : LeveledHEScheme) (𝓜 : CompModel) : Prop :=
  (∀ (dL dS : ℕ),
    ∃ errFresh errEval : ℕ → ℝ,
      IsNegligible errFresh ∧ IsNegligible errEval ∧
      ∀ (lam L μ : ℕ) (hμ : 1 ≤ μ), L ≤ lam ^ dL →
        ∀ (C : LayeredCircuit μ L), C.IsLinear → C.size ≤ lam ^ dS →
          ∀ (b : Fin μ → F2),
            ((scheme.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
              scheme.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
                (fun p => scheme.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) ≤ errFresh lam ∧
            ((scheme.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => scheme.enc pk (b i)).bind fun cts =>
                (scheme.eval evk C cts).map fun ctC => (sk, ctC)).prob
                (fun p => scheme.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
  (∃ (C_ct d_ct : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
    scheme.ctEvalBitLen lam L ≤ C_ct * lam ^ d_ct ∧ scheme.decTime lam L ≤ C_ct * lam ^ d_ct) ∧
  (∃ (C_ef d_ef : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
    scheme.keygenTime lam L ≤ C_ef * (lam + L + 1) ^ d_ef ∧
    scheme.encTime lam L ≤ C_ef * lam ^ d_ef ∧
    scheme.decFreshTime lam L ≤ C_ef * lam ^ d_ef ∧
    scheme.gateEvalTime lam L ≤ C_ef * (lam + L + 1) ^ d_ef) ∧
  (∀ (dL dAdv : ℕ),
    ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
      ∀ (lam L : ℕ), L ≤ lam ^ dL →
        ∀ D : FinDist.Distinguisher (scheme.PK lam L × scheme.EVK lam L × scheme.CT0 lam L),
          𝓜.Admissible D →
          D.time ≤ lam ^ dAdv →
          FinDist.adv (indCpaDist scheme lam L 1) (indCpaDist scheme lam L 0) D.acc ≤ advBound lam)

/-- On every `𝔽₂`-linear circuit `C.IsLinear`, `(linearLeveledKeyGen, linearLeveledEval)` produces
the exact same joint `(sk, ct_C)` distribution as `(leveledKeyGen, leveledEval)`. -/
lemma linearLeveled_eval_dist_eq {a n₀ μ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    {C : LayeredCircuit μ L} (hLin : C.IsLinear) (b : Fin μ → F2) :
    ((linearLeveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
      (FinDist.piFin fun i => encDist hn₀ pk (b i)).bind fun cts =>
        (linearLeveledEval cfg evk C cts).map fun ctC => (sk, ctC)) =
    ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, evk, sk⟩ =>
      (FinDist.piFin fun i => encDist hn₀ pk (b i)).bind fun cts =>
        (leveledEval cfg evk C cts).map fun ctC => (sk, ctC)) := by
  let projEvk (evk : FullLeveledEvk a n₀ cfg L) : LinearLeveledEvk a n₀ cfg L :=
    { K_in := evk.K_in, xorLevels := fun τ => (evk.levels τ).K_xor }
  have heval_eq : ∀ (evk : FullLeveledEvk a n₀ cfg L) (cts : Fin μ → Ct n₀ (2 ^ a)),
      linearLeveledEval cfg (projEvk evk) C cts = leveledEval cfg evk C cts := by
    intro evk cts
    unfold linearLeveledEval leveledEval
    congr 1; funext cts₀; congr 1
    have hlay : ∀ (t : ℕ) (ht : t ≤ L),
        evalLayersHom cfg (linearToFullEvk cfg (projEvk evk)).levels C cts₀
          ⟨t, Nat.lt_succ_of_le ht⟩ =
        evalLayersHom cfg evk.levels C cts₀ ⟨t, Nat.lt_succ_of_le ht⟩ := by
      intro t
      induction t with
      | zero => intro _; simp only [evalLayersHom]
      | succ t ih =>
          intro htL
          simp only [evalLayersHom]
          rw [ih (le_of_lt htL)]
          congr 1; funext prev; congr 1; funext j
          have hgj := hLin ⟨t, htL⟩ j
          cases hg : C.gates ⟨t, htL⟩ j with
          | pass i => rfl
          | xorGate i₀ i₁ => rfl
          | nandGate i₀ i₁ => rw [hg] at hgj; exact hgj.elim
    exact hlay L le_rfl
  have hkg_map :
      (leveledKeyGen hn₀ cfg L).map (fun q => (q.1, projEvk q.2.1, q.2.2)) =
        linearLeveledKeyGen hn₀ cfg L := by
    have hdrop2 : ∀ {α β γ : Type} (d₁ : FinDist α) (d₂ : FinDist β) (d₃ : FinDist γ),
        (d₁.bind fun x => d₂.bind fun _ => d₃.map fun _ => x) = d₁ := by
      intro α β γ d₁ d₂ d₃
      ext z
      rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_bind]
      unfold FinDist.prob
      refine FinDist.expect_congr d₁ fun x _ => ?_
      rw [FinDist.expect_bind]
      simp_rw [FinDist.expect_map, FinDist.expect_const]
    have hpi_proj : ∀ (S_lvl : Fin (L + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
        (S_mid : Fin L → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2),
        (FinDist.piFin fun τ : Fin L =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).map
          (fun lvls (τ : Fin L) => (lvls τ).K_xor) =
        FinDist.piFin (fun τ : Fin L =>
          sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))) := by
      intro S_lvl S_mid
      let dFull (τ : Fin L) :=
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
              ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)
      let dXor (τ : Fin L) :=
        sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))
      have hone : ∀ τ : Fin L, (dFull τ).map (fun e => e.K_xor) = dXor τ := by
        intro τ
        have h1 := hdrop2 (dXor τ)
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc)))
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_nand (S_mid τ)))
        ext Kx
        rw [← h1]
        dsimp [dFull, dXor]
        rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf,
          FinDist.prob_map, FinDist.prob_bind, FinDist.prob_bind]
        unfold FinDist.prob
        refine FinDist.expect_congr _ fun x _ => ?_
        rw [FinDist.expect_bind, FinDist.expect_bind]
        refine FinDist.expect_congr _ fun y _ => ?_
        rw [FinDist.expect_map, FinDist.expect_map]
      change (FinDist.piFin dFull).map (fun lvls τ => (lvls τ).K_xor) = FinDist.piFin dXor
      rw [piFin_eq_piFintype_sec dFull, piFin_eq_piFintype_sec dXor]
      have hfun : dXor = fun τ => (dFull τ).map (fun e => e.K_xor) :=
        funext fun τ => (hone τ).symm
      rw [hfun]
      ext f
      rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype]
      simp_rw [FinDist.pmf_map_fintype, FinDist.pmf_piFintype, Finset.sum_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun lvls _ => ?_
      by_cases hEq : (fun τ => (lvls τ).K_xor) = f
      · rw [if_pos hEq]
        exact (Finset.prod_congr rfl fun τ _ => if_pos (congrFun hEq τ)).symm
      · rw [if_neg hEq]
        obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp hEq
        exact (Finset.prod_eq_zero (Finset.mem_univ τ₀) (if_neg hτ₀)).symm
    unfold leveledKeyGen linearLeveledKeyGen
    ext z
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
      FinDist.prob_bind, FinDist.prob_bind]
    unfold FinDist.prob
    refine FinDist.expect_congr _ fun p _ => ?_
    rcases p with ⟨pk, S_init⟩
    rw [FinDist.expect_bind, FinDist.expect_bind]
    refine FinDist.expect_congr _ fun S_lvl _ => ?_
    rw [FinDist.expect_bind]
    have hconst : ∀ S_mid : Fin L → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2,
        ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          (FinDist.piFin fun τ : Fin L =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                  ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).map
            fun lvls =>
              (pk, { K_in := K_in, levels := lvls }, (S_init, S_lvl (Fin.last L)))).expect
          (fun q => if (q.1, projEvk q.2.1, q.2.2) = z then (1 : ℝ) else 0) =
        ((sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          (FinDist.piFin fun τ : Fin L =>
            sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).map fun xorLvls =>
            (pk, { K_in := K_in, xorLevels := xorLvls }, (S_init, S_lvl (Fin.last L)))).expect
          (fun q => if q = z then (1 : ℝ) else 0) := by
      intro S_mid
      rw [FinDist.expect_bind, FinDist.expect_bind]
      refine FinDist.expect_congr _ fun K_in _ => ?_
      rw [← hpi_proj S_lvl S_mid, FinDist.expect_map, FinDist.expect_map, FinDist.expect_map]
    have hcongr_mid :=
      (FinDist.expect_congr
        (FinDist.unifType (Fin L → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2))
        (fun S_mid _ => hconst S_mid)).trans (FinDist.expect_const _ _)
    convert hcongr_mid
  rw [← hkg_map]
  ext p_out
  rw [FinDist.pmf_bind, FinDist.pmf_bind, FinDist.expect_map]
  refine FinDist.expect_congr _ fun q _ => ?_
  rcases q with ⟨pk, evk, sk⟩
  dsimp only
  simp_rw [heval_eq evk]

private lemma finDist_map_bind_sec {α β γ : Type*} (d : FinDist α) (f : α → β)
    (g : β → FinDist γ) :
    (d.map f).bind g = d.bind (fun a => g (f a)) := by
  ext c; simp only [FinDist.pmf_bind, FinDist.expect_map]

private lemma finDist_bind_const_sec {α β : Type*} (d₁ : FinDist α) (d₂ : FinDist β) :
    d₁.bind (fun _ => d₂) = d₂ := by
  ext b
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_bind]
  unfold FinDist.prob
  rw [FinDist.expect_const]

/-- Likewise, fresh encryption error probability under `linearLeveledKeyGen` equals that under
`pkKeyGenDist`. -/
lemma linearLeveled_fresh_dist_eq {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (b₀ : F2) :
    ((linearLeveledKeyGen hn₀ cfg L).bind fun ⟨pk, _evk, sk⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (sk.1, ct₁)) =
    ((pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (S_init, ct₁)) := by
  unfold linearLeveledKeyGen
  simp only [finDist_bind_assoc_sec, finDist_map_bind_sec]
  refine congrArg (FinDist.bind _) (funext fun p => ?_)
  rcases p with ⟨pk, S_init⟩
  simp only [finDist_bind_const_sec]

/-- Likewise, fresh encryption error probability under `leveledKeyGen` equals that under
`pkKeyGenDist`. -/
lemma leveled_fresh_dist_eq {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (b₀ : F2) :
    ((leveledKeyGen hn₀ cfg L).bind fun ⟨pk, _evk, sk⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (sk.1, ct₁)) =
    ((pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (S_init, ct₁)) := by
  unfold leveledKeyGen
  simp only [finDist_bind_assoc_sec, finDist_map_bind_sec]
  refine congrArg (FinDist.bind _) (funext fun p => ?_)
  rcases p with ⟨pk, S_init⟩
  simp only [finDist_bind_const_sec]

/-- Likewise, fresh encryption error probability under `cyclicFHEKeyGen` equals that under
`pkKeyGenDist`. -/
lemma cyclicFHE_fresh_dist_eq {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (b₀ : F2) :
    ((cyclicFHEKeyGen hn₀ cfg).bind fun ⟨pk, _evk, sk⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (sk.1, ct₁)) =
    ((pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (S_init, ct₁)) := by
  unfold cyclicFHEKeyGen
  simp only [finDist_bind_assoc_sec, finDist_map_bind_sec]
  refine congrArg (FinDist.bind _) (funext fun p => ?_)
  rcases p with ⟨pk, S_init⟩
  simp only [finDist_bind_const_sec]

/-- Likewise, fresh encryption error probability under `bootFHEKeyGen` equals that under
`pkKeyGenDist`. -/
lemma bootFHE_fresh_dist_eq {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (b₀ : F2) :
    ((bootFHEKeyGen hn₀ cfg).bind fun ⟨pk, _evk, sk⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (sk.1, ct₁)) =
    ((pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
      (encDist hn₀ pk b₀).map fun ct₁ => (S_init, ct₁)) := by
  unfold bootFHEKeyGen
  dsimp only
  simp only [finDist_bind_assoc_sec, finDist_map_bind_sec]
  refine congrArg (FinDist.bind _) (funext fun p => ?_)
  rcases p with ⟨pk, S_init⟩
  simp only [finDist_bind_const_sec]

/-! ### Calibrated Margin, Coarse Gate-Lookup, and Binary Universal-Closure Bounds -/

lemma fresh_margin_of_ge_256 {n₀ : ℕ} (hn₀ : 256 ≤ n₀) :
    (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ (3 / 16 : ℝ) - (1 / 64 : ℝ) := by
  have h16 : (16 : ℝ) ≤ Real.sqrt (n₀ : ℝ) := by
    have : (16 : ℝ) = Real.sqrt 256 := by
      rw [show (256 : ℝ) = (16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn₀)
  have hfn : freshNoiseRate n₀ ≤ 1 / 64 := by
    unfold freshNoiseRate
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma errFresh_calib_le (a n₀ : ℕ) :
    Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
      Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ)) ≤
    (2 : ℝ) ^ (-(Real.sqrt (n₀ : ℝ) / 200)) +
      (2 : ℝ) ^ (-(((2 ^ a : ℕ) : ℝ) / 2048)) := by
  have h1 : Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) ≤
      (2 : ℝ) ^ (-(Real.sqrt (n₀ : ℝ) / 200)) := by
    have hsq : 0 ≤ Real.sqrt (n₀ : ℝ) := Real.sqrt_nonneg _
    have hexp : -(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ) ≤ -(Real.sqrt (n₀ : ℝ) / 200) := by
      linarith
    exact (Real.exp_le_exp.mpr hexp).trans (exp_neg_le_two_rpow_neg (by positivity))
  have h2 : Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(((2 ^ a : ℕ) : ℝ) / 2048)) := by
    have hexp : -2 * (1 / 64 : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) = -(((2 ^ a : ℕ) : ℝ) / 2048) := by
      ring
    rw [hexp]
    have hnn : (0 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) / 2048 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact exp_neg_le_two_rpow_neg hnn
  exact add_le_add h1 h2

lemma coarse_s_op_valid {a n₀ : ℕ} (ha : 8 ≤ a) :
    let s_op : TableOp → ℕ := fun _ => (2 ^ a) / (8 * a)
    (∀ op, 1 ≤ s_op op) ∧
    (∀ op, s_op op ≤ min ((binCorSpec (n₀ := n₀) ha).k_op op) (2 ^ a)) ∧
    (∀ op, s_op op ≤ min ((twoBCorSpec a n₀).k_op op) (2 ^ a)) ∧
    (∀ op, s_op op ≤ Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ a : ℕ) : ℝ))) := by
  have h32a : 32 * a ≤ 2 ^ a := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
    induction d with
    | zero => decide
    | succ d ih =>
        calc
          32 * (8 + (d + 1)) ≤ 2 * (32 * (8 + d)) := by omega
          _ ≤ 2 * 2 ^ (8 + d) := Nat.mul_le_mul_left 2 (ih (by omega))
          _ = 2 ^ (8 + (d + 1)) := by rw [← pow_succ', Nat.add_assoc]
  have hs4 : 4 ≤ (2 ^ a) / (8 * a) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 8 * a)]
    calc 4 * (8 * a) = 32 * a := by ring
      _ ≤ 2 ^ a := h32a
  obtain ⟨⟨hm_lo, _⟩, ⟨hn_lo, _⟩⟩ := kMajCalib_kNandCalib_bounds ha
  have h8as : (8 * a) * ((2 ^ a) / (8 * a)) ≤ 2 ^ a := Nat.mul_div_le (2 ^ a) (8 * a)
  have hs_kmaj : (2 ^ a) / (8 * a) ≤ kMajCalib a := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 15 * a)
    calc
      (15 * a) * ((2 ^ a) / (8 * a)) ≤ (64 * a) * ((2 ^ a) / (8 * a)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 8 * ((8 * a) * ((2 ^ a) / (8 * a))) := by ring
      _ ≤ 8 * (2 ^ a) := Nat.mul_le_mul_left 8 h8as
      _ ≤ 15 * (kMajCalib a * a) := hm_lo
      _ = (15 * a) * kMajCalib a := by ring
  have hs_knand : (2 ^ a) / (8 * a) ≤ kNandCalib a := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 7 * a)
    calc
      (7 * a) * ((2 ^ a) / (8 * a)) ≤ (8 * a) * ((2 ^ a) / (8 * a)) :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ a := h8as
      _ ≤ 8 * (2 ^ a) := by omega
      _ ≤ 7 * (kNandCalib a * a) := hn_lo
      _ = (7 * a) * kNandCalib a := by ring
  have hs_2a : (2 ^ a) / (8 * a) ≤ 2 ^ a := Nat.div_le_self _ _
  let m64 := 2 ^ (a - 6)
  have hn64 : 2 ^ a = 64 * m64 := by
    dsimp [m64]
    have hsplit : a = 6 + (a - 6) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hs_m64 : (2 ^ a) / (8 * a) ≤ m64 := by
    rw [hn64]
    calc
      (64 * m64) / (8 * a) ≤ (64 * m64) / 64 :=
        Nat.div_le_div_left (by omega : 64 ≤ 8 * a) (by decide : 0 < 64)
      _ = m64 := Nat.mul_div_right m64 (by decide : 0 < 64)
  refine ⟨fun _ => Nat.le_trans (by decide : 1 ≤ 4) hs4, ?_, ?_, ?_⟩
  · intro op
    refine le_min ?_ hs_2a
    dsimp only
    unfold binCorSpec
    rw [(spec_cast_N_op_k_op (binCorCfgFamily_of_ge_eight ha).symm _ op).2]
    cases op
    · exact hs_kmaj
    · exact hs_kmaj
    · exact hs_knand
  · intro op
    refine le_min ?_ hs_2a
    cases op <;> exact hs_2a
  · intro op
    have hδ : (3 / 16 : ℝ) ≤ tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op := by
      cases op <;> dsimp [tableOpDelta] <;> norm_num
    have h12 : ((12 * m64 : ℕ) : ℝ) ≤
        tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ a : ℕ) : ℝ) := by
      rw [hn64]; push_cast; nlinarith
    have hfl : 12 * m64 ≤
        Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ a : ℕ) : ℝ)) :=
      Nat.le_floor h12
    have hm1 : 1 ≤ m64 := Nat.one_le_pow _ _ (by decide)
    exact hs_m64.trans (by omega)

lemma pow_24_25_le_two_rpow (s : ℕ) :
    (24 / 25 : ℝ) ^ s ≤ (2 : ℝ) ^ (-((s : ℝ) / 25)) := by
  calc
    (24 / 25 : ℝ) ^ s
      ≤ (Real.exp (-1 / 25 : ℝ)) ^ s := by
          refine pow_le_pow_left₀ (by norm_num) ?_ s
          have h := Real.add_one_le_exp (-1 / 25 : ℝ)
          linarith
    _ = Real.exp (-((s : ℝ) / 25)) := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
    _ ≤ (2 : ℝ) ^ (-((s : ℝ) / 25)) := exp_neg_le_two_rpow_neg (by positivity)

lemma coarse_maxGateLookupErr_le {a : ℕ} (ha : 8 ≤ a) :
    let s := (2 ^ a) / (8 * a)
    maxGateLookupErr (2 ^ a) (fun _ => s) (ermRate (prmHMask a) (prmLSum a))
      8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
      (2 : ℝ) ^ (-((s : ℝ) / 25)) := by
  dsimp only
  have hrates := calibrated_rates_lt ha
  dsimp only at hrates
  unfold pRefRate pXorRate pNandRate at hrates
  have hp_nn : 0 ≤ ermRate (prmHMask a) (prmLSum a) :=
    ermRate_nonneg (by have := prmHMask_ge_ten ha; omega) (prmLSum a)
  have hop : ∀ op : TableOp,
      gateLookupErr (2 ^ a) (fun _ => (2 ^ a) / (8 * a))
        (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤
      (2 : ℝ) ^ (-((((2 ^ a) / (8 * a) : ℕ) : ℝ) / 25)) := by
    intro op
    unfold gateLookupErr
    have hq : 0 ≤ tableOpRate (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ∧
        tableOpRate (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤
          1643 / 10000 := by
      cases op with
      | ref =>
          dsimp [tableOpRate, pRefRate]
          exact ⟨add_nonneg hp_nn (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)),
                 by linarith [hrates.2.1]⟩
      | xor =>
          dsimp [tableOpRate, pXorRate]
          exact ⟨add_nonneg hp_nn (mul_nonneg (by norm_num)
                   (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))),
                 by linarith [hrates.2.2.1]⟩
      | nand =>
          dsimp [tableOpRate, pNandRate]
          exact ⟨add_nonneg hp_nn (mul_nonneg (by norm_num)
                   (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))),
                 by linarith [hrates.2.2.2]⟩
    have hδ : (3 / 16 : ℝ) ≤ tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op := by
      cases op <;> dsimp [tableOpDelta] <;> norm_num
    exact (bin_choose_ratio_pow_le ha hδ hq.1 hq.2).trans (pow_24_25_le_two_rpow _)
  unfold maxGateLookupErr
  exact max_le (hop .ref) (max_le (hop .xor) (hop .nand))

/-- Universal-closure bounds (`maxUnivTableErr` and `eps_in`) for binary index encoding
(`binCorCfgFamily`) at `a ≥ 65537`, `n₀ = (2^a)^2`, `κ = 2^a / a^2`, and `s_op = 2^a / (8 * a)`
(`Corollary 7.6(b)(i)`, `security.tex`). -/
lemma bin_maxUnivTableErr_le {a : ℕ} (ha : 65537 ≤ a) :
    let n : ℕ := 2 ^ a
    let n₀ : ℕ := n ^ 2
    let cfg := binCorCfgFamily a n₀
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let κ : ℕ := n / (a ^ 2)
    let s : ℕ := n / (8 * a)
    let p := ermRate (prmHMask a) (prmLSum a)
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n (fun _ => s) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref
    1 ≤ κ ∧
    maxUnivTableErr n T_ev κ
      (binCorSpec (n₀ := n₀) (Nat.le_trans (by decide : 8 ≤ 65537) ha)).N_op (fun _ => s)
      p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
      (2 : ℝ) ^ (-((n : ℝ) / (800 * (a : ℝ)))) ∧
    (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef) ≤
      6 * (2 : ℝ) ^ (-((n : ℝ) / (4096 * (a : ℝ)))) := by
  dsimp only
  let n : ℕ := 2 ^ a
  let n₀ : ℕ := n ^ 2
  let cfg := binCorCfgFamily a n₀
  let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
  let κ : ℕ := n / (a ^ 2)
  let s : ℕ := n / (8 * a)
  let p := ermRate (prmHMask a) (prmLSum a)
  have ha8 : 8 ≤ a := Nat.le_trans (by decide : 8 ≤ 65537) ha
  have ha32 : 32 ≤ a := by omega
  have ha5 : a ^ 5 ≤ n := pow_five_le_two_pow ha32
  have hκ_ge : a ^ 3 ≤ κ := by
    dsimp [κ]
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < a ^ 2)]
    calc a ^ 3 * a ^ 2 = a ^ 5 := by ring
      _ ≤ n := ha5
  have hκ1 : 1 ≤ κ := (Nat.one_le_pow 3 a (by omega)).trans hκ_ge
  have hTev_ge : 4000 * a ≤ T_ev := by
    let u := Nat.clog 2 a
    have hu17 : 17 ≤ u := by
      by_contra hlt
      have hle : u ≤ 16 := by omega
      have hp := (Nat.le_pow_clog (by decide : 1 < 2) a).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
      omega
    have h2u_le_2a : 2 ^ u ≤ 2 * a := by
      have hlt : 2 ^ (u - 1) < a := by
        by_contra hge
        push Not at hge
        have hc : u ≤ u - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      have hu_eq : u = (u - 1) + 1 := by omega
      calc 2 ^ u = 2 * 2 ^ (u - 1) := by conv_lhs => rw [hu_eq, pow_succ']
        _ ≤ 2 * a := Nat.mul_le_mul_left 2 (le_of_lt hlt)
    have hu4 : u ^ 4 ≤ 2 * a := (pow_four_le_two_pow (by omega : 16 ≤ u)).trans h2u_le_2a
    have hh_le : prmHMask a ≤ 4 * u := prmHMask_le_four_clog ha8
    have hd_ge : 13 + u ≤ cfg.dStar := by
      have hcfg : cfg.dStar = dStarCalib 8 a (prmHMask a) := by
        dsimp [cfg]; rw [binCorCfgFamily_of_ge_eight ha8]; rfl
      rw [hcfg]
      unfold dStarCalib
      have hh10 : 10 ≤ prmHMask a := prmHMask_ge_ten ha8
      have hu3 : 14 + u ≤ u ^ 3 := by
        calc
          14 + u ≤ 2 * u := by omega
          _ ≤ (17 * 17) * u := Nat.mul_le_mul_right u (by decide)
          _ ≤ (u * u) * u := Nat.mul_le_mul_right u (Nat.mul_le_mul hu17 hu17)
          _ = u ^ 3 := by ring
      have hmul : (prmHMask a) * (14 + u) ≤ 8 * a := by
        calc
          (prmHMask a) * (14 + u) ≤ (4 * u) * (u ^ 3) := Nat.mul_le_mul hh_le hu3
          _ = 4 * u ^ 4 := by ring
          _ ≤ 4 * (2 * a) := Nat.mul_le_mul_left 4 hu4
          _ = 8 * a := by ring
      have hq : (14 + u) / 2 ≤ (8 * a + 1 + (2 * prmHMask a - 1)) / (2 * prmHMask a) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * prmHMask a)]
        have h2 : ((14 + u) / 2) * (2 * prmHMask a) ≤ (prmHMask a) * (14 + u) := by
          have : 2 * ((14 + u) / 2) ≤ 14 + u := Nat.mul_div_le (14 + u) 2
          calc ((14 + u) / 2) * (2 * prmHMask a) = prmHMask a * (2 * ((14 + u) / 2)) := by ring
            _ ≤ prmHMask a * (14 + u) := Nat.mul_le_mul_left _ this
        omega
      have h2q : 13 + u ≤ 2 * ((14 + u) / 2) := by omega
      exact (h2q.trans (Nat.mul_le_mul_left 2 hq)).trans (le_max_right 8 _)
    have hpow_d : 8192 * a ≤ 2 ^ cfg.dStar := by
      calc
        8192 * a ≤ 2 ^ 13 * 2 ^ u :=
          Nat.mul_le_mul (by decide : 8192 ≤ 2 ^ 13) (Nat.le_pow_clog (by decide : 1 < 2) a)
        _ = 2 ^ (13 + u) := (pow_add 2 13 u).symm
        _ ≤ 2 ^ cfg.dStar := Nat.pow_le_pow_right (by decide : 0 < 2) hd_ge
    dsimp [T_ev]
    have h2 : 2 ^ (cfg.dStar + 1) = 2 * 2 ^ cfg.dStar := pow_succ' 2 cfg.dStar
    omega
  have hs_pos : 1 ≤ s := (coarse_s_op_valid (n₀ := n₀) ha8).1 .ref
  have hd_le_a : cfg.dStar ≤ a := (binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8).2.2.1
  have hN_tail : ∀ op : TableOp,
      (T_ev : ℝ) * (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ)⁻¹ ≤
        (15 / 100000 : ℝ) ^ s := by
    intro op
    have hN_ge : 2 ^ (7 * ((n / a) * a)) ≤ (binCorSpec (n₀ := n₀) ha8).N_op op := by
      obtain ⟨⟨hm_lo, _⟩, ⟨hn_lo, _⟩⟩ := kMajCalib_kNandCalib_bounds ha8
      have hdiv_le : (n / a) * a ≤ n := Nat.div_mul_le_self n a
      have hm_ge7 : 7 * ((n / a) * a) ≤ 15 * (kMajCalib a * a) :=
        (Nat.mul_le_mul_left 7 hdiv_le).trans ((show 7 * n ≤ 8 * n by omega).trans hm_lo)
      have hn_ge7 : 7 * ((n / a) * a) ≤ 7 * (kNandCalib a * a) :=
        (Nat.mul_le_mul_left 7 hdiv_le).trans ((show 7 * n ≤ 8 * n by omega).trans hn_lo)
      unfold binCorSpec
      rw [(spec_cast_N_op_k_op (binCorCfgFamily_of_ge_eight ha8).symm _ op).1]
      cases op
      · dsimp [EncodingCorrectnessSpec.N_op, binaryEncodingCorrectnessSpec]
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hm_ge7
      · dsimp [EncodingCorrectnessSpec.N_op, binaryEncodingCorrectnessSpec]
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hm_ge7
      · dsimp [EncodingCorrectnessSpec.N_op, binaryEncodingCorrectnessSpec]
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hn_ge7
    have h8s_le : 8 * s ≤ n / a := by
      dsimp [s]
      have hd : n / (8 * a) = (n / a) / 8 := by rw [Nat.div_div_eq_div_mul, mul_comm]
      rw [hd]
      exact Nat.mul_div_le (n / a) 8
    have h64s : 64 * s ≤ (n / a) * a := by
      calc 64 * s = (8 * s) * 8 := by ring
        _ ≤ (n / a) * a := Nat.mul_le_mul h8s_le ha8
    have ha1_le : a + 1 ≤ (n / a) * a := by
      have hdiv : n - a ≤ (n / a) * a := by
        have := Nat.div_add_mod n a
        have hlt : n % a < a := Nat.mod_lt n (by omega)
        rw [mul_comm]
        omega
      have hn_ge : 2 * a + 1 ≤ n := by
        calc 2 * a + 1 ≤ a ^ 5 := by
              have h2 : a * a ≤ a ^ 5 := by
                calc a * a = a ^ 2 := by ring
                  _ ≤ a ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
              have : 3 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
              omega
          _ ≤ n := ha5
      omega
    have hexp_ge : (a + 1) + 14 * s ≤ 7 * ((n / a) * a) := by omega
    have hTev_le : T_ev ≤ 2 ^ (a + 1) := by
      dsimp [T_ev]
      exact (Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hd_le_a))
    have hprod_nat : T_ev * (16384 ^ s) ≤ (binCorSpec (n₀ := n₀) ha8).N_op op := by
      calc
        T_ev * (16384 ^ s)
          ≤ 2 ^ (a + 1) * (2 ^ 14) ^ s :=
            Nat.mul_le_mul hTev_le (by norm_num)
        _ = 2 ^ ((a + 1) + 14 * s) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (7 * ((n / a) * a)) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp_ge
        _ ≤ (binCorSpec (n₀ := n₀) ha8).N_op op := hN_ge
    have hN_pos : (0 : ℝ) < (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ) := by
      have : 0 < T_ev * (16384 ^ s) := Nat.mul_pos (by omega) (by positivity)
      exact_mod_cast lt_of_lt_of_le this hprod_nat
    have hprod_r : (T_ev : ℝ) * (16384 : ℝ) ^ s ≤
        (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ) := by
      exact_mod_cast hprod_nat
    calc
      (T_ev : ℝ) * (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ)⁻¹
        = (T_ev : ℝ) / (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ) :=
            (div_eq_mul_inv _ _).symm
      _ ≤ 1 / ((16384 : ℝ) ^ s) := by
            rw [div_le_div_iff₀ hN_pos (by positivity)]
            linarith
      _ = ((1 / 16384 : ℝ)) ^ s := by rw [one_div, ← inv_pow, one_div]
      _ ≤ (15 / 100000 : ℝ) ^ s :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) s
  have hs_real_ge : (n : ℝ) / (16 * (a : ℝ)) ≤ (s : ℝ) := by
    have hmod_lt : n % (8 * a) < 8 * a := Nat.mod_lt n (by omega)
    have h8a_s : 8 * a ≤ (8 * a) * s := by
      calc 8 * a = (8 * a) * 1 := (mul_one _).symm
        _ ≤ (8 * a) * s := Nat.mul_le_mul_left _ hs_pos
    have hn_le_2 : n ≤ 16 * a * s := by
      calc
        n = (8 * a) * s + n % (8 * a) := (Nat.div_add_mod n (8 * a)).symm
        _ ≤ (8 * a) * s + (8 * a) * s :=
          Nat.add_le_add_left ((le_of_lt hmod_lt).trans h8a_s) _
        _ = 16 * a * s := by ring
    have hnr : (n : ℝ) ≤ (16 * (a : ℝ)) * (s : ℝ) := by
      have : (n : ℝ) ≤ ((16 * a * s : ℕ) : ℝ) := by exact_mod_cast hn_le_2
      refine this.trans_eq (by push_cast; ring)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (a : ℝ))).mpr (by linarith)
  have hrates := calibrated_rates_lt ha8
  dsimp only at hrates
  unfold pRefRate pXorRate pNandRate at hrates
  have hp_nn : 0 ≤ p := ermRate_nonneg (by have := prmHMask_ge_ten ha8; omega) (prmLSum a)
  have hop_univ : ∀ op : TableOp,
      univTableErr n T_ev κ (binCorSpec (n₀ := n₀) ha8).N_op (fun _ => s)
        p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤
      (2 : ℝ) ^ (-((n : ℝ) / (800 * (a : ℝ)))) := by
    intro op
    unfold univTableErr
    have hrate_b : 0 ≤ tableOpRate p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ∧
        tableOpRate p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤ 16415 / 100000 := by
      cases op with
      | ref =>
          dsimp [tableOpRate, pRefRate]
          exact ⟨add_nonneg hp_nn (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)),
                 by dsimp [p]; linarith [hrates.2.1]⟩
      | xor =>
          dsimp [tableOpRate, pXorRate]
          exact ⟨add_nonneg hp_nn (mul_nonneg (by norm_num)
                   (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))),
                 by dsimp [p]; linarith [hrates.2.2.1]⟩
      | nand =>
          dsimp [tableOpRate, pNandRate]
          exact ⟨add_nonneg hp_nn (mul_nonneg (by norm_num)
                   (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))),
                 by dsimp [p]; linarith [hrates.2.2.2]⟩
    have hsum_pow :
        (tableOpRate p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op) ^ s +
          (T_ev : ℝ) * (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ)⁻¹ ≤
        (1643 / 10000 : ℝ) ^ s := by
      calc
        _ ≤ (16415 / 100000 : ℝ) ^ s + (15 / 100000 : ℝ) ^ s :=
            add_le_add (pow_le_pow_left₀ hrate_b.1 hrate_b.2 s) (hN_tail op)
        _ ≤ (16415 / 100000 + 15 / 100000 : ℝ) ^ s :=
            add_pow_ge_pow_add_pow hs_pos (by norm_num) (by norm_num)
        _ = (1643 / 10000 : ℝ) ^ s := by norm_num
    have hδ : (3 / 16 : ℝ) ≤ tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op := by
      cases op <;> dsimp [tableOpDelta] <;> norm_num
    have hs_fl := (coarse_s_op_valid (n₀ := n₀) ha8).2.2.2 op
    have hden_pos :
        (0 : ℝ) < (((Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * (n : ℝ)) + 1).choose s : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le hs_fl))
    have hmid :
        (((n.choose s : ℝ) *
          ((tableOpRate p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op) ^ s +
            (T_ev : ℝ) * (((binCorSpec (n₀ := n₀) ha8).N_op op : ℕ) : ℝ)⁻¹)) /
          (((Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * (n : ℝ)) + 1).choose s : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-((s : ℝ) / 25)) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_pow (Nat.cast_nonneg _)) hden_pos.le).trans ?_
      exact (bin_choose_ratio_pow_le ha8 hδ (by norm_num) le_rfl).trans (pow_24_25_le_two_rpow s)
    have hd_le4 : tableOpDim op ≤ 4 := by cases op <;> dsimp [tableOpDim] <;> omega
    have hκ_le_n : κ ≤ n := Nat.div_le_self _ _
    have hfront_exp :
        (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) ≤ (n : ℝ) / (800 * (a : ℝ)) := by
      have hnum : ((tableOpDim op * n + κ : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by
        have : tableOpDim op * n + κ ≤ 5 * n := by
          have := Nat.mul_le_mul_right n hd_le4
          omega
        exact_mod_cast this
      have hden : 4000 * (a : ℝ) ≤ (T_ev : ℝ) := by exact_mod_cast hTev_ge
      calc
        (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ))
          ≤ (5 * (n : ℝ)) / (T_ev : ℝ) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (5 * (n : ℝ)) / (4000 * (a : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (n : ℝ) / (800 * (a : ℝ)) := by ring
    calc
      (2 : ℝ) ^ (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) * _
        ≤ (2 : ℝ) ^ (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) *
            (2 : ℝ) ^ (-((s : ℝ) / 25)) :=
          mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) + (-((s : ℝ) / 25))) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-((n : ℝ) / (800 * (a : ℝ)))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hs25 : (n : ℝ) / (400 * (a : ℝ)) ≤ (s : ℝ) / 25 := by
            have := div_le_div_of_nonneg_right hs_real_ge (by norm_num : (0 : ℝ) ≤ 25)
            refine le_trans (le_of_eq (by ring)) this
          have hgoal : (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) + (-((s : ℝ) / 25)) ≤
              (n : ℝ) / (800 * (a : ℝ)) - (n : ℝ) / (400 * (a : ℝ)) := by
            linarith [hfront_exp, hs25]
          refine hgoal.trans_eq ?_
          ring
  have heps_in :
      (2 : ℝ) ^ (κ : ℝ) *
        (2 * (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
              Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * (n : ℝ))) +
         2 * gateLookupErr n (fun _ => s) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref) ≤
      6 * (2 : ℝ) ^ (-((n : ℝ) / (4096 * (a : ℝ)))) := by
    have hκ_r : (κ : ℝ) ≤ (n : ℝ) / (4096 * (a : ℝ)) := by
      have h1 : κ * (a ^ 2) ≤ n := Nat.div_mul_le_self n (a ^ 2)
      have h4096 : 4096 * a ≤ a ^ 2 := by
        calc 4096 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
          _ = a ^ 2 := by ring
      have h2 : κ * (4096 * a) ≤ n := (Nat.mul_le_mul_left κ h4096).trans h1
      have h2r : (κ : ℝ) * (4096 * (a : ℝ)) ≤ (n : ℝ) := by
        have : ((κ * (4096 * a) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        refine le_trans (le_of_eq (by push_cast; ring)) this
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4096 * (a : ℝ))).mpr h2r
    have hsqrt_n0 : Real.sqrt (n₀ : ℝ) = (n : ℝ) := by
      dsimp [n₀]
      push_cast
      exact Real.sqrt_sq (by positivity)
    have hfr := errFresh_calib_le a n₀
    rw [hsqrt_n0] at hfr
    have ha1_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hn_div_a : (n : ℝ) / (2048 * (a : ℝ)) ≤ (n : ℝ) / 2048 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith
    have hfr2 :
        Real.exp (-(7 / 1152 : ℝ) * (n : ℝ)) +
          Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * (n : ℝ)) ≤
        2 * (2 : ℝ) ^ (-((n : ℝ) / (2048 * (a : ℝ)))) := by
      have h200 : (2 : ℝ) ^ (-((n : ℝ) / 200)) ≤ (2 : ℝ) ^ (-((n : ℝ) / (2048 * (a : ℝ)))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (n : ℝ) / (2048 * (a : ℝ)) ≤ (n : ℝ) / 200 :=
          hn_div_a.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
        exact neg_le_neg this
      have h2048 : (2 : ℝ) ^ (-(((2 ^ a : ℕ) : ℝ) / 2048)) ≤
          (2 : ℝ) ^ (-((n : ℝ) / (2048 * (a : ℝ)))) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact neg_le_neg hn_div_a
      linarith [hfr]
    rw [hsqrt_n0]
    have href_le :
        gateLookupErr n (fun _ => s) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref ≤
          (2 : ℝ) ^ (-((n : ℝ) / (2048 * (a : ℝ)))) := by
      have h1 : gateLookupErr n (fun _ => s) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref ≤
          maxGateLookupErr n (fun _ => s) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) := le_max_left _ _
      refine (h1.trans (coarse_maxGateLookupErr_le ha8)).trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hs25 : (n : ℝ) / (400 * (a : ℝ)) ≤ (((2 ^ a) / (8 * a) : ℕ) : ℝ) / 25 := by
        have := div_le_div_of_nonneg_right hs_real_ge (by norm_num : (0 : ℝ) ≤ 25)
        refine le_trans (le_of_eq (by ring)) this
      have h400 : (n : ℝ) / (2048 * (a : ℝ)) ≤ (n : ℝ) / (400 * (a : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact neg_le_neg (h400.trans hs25)
    calc
      (2 : ℝ) ^ (κ : ℝ) * (2 * _ + 2 * _)
        ≤ (2 : ℝ) ^ ((n : ℝ) / (4096 * (a : ℝ))) *
            (6 * (2 : ℝ) ^ (-((n : ℝ) / (2048 * (a : ℝ))))) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ_r) ?_ ?_
            (Real.rpow_nonneg (by norm_num) _)
          · linarith [hfr2, href_le]
          · have hg_nn : 0 ≤ gateLookupErr n (fun _ => s) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref := by
              unfold gateLookupErr
              dsimp [tableOpRate, pRefRate, tableOpDelta]
              have hd : (0 : ℝ) < (((Nat.floor ((3 / 16 : ℝ) * (n : ℝ)) + 1).choose s : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le ((coarse_s_op_valid (n₀ := n₀) ha8).2.2.2 .ref)))
              have hm : 0 ≤ majFailProb 8 (15 / 64 : ℝ) :=
                majFailProb_nonneg (by decide) (by norm_num) (by norm_num)
              positivity
            positivity
      _ = 6 * ((2 : ℝ) ^ ((n : ℝ) / (4096 * (a : ℝ))) *
            (2 : ℝ) ^ (-((n : ℝ) / (2048 * (a : ℝ))))) := by ring
      _ = 6 * (2 : ℝ) ^ (-((n : ℝ) / (4096 * (a : ℝ)))) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 2; ring
  exact ⟨hκ1, max_le (hop_univ .ref) (max_le (hop_univ .xor) (hop_univ .nand)), heps_in⟩

/-! ## Calibrated Analytic Helpers, Reused-Key Leveled Closure, and IND-CPA Glue -/

lemma le_logb_two_of_rpow_le {x y : ℝ} (h : (2 : ℝ) ^ y ≤ x) :
    y ≤ Real.logb 2 x := by
  have hrpos : 0 < (2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) y
  have hx : 0 < x := lt_of_lt_of_le hrpos h
  unfold Real.logb
  rw [le_div_iff₀ log_two_pos_sec]
  have h1 := Real.log_le_log hrpos h
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp] at h1
  linarith

lemma log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  have h101 : (2 : ℝ) ≤ (101 / 100 : ℝ) ^ 70 := by norm_num
  have hexp1 : (101 / 100 : ℝ) ≤ Real.exp (1 / 100 : ℝ) := by
    have := Real.add_one_le_exp (1 / 100 : ℝ)
    linarith
  have h2_le : (2 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
    refine h101.trans ((pow_le_pow_left₀ (by norm_num) hexp1 70).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1; norm_num
  have hlog := Real.log_le_log (by norm_num) h2_le
  rwa [Real.log_exp] at hlog

lemma exp_neg_le_two_rpow_ten_sevenths {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ (2 : ℝ) ^ (-(10 / 7 : ℝ) * u) := by
  have hlog2 := log_two_le_seven_tenths
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

lemma fresh_margin_three_hundredths {a : ℕ} (ha : 8 ≤ a) :
    (5 / 32 : ℝ) + freshNoiseRate ((2 ^ a) ^ 2) ≤ (3 / 16 : ℝ) - (3 / 100 : ℝ) := by
  have hn : (256 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
    have : 256 ≤ 2 ^ a := by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
    exact_mod_cast this
  have hsq : Real.sqrt (((2 ^ a) ^ 2 : ℕ) : ℝ) = ((2 ^ a : ℕ) : ℝ) := by
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hfn : freshNoiseRate ((2 ^ a) ^ 2) ≤ 1 / 1024 := by
    unfold freshNoiseRate
    rw [hsq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma errFresh_three_hundredths_le (a : ℕ) :
    Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (((2 ^ a) ^ 2 : ℕ) : ℝ)) +
      Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ)) ≤
    2 * (2 : ℝ) ^ (-(25 / 10000 : ℝ) * ((2 ^ a : ℕ) : ℝ)) := by
  let n : ℝ := ((2 ^ a : ℕ) : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hsq : Real.sqrt (((2 ^ a) ^ 2 : ℕ) : ℝ) = n := by
    dsimp [n]; push_cast; exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have h1 : Real.exp (-(7 / 1152 : ℝ) * n) ≤ (2 : ℝ) ^ (-(25 / 10000 : ℝ) * n) := by
    have he := exp_neg_le_two_rpow_ten_sevenths (show 0 ≤ (7 / 1152 : ℝ) * n by positivity)
    rw [show -((7 / 1152 : ℝ) * n) = -(7 / 1152 : ℝ) * n by ring] at he
    refine he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h2 : Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * n) ≤ (2 : ℝ) ^ (-(25 / 10000 : ℝ) * n) := by
    have he := exp_neg_le_two_rpow_ten_sevenths (show 0 ≤ 2 * (3 / 100 : ℝ) ^ 2 * n by positivity)
    rw [show -(2 * (3 / 100 : ℝ) ^ 2 * n) = -2 * (3 / 100 : ℝ) ^ 2 * n by ring] at he
    refine he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  linarith

lemma gateLookupErr_le_univTableErr (n T_ev κ : ℕ) (N_op : TableOp → ℕ) (s_op : TableOp → ℕ)
    (p : ℝ) (h_maj h' : ℕ) (δ_mid δ_inv : ℝ) (op : TableOp)
    (hrate : 0 ≤ tableOpRate p h_maj h' δ_mid δ_inv op)
    (hs_fl : s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * (n : ℝ))) :
    gateLookupErr n s_op p h_maj h' δ_mid δ_inv op ≤
      univTableErr n T_ev κ N_op s_op p h_maj h' δ_mid δ_inv op := by
  unfold gateLookupErr univTableErr
  have hden_pos :
      (0 : ℝ) < (((Nat.floor (tableOpDelta δ_mid δ_inv op * (n : ℝ)) + 1).choose (s_op op) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le hs_fl))
  have hfront : (1 : ℝ) ≤ (2 : ℝ) ^ (((tableOpDim op * n + κ : ℕ) : ℝ) / (T_ev : ℝ)) := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  have htail_nn : 0 ≤ (T_ev : ℝ) * ((N_op op : ℕ) : ℝ)⁻¹ := by positivity
  have hnum_le :
      ((n.choose (s_op op) : ℝ) * (tableOpRate p h_maj h' δ_mid δ_inv op) ^ (s_op op)) /
        (((Nat.floor (tableOpDelta δ_mid δ_inv op * (n : ℝ)) + 1).choose (s_op op) : ℕ) : ℝ) ≤
      ((n.choose (s_op op) : ℝ) * ((tableOpRate p h_maj h' δ_mid δ_inv op) ^ (s_op op) +
        (T_ev : ℝ) * ((N_op op : ℕ) : ℝ)⁻¹)) /
        (((Nat.floor (tableOpDelta δ_mid δ_inv op * (n : ℝ)) + 1).choose (s_op op) : ℕ) : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hrhs_nn :
      0 ≤ ((n.choose (s_op op) : ℝ) * ((tableOpRate p h_maj h' δ_mid δ_inv op) ^ (s_op op) +
        (T_ev : ℝ) * ((N_op op : ℕ) : ℝ)⁻¹)) /
        (((Nat.floor (tableOpDelta δ_mid δ_inv op * (n : ℝ)) + 1).choose (s_op op) : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (pow_nonneg hrate _) htail_nn))
      hden_pos.le
  calc
    _ ≤ 1 * _ := by rw [one_mul]; exact hnum_le
    _ ≤ _ := mul_le_mul_of_nonneg_right hfront hrhs_nn

lemma twoB_s_op_valid {a n₀ : ℕ} (ha : 9 ≤ a) :
    let s_op : TableOp → ℕ := fun _ => 3 * (2 ^ (a - 5))
    (∀ op, 1 ≤ s_op op) ∧
    (∀ op, s_op op ≤ min ((twoBCorSpec a n₀).k_op op) (2 ^ a)) ∧
    (∀ op, s_op op ≤ Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ a : ℕ) : ℝ))) := by
  let m32 := 2 ^ (a - 5)
  have hm32 : 1 ≤ m32 := Nat.one_le_pow _ _ (by decide)
  have hn_eq : 2 ^ a = 32 * m32 := by
    dsimp [m32]
    have hsplit : a = 5 + (a - 5) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  refine ⟨fun _ => by change 1 ≤ 3 * m32; omega, ?_, ?_⟩
  · intro op
    refine le_min ?_ (by change 3 * m32 ≤ 2 ^ a; omega)
    cases op <;> change 3 * m32 ≤ 2 ^ a <;> omega
  · intro op
    have hδ : (3 / 16 : ℝ) ≤ tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op := by
      cases op <;> dsimp [tableOpDelta] <;> norm_num
    have h6 : ((6 * m32 : ℕ) : ℝ) ≤
        tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ a : ℕ) : ℝ) := by
      rw [hn_eq]; push_cast; nlinarith
    have hfl : 6 * m32 ≤
        Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ a : ℕ) : ℝ)) :=
      Nat.le_floor h6
    change 3 * m32 ≤ _
    omega

lemma bootDepth_le_pow {a : ℕ} (ha : 8 ≤ a) : bootDepth a ≤ 2 ^ a := by
  have h16a : 16 * a ≤ 2 ^ a := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
    induction d with
    | zero => decide
    | succ d ih =>
        rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ']
        omega
  unfold bootDepth
  have hcs := csNumStages_le a
  have hcl : Nat.clog 2 (a + 1) ≤ a + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  omega

lemma bootKey_tail_le_cube {a : ℕ} (ha : 65537 ≤ a) :
    let n : ℕ := 2 ^ a
    let p := ermRate (prmHMask a) (prmLSum a)
    (((n * n : ℕ) : ℝ)) * Real.exp (-2 * ((3 / 16 : ℝ) - p) ^ 2 * (n : ℝ)) ≤
      (2 : ℝ) ^ (-((a : ℝ) ^ 3)) := by
  dsimp only
  let n : ℕ := 2 ^ a
  let p := ermRate (prmHMask a) (prmLSum a)
  have ha8 : 8 ≤ a := by omega
  have hp_lt : p < 11075 / 100000 := ermRate_calib_lt ha8
  have hp_nn : 0 ≤ p := ermRate_nonneg (by have := prmHMask_ge_ten ha8; omega) (prmLSum a)
  have hdiff : (3 / 40 : ℝ) ≤ (3 / 16 : ℝ) - p := by linarith
  have hsq : (1 / 100 : ℝ) ≤ 2 * ((3 / 16 : ℝ) - p) ^ 2 := by nlinarith
  have hexp_le :
      Real.exp (-2 * ((3 / 16 : ℝ) - p) ^ 2 * (n : ℝ)) ≤ (2 : ℝ) ^ (-((n : ℝ) / 100)) := by
    have h1 : -2 * ((3 / 16 : ℝ) - p) ^ 2 * (n : ℝ) ≤ -((n : ℝ) / 100) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (Real.exp_le_exp.mpr h1).trans (exp_neg_le_two_rpow_neg (by positivity))
  have hnn_eq : (((n * n : ℕ) : ℝ)) = (2 : ℝ) ^ (2 * (a : ℝ)) := by
    dsimp [n]
    rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    congr 2; push_cast; ring
  have ha4 : a ^ 4 ≤ n := pow_four_le_two_pow (by omega : 16 ≤ a)
  have h100 : 100 * (2 * a + a ^ 3) ≤ n := by
    have h1 : 2 * a ≤ a ^ 3 := by
      have : 2 ≤ a ^ 2 := by nlinarith
      nlinarith
    calc
      100 * (2 * a + a ^ 3) ≤ 200 * a ^ 3 := by omega
      _ ≤ a * a ^ 3 := Nat.mul_le_mul_right (a ^ 3) (by omega)
      _ = a ^ 4 := by ring
      _ ≤ n := ha4
  have h100_r : 2 * (a : ℝ) + (a : ℝ) ^ 3 ≤ (n : ℝ) / 100 := by
    have : ((100 * (2 * a + a ^ 3) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h100
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    refine le_trans (le_of_eq (by push_cast; ring)) this
  calc
    (((n * n : ℕ) : ℝ)) * Real.exp (-2 * ((3 / 16 : ℝ) - p) ^ 2 * (n : ℝ))
      ≤ (2 : ℝ) ^ (2 * (a : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) / 100)) := by
          rw [hnn_eq]
          exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (2 * (a : ℝ) + (-((n : ℝ) / 100))) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (-((a : ℝ) ^ 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### Reused-Key Universal Closure for Leveled Schemes (`Informal Theorem 3(i)`) -/

private lemma finDist_bind_comm_sec {α β γ : Type*} (d₁ : FinDist α) (d₂ : FinDist β)
    (f : α → β → FinDist γ) :
    (d₁.bind fun a => d₂.bind fun b => f a b) =
    (d₂.bind fun b => d₁.bind fun a => f a b) := by
  ext c
  simp only [FinDist.pmf_bind]
  unfold FinDist.expect Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma expect_ite_eq_prob_sec {α : Type*} (d : FinDist α) (P : α → Prop)
    [DecidablePred P] :
    d.expect (fun a => if P a then (1 : ℝ) else 0) = d.prob P := by
  unfold FinDist.prob
  refine FinDist.expect_congr d fun a _ => ?_
  by_cases h : P a <;> simp [h]

private lemma prob_bind_le_prob_not_add_sec {α β : Type*} {d : FinDist α} {f : α → FinDist β}
    (P : α → Prop) {Q : β → Prop} (C : ℝ) (hC : 0 ≤ C)
    (hok : ∀ a, P a → (f a).prob Q ≤ C) :
    (d.bind f).prob Q ≤ d.prob (fun a => ¬ P a) + C := by
  rw [FinDist.prob_bind]
  have hpt : ∀ a, (f a).prob Q ≤ (if ¬ P a then (1 : ℝ) else 0) + C := by
    intro a
    by_cases ha : P a
    · rw [if_neg (not_not.mpr ha), zero_add]; exact hok a ha
    · rw [if_pos ha]; linarith [FinDist.prob_le_one (f a) Q]
  refine (FinDist.expect_mono d hpt).trans ?_
  rw [FinDist.expect_add, FinDist.expect_const, expect_ite_eq_prob_sec]

private lemma piFin_prob_not_forall_le_sec {α : Type*} :
    ∀ {m : ℕ} (ds : Fin m → FinDist α) (Qs : Fin m → α → Prop),
      (FinDist.piFin ds).prob (fun xs => ¬ ∀ i : Fin m, Qs i (xs i)) ≤
      ∑ i : Fin m, (ds i).prob (fun x => ¬ Qs i x)
  | 0, _ds, _Qs => by
      unfold FinDist.piFin FinDist.prob
      rw [FinDist.expect_pure]
      simp
  | m + 1, ds, Qs => by
      unfold FinDist.piFin
      rw [Fin.sum_univ_succ]
      refine prob_bind_le_prob_not_add_sec (Qs 0)
        (∑ i : Fin m, (ds i.succ).prob (fun x => ¬ Qs i.succ x))
        (Finset.sum_nonneg fun _ _ => FinDist.prob_nonneg _ _) fun x₀ hx0 => ?_
      rw [FinDist.prob_map]
      refine (FinDist.prob_mono _ fun xs hnot
          (hall : ∀ j : Fin m, Qs j.succ (xs j)) =>
        hnot (fun i => by
          refine Fin.cases ?_ ?_ i
          · exact hx0
          · intro j; exact hall j)).trans ?_
      exact piFin_prob_not_forall_le_sec (fun i => ds i.succ) (fun i => Qs i.succ)

private lemma piFin_bind_each_sec {α β : Type*} :
    ∀ {m : ℕ} (d₁ : Fin m → FinDist α) (d₂ : Fin m → α → FinDist β),
      ((FinDist.piFin d₁).bind fun xs => FinDist.piFin fun k => d₂ k (xs k)) =
        FinDist.piFin (fun k => (d₁ k).bind (d₂ k))
  | 0, _d₁, _d₂ => by
      unfold FinDist.piFin
      rw [hpure_bind_sec]
  | m + 1, d₁, d₂ => by
      conv_lhs =>
        unfold FinDist.piFin
        rw [finDist_bind_assoc_sec]
      conv_rhs =>
        unfold FinDist.piFin
      simp only [finDist_map_bind_sec, finDist_bind_assoc_sec, Fin.cons_zero, Fin.cons_succ]
      refine congrArg (FinDist.bind _) (funext fun x₀ => ?_)
      have hcomm :
          ((FinDist.piFin fun i : Fin m => d₁ i.succ).bind fun tl =>
            (d₂ 0 x₀).bind fun y₀ =>
              (FinDist.piFin fun k : Fin m => d₂ k.succ (tl k)).map fun ytl =>
                Fin.cons (α := fun _ => β) y₀ ytl) =
          ((d₂ 0 x₀).bind fun y₀ =>
            (FinDist.piFin fun i : Fin m => d₁ i.succ).bind fun tl =>
              (FinDist.piFin fun k : Fin m => d₂ k.succ (tl k)).map fun ytl =>
                Fin.cons (α := fun _ => β) y₀ ytl) :=
        finDist_bind_comm_sec _ _ _
      rw [hcomm]
      refine congrArg (FinDist.bind _) (funext fun y₀ => ?_)
      rw [← piFin_bind_each_sec (fun i => d₁ i.succ) (fun k => d₂ k.succ)]
      ext z
      rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map,
        FinDist.prob_bind, FinDist.prob_bind]
      refine FinDist.expect_congr _ fun tl _ => by rw [FinDist.prob_map]

/-- Projected key-generation closure predicate for `SchemeLevel` / `SchemeLevelTwoB`
(`Theorem 7.3` & `Informal Theorem 3(i)`): `(pk, evk, sk)` satisfies `FreshInClosed` on `K_in`
and `LevelEvkClosed` across all `L` levels simultaneously. -/
def LeveledKeyGood {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀)
    (δ_mid δ_inv eps_in epsRef epsXor epsNand : ℝ)
    (q : PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a)) : Prop :=
  ∃ (S_lvl : Fin (L + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (S_mid : Fin L → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2),
    q.2.2.2 = S_lvl (Fin.last L) ∧
    FreshInClosed cfg hn₀ δ_mid eps_in q.1 (S_lvl 0) q.2.1.K_in ∧
    ∀ τ : Fin L, LevelEvkClosed cfg δ_mid δ_inv epsRef epsXor epsNand
      (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ) (q.2.1.levels τ)

lemma leveledTranscriptGood_prob_not_le {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (hκ : 1 ≤ κ) :
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    (leveledKeyGenTranscript hn₀ cfg L).prob
      (fun q => ¬ LeveledTranscriptGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q.1 q.2.1 q.2.2) ≤
      ((3 * L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
  exact (thm_univ_closure_paper hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt
    s_op hs_pos hs_k hs_fl hκ).leveled (L := L)

lemma leveledKeyGood_prob_not_le {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (hκ : 1 ≤ κ) :
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    (leveledKeyGen hn₀ cfg L).prob
      (fun q => ¬ LeveledKeyGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤
      ((3 * L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(κ : ℝ)) := by
  have h := thm_univ_closure_paper hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt
    s_op hs_pos hs_k hs_fl hκ
  dsimp only
  rw [← leveledTranscript_fst hn₀ cfg L, FinDist.prob_map]
  refine (FinDist.prob_mono _ ?_).trans (h.leveled (L := L))
  intro g hn hg
  exact hn ⟨g.2.1, g.2.2, hg⟩

private lemma leveledEval_prob_of_keyGood_abstract {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {δ_mid δ_inv : ℝ}
    (hδ_mid0 : 0 ≤ δ_mid) (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    {eps_in epsRef epsXor epsNand maxUniv : ℝ}
    (heps_in_nn : 0 ≤ eps_in) (hmaxUniv_nn : 0 ≤ maxUniv)
    (hepsRef_le : epsRef ≤ maxUniv) (hepsXor_le : epsXor ≤ maxUniv) (hepsNand_le : epsNand ≤ maxUniv)
    (hnand_comp : ∀ (S_in S_mid S_out : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
      (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a))
      (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)),
      RefTableClosed cfg δ_inv δ_mid epsRef S_in S_mid K_ref →
      NandTableClosed cfg δ_mid δ_inv epsNand S_mid S_out K_nand →
      ∀ (b₀ b₁ : F2) (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)),
        ValidCt δ_inv S_in b₀ ct₀ → ValidCt δ_inv S_in b₁ ct₁ →
        (evalNAND cfg K_ref K_nand ct₀ ct₁).prob
          (fun ct' => ¬ ValidCt δ_inv S_out (1 + b₀ * b₁) ct') ≤ 2 * epsRef + epsNand)
    {q : PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a)}
    (hq : LeveledKeyGood hn₀ cfg δ_mid δ_inv eps_in epsRef epsXor epsNand q)
    {μ : ℕ} (hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2) :
    ((FinDist.piFin fun i => encDist hn₀ q.1 (b i)).bind fun cts =>
      leveledEval cfg q.2.1 C cts).prob
        (fun ct_C => decWithKey q.2.2.2 ct_C ≠ C.eval b) ≤
      ((2 * C.size + 1 : ℕ) : ℝ) * eps_in + 3 * (C.size : ℝ) * maxUniv := by
  let n : ℕ := 2 ^ a
  have hn_pos : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  obtain ⟨S_lvl, S_mid, hsk_eq, hIn, hLvls⟩ := hq
  obtain ⟨μ', _hμ'1, hμ'le, emb, C', hsz, _, heval_b, hlev_eq, _, _⟩ :=
    LayeredCircuit.exists_active_compaction hμ C
  let b' : Fin μ' → F2 := fun k => b (emb k)
  have hdist_eq :
      ((FinDist.piFin fun i => encDist hn₀ q.1 (b i)).bind fun cts =>
        leveledEval cfg q.2.1 C cts) =
      ((FinDist.piFin fun k => encDist hn₀ q.1 (b' k)).bind fun cts' =>
        leveledEval cfg q.2.1 C' cts') := by
    simp_rw [hlev_eq cfg q.2.1]
    rw [← piFin_map_embedding (fun i => encDist hn₀ q.1 (b i)) emb, finDist_map_bind_sec]
  rw [hdist_eq, ← heval_b b, hsk_eq]
  unfold leveledEval
  rw [← finDist_bind_assoc_sec, piFin_bind_each_sec]
  have hconv_err :
      (FinDist.piFin fun k : Fin μ' => (encDist hn₀ q.1 (b' k)).bind (evalRef cfg q.2.1.K_in)).prob
        (fun cts₀ => ¬ ∀ k : Fin μ', ValidCt δ_inv (S_lvl 0) (b' k) (cts₀ k)) ≤
      (μ' : ℝ) * eps_in := by
    refine (piFin_prob_not_forall_le_sec _ _).trans ?_
    calc
      (∑ k : Fin μ', _)
        ≤ ∑ _k : Fin μ', eps_in := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine (FinDist.prob_mono _ fun ct hnot hv => hnot ?_).trans (hIn (b' k))
            exact hv.trans (mul_le_mul_of_nonneg_right hδ_mid_le (Nat.cast_nonneg _))
      _ = (μ' : ℝ) * eps_in := by simp
  have hgate_step : ∀ (τ : Fin L) {w_prev : ℕ} (prevVals : Fin w_prev → F2)
      (prevCts : Fin w_prev → Ct n n),
      (∀ i, ValidCt δ_inv (S_lvl τ.castSucc) (prevVals i) (prevCts i)) →
      ∀ op : GateOp w_prev,
        (evalGateHom cfg (q.2.1.levels τ) prevCts op).prob
          (fun ct' => ¬ ValidCt δ_inv (S_lvl τ.succ) (LayeredCircuit.evalGate prevVals op) ct') ≤
        3 * maxUniv := by
    intro τ w_prev prevVals prevCts hprev op
    have h1_le_3 : maxUniv ≤ 3 * maxUniv := by linarith only [hmaxUniv_nn]
    cases op with
    | pass i =>
        dsimp only [evalGateHom, LayeredCircuit.evalGate]
        have hz : ValidCt δ_inv (S_lvl τ.castSucc) 0 (zeroCt n n) :=
          validCt_zeroCt hδ_inv0 (S_lvl τ.castSucc)
        have h1 := (hLvls τ).2.1 (prevVals i) 0 (prevCts i) (zeroCt n n) (hprev i) hz
        rw [add_zero] at h1
        exact (h1.trans hepsXor_le).trans h1_le_3
    | xorGate i₀ i₁ =>
        dsimp only [evalGateHom, LayeredCircuit.evalGate]
        have h1 := (hLvls τ).2.1 (prevVals i₀) (prevVals i₁) (prevCts i₀) (prevCts i₁)
          (hprev i₀) (hprev i₁)
        exact (h1.trans hepsXor_le).trans h1_le_3
    | nandGate i₀ i₁ =>
        dsimp only [evalGateHom, LayeredCircuit.evalGate]
        have h1 := hnand_comp (S_lvl τ.castSucc) (S_mid τ) (S_lvl τ.succ)
          (q.2.1.levels τ).K_ref (q.2.1.levels τ).K_nand
          (hLvls τ).1 (hLvls τ).2.2
          (prevVals i₀) (prevVals i₁) (prevCts i₀) (prevCts i₁) (hprev i₀) (hprev i₁)
        exact (h1.trans (add_le_add (mul_le_mul_of_nonneg_left hepsRef_le (by norm_num))
          hepsNand_le)).trans_eq (by ring)
  have hlay_err : ∀ (cts₀ : Fin μ' → Ct n n),
      (∀ k, ValidCt δ_inv (S_lvl 0) (b' k) (cts₀ k)) →
      ((evalLayersHom cfg q.2.1.levels C' cts₀ (Fin.last L)).map fun f => f C'.outWire).prob
        (fun ct_C => decWithKey (S_lvl (Fin.last L)) ct_C ≠ C'.eval b') ≤
      3 * (C'.size : ℝ) * maxUniv := by
    intro cts₀ hcts₀
    rw [FinDist.prob_map]
    have hind : ∀ (r : ℕ) (hr : r ≤ L),
        (evalLayersHom cfg q.2.1.levels C' cts₀ ⟨r, Nat.lt_succ_of_le hr⟩).prob
          (fun layerCts =>
            ¬ ∀ w : Fin (C'.width ⟨r, Nat.lt_succ_of_le hr⟩),
                ValidCt δ_inv (S_lvl ⟨r, Nat.lt_succ_of_le hr⟩)
                  (C'.layerVals b' ⟨r, Nat.lt_succ_of_le hr⟩ w) (layerCts w)) ≤
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < r),
          3 * (C'.width τ.succ : ℝ) * maxUniv := by
      intro r
      induction r with
      | zero =>
          intro _
          have hemp : Finset.univ.filter (fun τ : Fin L => τ.1 < 0) = ∅ := by ext τ; simp
          rw [hemp, Finset.sum_empty]
          simp only [evalLayersHom, LayeredCircuit.layerVals]
          unfold FinDist.prob
          rw [FinDist.expect_pure]
          have hok : ¬ (¬ ∀ w : Fin (C'.width ⟨0, Nat.zero_lt_succ L⟩),
              ValidCt δ_inv (S_lvl 0) (b' (Fin.cast C'.width_zero w))
                (cts₀ (Fin.cast C'.width_zero w))) := not_not.mpr fun w => hcts₀ _
          exact le_of_eq (if_neg hok)
      | succ r ihr =>
          intro hrL
          let τ_cur : Fin L := ⟨r, hrL⟩
          simp only [evalLayersHom]
          have hfilt_succ :
              Finset.univ.filter (fun τ : Fin L => τ.1 < r + 1) =
              insert τ_cur (Finset.univ.filter (fun τ : Fin L => τ.1 < r)) := by
            ext τ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            exact ⟨fun h => if hEq : τ.1 = r then Or.inl (Fin.ext hEq) else Or.inr (by omega),
                   fun h => h.elim (fun hEq => hEq ▸ Nat.lt_succ_self r) Nat.lt_succ_of_lt⟩
          have hnot_mem : τ_cur ∉ Finset.univ.filter (fun τ : Fin L => τ.1 < r) := by simp [τ_cur]
          have hsum_step :
              (∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < r),
                3 * (C'.width τ.succ : ℝ) * maxUniv) +
              3 * (C'.width τ_cur.succ : ℝ) * maxUniv =
              ∑ τ ∈ Finset.univ.filter (fun τ : Fin L => τ.1 < r + 1),
                3 * (C'.width τ.succ : ℝ) * maxUniv := by
            rw [hfilt_succ, Finset.sum_insert hnot_mem, add_comm]
          have hstep_bind :
              ((evalLayersHom cfg q.2.1.levels C' cts₀ ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩).bind
                fun prev => FinDist.piFin fun j =>
                  evalGateHom cfg (q.2.1.levels τ_cur) prev (C'.gates τ_cur j)).prob
                (fun layerCts =>
                  ¬ ∀ w : Fin (C'.width ⟨r + 1, Nat.lt_succ_of_le hrL⟩),
                      ValidCt δ_inv (S_lvl ⟨r + 1, Nat.lt_succ_of_le hrL⟩)
                        (C'.layerVals b' ⟨r + 1, Nat.lt_succ_of_le hrL⟩ w) (layerCts w)) ≤
              (evalLayersHom cfg q.2.1.levels C' cts₀ ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩).prob
                (fun prev => ¬ ∀ w : Fin (C'.width ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩),
                  ValidCt δ_inv (S_lvl ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩)
                    (C'.layerVals b' ⟨r, Nat.lt_succ_of_le (le_of_lt hrL)⟩ w) (prev w)) +
              3 * (C'.width τ_cur.succ : ℝ) * maxUniv := by
            apply prob_bind_le_prob_not_add_sec
            · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hmaxUniv_nn
            · intro prev hvp
              simp only [LayeredCircuit.layerVals]
              refine (piFin_prob_not_forall_le_sec _ _).trans ?_
              calc
                (∑ j : Fin (C'.width τ_cur.succ), _)
                  ≤ ∑ _j : Fin (C'.width τ_cur.succ), (3 * maxUniv) :=
                      Finset.sum_le_sum fun j _ => hgate_step τ_cur _ prev hvp (C'.gates τ_cur j)
                _ = 3 * (C'.width τ_cur.succ : ℝ) * maxUniv := by simp; ring
          exact (hstep_bind.trans (add_le_add (ihr (le_of_lt hrL)) le_rfl)).trans_eq hsum_step
    have hL := hind L le_rfl
    have hlast_eq : (⟨L, Nat.lt_succ_of_le le_rfl⟩ : Fin (L + 1)) = Fin.last L := Fin.ext rfl
    rw [hlast_eq] at hL
    have hfilt_univ : Finset.univ.filter (fun τ : Fin L => τ.1 < L) = Finset.univ := by ext τ; simp
    rw [hfilt_univ] at hL
    have hsize_eq :
        (∑ τ : Fin L, 3 * (C'.width τ.succ : ℝ) * maxUniv) = 3 * (C'.size : ℝ) * maxUniv := by
      unfold LayeredCircuit.size
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    rw [hsize_eq] at hL
    refine (FinDist.prob_mono _ fun finalLayer hne hall => ?_).trans hL
    exact hne (decWithKey_of_validCt hδ_inv_lt hn_pos _ _ (hall C'.outWire))
  have houter_bind :
      ((FinDist.piFin fun k : Fin μ' => (encDist hn₀ q.1 (b' k)).bind (evalRef cfg q.2.1.K_in)).bind
        fun cts₀ => (evalLayersHom cfg q.2.1.levels C' cts₀ (Fin.last L)).map fun f => f C'.outWire).prob
        (fun ct_C => decWithKey (S_lvl (Fin.last L)) ct_C ≠ C'.eval b') ≤
      (FinDist.piFin fun k : Fin μ' => (encDist hn₀ q.1 (b' k)).bind (evalRef cfg q.2.1.K_in)).prob
        (fun cts₀ => ¬ ∀ k : Fin μ', ValidCt δ_inv (S_lvl 0) (b' k) (cts₀ k)) +
      3 * (C'.size : ℝ) * maxUniv := by
    apply prob_bind_le_prob_not_add_sec
    · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hmaxUniv_nn
    · exact hlay_err
  refine houter_bind.trans ?_
  rw [hsz]
  have hμ'_r : (μ' : ℝ) ≤ ((2 * C.size + 1 : ℕ) : ℝ) := by exact_mod_cast hμ'le
  have hmul_in : (μ' : ℝ) * eps_in ≤ ((2 * C.size + 1 : ℕ) : ℝ) * eps_in :=
    mul_le_mul_of_nonneg_right hμ'_r heps_in_nn
  exact (add_le_add hconv_err le_rfl).trans (add_le_add hmul_in le_rfl)

/-- Conditioned on ANY fixed `(pk, evk, sk)` satisfying `LeveledKeyGood`, every circuit
`C : LayeredCircuit μ L` (`1 ≤ μ`, even chosen adaptively from `(pk, evk)`) and every plaintext
vector `b : Fin μ → F2` (even chosen adaptively from `(pk, evk)`) evaluates to `C(b)` except with
probability at most `(2 * |C| + 1) * eps_in + 3 * |C| * maxUniv`. -/
lemma leveledEval_prob_of_leveledKeyGood {a n₀ L : ℕ} (hn₀ : 1 ≤ n₀)
    {cfg : EncodingConfig a n₀} {h_maj h' k_maj k_nand : ℕ} {δ_mid δ_inv γ₀ : ℝ}
    (spec : EncodingCorrectnessSpec cfg h_maj h' k_maj k_nand δ_mid δ_inv)
    (hγ₀ : 0 < γ₀)
    (hmargin : (5 / 32 : ℝ) + freshNoiseRate n₀ ≤ δ_mid - γ₀)
    (hδ_mid_le : δ_mid ≤ δ_inv) (hδ_inv_lt : δ_inv < 1 / 2)
    (s_op : TableOp → ℕ)
    (hs_pos : ∀ op, 1 ≤ s_op op)
    (hs_k : ∀ op, s_op op ≤ min (spec.k_op op) (2 ^ a))
    (hs_fl : ∀ op, s_op op ≤ Nat.floor (tableOpDelta δ_mid δ_inv op * ((2 ^ a : ℕ) : ℝ)))
    {κ : ℕ} (hκ : 1 ≤ κ)
    {q : PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a)}
    (hq :
      let n : ℕ := 2 ^ a
      let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
      let p := ermRate cfg.h_mask cfg.L_sum
      let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                      Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
      let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
      let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
      let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
      LeveledKeyGood hn₀ cfg δ_mid δ_inv eps_in
        (epsOp .ref) (epsOp .xor) (epsOp .nand) q)
    {μ : ℕ} (hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2) :
    let n : ℕ := 2 ^ a
    let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
    let p := ermRate cfg.h_mask cfg.L_sum
    let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                    Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
    let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
    let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
    let maxUniv := maxUnivTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
    ((FinDist.piFin fun i => encDist hn₀ q.1 (b i)).bind fun cts =>
      leveledEval cfg q.2.1 C cts).prob
        (fun ct_C => decWithKey q.2.2.2 ct_C ≠ C.eval b) ≤
      ((2 * C.size + 1 : ℕ) : ℝ) * eps_in + 3 * (C.size : ℝ) * maxUniv := by
  dsimp only at hq ⊢
  let n : ℕ := 2 ^ a
  have hδ_mid0 : 0 ≤ δ_mid := by have := freshNoiseRate_nonneg n₀; linarith only [this, hγ₀, hmargin]
  have hδ_inv0 : 0 ≤ δ_inv := hδ_mid0.trans hδ_mid_le
  let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
  let p := ermRate cfg.h_mask cfg.L_sum
  let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                  Real.exp (-2 * γ₀ ^ 2 * (n : ℝ))
  let errRef := gateLookupErr n s_op p h_maj h' δ_mid δ_inv .ref
  let eps_in := (2 : ℝ) ^ (κ : ℝ) * (2 * errFresh + 2 * errRef)
  let epsOp := univTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
  let maxUniv := maxUnivTableErr n T_ev κ spec.N_op s_op p h_maj h' δ_mid δ_inv
  have huniv := thm_univ_closure hn₀ spec hγ₀ hmargin hδ_mid_le hδ_inv_lt
    s_op hs_pos hs_k hs_fl hκ
  have heps_in_nn : 0 ≤ eps_in := by
    obtain ⟨S_lvl, _, _, hIn, _⟩ := hq
    exact (FinDist.prob_nonneg _ _).trans (hIn 0)
  have hepsRef_le : epsOp .ref ≤ maxUniv := le_max_left _ _
  have hepsXor_le : epsOp .xor ≤ maxUniv := (le_max_left _ _).trans (le_max_right _ _)
  have hepsNand_le : epsOp .nand ≤ maxUniv := (le_max_right _ _).trans (le_max_right _ _)
  have hmaxUniv_nn : 0 ≤ maxUniv := by
    refine le_trans ?_ hepsRef_le
    unfold epsOp univTableErr
    have hp_nn : 0 ≤ p := ermRate_nonneg (le_trans (by decide) spec.hh_mask) cfg.L_sum
    have hδ_inv1 : δ_inv ≤ 1 := hδ_inv_lt.le.trans (by norm_num)
    have hr : 0 ≤ tableOpRate p h_maj h' δ_mid δ_inv .ref :=
      add_nonneg hp_nn (majFailProb_nonneg spec.hh_maj hδ_inv0 hδ_inv1)
    have hd : (0 : ℝ) <
        (((Nat.floor (tableOpDelta δ_mid δ_inv .ref * (n : ℝ)) + 1).choose (s_op .ref) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_fl .ref)))
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (pow_nonneg hr _) (by positivity))) hd.le)
  exact leveledEval_prob_of_keyGood_abstract hn₀ hδ_mid0 hδ_mid_le hδ_inv_lt
    heps_in_nn hmaxUniv_nn hepsRef_le hepsXor_le hepsNand_le huniv.2.1 hq hμ C b

/-! ### IND-CPA Quantitative Advantage Bounds from Assumptions 3.4, 4.2, and 6.6 -/

/-- Combine `ExistsPRMDistinguisher ∨ ExistsDLPNDistinguisher` (`Theorem 7.4`) with `Assumption 4.2`
(`C_m = 3`) and `Assumption 3.4` (`2 * n₀ + 2^a ≤ 3 * n₀`) into a single exponential upper bound
in `(a^3 : ℝ)`. -/
lemma indCpa_dichotomy_bound
    {a n₀ T_tot L : ℕ} (hn₀ : 1 ≤ n₀) {cfg : EncodingConfig a n₀}
    {𝓜 : CompModel}
    {η η₀ ε₀ : ℝ} {n_min a₀ : ℕ}
    (hη : 0 < η) (hη₀ : 0 < η₀)
    (ha16 : 16 ≤ a) (ha₀ : a₀ ≤ a) (_hn_min : n_min ≤ 2 ^ a)
    (hn_le_n₀ : 2 ^ a ≤ n₀)
    (hrpow : ∀ a' ≥ a₀, ∀ n₀' : ℕ, 2 ^ a' ≤ n₀' → ((a' ^ 3 : ℕ) : ℝ) ≤ (n₀' : ℝ) ^ ε₀)
    (hd_props : Even cfg.dStar ∧ 4 ≤ cfg.dStar ∧ cfg.dStar ≤ a)
    (hh_eq : cfg.h_mask = prmHMask a) (hL_eq : cfg.L_sum = prmLSum a)
    (hm_bnds : ∀ m, IsCfgTableVarCount cfg m →
      2 ^ a + prmHMask a * cfg.dStar ≤ m ∧ m ≤ (2 ^ a) ^ 3)
    (hPrmAsm : ∀ (c : ℕ), (c = 1 ∨ c = 2) → ∀ (mVec : Fin c → ℕ),
      (∀ ι : Fin c, 2 ^ a + prmHMask a * cfg.dStar ≤ mVec ι ∧ mVec ι ≤ (2 ^ a) ^ 3) →
      ∀ D : FinDist.Distinguisher
          (∀ ι : Fin c,
            CoeffMat (prmHMask a * cfg.dStar) (mVec ι) (2 ^ a) ×
            CoeffMat (prmHMask a * cfg.dStar) (mVec ι) (2 ^ a)),
        𝓜.Admissible D →
        FinDist.adv
          (DPRMLPNReal (2 ^ a) (2 ^ a) mVec cfg.dStar (prmHMask a) (prmLSum a))
          (DPRMLPNUnif (2 ^ a) (2 ^ a) mVec cfg.dStar (prmHMask a)) D.acc ≤
          ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar))
    (hLpnAsm : ∀ (N : ℕ), N ≤ 3 * n₀ →
      ∀ D : FinDist.Distinguisher (Matrix (Fin N) (Fin n₀) F2 × (Fin N → F2)),
        𝓜.Admissible D →
        FinDist.adv
          (DLPNReal n₀ N (lowNoiseRate n₀) (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
          (DLPNUnif n₀ N) D.acc ≤
          ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀))
    {eps : ℝ}
    (hdich : ExistsPRMDistinguisher cfg 𝓜 T_tot (eps / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
             ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 T_tot eps) :
    eps ≤ (4 * ((2 * L + 1 : ℕ) : ℝ) + 16 * ((2 ^ a + 1 : ℕ) : ℝ)) *
      ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ)) := by
  have hΛ : ((a ^ 3 : ℕ) : ℝ) ≤ prmLambdaReal a cfg.dStar :=
    (show ((a ^ 3 : ℕ) : ℝ) ≤ (prmLambda a cfg.dStar : ℝ) by
      exact_mod_cast prmLambda_ge_cube ha16 hd_props.2.1).trans
      (prmLambda_le_prmLambdaReal a cfg.dStar)
  have hε_cube : ((a ^ 3 : ℕ) : ℝ) ≤ (n₀ : ℝ) ^ ε₀ := hrpow a ha₀ n₀ hn_le_n₀
  have hmin_pos : 0 < min η η₀ := lt_min hη hη₀
  rcases hdich with hprm | hdlpn
  · rcases hprm with ⟨c, hc, mVec, hm, D_prm, hAdm_prm, hT, hadv⟩
    -- Cast `cfg.h_mask` and `cfg.L_sum` to `prmHMask a` and `prmLSum a`:
    have hadv_prm :
        eps / (4 * ((2 * L + 1 : ℕ) : ℝ)) ≤
          ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar) := by
      have hcast : ∀ (h₁ h₂ L₁ L₂ : ℕ) (hh : h₁ = h₂) (hL : L₁ = L₂)
          (hPrm' : ∀ D : FinDist.Distinguisher
              (∀ ι : Fin c,
                CoeffMat (h₂ * cfg.dStar) (mVec ι) (2 ^ a) ×
                CoeffMat (h₂ * cfg.dStar) (mVec ι) (2 ^ a)),
            𝓜.Admissible D →
            FinDist.adv
              (DPRMLPNReal (2 ^ a) (2 ^ a) mVec cfg.dStar h₂ L₂)
              (DPRMLPNUnif (2 ^ a) (2 ^ a) mVec cfg.dStar h₂) D.acc ≤
              ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar))
          (D : FinDist.Distinguisher
            (∀ ι : Fin c,
              CoeffMat (h₁ * cfg.dStar) (mVec ι) (2 ^ a) ×
              CoeffMat (h₁ * cfg.dStar) (mVec ι) (2 ^ a))),
          𝓜.Admissible D →
          D.time ≤ T_tot →
          FinDist.adv
            (DPRMLPNReal (2 ^ a) (2 ^ a) mVec cfg.dStar h₁ L₁)
            (DPRMLPNUnif (2 ^ a) (2 ^ a) mVec cfg.dStar h₁) D.acc ≤
          ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar) := by
        intro h₁ h₂ L₁ L₂ hh hL hPrm' D hAdmD hDT
        subst hh; subst hL
        refine (hPrm' D hAdmD).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
        have : (D.time : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hDT
        linarith
      exact hadv.trans (hcast cfg.h_mask (prmHMask a) cfg.L_sum (prmLSum a) hh_eq hL_eq
        (hPrmAsm c hc mVec (fun ι => hm_bnds (mVec ι) (hm ι))) D_prm hAdm_prm hT)
    have hexp_le :
        (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar) ≤
          (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : min η η₀ * ((a ^ 3 : ℕ) : ℝ) ≤ η * prmLambdaReal a cfg.dStar :=
        mul_le_mul (min_le_left η η₀) hΛ (Nat.cast_nonneg _) hη.le
      linarith
    have hmul1 :
        eps ≤ (4 * ((2 * L + 1 : ℕ) : ℝ)) *
          (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by
      have hden : (0 : ℝ) < 4 * ((2 * L + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hden] at hadv_prm
      have hrhs := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ (T_tot : ℝ) + 1 by positivity)
      nlinarith
    have hextra : (0 : ℝ) ≤ (16 * ((2 ^ a + 1 : ℕ) : ℝ)) *
        (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by positivity
    linarith
  · rcases hdlpn with ⟨D_lpn, hAdm_lpn, hT, h1, h2⟩
    have hN : 2 * n₀ + 2 ^ a ≤ 3 * n₀ := by omega
    have hadv_lpn :
        eps / (16 * ((2 ^ a + 1 : ℕ) : ℝ)) ≤
          ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀) := by
      refine (h2.trans h1).trans ((hLpnAsm (2 * n₀ + 2 ^ a) hN D_lpn hAdm_lpn).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
      have : (D_lpn.time : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT
      linarith
    have hexp_le :
        (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀) ≤
          (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1' : min η η₀ * ((a ^ 3 : ℕ) : ℝ) ≤ η₀ * (n₀ : ℝ) ^ ε₀ :=
        mul_le_mul (min_le_right η η₀) hε_cube (Nat.cast_nonneg _) hη₀.le
      linarith
    have hmul2 :
        eps ≤ (16 * ((2 ^ a + 1 : ℕ) : ℝ)) *
          (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by
      have hden : (0 : ℝ) < 16 * ((2 ^ a + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hden] at hadv_lpn
      have hrhs := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ (T_tot : ℝ) + 1 by positivity)
      nlinarith
    have hextra : (0 : ℝ) ≤ (4 * ((2 * L + 1 : ℕ) : ℝ)) *
        (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by positivity
    linarith

/-! ## Corollary 7.6(a): Polynomial-Dimension Relaxed-Efficiency Regime (`cor_fhe_cpa_part_a`) -/

/-- Parameter `a(λ) = max(8, ⌈log₂(λ log₂ λ)⌉)` of Corollary 7.6(a) (`cor:fhe-cpa`(a)). -/
def aPartA (lam : ℕ) : ℕ :=
  max 8 (if lam < 4 then 0 else Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))))

/-- Parameter `n₀(λ) = max(256, λ²) = Θ(λ²)` of Corollary 7.6(a) (`cor:fhe-cpa`(a)). -/
def n₀PartA (lam : ℕ) : ℕ :=
  max 256 (lam ^ 2)

lemma hn₀PartA_pos (lam : ℕ) : 1 ≤ n₀PartA lam :=
  Nat.le_trans (by decide : 1 ≤ 256) (le_max_left 256 (lam ^ 2))

private lemma aPartA_asymptotics :
    (∀ lam : ℕ, 8 ≤ aPartA lam ∧ 256 ≤ n₀PartA lam) ∧
    (∀ lam : ℕ, 256 ≤ lam →
      n₀PartA lam = lam ^ 2 ∧
      8 ≤ Real.logb 2 (lam : ℝ) ∧
      (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ ((2 ^ (aPartA lam) : ℕ) : ℝ) ∧
      ((2 ^ (aPartA lam) : ℕ) : ℝ) ≤ 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ∧
      2 ^ (aPartA lam) ≤ n₀PartA lam ∧
      n₀PartA lam ≤ (2 ^ (aPartA lam)) ^ 2 ∧
      2 ^ (aPartA lam) ≤ 2 * lam ^ 2) ∧
    (∀ lam : ℕ, 65536 ≤ lam →
      16 ≤ Real.logb 2 (lam : ℝ) ∧
      Real.logb 2 (lam : ℝ) ≤ (aPartA lam : ℝ) ∧
      16 ≤ aPartA lam ∧
      (aPartA lam : ℝ) ≤ 3 * Real.logb 2 (lam : ℝ) ∧
      (lam : ℝ) / 2048 ≤ (((2 ^ (aPartA lam)) / (8 * aPartA lam) : ℕ) : ℝ) / 25) := by
  refine ⟨fun lam => ⟨le_max_left _ _, le_max_left _ _⟩, ?_, ?_⟩
  · intro lam hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
    have hn0_eq : n₀PartA lam = lam ^ 2 :=
      max_eq_right (by calc 256 = 16 ^ 2 := by norm_num
        _ ≤ lam ^ 2 := Nat.pow_le_pow_left (by omega) 2)
    have hlog8 : (8 : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
      refine le_logb_two_of_rpow_le ?_
      have : ((256 : ℕ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
      refine le_trans (by norm_num : (2 : ℝ) ^ (8 : ℝ) ≤ (256 : ℝ)) this
    have hprod_ge : (2048 : ℝ) ≤ (lam : ℝ) * Real.logb 2 (lam : ℝ) := by
      have : (256 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
      nlinarith
    have hlog_prod_ge8 : (8 : ℝ) ≤ Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) := by
      refine le_logb_two_of_rpow_le ?_
      linarith [show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num]
    have hceil_ge8' : 8 ≤ Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) := by
      by_contra hlt
      have hle7 : (Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) : ℝ) ≤ 7 := by
        exact_mod_cast (show Nat.ceil _ ≤ 7 by omega)
      linarith [Nat.le_ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)))]
    have ha_eq : aPartA lam = Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) := by
      unfold aPartA
      rw [if_neg (by omega), max_eq_right hceil_ge8']
    have hlow : (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ ((2 ^ (aPartA lam) : ℕ) : ℝ) := by
      have h1 : Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) ≤ (aPartA lam : ℝ) := by
        rw [ha_eq]; exact Nat.le_ceil _
      refine (le_rpow_of_logb_two_le (by linarith) h1).trans_eq ?_
      rw [Real.rpow_natCast]; push_cast; rfl
    have hhi : ((2 ^ (aPartA lam) : ℕ) : ℝ) ≤ 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) := by
      have h1 : (aPartA lam : ℝ) ≤ Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) + 1 := by
        rw [ha_eq]
        have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) by linarith)
        linarith
      calc
        ((2 ^ (aPartA lam) : ℕ) : ℝ)
          = (2 : ℝ) ^ (aPartA lam : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = (2 : ℝ) ^ (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) * (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_add (by norm_num) _ _
        _ = 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_one]
            ring
    have hlog_sqrt : Real.logb 2 (lam : ℝ) ≤ Real.sqrt (lam : ℝ) :=
      logb_two_le_sqrt (by exact_mod_cast (show 64 ≤ lam by omega))
    have hsqrt16 : (16 : ℝ) ≤ Real.sqrt (lam : ℝ) := by
      have : (16 : ℝ) = Real.sqrt 256 := by
        rw [show (256 : ℝ) = (16 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt (by exact_mod_cast hlam)
    have h2n_le_sq : 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ ((lam ^ 2 : ℕ) : ℝ) := by
      have hsq_lam : Real.sqrt (lam : ℝ) * Real.sqrt (lam : ℝ) = (lam : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have h2s : 2 * Real.logb 2 (lam : ℝ) ≤ (lam : ℝ) := by
        calc
          2 * Real.logb 2 (lam : ℝ) ≤ 2 * Real.sqrt (lam : ℝ) := by linarith
          _ ≤ Real.sqrt (lam : ℝ) * Real.sqrt (lam : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (lam : ℝ) := hsq_lam
      push_cast
      nlinarith
    have hn_le_n0 : 2 ^ (aPartA lam) ≤ n₀PartA lam := by
      rw [hn0_eq]
      exact_mod_cast hhi.trans h2n_le_sq
    have hn0_le_n2 : n₀PartA lam ≤ (2 ^ (aPartA lam)) ^ 2 := by
      rw [hn0_eq]
      have hlam_le_n : (lam : ℝ) ≤ ((2 ^ (aPartA lam) : ℕ) : ℝ) := by nlinarith
      have hlam_nat : lam ≤ 2 ^ (aPartA lam) := by exact_mod_cast hlam_le_n
      exact Nat.pow_le_pow_left hlam_nat 2
    have hn_le_2sq : 2 ^ (aPartA lam) ≤ 2 * lam ^ 2 := by
      have : 2 ^ (aPartA lam) ≤ lam ^ 2 := by rw [← hn0_eq]; exact hn_le_n0
      omega
    exact ⟨hn0_eq, hlog8, hlow, hhi, hn_le_n0, hn0_le_n2, hn_le_2sq⟩
  · intro lam hlam
    obtain ⟨_, hlog8, hlow, hhi, _, _, _⟩ :=
      -- Re-derive or invoke the `256 ≤ lam` branch:
      (show n₀PartA lam = lam ^ 2 ∧ 8 ≤ Real.logb 2 (lam : ℝ) ∧
          (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ ((2 ^ (aPartA lam) : ℕ) : ℝ) ∧
          ((2 ^ (aPartA lam) : ℕ) : ℝ) ≤ 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ∧
          True ∧ True ∧ True from by
        have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
        have h8 : (8 : ℝ) ≤ Real.logb 2 (lam : ℝ) :=
          le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (8 : ℝ) ≤ 65536)
            (by exact_mod_cast hlam))
        have hp : (2048 : ℝ) ≤ (lam : ℝ) * Real.logb 2 (lam : ℝ) := by
          have : (65536 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
          nlinarith
        have hlp : (8 : ℝ) ≤ Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) :=
          le_logb_two_of_rpow_le (by linarith [show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num])
        have hc8 : 8 ≤ Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) := by
          by_contra hlt
          have hle7 : (Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) : ℝ) ≤ 7 := by
            exact_mod_cast (show Nat.ceil _ ≤ 7 by omega)
          linarith [Nat.le_ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)))]
        have ha_eq : aPartA lam = Nat.ceil (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) := by
          unfold aPartA; rw [if_neg (by omega), max_eq_right hc8]
        have hl : (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ ((2 ^ (aPartA lam) : ℕ) : ℝ) := by
          have h1 : Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) ≤ (aPartA lam : ℝ) := by
            rw [ha_eq]; exact Nat.le_ceil _
          refine (le_rpow_of_logb_two_le (by linarith) h1).trans_eq ?_
          rw [Real.rpow_natCast]; push_cast; rfl
        have hh : ((2 ^ (aPartA lam) : ℕ) : ℝ) ≤ 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) := by
          have h1 : (aPartA lam : ℝ) ≤ Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) + 1 := by
            rw [ha_eq]
            have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) by linarith)
            linarith
          calc
            ((2 ^ (aPartA lam) : ℕ) : ℝ) = (2 : ℝ) ^ (aPartA lam : ℝ) := by
              rw [Real.rpow_natCast]; push_cast; rfl
            _ ≤ (2 : ℝ) ^ (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ)) + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
            _ = (2 : ℝ) ^ (Real.logb 2 ((lam : ℝ) * Real.logb 2 (lam : ℝ))) * (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_add (by norm_num) _ _
            _ = 2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_one]; ring
        exact ⟨max_eq_right (by nlinarith), h8, hl, hh, trivial, trivial, trivial⟩)
    let ℓ := Real.logb 2 (lam : ℝ)
    have h16 : (16 : ℝ) ≤ ℓ := by
      refine le_logb_two_of_rpow_le ?_
      have : ((65536 : ℕ) : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
      exact le_trans (by norm_num : (2 : ℝ) ^ (16 : ℝ) ≤ (65536 : ℝ)) this
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by positivity
    have hℓ_le_a : ℓ ≤ (aPartA lam : ℝ) := by
      have h1 : (2 : ℝ) ^ ℓ ≤ ((2 ^ (aPartA lam) : ℕ) : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hlam_pos]
        nlinarith [hlow, h16]
      have h2 := le_logb_two_of_rpow_le h1
      have hlog_pow : Real.logb 2 ((2 ^ (aPartA lam) : ℕ) : ℝ) ≤ (aPartA lam : ℝ) := by
        refine logb_two_le_of_le_rpow (by positivity) ?_
        rw [Real.rpow_natCast]; push_cast; exact le_rfl
      exact h2.trans hlog_pow
    have ha16 : 16 ≤ aPartA lam := by
      have : (16 : ℝ) ≤ (aPartA lam : ℝ) := h16.trans hℓ_le_a
      exact_mod_cast this
    have ha_le_3ℓ : (aPartA lam : ℝ) ≤ 3 * ℓ := by
      have hlog_le_lam : ℓ ≤ (lam : ℝ) :=
        (logb_two_le_sqrt (by exact_mod_cast (show 64 ≤ lam by omega))).trans
          (by
            have h1 : (1 : ℝ) ≤ Real.sqrt (lam : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ lam by omega))
            nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (lam : ℝ) by positivity)])
      have h2_2n : (2 : ℝ) ^ (aPartA lam : ℝ) ≤ 2 * (lam : ℝ) ^ 2 := by
        calc
          (2 : ℝ) ^ (aPartA lam : ℝ) = ((2 ^ (aPartA lam) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
          _ ≤ 2 * (lam : ℝ) * ℓ := hhi
          _ ≤ 2 * (lam : ℝ) ^ 2 := by nlinarith
      have hrhs_pow : 2 * (lam : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * ℓ + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm 2 ℓ,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        push_cast; linarith
      have ha_le_2ℓ1 : (aPartA lam : ℝ) ≤ 2 * ℓ + 1 := by
        have h1 := le_logb_two_of_rpow_le (h2_2n.trans hrhs_pow)
        have h2 : Real.logb 2 ((2 : ℝ) ^ (2 * ℓ + 1)) ≤ 2 * ℓ + 1 :=
          logb_two_le_of_le_rpow (Real.rpow_pos_of_pos (by norm_num) _) le_rfl
        exact h1.trans h2
      linarith
    have hs_ge : (lam : ℝ) / 2048 ≤ (((2 ^ (aPartA lam)) / (8 * aPartA lam) : ℕ) : ℝ) / 25 := by
      let a := aPartA lam
      let n := 2 ^ a
      let s := n / (8 * a)
      have ha8 : 8 ≤ a := le_max_left _ _
      have hs1 : 1 ≤ s := (coarse_s_op_valid (n₀ := n₀PartA lam) ha8).1 .ref
      have hmod : n % (8 * a) < 8 * a := Nat.mod_lt n (by omega)
      have h8as : 8 * a ≤ 8 * a * s := by
        calc 8 * a = (8 * a) * 1 := (mul_one _).symm
          _ ≤ (8 * a) * s := Nat.mul_le_mul_left _ hs1
      have hn16 : n ≤ 16 * a * s := by
        calc
          n = (8 * a) * s + n % (8 * a) := (Nat.div_add_mod n (8 * a)).symm
          _ ≤ (8 * a) * s + (8 * a) * s := Nat.add_le_add_left ((le_of_lt hmod).trans h8as) _
          _ = 16 * a * s := by ring
      have hn16_r : (n : ℝ) ≤ 16 * (a : ℝ) * (s : ℝ) := by
        have : (n : ℝ) ≤ ((16 * a * s : ℕ) : ℝ) := by exact_mod_cast hn16
        exact this.trans_eq (by push_cast; ring)
      have h48 : (lam : ℝ) * ℓ ≤ 48 * ℓ * (s : ℝ) := by
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
        nlinarith [hlow, hn16_r, ha_le_3ℓ]
      have hlam48 : (lam : ℝ) ≤ 48 * (s : ℝ) := by nlinarith
      change (lam : ℝ) / 2048 ≤ (s : ℝ) / 25
      linarith
    exact ⟨h16, hℓ_le_a, ha16, ha_le_3ℓ, hs_ge⟩

/-- Companion dichotomy bound for `SchemeFHE` and `SchemeBoot`: combines a circular-assumption
advantage bound `eps / 4 ≤ (T_tot + 1) · 2^{-η Λ}` or `ExistsDLPNDistinguisher` with `Assumption 3.4`
into a single exponential upper bound in `(a^3 : ℝ)`. -/
lemma fhe_dichotomy_bound
    {a n₀ T_tot : ℕ} (hn₀ : 1 ≤ n₀) {cfg : EncodingConfig a n₀}
    {𝓜 : CompModel}
    {η η₀ ε₀ : ℝ} {a₀ : ℕ}
    (hη : 0 < η) (hη₀ : 0 < η₀)
    (ha16 : 16 ≤ a) (ha₀ : a₀ ≤ a)
    (hn_le_n₀ : 2 ^ a ≤ n₀)
    (hrpow : ∀ a' ≥ a₀, ∀ n₀' : ℕ, 2 ^ a' ≤ n₀' → ((a' ^ 3 : ℕ) : ℝ) ≤ (n₀' : ℝ) ^ ε₀)
    (hd4 : 4 ≤ cfg.dStar)
    (hLpnAsm : ∀ (N : ℕ), N ≤ 3 * n₀ →
      ∀ D : FinDist.Distinguisher (Matrix (Fin N) (Fin n₀) F2 × (Fin N → F2)),
        𝓜.Admissible D →
        FinDist.adv
          (DLPNReal n₀ N (lowNoiseRate n₀) (lowNoiseRate_nonneg n₀) (lowNoiseRate_le_one hn₀))
          (DLPNUnif n₀ N) D.acc ≤
          ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀))
    {eps : ℝ}
    (hdich :
      (eps / 4 ≤ ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar)) ∨
      ExistsDLPNDistinguisher hn₀ (2 ^ a) 𝓜 T_tot eps) :
    eps ≤ (4 + 16 * ((2 ^ a + 1 : ℕ) : ℝ)) *
      ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ)) := by
  have hΛ : ((a ^ 3 : ℕ) : ℝ) ≤ prmLambdaReal a cfg.dStar :=
    (show ((a ^ 3 : ℕ) : ℝ) ≤ (prmLambda a cfg.dStar : ℝ) by
      exact_mod_cast prmLambda_ge_cube ha16 hd4).trans
      (prmLambda_le_prmLambdaReal a cfg.dStar)
  have hε_cube : ((a ^ 3 : ℕ) : ℝ) ≤ (n₀ : ℝ) ^ ε₀ := hrpow a ha₀ n₀ hn_le_n₀
  rcases hdich with hcirc | hdlpn
  · have hexp_le :
        (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar) ≤
          (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : min η η₀ * ((a ^ 3 : ℕ) : ℝ) ≤ η * prmLambdaReal a cfg.dStar :=
        mul_le_mul (min_le_left η η₀) hΛ (Nat.cast_nonneg _) hη.le
      linarith
    have hmul1 :
        eps ≤ 4 * (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by
      have hrhs := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ (T_tot : ℝ) + 1 by positivity)
      linarith
    have hextra : (0 : ℝ) ≤ (16 * ((2 ^ a + 1 : ℕ) : ℝ)) *
        (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by positivity
    linarith
  · rcases hdlpn with ⟨D_lpn, hAdm_lpn, hT, h1, h2⟩
    have hN : 2 * n₀ + 2 ^ a ≤ 3 * n₀ := by omega
    have hadv_lpn :
        eps / (16 * ((2 ^ a + 1 : ℕ) : ℝ)) ≤
          ((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀) := by
      refine (h2.trans h1).trans ((hLpnAsm (2 * n₀ + 2 ^ a) hN D_lpn hAdm_lpn).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
      have : (D_lpn.time : ℝ) ≤ (T_tot : ℝ) := by exact_mod_cast hT
      linarith
    have hexp_le :
        (2 : ℝ) ^ (-η₀ * (n₀ : ℝ) ^ ε₀) ≤
          (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1' : min η η₀ * ((a ^ 3 : ℕ) : ℝ) ≤ η₀ * (n₀ : ℝ) ^ ε₀ :=
        mul_le_mul (min_le_right η η₀) hε_cube (Nat.cast_nonneg _) hη₀.le
      linarith
    have hmul2 :
        eps ≤ (16 * ((2 ^ a + 1 : ℕ) : ℝ)) *
          (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by
      have hden : (0 : ℝ) < 16 * ((2 ^ a + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hden] at hadv_lpn
      have hrhs := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ (T_tot : ℝ) + 1 by positivity)
      nlinarith
    have hextra : (0 : ℝ) ≤ 4 *
        (((T_tot : ℝ) + 1) * (2 : ℝ) ^ (-min η η₀ * ((a ^ 3 : ℕ) : ℝ))) := by positivity
    linarith

private lemma partA_exp_bounds {a dL dAdv : ℕ} (ha : 8 ≤ a) :
    (dL * a + 3 + a + 128 * a ^ 2 ≤ (dL + 134) * a ^ 2) ∧
    (a ≤ (dL + 134) * a ^ 2) ∧
    ((dL + 134) * a ^ 2 + 1 ≤ (dL + 135) * a ^ 2) ∧
    (a ^ 3 + 1 ≤ a ^ 4) ∧
    (dL * a + 4 + 2 * a + 256 * a ^ 2 ≤ (dL + 298) * a ^ 2) ∧
    (a * 4 ≤ (dL + 298) * a ^ 2) ∧
    (6 * a + 5 ≤ (dL + 298) * a ^ 2) ∧
    ((dL + 298) * a ^ 2 + 2 ≤ (dL + 300) * a ^ 2) ∧
    (dAdv * ((dL + 135) * a ^ 2) ≤ (dAdv + 1) * (dL + 309) * a ^ 2) ∧
    ((dL + 300) * a ^ 2 ≤ (dAdv + 1) * (dL + 309) * a ^ 2) ∧
    ((dAdv + 1) * (dL + 309) * a ^ 2 + 2 ≤ (dAdv + 1) * (dL + 310) * a ^ 2) ∧
    (dL * a + 4 ≤ (dL + 19) * a ^ 2) ∧
    (a + 5 ≤ (dL + 19) * a ^ 2) ∧
    ((dL + 19) * a ^ 2 + 1 ≤ (dL + 20) * a ^ 2) := by
  have ha2 : 64 ≤ a ^ 2 := by nlinarith
  have ha_a2 : a ≤ a ^ 2 := by nlinarith
  have hdL_a2 : dL * a ≤ dL * a ^ 2 := Nat.mul_le_mul_left dL ha_a2
  have ha34 : a ^ 3 + 1 ≤ a ^ 4 := by
    have : 8 * a ^ 3 ≤ a * a ^ 3 := Nat.mul_le_mul_right _ ha
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
    calc a ^ 3 + 1 ≤ 8 * a ^ 3 := by omega
      _ ≤ a * a ^ 3 := ‹_›
      _ = a ^ 4 := by ring
  have h9 : dAdv * ((dL + 135) * a ^ 2) ≤ (dAdv + 1) * (dL + 309) * a ^ 2 := by
    calc dAdv * ((dL + 135) * a ^ 2)
        ≤ (dAdv + 1) * ((dL + 309) * a ^ 2) :=
          Nat.mul_le_mul (Nat.le_succ dAdv) (Nat.mul_le_mul_right _ (by omega))
      _ = (dAdv + 1) * (dL + 309) * a ^ 2 := (mul_assoc _ _ _).symm
  have h10 : (dL + 300) * a ^ 2 ≤ (dAdv + 1) * (dL + 309) * a ^ 2 := by
    calc (dL + 300) * a ^ 2 = 1 * ((dL + 300) * a ^ 2) := (one_mul _).symm
      _ ≤ (dAdv + 1) * ((dL + 309) * a ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      _ = (dAdv + 1) * (dL + 309) * a ^ 2 := (mul_assoc _ _ _).symm
  have h11 : (dAdv + 1) * (dL + 309) * a ^ 2 + 2 ≤ (dAdv + 1) * (dL + 310) * a ^ 2 := by
    have h2_le : 2 ≤ (dAdv + 1) * a ^ 2 := by
      calc 2 ≤ 1 * 64 := by decide
        _ ≤ (dAdv + 1) * a ^ 2 := Nat.mul_le_mul (by omega) ha2
    calc (dAdv + 1) * (dL + 309) * a ^ 2 + 2
        ≤ (dAdv + 1) * (dL + 309) * a ^ 2 + (dAdv + 1) * a ^ 2 := Nat.add_le_add_left h2_le _
      _ = (dAdv + 1) * (dL + 310) * a ^ 2 := by ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ha34,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith,
          h9, h10, h11,
          by nlinarith, by nlinarith, by nlinarith⟩

lemma rmDim_mono_m (D : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    rmDim D m₁ ≤ rmDim D m₂ := by
  unfold rmDim
  by_cases h1 : D ≤ m₁
  · rw [if_pos h1, if_pos (h1.trans hm)]
    exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hm
  · rw [if_neg h1]
    by_cases h2 : D ≤ m₂
    · rw [if_pos h2, ← Nat.sum_range_choose m₁]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ => Nat.zero_le _).trans
        (Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hm)
    · rw [if_neg h2]
      exact Nat.pow_le_pow_right (by decide) hm

lemma keySwitchKey_bitLen (D m n : ℕ) :
    (inferInstance : BitEncoding (KeySwitchKey D m n)).bitLen = 2 * n * rmDim D m := by
  change Fintype.card {I : Finset (Fin m) // I.card ≤ D} * n +
    Fintype.card {I : Finset (Fin m) // I.card ≤ D} * n = _
  rw [card_monomLe]
  ring

lemma levelEvk_and_fullEvk_bitLen_bounds (a n₀ L : ℕ) (cfg : EncodingConfig a n₀) :
    let D := cfg.h_mask * cfg.dStar
    let mMax := cfgMaxVars cfg
    rmDim D (2 ^ a) ≤ (instBitEncodingLevelEvk a n₀ cfg).bitLen ∧
    (instBitEncodingLevelEvk a n₀ cfg).bitLen ≤ 6 * 2 ^ a * rmDim D mMax ∧
    (L + 1) * rmDim D (2 ^ a) ≤ (instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen ∧
    (instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen ≤ (3 * L + 1) * 2 * 2 ^ a * rmDim D mMax := by
  dsimp only
  let D := cfg.h_mask * cfg.dStar
  let m_in := n₀ + 2 ^ a + cfg.r_maj
  let m_xor := (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj
  let m_ref := 2 ^ a + 2 ^ a + cfg.r_maj
  let m_nand := (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand
  let mMax := cfgMaxVars cfg
  have h1a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hlev_eq : (instBitEncodingLevelEvk a n₀ cfg).bitLen =
      2 * 2 ^ a * rmDim D m_xor + (2 * 2 ^ a * rmDim D m_ref + 2 * 2 ^ a * rmDim D m_nand) := by
    change (inferInstance : BitEncoding (KeySwitchKey D m_xor (2 ^ a))).bitLen +
      ((inferInstance : BitEncoding (KeySwitchKey D m_ref (2 ^ a))).bitLen +
       (inferInstance : BitEncoding (KeySwitchKey D m_nand (2 ^ a))).bitLen) = _
    rw [keySwitchKey_bitLen, keySwitchKey_bitLen, keySwitchKey_bitLen]
  have hfull_eq : (instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen =
      2 * 2 ^ a * rmDim D m_in + L * (instBitEncodingLevelEvk a n₀ cfg).bitLen := by
    change (inferInstance : BitEncoding (KeySwitchKey D m_in (2 ^ a))).bitLen +
      ∑ _ : Fin L, (instBitEncodingLevelEvk a n₀ cfg).bitLen = _
    rw [keySwitchKey_bitLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlev_lo : rmDim D (2 ^ a) ≤ (instBitEncodingLevelEvk a n₀ cfg).bitLen := by
    rw [hlev_eq]
    have h1 : rmDim D (2 ^ a) ≤ rmDim D m_xor := rmDim_mono_m D (by dsimp [m_xor]; omega)
    have h2 : rmDim D m_xor ≤ 2 * 2 ^ a * rmDim D m_xor :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact (h1.trans h2).trans (Nat.le_add_right _ _)
  have hlev_hi : (instBitEncodingLevelEvk a n₀ cfg).bitLen ≤ 6 * 2 ^ a * rmDim D mMax := by
    rw [hlev_eq]
    have hxor : rmDim D m_xor ≤ rmDim D mMax :=
      rmDim_mono_m D ((le_max_left m_xor m_nand).trans (le_max_right m_in _))
    have href : rmDim D m_ref ≤ rmDim D mMax :=
      rmDim_mono_m D ((show m_ref ≤ m_xor by dsimp [m_ref, m_xor]; omega).trans
        ((le_max_left m_xor m_nand).trans (le_max_right m_in _)))
    have hnand : rmDim D m_nand ≤ rmDim D mMax :=
      rmDim_mono_m D ((le_max_right m_xor m_nand).trans (le_max_right m_in _))
    calc
      2 * 2 ^ a * rmDim D m_xor + (2 * 2 ^ a * rmDim D m_ref + 2 * 2 ^ a * rmDim D m_nand)
        ≤ 2 * 2 ^ a * rmDim D mMax + (2 * 2 ^ a * rmDim D mMax + 2 * 2 ^ a * rmDim D mMax) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hxor)
            (Nat.add_le_add (Nat.mul_le_mul_left _ href) (Nat.mul_le_mul_left _ hnand))
      _ = 6 * 2 ^ a * rmDim D mMax := by ring
  have hfull_lo : (L + 1) * rmDim D (2 ^ a) ≤ (instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen := by
    rw [hfull_eq]
    have hin : rmDim D (2 ^ a) ≤ 2 * 2 ^ a * rmDim D m_in :=
      (rmDim_mono_m D (by dsimp [m_in]; omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    calc
      (L + 1) * rmDim D (2 ^ a) = rmDim D (2 ^ a) + L * rmDim D (2 ^ a) := by ring
      _ ≤ 2 * 2 ^ a * rmDim D m_in + L * (instBitEncodingLevelEvk a n₀ cfg).bitLen :=
          Nat.add_le_add hin (Nat.mul_le_mul_left L hlev_lo)
  have hfull_hi : (instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen ≤
      (3 * L + 1) * 2 * 2 ^ a * rmDim D mMax := by
    rw [hfull_eq]
    have hin : rmDim D m_in ≤ rmDim D mMax := rmDim_mono_m D (le_max_left m_in _)
    calc
      2 * 2 ^ a * rmDim D m_in + L * (instBitEncodingLevelEvk a n₀ cfg).bitLen
        ≤ 2 * 2 ^ a * rmDim D mMax + L * (6 * 2 ^ a * rmDim D mMax) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hin) (Nat.mul_le_mul_left L hlev_hi)
      _ = (3 * L + 1) * 2 * 2 ^ a * rmDim D mMax := by ring
  exact ⟨hlev_lo, hlev_hi, hfull_lo, hfull_hi⟩

/-- Conditions on the outer dimension used by the full proof of 7.6(a). -/
structure PartADimensionBounds (N : ℕ → ℕ) : Prop where
  base : ∀ l, 256 ≤ N l
  quad : ∀ l ≥ 256, l^2 ≤ N l ∧ N l ≤ 4*l^2

theorem partA_default_bounds : PartADimensionBounds n₀PartA := by
  refine ⟨fun _ => le_max_left _ _, fun l hl => ?_⟩
  rw [(aPartA_asymptotics.2.1 l hl).1]
  omega

private theorem PartADimensionBounds.asymptotics {N : ℕ → ℕ} (h : PartADimensionBounds N)
    (l : ℕ) (hl : 256 ≤ l) :
    (l^2 ≤ N l ∧ N l ≤ 4*l^2) ∧
    8 ≤ Real.logb 2 (l : ℝ) ∧
    (l : ℝ) * Real.logb 2 (l : ℝ) ≤ ((2 ^ (aPartA l) : ℕ) : ℝ) ∧
    ((2 ^ (aPartA l) : ℕ) : ℝ) ≤ 2 * (l : ℝ) * Real.logb 2 (l : ℝ) ∧
    2 ^ (aPartA l) ≤ N l ∧ N l ≤ (2 ^ (aPartA l)) ^ 2 ∧
    2 ^ (aPartA l) ≤ 2 * l ^ 2 := by
  obtain ⟨he, hg, hlo, hhi, hn, _, hu⟩ := aPartA_asymptotics.2.1 l hl
  rw [he] at hn
  have h2 : 2*l ≤ 2 ^ aPartA l := by
    exact_mod_cast (show 2*(l : ℝ) ≤ ((2 ^ aPartA l : ℕ) : ℝ) by
      nlinarith [Nat.cast_nonneg (α := ℝ) l])
  exact ⟨h.quad l hl, hg, hlo, hhi, hn.trans (h.quad l hl).1,
    (h.quad l hl).2.trans ((show 4*l^2 = (2*l)^2 by ring).le.trans
      (Nat.pow_le_pow_left h2 2)), hu⟩

/-- Eventual bounds used by the parameter proof. The thresholds T, U and
the exponential rate r may depend on the outer dimension schedule. -/
private structure PartAWindow (N : ℕ → ℕ) (T U K : ℕ) (r : ℝ) : Prop where
  t : 65536 ≤ T
  u : T ≤ U
  big : 2^64 ≤ U
  pos : 0 < r
  small : r ≤ 1
  growth : ∀ l ≥ T, 65536 ≤ r*l ∧ r*l ≤ Real.sqrt (N l) ∧
    N l ≤ K*l^2 ∧ 2 ^ aPartA l ≤ N l ∧ N l ≤ (2 ^ aPartA l)^2

private theorem PartADimensionBounds.window {N : ℕ → ℕ} (h : PartADimensionBounds N) :
    PartAWindow N 65536 (2^64) 4 1 := by
  refine ⟨le_rfl, by decide, le_rfl, by norm_num, le_rfl, fun l hl => ?_⟩
  obtain ⟨hq, _, _, _, hn, hu, _⟩ := h.asymptotics l (by omega)
  rw [one_mul]
  exact ⟨by exact_mod_cast hl, Real.le_sqrt_of_sq_le (by exact_mod_cast hq.1), hq.2, hn, hu⟩

private theorem partA_window_of_theta {N : ℕ → ℕ}
    (hgt : ∀ l, 2 ^ aPartA l < N l)
    (h : Asymptotics.IsTheta Filter.atTop (fun l => (N l : ℝ)) (fun l => (l : ℝ)^2)) :
    ∃ T U K r, PartAWindow N T U K r := by
  obtain ⟨C, _, hC⟩ := h.1.exists_pos
  obtain ⟨B, hB, hB'⟩ := h.2.exists_pos
  obtain ⟨l₀, h₀⟩ := Filter.eventually_atTop.mp (hC.bound.and hB'.bound)
  let K := Nat.ceil C + 1
  let r := 1 / (B + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  let T := max (max 65536 l₀) (max (2^K) (Nat.ceil (65536 / r)))
  refine ⟨T, max T (2^64), K, r, by unfold T; omega, le_max_left _ _,
    le_max_right _ _, hr, hr1, fun l hl => ?_⟩
  unfold T at hl
  obtain ⟨hx, hy⟩ := h₀ l (by omega)
  have hN0 : (0:ℝ) ≤ (N l : ℝ) := Nat.cast_nonneg _
  have hl0 : (0:ℝ) ≤ (l:ℝ)^2 := sq_nonneg _
  rw [Real.norm_of_nonneg hN0, Real.norm_of_nonneg hl0] at hx hy
  have hk : C ≤ (K : ℝ) := (Nat.le_ceil _).trans (by unfold K; push_cast; linarith)
  have hu : N l ≤ K*l^2 := by
    exact_mod_cast (hx.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _)))
  refine ⟨?_, ?_, hu, (hgt l).le, ?_⟩
  · rw [mul_comm]
    apply (div_le_iff₀ hr).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (65536 / r) ≤ l by omega))
  · apply Real.le_sqrt_of_sq_le
    unfold r
    rw [one_div, inv_mul_eq_div, div_pow, div_le_iff₀ (by positivity)]
    have hBB : B ≤ (B+1)^2 := by nlinarith
    calc (l:ℝ)^2 ≤ B * N l := hy
      _ ≤ (B+1)^2 * N l := mul_le_mul_of_nonneg_right hBB hN0
      _ = N l * (B+1)^2 := by ring
  · have hlog : (K : ℝ) ≤ Real.logb 2 l := by
      apply le_logb_two_of_rpow_le
      rw [Real.rpow_natCast]
      exact_mod_cast (show 2^K ≤ l by omega)
    have hlo := (aPartA_asymptotics.2.1 l (by omega)).2.2.1
    have hkl : K*l ≤ 2 ^ aPartA l := by
      rw [mul_comm]
      exact_mod_cast ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) l)).trans hlo)
    exact hu.trans ((show K*l^2 ≤ (K*l)^2 by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (by unfold K; nlinarith)).trans
      (Nat.pow_le_pow_left hkl 2))

private lemma partA_fresh_exp {l N n : ℕ} {r : ℝ}
    (hlo : 65536 ≤ r*l) (hsq : r*l ≤ Real.sqrt (N : ℝ))
    (hs : r ≤ 1) (hn : (l : ℝ) ≤ (n : ℝ)) :
    (2:ℝ) ^ (-(Real.sqrt (N : ℝ) / 200)) + (2:ℝ) ^ (-((n : ℝ) / 2048)) ≤
      2 * (2:ℝ) ^ (-(r*l / 2048)) := by
  rw [two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) l)]))

set_option maxHeartbeats 1600000 in
private lemma partA_circuit_error {N : ℕ → ℕ} {T U K : ℕ} {r : ℝ} (hN : PartAWindow N T U K r)
    (hpos : ∀ l, 1 ≤ N l)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    let schemeBin := mkLeveledHEScheme aPartA N hpos
      (fun lam => binCorCfgFamily (aPartA lam) (N lam))
    let schemeTwoB := mkLeveledHEScheme aPartA N hpos
      (fun lam => twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))
    (∀ (lam : ℕ), T ≤ lam → ∀ (L μ : ℕ) (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2),
      ((schemeBin.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => schemeBin.enc pk (b i)).bind fun cts =>
          (schemeBin.eval evk C cts).map fun ctC => (sk, ctC)).prob
        (fun p => schemeBin.decEval p.1 p.2 ≠ C.eval b) ≤
        ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) ∧
      ((schemeTwoB.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => schemeTwoB.enc pk (b i)).bind fun cts =>
          (schemeTwoB.eval evk C cts).map fun ctC => (sk, ctC)).prob
        (fun p => schemeTwoB.decEval p.1 p.2 ≠ C.eval b) ≤
        ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048))) := by
  dsimp only
  -- Shared exponential `2^{-Ω(λ)}` circuit decryption failure bound for any `cfgFamily` with a `spec`:
  have hexp_corr :
      ∀ (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
        (kmFn knFn : ℕ → ℕ)
        (specOf : ∀ lam : ℕ,
          EncodingCorrectnessSpec (cfgFamily (aPartA lam) (N lam))
            8 4 (kmFn lam) (knFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ))
        (hcfg_hm : ∀ a n₀ : ℕ, 8 ≤ a →
          (cfgFamily a n₀).h_mask = prmHMask a ∧ (cfgFamily a n₀).L_sum = prmLSum a)
        (hs_k_of : ∀ lam : ℕ, ∀ op : TableOp,
          (2 ^ (aPartA lam)) / (8 * aPartA lam) ≤ min ((specOf lam).k_op op) (2 ^ (aPartA lam))),
      ∀ lam ≥ T, ∀ (L μ : ℕ) (hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2),
        let sch := mkLeveledHEScheme aPartA N hpos
          (fun l => cfgFamily (aPartA l) (N l))
        ((sch.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => sch.enc pk (b i)).bind fun cts =>
            (sch.eval evk C cts).map fun ctC => (sk, ctC)).prob
          (fun p => sch.decEval p.1 p.2 ≠ C.eval b) ≤
        ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := by
    intro cfgFamily kmFn knFn specOf hcfg_hm hs_k_of lam hlam L μ hμ C b
    dsimp only
    let a := aPartA lam
    let n₀ := N lam
    let cfg := cfgFamily a n₀
    have ha8 : 8 ≤ a := (aPartA_asymptotics.1 lam).1
    have h65 : 65536 ≤ lam := hN.t.trans hlam
    obtain ⟨hlarge, hsq, _, hn, _⟩ := hN.growth lam hlam
    have hn0_256 : 256 ≤ n₀ := (Nat.pow_le_pow_right (show 1 ≤ 2 by decide) ha8).trans hn
    obtain ⟨_, hlog8, hlow, _, _, _, _⟩ := aPartA_asymptotics.2.1 lam (by omega)
    obtain ⟨_, _, _, _, hs_ge⟩ := aPartA_asymptotics.2.2 lam h65
    have hs_val := coarse_s_op_valid (n₀ := n₀) ha8
    obtain ⟨μ', _hμ'1, hμ'le, emb, C', hsz, _, hev_b, hlev_eq, _, _⟩ :=
      LayeredCircuit.exists_active_compaction hμ C
    let b' : Fin μ' → F2 := fun k => b (emb k)
    have hdist_eq :
        ((leveledKeyGen (hpos lam) cfg L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => encDist (hpos lam) pk (b i)).bind fun cts =>
            (leveledEval cfg evk C cts).map fun ctC => (sk, ctC)) =
        ((leveledKeyGen (hpos lam) cfg L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun k => encDist (hpos lam) pk (b' k)).bind fun cts' =>
            (leveledEval cfg evk C' cts').map fun ctC => (sk, ctC)) := by
      refine congrArg (FinDist.bind _) (funext fun q => ?_)
      rcases q with ⟨pk, evk, sk⟩
      simp_rw [hlev_eq cfg evk]
      rw [← piFin_map_embedding (fun i => encDist (hpos lam) pk (b i)) emb,
        finDist_map_bind_sec]
    change ((leveledKeyGen (hpos lam) cfg L).bind fun ⟨pk, evk, sk⟩ =>
      (FinDist.piFin fun i => encDist (hpos lam) pk (b i)).bind fun cts =>
        (leveledEval cfg evk C cts).map fun ctC => (sk, ctC)).prob
      (fun p => decWithKey p.1.2 p.2 ≠ C.eval b) ≤ _
    rw [hdist_eq, ← hev_b b]
    have htc := (thm_correctness (hpos lam) (specOf lam)
      (by norm_num : (0 : ℝ) < 1 / 64)
      (fresh_margin_of_ge_256 hn0_256)
      (by norm_num) (by norm_num)
      (fun _ => (2 ^ a) / (8 * a))
      hs_val.1 (hs_k_of lam) hs_val.2.2.2).2 C' b'
    refine htc.trans ?_
    have hfr_le :
        Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
          Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ)) ≤
        2 * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := by
      have h1 := errFresh_calib_le a n₀
      have hlam_le_n : (lam : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
        have : (lam : ℝ) * 1 ≤ (lam : ℝ) * Real.logb 2 (lam : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [hlow]
      exact h1.trans (partA_fresh_exp hlarge hsq hN.small hlam_le_n)
    have hgate_le :
        maxGateLookupErr (2 ^ a) (fun _ => (2 ^ a) / (8 * a))
          (ermRate cfg.h_mask cfg.L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
        (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := by
      obtain ⟨hhm, hLs⟩ := hcfg_hm a n₀ ha8
      rw [hhm, hLs]
      exact (coarse_maxGateLookupErr_le ha8).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (le_trans (by linarith [mul_le_mul_of_nonneg_right hN.small (Nat.cast_nonneg (α := ℝ) lam)]) hs_ge)))
    have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := Real.rpow_nonneg (by norm_num) _
    have hμ'_r : (μ' : ℝ) ≤ ((2 * C.size + 1 : ℕ) : ℝ) := by exact_mod_cast hμ'le
    rw [hsz]
    calc
      (μ' : ℝ) * _ + ((3 * C.size + μ' : ℕ) : ℝ) * _
        ≤ (μ' : ℝ) * (2 * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048))) +
            ((3 * C.size + μ' : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hfr_le (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hgate_le (Nat.cast_nonneg _))
      _ = (3 * (μ' : ℝ) + 3 * (C.size : ℝ)) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := by
          push_cast; ring
      _ ≤ ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := by
          refine mul_le_mul_of_nonneg_right ?_ hpos2
          push_cast at hμ'_r ⊢
          linarith
  have hcorrBin := hexp_corr binCorCfgFamily
    (fun lam => kMajCalib (aPartA lam))
    (fun lam => kNandCalib (aPartA lam))
    (fun lam => binCorSpec (n₀ := N lam) (aPartA_asymptotics.1 lam).1)
    (fun a n₀ ha => by rw [binCorCfgFamily_of_ge_eight ha]; exact ⟨rfl, rfl⟩)
    (fun lam => (coarse_s_op_valid (n₀ := N lam) (aPartA_asymptotics.1 lam).1).2.1)
  have hcorrTwoB := hexp_corr (twoBCorCfgFamilyOf d₀ hd₀)
    (fun lam => 2 ^ (aPartA lam))
    (fun lam => 2 ^ (aPartA lam))
    (fun lam => twoBCorSpecOf d₀ hd₀ (aPartA lam) (N lam))
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun lam => (coarse_s_op_valid (n₀ := N lam) (aPartA_asymptotics.1 lam).1).2.2.1)
  exact fun lam hlam L μ hμ C b => ⟨hcorrBin lam hlam L μ hμ C b, hcorrTwoB lam hlam L μ hμ C b⟩

/-- Shared conclusion for both choices of outer dimension in Corollary 7.6(a). -/
def PartACircuitErrorAt
  (N : ℕ → ℕ) (hpos : ∀ l, 1 ≤ N l) (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8)
  (T : ℕ) (F : ℕ → ℝ) : Prop :=
    let schemeBin := mkLeveledHEScheme aPartA N hpos
      (fun lam => binCorCfgFamily (aPartA lam) (N lam))
    let schemeTwoB := mkLeveledHEScheme aPartA N hpos
      (fun lam => twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))
    (∀ (lam : ℕ), T ≤ lam → ∀ (L μ : ℕ) (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2),
      ((schemeBin.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => schemeBin.enc pk (b i)).bind fun cts =>
          (schemeBin.eval evk C cts).map fun ctC => (sk, ctC)).prob
        (fun p => schemeBin.decEval p.1 p.2 ≠ C.eval b) ≤
        ((5 * C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(F lam / 4096)) ∧
      ((schemeTwoB.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => schemeTwoB.enc pk (b i)).bind fun cts =>
          (schemeTwoB.eval evk C cts).map fun ctC => (sk, ctC)).prob
        (fun p => schemeTwoB.decEval p.1 p.2 ≠ C.eval b) ≤
        ((5 * C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(F lam / 4096)))


/-- Shared conclusion for both choices of outer dimension in Corollary 7.6(a). -/
abbrev PartACircuitError
  (N : ℕ → ℕ) (hpos : ∀ l, 1 ≤ N l) (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) : Prop :=
  PartACircuitErrorAt N hpos d₀ hd₀ 65536 (fun l => l)

/-- Corollary 7.6(a). Both encodings satisfy the stated circuit-size bound for
every λ ≥ 65536, with explicit exponent λ / 4096. This is an upper bound on
decryption failure and needs no computational assumption. -/
private theorem partA_error_window {N : ℕ → ℕ} {T U K : ℕ} {r : ℝ} (hN : PartAWindow N T U K r)
    (hpos : ∀ l, 1 ≤ N l)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartACircuitErrorAt N hpos d₀ hd₀ T (fun l => r*l) := by
  unfold PartACircuitErrorAt
  intro schemeBin schemeTwoB lam hl L μ hμ C b
  obtain ⟨hb, ht⟩ := partA_circuit_error hN hpos d₀ hd₀ lam hl L μ hμ C b
  suffices h : ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) ≤
      ((5 * C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 4096)) from
    ⟨hb.trans h, ht.trans h⟩
  have h := (hN.growth lam hl).1
  have h₁ : (3 : ℝ) ≤ (2 : ℝ) ^ (r * (lam : ℝ) / 4096) := by
    calc
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h₂ : ((9 * C.size + 3 : ℕ) : ℝ) ≤
      ((5 * C.size + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (r * (lam : ℝ) / 4096) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) C.size]
  refine le_trans (mul_le_mul_of_nonneg_right h₂ (by positivity)) ?_
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact le_of_eq (by ring_nf)


theorem cor_fhe_cpa_part_a_error_of_bounds {N : ℕ → ℕ} (hN : PartADimensionBounds N)
    (hpos : ∀ l, 1 ≤ N l)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartACircuitError N hpos d₀ hd₀ := by
  simpa only [one_mul] using partA_error_window hN.window hpos d₀ hd₀

theorem cor_fhe_cpa_part_a_error
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartACircuitError n₀PartA hn₀PartA_pos d₀ hd₀ :=
  cor_fhe_cpa_part_a_error_of_bounds partA_default_bounds hn₀PartA_pos d₀ hd₀

/-- Shared conclusion for both choices of outer dimension in Corollary 7.6(a). -/
def PartAConclusionAt
  (N : ℕ → ℕ) (hpos : ∀ l, 1 ≤ N l) (𝓜 : CompModel)
  (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8)
  (T U : ℕ) (F : ℕ → ℝ) : Prop :=
    let schemeBin := mkLeveledHEScheme aPartA N hpos
      (fun lam => binCorCfgFamily (aPartA lam) (N lam))
    let schemeTwoB := mkLeveledHEScheme aPartA N hpos
      (fun lam => twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))
    RelaxedLeveledHESpec schemeBin (fun lam => (Real.logb 2 (lam : ℝ)) ^ 2) 𝓜 ∧
    RelaxedLeveledHESpec schemeTwoB
      (fun lam => Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) 𝓜 ∧
    (∀ (lam : ℕ), 256 ≤ lam → ∀ L : ℕ,
      2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ (schemeBin.ctEvalBitLen lam L : ℝ) ∧
      (schemeBin.ctEvalBitLen lam L : ℝ) ≤ 4 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ∧
      schemeTwoB.ctEvalBitLen lam L = schemeBin.ctEvalBitLen lam L) ∧
    (∀ (lam : ℕ), T ≤ lam → ∀ L : ℕ,
      (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2) ≤
        ((instBitEncodingLevelEvk (aPartA lam) (N lam)
            (binCorCfgFamily (aPartA lam) (N lam))).bitLen : ℝ) ∧
      ((instBitEncodingLevelEvk (aPartA lam) (N lam)
          (binCorCfgFamily (aPartA lam) (N lam))).bitLen : ℝ) ≤
        (2 : ℝ) ^ ((900 : ℝ) * (Real.logb 2 (lam : ℝ)) ^ 2) ∧
      ((L : ℝ) + 1) * (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2) ≤
        ((schemeBin.bitEVK lam L).bitLen : ℝ) ∧
      ((schemeBin.bitEVK lam L).bitLen : ℝ) ≤ (schemeBin.evkBitLen lam L : ℝ) ∧
      (schemeBin.evkBitLen lam L : ℝ) ≤
        ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * (Real.logb 2 (lam : ℝ)) ^ 2)) ∧
    (∀ (lam : ℕ), U ≤ lam → ∀ L : ℕ,
      (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) ≤
        ((instBitEncodingLevelEvk (aPartA lam) (N lam)
            (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))).bitLen : ℝ) ∧
      ((instBitEncodingLevelEvk (aPartA lam) (N lam)
          (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))).bitLen : ℝ) ≤
        (2 : ℝ) ^ ((3200 : ℝ) * (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ)))) ∧
      ((L : ℝ) + 1) *
        (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) ≤
        ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ∧
      ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ≤ (schemeTwoB.evkBitLen lam L : ℝ) ∧
      (schemeTwoB.evkBitLen lam L : ℝ) ≤
        ((L : ℝ) + 1) *
          (2 : ℝ) ^ ((3200 : ℝ) * (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))))) ∧
    (∀ (lam : ℕ), T ≤ lam → ∀ (L μ : ℕ) (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2),
      ((schemeBin.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => schemeBin.enc pk (b i)).bind fun cts =>
          (schemeBin.eval evk C cts).map fun ctC => (sk, ctC)).prob
        (fun p => schemeBin.decEval p.1 p.2 ≠ C.eval b) ≤
        ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(F lam / 2048)) ∧
      ((schemeTwoB.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
        (FinDist.piFin fun i => schemeTwoB.enc pk (b i)).bind fun cts =>
          (schemeTwoB.eval evk C cts).map fun ctC => (sk, ctC)).prob
        (fun p => schemeTwoB.decEval p.1 p.2 ≠ C.eval b) ≤
        ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(F lam / 2048)))


/-- Shared conclusion for both choices of outer dimension in Corollary 7.6(a). -/
abbrev PartAConclusion
  (N : ℕ → ℕ) (hpos : ∀ l, 1 ≤ N l) (𝓜 : CompModel)
  (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) : Prop :=
  PartAConclusionAt N hpos 𝓜 d₀ hd₀ 65536 (2^64) (fun l => l)

set_option maxHeartbeats 2000000 in
private theorem partA_window_spec {N : ℕ → ℕ} {T U K : ℕ} {r : ℝ} (hN : PartAWindow N T U K r)
    (hpos : ∀ l, 1 ≤ N l) (𝓜 : CompModel)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartAConclusionAt N hpos 𝓜 d₀ hd₀ T U (fun l => r*l) := by
  unfold PartAConclusionAt
  have hr := hN.pos
  have hT := hN.t
  dsimp only
  let schemeBin := mkLeveledHEScheme aPartA N hpos
    (fun lam => binCorCfgFamily (aPartA lam) (N lam))
  let schemeTwoB := mkLeveledHEScheme aPartA N hpos
    (fun lam => twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))
  have hcorr := partA_circuit_error hN hpos d₀ hd₀
  have hfresh_corr :
      ∀ (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
        (kmFn knFn : ℕ → ℕ)
        (specOf : ∀ lam : ℕ,
          EncodingCorrectnessSpec (cfgFamily (aPartA lam) (N lam))
            8 4 (kmFn lam) (knFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ))
        (hs_k_of : ∀ lam : ℕ, ∀ op : TableOp,
          (2 ^ (aPartA lam)) / (8 * aPartA lam) ≤ min ((specOf lam).k_op op) (2 ^ (aPartA lam))),
      ∀ lam ≥ T, ∀ (L : ℕ) (b₀ : F2),
        let sch := mkLeveledHEScheme aPartA N hpos
          (fun l => cfgFamily (aPartA l) (N l))
        ((sch.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
          (sch.enc pk b₀).map fun ct₁ => (sk, ct₁)).prob
          (fun p => sch.decFresh p.1 p.2 ≠ b₀) ≤
        2 * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048)) := by
    intro cfgFamily kmFn knFn specOf hs_k_of lam hlam L b₀
    dsimp only
    let a := aPartA lam
    let n₀ := N lam
    let cfg := cfgFamily a n₀
    have ha8 : 8 ≤ a := (aPartA_asymptotics.1 lam).1
    have h65 : 65536 ≤ lam := hN.t.trans hlam
    obtain ⟨hlarge, hsq, _, hn, _⟩ := hN.growth lam hlam
    have hn0_256 : 256 ≤ n₀ := (Nat.pow_le_pow_right (show 1 ≤ 2 by decide) ha8).trans hn
    obtain ⟨_, hlog8, hlow, _, _, _, _⟩ := aPartA_asymptotics.2.1 lam (by omega)
    have hs_val := coarse_s_op_valid (n₀ := n₀) ha8
    have hfeq :
        ((leveledKeyGen (hpos lam) cfg L).bind fun ⟨pk, _evk, sk⟩ =>
          (encDist (hpos lam) pk b₀).map fun ct₁ => (sk, ct₁)).prob
          (fun p => decWithKey p.1.1 p.2 ≠ b₀) =
        ((pkKeyGenDist n₀ (2 ^ a) (hpos lam)).bind fun ⟨pk, S_init⟩ =>
          (encDist (hpos lam) pk b₀).map fun ct₁ => (S_init, ct₁)).prob
          (fun q => decWithKey q.1 q.2 ≠ b₀) := by
      rw [← leveled_fresh_dist_eq (L := L) (hpos lam) cfg b₀]
      unfold FinDist.prob
      simp only [FinDist.expect_bind, FinDist.expect_map]
    change ((leveledKeyGen (hpos lam) cfg L).bind fun ⟨pk, _evk, sk⟩ =>
      (encDist (hpos lam) pk b₀).map fun ct₁ => (sk, ct₁)).prob
      (fun p => decWithKey p.1.1 p.2 ≠ b₀) ≤ _
    rw [hfeq]
    have htc1 := (thm_correctness (hpos lam) (specOf lam)
      (by norm_num : (0 : ℝ) < 1 / 64)
      (fresh_margin_of_ge_256 hn0_256)
      (by norm_num) (by norm_num)
      (fun _ => (2 ^ a) / (8 * a))
      hs_val.1 (hs_k_of lam) hs_val.2.2.2).1 b₀
    refine ((FinDist.prob_mono _ fun q hne => Or.inr hne).trans htc1).trans ?_
    have h1 := errFresh_calib_le a n₀
    dsimp [a, n₀] at h1 ⊢
    have hlam_le_n : (lam : ℝ) ≤ ((2 ^ aPartA lam : ℕ) : ℝ) := by
      have : (lam : ℝ) * 1 ≤ (lam : ℝ) * Real.logb 2 (lam : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [hlow]
    exact h1.trans (partA_fresh_exp hlarge hsq hN.small hlam_le_n)
  have hfreshBin := hfresh_corr binCorCfgFamily
    (fun lam => kMajCalib (aPartA lam))
    (fun lam => kNandCalib (aPartA lam))
    (fun lam => binCorSpec (n₀ := N lam) (aPartA_asymptotics.1 lam).1)
    (fun lam => (coarse_s_op_valid (n₀ := N lam) (aPartA_asymptotics.1 lam).1).2.1)
  have hfreshTwoB := hfresh_corr (twoBCorCfgFamilyOf d₀ hd₀)
    (fun lam => 2 ^ (aPartA lam))
    (fun lam => 2 ^ (aPartA lam))
    (fun lam => twoBCorSpecOf d₀ hd₀ (aPartA lam) (N lam))
    (fun lam => (coarse_s_op_valid (n₀ := N lam) (aPartA_asymptotics.1 lam).1).2.2.1)
  -- Shared client polynomial bound `C_cl * lam ^ 4` for `schemeBin` and `schemeTwoB`:
  have hclient_poly :
      ∃ (C_cl d_cl : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
        schemeBin.pkBitLen lam L ≤ C_cl * lam ^ d_cl ∧
        schemeBin.encTime lam L ≤ C_cl * lam ^ d_cl ∧
        schemeBin.decFreshTime lam L ≤ C_cl * lam ^ d_cl ∧
        schemeBin.ctEvalBitLen lam L ≤ C_cl * lam ^ d_cl ∧
        schemeBin.decTime lam L ≤ C_cl * lam ^ d_cl := by
    let fMax (lam : ℕ) : ℕ :=
      N lam * (N lam + 2 ^ (aPartA lam)) +
        2 * 2 ^ (aPartA lam) + (2 ^ (aPartA lam)) ^ 2
    have h256 : ∀ lam ≥ T, fMax lam ≤ (K*(K+2)+8) * lam ^ 4 := by
      intro lam hlam
      have hu := (hN.growth lam hlam).2.2.1
      have hn := (aPartA_asymptotics.2.1 lam (by omega)).2.2.2.2.2.2
      have h1 : 1 ≤ lam ^ 2 := Nat.one_le_pow 2 lam (by omega)
      have hsq := Nat.pow_le_pow_left hn 2
      have hm := Nat.mul_le_mul hu (Nat.add_le_add hu hn)
      dsimp [fMax]
      nlinarith only [hm, hsq, hn, show lam^2 ≤ lam^4 by
        exact Nat.pow_le_pow_right (by omega) (by decide)]
    obtain ⟨C_cl, _, hC_cl⟩ := eventually_poly_to_all h256
    refine ⟨C_cl, 4, fun lam L hlam1 => ?_⟩
    have hb := hC_cl lam hlam1
    dsimp [schemeBin, mkLeveledHEScheme, fMax] at hb ⊢
    have hdf : N lam * 2 ^ (aPartA lam) ≤ N lam * (N lam + 2 ^ (aPartA lam)) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  -- Shared `IsNegligible` correctness & IND-CPA proofs for both `binCorCfgFamily` and `twoBCorCfgFamily`:
  have hsuper_base : ∀ K : ℝ, 0 < K → ∃ lam₂ : ℕ, ∀ lam ≥ lam₂,
      K * Real.logb 2 (lam : ℝ) ≤ (lam : ℝ) / 2048 := by
    intro K hK
    let B := Nat.ceil (2048 * K) + 8
    refine ⟨B ^ 2, fun lam hlam => ?_⟩
    have h64 : 64 ≤ lam := by
      have : 8 ≤ B := by dsimp [B]; omega
      calc 64 = 8 ^ 2 := by norm_num
        _ ≤ B ^ 2 := Nat.pow_le_pow_left this 2
        _ ≤ lam := hlam
    have hls := logb_two_le_sqrt (show (64 : ℝ) ≤ (lam : ℝ) by exact_mod_cast h64)
    have hB_sq : (B : ℝ) ≤ Real.sqrt (lam : ℝ) := by
      have : (B : ℝ) = Real.sqrt (((B ^ 2 : ℕ) : ℝ)) := by
        push_cast; exact (Real.sqrt_sq (by positivity)).symm
      rw [this]; exact Real.sqrt_le_sqrt (by exact_mod_cast hlam)
    have hKB : 2048 * K ≤ (B : ℝ) := by
      dsimp [B]; push_cast
      linarith [Nat.le_ceil (2048 * K)]
    have hsq_lam : Real.sqrt (lam : ℝ) * Real.sqrt (lam : ℝ) = (lam : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc
      K * Real.logb 2 (lam : ℝ) ≤ K * Real.sqrt (lam : ℝ) :=
        mul_le_mul_of_nonneg_left hls hK.le
      _ = ((2048 * K) * Real.sqrt (lam : ℝ)) / 2048 := by ring
      _ ≤ (Real.sqrt (lam : ℝ) * Real.sqrt (lam : ℝ)) / 2048 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hKB.trans hB_sq) (Real.sqrt_nonneg _)) (by norm_num)
      _ = (lam : ℝ) / 2048 := by rw [hsq_lam]
  have hsuper_lin : ∀ c : ℝ, 0 < c → ∃ l₀ : ℕ, ∀ l ≥ l₀,
      c * Real.logb 2 (l : ℝ) ≤ r*l / 2048 := by
    intro c hc
    obtain ⟨l₀, hh⟩ := hsuper_base (c/r) (by positivity)
    refine ⟨l₀, fun l hl => ?_⟩
    specialize hh l hl
    rw [div_mul_eq_mul_div, div_le_iff₀ hr] at hh
    linarith
  have hindCpa_partA :
      ∀ (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
        (hprops : ∀ a n₀ : ℕ, 8 ≤ a → n₀ ≤ (2 ^ a) ^ 2 →
          (Even (cfgFamily a n₀).dStar ∧ 4 ≤ (cfgFamily a n₀).dStar ∧ (cfgFamily a n₀).dStar ≤ a) ∧
          (cfgFamily a n₀).h_mask = prmHMask a ∧ (cfgFamily a n₀).L_sum = prmLSum a ∧
          (cfgFamily a n₀).h_mask * (cfgFamily a n₀).dStar ≤ 32 * a ∧
          (∀ m, IsCfgTableVarCount (cfgFamily a n₀) m →
            2 ^ a + prmHMask a * (cfgFamily a n₀).dStar ≤ m ∧ m ≤ (2 ^ a) ^ 3)),
      let sch := mkLeveledHEScheme aPartA N hpos
        (fun l => cfgFamily (aPartA l) (N l))
      ∀ (dL dAdv : ℕ),
        ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
          ∀ (lam L : ℕ), L ≤ lam ^ dL →
            ∀ D : FinDist.Distinguisher (sch.PK lam L × sch.EVK lam L × sch.CT0 lam L),
              𝓜.Admissible D →
              D.time ≤ (lam + sch.evkBitLen lam L) ^ dAdv →
              FinDist.adv (indCpaDist sch lam L 1) (indCpaDist sch lam L 0) D.acc ≤ advBound lam := by
    intro cfgFamily hprops sch dL dAdv
    obtain ⟨ε₀, η₀, hε₀, _, hη₀, hLpnB⟩ := hLPN
    obtain ⟨η, n_min, hη, _, hPrmB⟩ := hPRM 3 (by decide)
    obtain ⟨a₀, hrpow⟩ := rpow_eps_ge_cube hε₀
    let K_exp : ℕ := (dAdv + 1) * (dL + 310) + dL + 20
    let η_min : ℝ := min η η₀
    have hη_min : 0 < η_min := lt_min hη hη₀
    let a_thr : ℕ := max 64 (max a₀ (Nat.ceil (((K_exp + 2 : ℕ) : ℝ) / η_min) + 1))
    let lam₁ : ℕ := max (2 ^ a_thr) (max T n_min)
    let gAdv (lam : ℕ) : ℝ := (2 : ℝ) ^ (-((aPartA lam : ℝ) ^ 2))
    have hg_neg : IsNegligible gAdv := by
      refine isNegligible_of_superlog_exp 0 65536 (fun lam => (aPartA lam : ℝ) ^ 2) ?_ ?_
      · intro lam _
        dsimp [gAdv]
        simp only [pow_zero, one_mul]
        exact ⟨Real.rpow_nonneg (by norm_num) _, le_rfl⟩
      · intro K hK
        let mK := max 16 (Nat.ceil K + 1)
        refine ⟨max 65536 (2 ^ mK), fun lam hlam => ?_⟩
        have h65 : 65536 ≤ lam := (le_max_left _ _).trans hlam
        have h2m : 2 ^ mK ≤ lam := (le_max_right _ _).trans hlam
        have hℓ_le_a := (aPartA_asymptotics.2.2 lam h65).2.1
        have hm_le_ℓ : (mK : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
          refine le_logb_two_of_rpow_le ?_
          rw [Real.rpow_natCast]
          exact_mod_cast h2m
        have hK_le_ℓ : K ≤ Real.logb 2 (lam : ℝ) := by
          have : K ≤ (mK : ℝ) :=
            (Nat.le_ceil K).trans (by exact_mod_cast ( (Nat.le_succ _).trans (le_max_right 16 _) ))
          exact this.trans hm_le_ℓ
        have hlog_nn : 0 ≤ Real.logb 2 (lam : ℝ) := by
          linarith [(aPartA_asymptotics.2.2 lam h65).1]
        calc
          K * Real.logb 2 (lam : ℝ)
            ≤ Real.logb 2 (lam : ℝ) * Real.logb 2 (lam : ℝ) :=
              mul_le_mul_of_nonneg_right hK_le_ℓ hlog_nn
          _ = (Real.logb 2 (lam : ℝ)) ^ 2 := (sq _).symm
          _ ≤ (aPartA lam : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nn hℓ_le_a 2
    refine ⟨fun lam => if lam < lam₁ then 1 else gAdv lam,
      isNegligible_ite_one lam₁ (fun _ _ => Real.rpow_nonneg (by norm_num) _) hg_neg, ?_⟩
    intro lam L hL D hAdmD hDT
    dsimp only
    by_cases hlt : lam < lam₁
    · rw [if_pos hlt]; exact adv_le_one_sec _ _ D
    · rw [if_neg hlt]
      have hlam₁ : lam₁ ≤ lam := Nat.le_of_not_lt hlt
      have hcut : T ≤ lam := ((le_max_left T n_min).trans (le_max_right _ _)).trans hlam₁
      have h65 := hT.trans hcut
      have hnmin_lam : n_min ≤ lam := ((le_max_right T n_min).trans (le_max_right _ _)).trans hlam₁
      have hathr_lam : 2 ^ a_thr ≤ lam := (le_max_left _ _).trans hlam₁
      let a := aPartA lam
      let n₀ := N lam
      let cfg := cfgFamily a n₀
      have ha8 : 8 ≤ a := (aPartA_asymptotics.1 lam).1
      obtain ⟨_, hlog8, hlow, _, _, _, _⟩ := aPartA_asymptotics.2.1 lam (by omega)
      obtain ⟨_, _, _, hn_le_n0, hn0_le_n2⟩ := hN.growth lam hcut
      obtain ⟨_, hℓ_le_a, ha16, _, _⟩ := aPartA_asymptotics.2.2 lam h65
      have hathr_le_a : a_thr ≤ a := by
        have h1 : (a_thr : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
          refine le_logb_two_of_rpow_le ?_
          rw [Real.rpow_natCast]; exact_mod_cast hathr_lam
        exact_mod_cast (h1.trans hℓ_le_a)
      have ha64 : 64 ≤ a := (le_max_left 64 _).trans hathr_le_a
      have ha0_le : a₀ ≤ a := ((le_max_left a₀ _).trans (le_max_right 64 _)).trans hathr_le_a
      have hK_le_a : (((K_exp + 2 : ℕ) : ℝ) / η_min) ≤ (a : ℝ) := by
        have hnat : Nat.ceil (((K_exp + 2 : ℕ) : ℝ) / η_min) + 1 ≤ a :=
          ((le_max_right a₀ _).trans (le_max_right 64 _)).trans hathr_le_a
        exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hnat))
      have hlam_le_2a : lam ≤ 2 ^ a := by
        have : (lam : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
          have : (lam : ℝ) * 1 ≤ (lam : ℝ) * Real.logb 2 (lam : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith [hlow]
        exact_mod_cast this
      have hnmin_2a : n_min ≤ 2 ^ a := hnmin_lam.trans hlam_le_2a
      obtain ⟨hd_p, hhm, hLs, hD32, hm_bnds⟩ := hprops a n₀ ha8 hn0_le_n2
      -- Bound `M ≤ 2 ^ (128 * a^2)` and `T_tot + 1 ≤ 2 ^ ((dAdv + 1) * (dL + 310) * a^2)`:
      let M := rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
      have hmMax_bnds : 1 ≤ cfgMaxVars cfg ∧ cfgMaxVars cfg ≤ (2 ^ a) ^ 3 := by
        have h_in := hm_bnds (n₀ + 2 ^ a + cfg.r_maj) (Or.inl rfl)
        have h_xor := hm_bnds ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (Or.inr (Or.inr (Or.inl rfl)))
        have h_nand := hm_bnds ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (Or.inr (Or.inr (Or.inr rfl)))
        refine ⟨Nat.le_trans (by omega : 1 ≤ 2 ^ a + prmHMask a * cfg.dStar)
          (h_in.1.trans (le_max_left _ _)), max_le h_in.2 (max_le h_xor.2 h_nand.2)⟩
      have hM_le : M ≤ 2 ^ (128 * a ^ 2) := by
        have h2m : 2 * cfgMaxVars cfg ≤ 2 ^ (4 * a) := by
          calc
            2 * cfgMaxVars cfg ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_bnds.2
            _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
            _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          M ≤ (2 * cfgMaxVars cfg) ^ (cfg.h_mask * cfg.dStar) :=
            rmDim_le_two_mul_pow _ hmMax_bnds.1
          _ ≤ (2 ^ (4 * a)) ^ (32 * a) :=
            (Nat.pow_le_pow_left h2m _).trans
              (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hD32)
          _ = 2 ^ (128 * a ^ 2) := by rw [← pow_mul]; congr 1; ring
      have hL_2a : L ≤ 2 ^ (dL * a) :=
        hL.trans ((Nat.pow_le_pow_left hlam_le_2a dL).trans_eq (by rw [← pow_mul, mul_comm]))
      have hevk_le : lam + sch.evkBitLen lam L ≤ 2 ^ ((dL + 135) * a ^ 2) := by
        obtain ⟨pe1, pe2, pe3, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          partA_exp_bounds (dL := dL) (dAdv := dAdv) ha8
        dsimp [sch, mkLeveledHEScheme]
        change lam + (3 * L + 1) * 2 * 2 ^ a * M ≤ _
        have h3L1 : 3 * L + 1 ≤ 2 ^ (dL * a + 2) := by
          have : 1 ≤ 2 ^ (dL * a) := Nat.one_le_pow _ _ (by decide)
          calc 3 * L + 1 ≤ 4 * 2 ^ (dL * a) := by omega
            _ = 2 ^ (dL * a) * 2 ^ 2 := by ring
            _ = 2 ^ (dL * a + 2) := (pow_add 2 _ 2).symm
        have hterm : (3 * L + 1) * 2 * 2 ^ a * M ≤ 2 ^ (dL * a + 3 + a + 128 * a ^ 2) := by
          calc
            (3 * L + 1) * 2 * 2 ^ a * M
              ≤ 2 ^ (dL * a + 2) * 2 ^ 1 * 2 ^ a * 2 ^ (128 * a ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3L1 le_rfl) le_rfl) hM_le
            _ = 2 ^ (dL * a + 3 + a + 128 * a ^ 2) := by
                simp only [← pow_add]
        calc
          lam + (3 * L + 1) * 2 * 2 ^ a * M
            ≤ 2 ^ a + 2 ^ ((dL + 134) * a ^ 2) :=
              Nat.add_le_add hlam_le_2a
                (hterm.trans (Nat.pow_le_pow_right (by decide) pe1))
          _ ≤ 2 ^ ((dL + 134) * a ^ 2) + 2 ^ ((dL + 134) * a ^ 2) :=
              Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) pe2) _
          _ = 2 ^ ((dL + 134) * a ^ 2 + 1) := by rw [pow_succ']; omega
          _ ≤ 2 ^ ((dL + 135) * a ^ 2) :=
              Nat.pow_le_pow_right (by decide) pe3
      have hovhd_le : indCpaSimOverhead cfg L ≤ 2 ^ ((dL + 300) * a ^ 2) := by
        obtain ⟨_, _, _, pe4, pe5, pe6, pe7, pe8, _, _, _, _, _, _⟩ :=
          partA_exp_bounds (dL := dL) (dAdv := dAdv) ha8
        unfold indCpaSimOverhead
        have h3L7 : 3 * L + 7 ≤ 2 ^ (dL * a + 4) := by
          have : 1 ≤ 2 ^ (dL * a) := Nat.one_le_pow _ _ (by decide)
          calc 3 * L + 7 ≤ 3 * 2 ^ (dL * a) + 7 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hL_2a) 7
            _ ≤ 16 * 2 ^ (dL * a) := by omega
            _ = 2 ^ (dL * a) * 2 ^ 4 := by ring
            _ = 2 ^ (dL * a + 4) := (pow_add 2 _ 4).symm
        have hLs_2a : cfg.L_sum + 1 ≤ 2 ^ a := by
          rw [hLs]
          have h1 : prmLSum a ≤ a ^ 3 := prmLSum_le_cube (by omega)
          exact ((Nat.add_le_add_right h1 1).trans pe4).trans (pow_four_le_two_pow ha16)
        have hM2 : M ^ 2 ≤ 2 ^ (256 * a ^ 2) := by
          calc M ^ 2 ≤ (2 ^ (128 * a ^ 2)) ^ 2 := Nat.pow_le_pow_left hM_le 2
            _ = 2 ^ (256 * a ^ 2) := by rw [← pow_mul]; congr 1; ring
        have ht1 : (3 * L + 7) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤
            2 ^ ((dL + 298) * a ^ 2) := by
          calc
            (3 * L + 7) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2
              ≤ 2 ^ (dL * a + 4) * 2 ^ a * 2 ^ a * 2 ^ (256 * a ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3L7 le_rfl) hLs_2a) hM2
            _ = 2 ^ (dL * a + 4 + 2 * a + 256 * a ^ 2) := by
                simp only [← pow_add]; congr 1; omega
            _ ≤ 2 ^ ((dL + 298) * a ^ 2) :=
                Nat.pow_le_pow_right (by decide) pe5
        have ht2 : (2 ^ a) ^ 4 ≤ 2 ^ ((dL + 298) * a ^ 2) := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) pe6
        have ht3 : 4 * (n₀ + 2 ^ a + 1) ^ 3 ≤ 2 ^ ((dL + 298) * a ^ 2) := by
          have hn0_step : n₀ + 2 ^ a + 1 ≤ 2 ^ (2 * a + 1) := by
            have h2a_sq : 2 ^ a + 1 ≤ (2 ^ a) ^ 2 := by
              have h256 : 256 ≤ 2 ^ a := by
                calc 256 = 2 ^ 8 := by norm_num
                  _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha8
              calc 2 ^ a + 1 ≤ 2 ^ a + 2 ^ a := by omega
                _ = 2 * 2 ^ a := by ring
                _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
                _ = (2 ^ a) ^ 2 := (sq _).symm
            calc n₀ + 2 ^ a + 1 = n₀ + (2 ^ a + 1) := Nat.add_assoc _ _ _
              _ ≤ (2 ^ a) ^ 2 + (2 ^ a) ^ 2 := Nat.add_le_add hn0_le_n2 h2a_sq
              _ = 2 ^ (2 * a + 1) := by rw [← two_mul, ← pow_mul, mul_comm a 2, ← pow_succ']
          calc
            4 * (n₀ + 2 ^ a + 1) ^ 3 ≤ 2 ^ 2 * (2 ^ (2 * a + 1)) ^ 3 :=
              Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hn0_step 3)
            _ = 2 ^ (6 * a + 5) := by rw [← pow_mul, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ ((dL + 298) * a ^ 2) :=
              Nat.pow_le_pow_right (by decide) pe7
        calc
          (3 * L + 7) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2 + (2 ^ a) ^ 4 + 4 * (n₀ + 2 ^ a + 1) ^ 3
            ≤ 4 * 2 ^ ((dL + 298) * a ^ 2) := by omega
          _ = 2 ^ ((dL + 298) * a ^ 2 + 2) := by
              rw [show 4 = 2 ^ 2 by norm_num, mul_comm, ← pow_add]
          _ ≤ 2 ^ ((dL + 300) * a ^ 2) :=
              Nat.pow_le_pow_right (by decide) pe8
      let T_tot := D.time + indCpaSimOverhead cfg L
      have hT_tot_le : T_tot + 1 ≤ 2 ^ ((dAdv + 1) * (dL + 310) * a ^ 2) := by
        obtain ⟨_, _, _, _, _, _, _, _, pe9, pe10, pe11, _, _, _⟩ :=
          partA_exp_bounds (dL := dL) (dAdv := dAdv) ha8
        have hD_pow : D.time ≤ 2 ^ (dAdv * ((dL + 135) * a ^ 2)) :=
          hDT.trans ((Nat.pow_le_pow_left hevk_le dAdv).trans_eq (by rw [← pow_mul, mul_comm]))
        have h1 : D.time ≤ 2 ^ ((dAdv + 1) * (dL + 309) * a ^ 2) :=
          hD_pow.trans (Nat.pow_le_pow_right (by decide) pe9)
        have h2 : indCpaSimOverhead cfg L ≤ 2 ^ ((dAdv + 1) * (dL + 309) * a ^ 2) :=
          hovhd_le.trans (Nat.pow_le_pow_right (by decide) pe10)
        have h1pos : 1 ≤ 2 ^ ((dAdv + 1) * (dL + 309) * a ^ 2) :=
          Nat.one_le_pow _ _ (by decide)
        calc
          T_tot + 1 ≤ 4 * 2 ^ ((dAdv + 1) * (dL + 309) * a ^ 2) := by dsimp [T_tot]; omega
          _ = 2 ^ ((dAdv + 1) * (dL + 309) * a ^ 2 + 2) := by
              rw [show 4 = 2 ^ 2 by norm_num, mul_comm, ← pow_add]
          _ ≤ 2 ^ ((dAdv + 1) * (dL + 310) * a ^ 2) :=
              Nat.pow_le_pow_right (by decide) pe11
      have hpref_le : 4 * (2 * L + 1) + 16 * (2 ^ a + 1) ≤ 2 ^ ((dL + 20) * a ^ 2) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pe12, pe13, pe14⟩ :=
          partA_exp_bounds (dL := dL) (dAdv := dAdv) ha8
        have h1 : 4 * (2 * L + 1) ≤ 2 ^ (dL * a + 4) := by
          have : 1 ≤ 2 ^ (dL * a) := Nat.one_le_pow _ _ (by decide)
          calc 4 * (2 * L + 1) ≤ 16 * 2 ^ (dL * a) := by omega
            _ = 2 ^ (dL * a) * 2 ^ 4 := by ring
            _ = 2 ^ (dL * a + 4) := (pow_add 2 _ 4).symm
        have h2 : 16 * (2 ^ a + 1) ≤ 2 ^ (a + 5) := by
          have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
          calc 16 * (2 ^ a + 1) ≤ 32 * 2 ^ a := by omega
            _ = 2 ^ a * 2 ^ 5 := by ring
            _ = 2 ^ (a + 5) := (pow_add 2 a 5).symm
        calc
          4 * (2 * L + 1) + 16 * (2 ^ a + 1)
            ≤ 2 ^ ((dL + 19) * a ^ 2) + 2 ^ ((dL + 19) * a ^ 2) :=
              Nat.add_le_add
                (h1.trans (Nat.pow_le_pow_right (by decide) pe12))
                (h2.trans (Nat.pow_le_pow_right (by decide) pe13))
          _ = 2 ^ ((dL + 19) * a ^ 2 + 1) := by rw [pow_succ']; omega
          _ ≤ 2 ^ ((dL + 20) * a ^ 2) :=
              Nat.pow_le_pow_right (by decide) pe14
      have hdich := (thm_ind_cpa (hpos lam) cfg L 𝓜).2.1 D hAdmD
      have hadv_bnd := indCpa_dichotomy_bound (hpos lam) hη hη₀
        ha16 ha0_le hnmin_2a hn_le_n0 hrpow hd_p hhm hLs hm_bnds
        (fun c hc mVec hm => hPrmB a cfg.dStar c hnmin_2a hd_p.1 hd_p.2.1 hd_p.2.2 hc mVec hm)
        (fun N hN => hLpnB n₀ N (hpos lam) hN)
        hdich
      have hprod_pow :
          (4 * ((2 * L + 1 : ℕ) : ℝ) + 16 * ((2 ^ a + 1 : ℕ) : ℝ)) * ((T_tot : ℝ) + 1) ≤
          (2 : ℝ) ^ ((K_exp : ℝ) * (a : ℝ) ^ 2) := by
        have hnat : (4 * (2 * L + 1) + 16 * (2 ^ a + 1)) * (T_tot + 1) ≤ 2 ^ (K_exp * a ^ 2) := by
          calc
            _ ≤ 2 ^ ((dL + 20) * a ^ 2) * 2 ^ ((dAdv + 1) * (dL + 310) * a ^ 2) :=
                Nat.mul_le_mul hpref_le hT_tot_le
            _ = 2 ^ (K_exp * a ^ 2) := by rw [← pow_add]; congr 1; dsimp [K_exp]; ring
        have hr : ((4 * ((2 * L + 1 : ℕ) : ℝ) + 16 * ((2 ^ a + 1 : ℕ) : ℝ)) * ((T_tot : ℝ) + 1)) ≤
            ((2 ^ (K_exp * a ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        refine hr.trans_eq ?_
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      refine hadv_bnd.trans ?_
      calc
        ((4 * ((2 * L + 1 : ℕ) : ℝ) + 16 * ((2 ^ a + 1 : ℕ) : ℝ)) * ((T_tot : ℝ) + 1)) *
            (2 : ℝ) ^ (-η_min * ((a ^ 3 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ ((K_exp : ℝ) * (a : ℝ) ^ 2) * (2 : ℝ) ^ (-η_min * ((a ^ 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod_pow (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((K_exp : ℝ) * (a : ℝ) ^ 2 + (-η_min * ((a ^ 3 : ℕ) : ℝ))) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-((a : ℝ) ^ 2)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hKa : ((K_exp + 2 : ℕ) : ℝ) ≤ η_min * (a : ℝ) :=
              ((div_le_iff₀ hη_min).mp hK_le_a).trans_eq (mul_comm _ _)
            have ha2_nn : (0 : ℝ) ≤ (a : ℝ) ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_right hKa ha2_nn
            push_cast at hmul ⊢
            linarith
  -- Assemble the 4 conjuncts of `cor_fhe_cpa_part_a`:
  have hneg_corr : ∀ dS : ℕ,
      IsNegligible (fun lam =>
        if lam < T then (1 : ℝ)
        else ((9 * lam ^ dS + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048))) := by
    intro dS
    refine isNegligible_ite_one T (fun _ _ => by positivity) ?_
    refine isNegligible_of_superlog_exp (dS + 4) 65536 (fun lam => r * (lam : ℝ) / 2048) ?_ hsuper_lin
    intro lam hlam
    refine ⟨by positivity, ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
    have h12 : 9 * lam ^ dS + 3 ≤ lam ^ (dS + 4) := by
      have h1 : 1 ≤ lam ^ dS := Nat.one_le_pow dS lam (by omega)
      have h2 : 12 ≤ lam ^ 4 := by
        calc 12 ≤ 65536 ^ 4 := by decide
          _ ≤ lam ^ 4 := Nat.pow_le_pow_left hlam 4
      calc
        9 * lam ^ dS + 3 ≤ 12 * lam ^ dS := by omega
        _ ≤ lam ^ 4 * lam ^ dS := Nat.mul_le_mul_right _ h2
        _ = lam ^ (dS + 4) := by rw [← pow_add, add_comm]
    exact_mod_cast h12
  -- Shared quasi-polynomial server efficiency + actual/padded `evk` bit-length bounds:
  have hservBin : ∀ (lam : ℕ), T ≤ lam → ∀ L : ℕ,
      let ℓ := Real.logb 2 (lam : ℝ)
      (2 : ℝ) ^ ((1 : ℝ) * ℓ ^ 2) ≤ (schemeBin.gateEvalTime lam L : ℝ) ∧
      (schemeBin.gateEvalTime lam L : ℝ) ≤ (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) ∧
      ((L : ℝ) + 1) * (2 : ℝ) ^ ((1 : ℝ) * ℓ ^ 2) ≤ (schemeBin.keygenTime lam L : ℝ) ∧
      (schemeBin.keygenTime lam L : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) ∧
      ((2 : ℝ) ^ (ℓ ^ 2) ≤
        ((instBitEncodingLevelEvk (aPartA lam) (N lam)
            (binCorCfgFamily (aPartA lam) (N lam))).bitLen : ℝ) ∧
       ((instBitEncodingLevelEvk (aPartA lam) (N lam)
          (binCorCfgFamily (aPartA lam) (N lam))).bitLen : ℝ) ≤
        (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) ∧
       ((L : ℝ) + 1) * (2 : ℝ) ^ (ℓ ^ 2) ≤ ((schemeBin.bitEVK lam L).bitLen : ℝ) ∧
       ((schemeBin.bitEVK lam L).bitLen : ℝ) ≤ (schemeBin.evkBitLen lam L : ℝ) ∧
       (schemeBin.evkBitLen lam L : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2)) := by
    intro lam hlam L
    dsimp only
    let a := aPartA lam
    let n₀ := N lam
    let cfg := binCorCfgFamily a n₀
    let D := cfg.h_mask * cfg.dStar
    let mMax := cfgMaxVars cfg
    let M := rmDim D mMax
    let ℓ := Real.logb 2 (lam : ℝ)
    have ha8 : 8 ≤ a := (aPartA_asymptotics.1 lam).1
    have hn0_le_n2 := (hN.growth lam hlam).2.2.2.2
    have h65 : 65536 ≤ lam := hT.trans hlam
    obtain ⟨h16, hℓ_le_a, ha16, ha_le_3ℓ, _⟩ := aPartA_asymptotics.2.2 lam h65
    have hd_props := binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8
    have hvb := cfgTableVars_bounds_bin (a := a) (n₀ := n₀) ha8 hn0_le_n2
    have hD_le12 : D ≤ 12 * a := hd_props.2.2.2.1
    have hD_ge8 : 8 * a ≤ D := by
      dsimp [D, cfg]; rw [binCorCfgFamily_of_ge_eight ha8]
      dsimp [binaryEncodingConfig]; unfold dStarCalib
      have hh10 := prmHMask_ge_ten ha8
      let q := (8 * a + 1 + (2 * prmHMask a - 1)) / (2 * prmHMask a)
      have hqm : 8 * a + 1 ≤ (2 * prmHMask a) * q := by
        have h1 := Nat.div_add_mod (8 * a + 1 + (2 * prmHMask a - 1)) (2 * prmHMask a)
        have h2 := Nat.mod_lt (8 * a + 1 + (2 * prmHMask a - 1)) (by omega : 0 < 2 * prmHMask a)
        dsimp [q]; omega
      have hmul : 8 * a ≤ prmHMask a * (2 * q) := by
        have : (2 * prmHMask a) * q = prmHMask a * (2 * q) := by ring
        omega
      exact hmul.trans (Nat.mul_le_mul_left _ (le_max_right 8 (2 * q)))
    have hmMax_ge : 2 ^ a ≤ mMax := by
      have : 2 ^ a ≤ n₀ + 2 ^ a + cfg.r_maj := by omega
      exact this.trans (le_max_left _ _)
    have hmMax_le : mMax ≤ (2 ^ a) ^ 3 :=
      max_le hvb.2.1.1 (max_le hvb.2.1.2.1 hvb.2.1.2.2)
    have hM2a_ge : (2 : ℝ) ^ (ℓ ^ 2) ≤ (rmDim D (2 ^ a) : ℝ) := by
      let k := a - a / 2
      have hk8 : 8 ≤ k := by dsimp [k]; omega
      have h24k : 24 * k ≤ 2 ^ k := by
        obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hk8
        rw [hd_eq]
        clear hk8 hd_eq k
        induction d with
        | zero => decide
        | succ d ih =>
            rw [show 8 + (d + 1) = (8 + d) + 1 by omega, pow_succ']
            omega
      have hD_pow : D * 2 ^ (a / 2) ≤ 2 ^ a := by
        have hD_2k : D ≤ 2 ^ k := (hD_le12.trans (by dsimp [k]; omega)).trans h24k
        calc
          D * 2 ^ (a / 2) ≤ 2 ^ k * 2 ^ (a / 2) := Nat.mul_le_mul_right _ hD_2k
          _ = 2 ^ (k + a / 2) := (pow_add 2 k (a / 2)).symm
          _ = 2 ^ a := by congr 1; dsimp [k]; omega
      have hD_pos : 1 ≤ D := by omega
      have hDm : D ≤ 2 ^ a := by
        have : 1 ≤ 2 ^ (a / 2) := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hrat : ((2 : ℝ) ^ ((a / 2 : ℕ) : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) / (D : ℝ) := by
        rw [Real.rpow_natCast, le_div_iff₀ (by exact_mod_cast hD_pos)]
        have : ((D * 2 ^ (a / 2) : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hD_pow
        refine le_trans (le_of_eq (by push_cast; ring)) this
      have h1 := (pow_le_pow_left₀ (by positivity) hrat D).trans (div_pow_le_rmDim hD_pos hDm)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((a / 2 : ℕ) : ℝ)) D, ← Real.rpow_mul (by norm_num)] at h1
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h1
      have hexp_nat : a ^ 2 ≤ (a / 2) * D := by
        have : a ≤ 8 * (a / 2) := by omega
        calc a ^ 2 = a * a := by ring
          _ ≤ (8 * (a / 2)) * a := Nat.mul_le_mul_right a this
          _ = (a / 2) * (8 * a) := by ring
          _ ≤ (a / 2) * D := Nat.mul_le_mul_left _ hD_ge8
      have hexp_r : (a : ℝ) ^ 2 ≤ ((a / 2 : ℕ) : ℝ) * (D : ℝ) := by exact_mod_cast hexp_nat
      exact (pow_le_pow_left₀ (by linarith) hℓ_le_a 2).trans hexp_r
    have hM_ge : (2 : ℝ) ^ (ℓ ^ 2) ≤ (M : ℝ) :=
      hM2a_ge.trans (by exact_mod_cast rmDim_mono_m D hmMax_ge)
    have hlo_gate : (2 : ℝ) ^ ((1 : ℝ) * ℓ ^ 2) ≤ (schemeBin.gateEvalTime lam L : ℝ) := by
      have hM_le_gate : M ≤ schemeBin.gateEvalTime lam L := by
        dsimp [schemeBin, mkLeveledHEScheme]
        change M ≤ 6 * 2 ^ a * M
        exact Nat.le_mul_of_pos_left M (Nat.succ_le_of_lt (by positivity))
      rw [one_mul]
      exact hM_ge.trans (by exact_mod_cast hM_le_gate)
    have hM_le_M2 : M ≤ M ^ 2 := by
      rw [sq]
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · simp [hM0]
      · exact Nat.le_mul_of_pos_left M hMpos
    have hlo_kg : ((L : ℝ) + 1) * (2 : ℝ) ^ ((1 : ℝ) * ℓ ^ 2) ≤ (schemeBin.keygenTime lam L : ℝ) := by
      have hnat : (L + 1) * M ≤ schemeBin.keygenTime lam L := by
        dsimp [schemeBin, mkLeveledHEScheme]
        change (L + 1) * M ≤ n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2
        have h1 : (L + 1) * M ≤ (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2 := by
          calc (L + 1) * M = ((L + 1) * 1 * 1) * M := by ring
            _ ≤ ((3 * L + 1) * 2 ^ a * (cfg.L_sum + 1)) * M ^ 2 :=
              Nat.mul_le_mul
                (Nat.mul_le_mul
                  (Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by decide)))
                  (Nat.succ_pos _))
                hM_le_M2
        exact h1.trans (Nat.le_add_left _ _)
      rw [one_mul]
      refine (mul_le_mul_of_nonneg_left hM_ge (by positivity)).trans ?_
      have hr : (((L + 1) * M : ℕ) : ℝ) ≤ (schemeBin.keygenTime lam L : ℝ) := by exact_mod_cast hnat
      exact (le_of_eq (by push_cast; ring)).trans hr
    have hevk_bnds := levelEvk_and_fullEvk_bitLen_bounds a n₀ L cfg
    have hlo_lev_evk : (2 : ℝ) ^ (ℓ ^ 2) ≤ ((instBitEncodingLevelEvk a n₀ cfg).bitLen : ℝ) :=
      hM2a_ge.trans (by exact_mod_cast hevk_bnds.1)
    have hlo_full_evk : ((L : ℝ) + 1) * (2 : ℝ) ^ (ℓ ^ 2) ≤ ((schemeBin.bitEVK lam L).bitLen : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hM2a_ge (by positivity)).trans ?_
      have hr : (((L + 1) * rmDim D (2 ^ a) : ℕ) : ℝ) ≤
          ((instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen : ℝ) := by exact_mod_cast hevk_bnds.2.2.1
      exact (le_of_eq (by push_cast; ring)).trans hr
    have hfull_le_pad : ((schemeBin.bitEVK lam L).bitLen : ℝ) ≤ (schemeBin.evkBitLen lam L : ℝ) := by
      exact_mod_cast hevk_bnds.2.2.2
    have hM_le : M ≤ 2 ^ (48 * a ^ 2) := by
      have h2m : 2 * mMax ≤ 2 ^ (4 * a) := by
        calc 2 * mMax ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_le
          _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
          _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        M ≤ (2 * mMax) ^ D := rmDim_le_two_mul_pow D (Nat.le_trans (Nat.one_le_pow _ _ (by decide)) hmMax_ge)
        _ ≤ (2 ^ (4 * a)) ^ (12 * a) :=
          (Nat.pow_le_pow_left h2m D).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hD_le12)
        _ = 2 ^ (48 * a ^ 2) := by rw [← pow_mul]; congr 1; ring
    have h100a_le : ((100 * a ^ 2 : ℕ) : ℝ) ≤ (900 : ℝ) * ℓ ^ 2 := by
      push_cast
      have : (a : ℝ) ^ 2 ≤ (3 * ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) ha_le_3ℓ 2
      linarith
    have hhi_gate : (schemeBin.gateEvalTime lam L : ℝ) ≤ (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) := by
      have hnat : schemeBin.gateEvalTime lam L ≤ 2 ^ (100 * a ^ 2) := by
        dsimp [schemeBin, mkLeveledHEScheme]
        change 6 * 2 ^ a * M ≤ _
        calc
          6 * 2 ^ a * M ≤ 2 ^ 3 * 2 ^ a * 2 ^ (48 * a ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl) hM_le
          _ = 2 ^ (3 + a + 48 * a ^ 2) := by simp only [← pow_add]
          _ ≤ 2 ^ (100 * a ^ 2) := Nat.pow_le_pow_right (by decide) (by
              have ha16' : 16 ≤ a := ha16
              nlinarith)
      calc
        (schemeBin.gateEvalTime lam L : ℝ) ≤ ((2 ^ (100 * a ^ 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        _ = (2 : ℝ) ^ ((100 * a ^ 2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h100a_le
    have hhi_evk : (schemeBin.evkBitLen lam L : ℝ) ≤
        ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) := by
      have hnat : schemeBin.evkBitLen lam L ≤ (L + 1) * schemeBin.gateEvalTime lam L := by
        dsimp [schemeBin, mkLeveledHEScheme]
        change (3 * L + 1) * 2 * 2 ^ a * M ≤ (L + 1) * (6 * 2 ^ a * M)
        calc
          (3 * L + 1) * 2 * 2 ^ a * M = ((3 * L + 1) * 2) * (2 ^ a * M) := by ring
          _ ≤ ((L + 1) * 6) * (2 ^ a * M) := Nat.mul_le_mul_right _ (by omega)
          _ = (L + 1) * (6 * 2 ^ a * M) := by ring
      have hr : (schemeBin.evkBitLen lam L : ℝ) ≤ ((L : ℝ) + 1) * (schemeBin.gateEvalTime lam L : ℝ) := by
        have : (schemeBin.evkBitLen lam L : ℝ) ≤ (((L + 1) * schemeBin.gateEvalTime lam L : ℕ) : ℝ) := by
          exact_mod_cast hnat
        exact this.trans_eq (by push_cast; ring)
      exact hr.trans (mul_le_mul_of_nonneg_left hhi_gate (by positivity))
    have hhi_kg : (schemeBin.keygenTime lam L : ℝ) ≤
        ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) := by
      have ha16' : 16 ≤ a := ha16
      have hnat : schemeBin.keygenTime lam L ≤ (L + 1) * 2 ^ (100 * a ^ 2) := by
        dsimp [schemeBin, mkLeveledHEScheme]
        change n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤ _
        have ht1 : n₀ * (n₀ + 2 ^ a) ≤ 2 ^ (98 * a ^ 2) := by
          have hn0_2a : n₀ ≤ 2 ^ (2 * a) := by simpa [← pow_mul, mul_comm] using hn0_le_n2
          calc
            n₀ * (n₀ + 2 ^ a) ≤ 2 ^ (2 * a) * (2 ^ (2 * a) + 2 ^ (2 * a)) :=
              Nat.mul_le_mul hn0_2a
                (Nat.add_le_add hn0_2a (Nat.pow_le_pow_right (by decide) (by omega)))
            _ = 2 ^ (4 * a + 1) := by rw [← two_mul, ← pow_succ', ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (98 * a ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        have hLs_2a : cfg.L_sum + 1 ≤ 2 ^ a := by
          have hLs : cfg.L_sum = prmLSum a := by
            dsimp [cfg]; rw [binCorCfgFamily_of_ge_eight ha8]; rfl
          rw [hLs]
          have h1 := prmLSum_le_cube (by omega : 2 ≤ a)
          exact ((Nat.add_le_add_right h1 1).trans
            (partA_exp_bounds (dL := 0) (dAdv := 0) ha8).2.2.2.1).trans
            (pow_four_le_two_pow ha16')
        have ht2 : 2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤ 2 ^ (98 * a ^ 2) := by
          have hM2 : M ^ 2 ≤ 2 ^ (96 * a ^ 2) := by
            calc M ^ 2 ≤ (2 ^ (48 * a ^ 2)) ^ 2 := Nat.pow_le_pow_left hM_le 2
              _ = 2 ^ (96 * a ^ 2) := by rw [← pow_mul]; congr 1; ring
          have h2a_98 : 2 * a + 96 * a ^ 2 ≤ 98 * a ^ 2 := by
            have : 2 * a ≤ 2 * (a * a) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left a (by omega))
            calc 2 * a + 96 * a ^ 2 ≤ 2 * (a * a) + 96 * a ^ 2 := Nat.add_le_add_right this _
              _ = 98 * a ^ 2 := by ring
          calc
            2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤ 2 ^ a * 2 ^ a * 2 ^ (96 * a ^ 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hLs_2a) hM2
            _ = 2 ^ (2 * a + 96 * a ^ 2) := by simp only [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (98 * a ^ 2) := Nat.pow_le_pow_right (by decide) h2a_98
        calc
          n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2
            = n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * (2 ^ a * (cfg.L_sum + 1) * M ^ 2) := by ring
          _ ≤ 1 * 2 ^ (98 * a ^ 2) + (3 * L + 1) * 2 ^ (98 * a ^ 2) :=
              Nat.add_le_add (by simpa using ht1) (Nat.mul_le_mul_left _ ht2)
          _ = (3 * L + 2) * 2 ^ (98 * a ^ 2) := by ring
          _ ≤ ((L + 1) * 4) * 2 ^ (98 * a ^ 2) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (L + 1) * (4 * 2 ^ (98 * a ^ 2)) := by ring
          _ = (L + 1) * 2 ^ (98 * a ^ 2 + 2) := by
              congr 1; rw [show 4 = 2 ^ 2 by norm_num, mul_comm, ← pow_add]
          _ ≤ (L + 1) * 2 ^ (100 * a ^ 2) := by
              have ha2_1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a (by omega)
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        (schemeBin.keygenTime lam L : ℝ) ≤ (((L + 1) * 2 ^ (100 * a ^ 2) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        _ = ((L : ℝ) + 1) * (2 : ℝ) ^ ((100 * a ^ 2 : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.rpow_natCast]; push_cast; rfl
        _ ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) h100a_le) (by positivity)
    have hhi_lev_evk : ((instBitEncodingLevelEvk a n₀ cfg).bitLen : ℝ) ≤ (2 : ℝ) ^ ((900 : ℝ) * ℓ ^ 2) :=
      (by exact_mod_cast hevk_bnds.2.1 : ((instBitEncodingLevelEvk a n₀ cfg).bitLen : ℝ) ≤
          (schemeBin.gateEvalTime lam L : ℝ)).trans hhi_gate
    exact ⟨hlo_gate, hhi_gate, hlo_kg, hhi_kg,
      ⟨hlo_lev_evk, hhi_lev_evk, hlo_full_evk, hfull_le_pad, hhi_evk⟩⟩
  have hservTwoB : ∀ (lam : ℕ), U ≤ lam → ∀ L : ℕ,
      let ℓ := Real.logb 2 (lam : ℝ)
      let Lℓ := Real.logb 2 ℓ
      (2 : ℝ) ^ ((1 : ℝ) * (ℓ * Lℓ)) ≤ (schemeTwoB.gateEvalTime lam L : ℝ) ∧
      (schemeTwoB.gateEvalTime lam L : ℝ) ≤ (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) ∧
      ((L : ℝ) + 1) * (2 : ℝ) ^ ((1 : ℝ) * (ℓ * Lℓ)) ≤ (schemeTwoB.keygenTime lam L : ℝ) ∧
      (schemeTwoB.keygenTime lam L : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) ∧
      ((2 : ℝ) ^ (ℓ * Lℓ) ≤
        ((instBitEncodingLevelEvk (aPartA lam) (N lam)
            (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))).bitLen : ℝ) ∧
       ((instBitEncodingLevelEvk (aPartA lam) (N lam)
          (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (N lam))).bitLen : ℝ) ≤
        (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) ∧
       ((L : ℝ) + 1) * (2 : ℝ) ^ (ℓ * Lℓ) ≤ ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ∧
       ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ≤ (schemeTwoB.evkBitLen lam L : ℝ) ∧
       (schemeTwoB.evkBitLen lam L : ℝ) ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ))) := by
    intro lam hlam L
    dsimp only
    have h65 : 65536 ≤ lam := hT.trans (hN.u.trans hlam)
    let a := aPartA lam
    let n₀ := N lam
    let cfg := twoBCorCfgFamilyOf d₀ hd₀ a n₀
    let D := cfg.h_mask * cfg.dStar
    let mMax := cfgMaxVars cfg
    let M := rmDim D mMax
    let ℓ := Real.logb 2 (lam : ℝ)
    let Lℓ := Real.logb 2 ℓ
    have ha8 : 8 ≤ a := (aPartA_asymptotics.1 lam).1
    have hn0_le_n2 := (hN.growth lam (hN.u.trans hlam)).2.2.2.2
    obtain ⟨_, hℓ_le_a, _, ha_le_3ℓ, _⟩ := aPartA_asymptotics.2.2 lam h65
    have hℓ64 : (64 : ℝ) ≤ ℓ := by
      refine le_logb_two_of_rpow_le ?_
      have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast hN.big.trans hlam
      exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ (((2 ^ 64 : ℕ) : ℝ))) this
    have ha64 : 64 ≤ a := by
      have : (64 : ℝ) ≤ (a : ℝ) := hℓ64.trans hℓ_le_a
      exact_mod_cast this
    have hLℓ6 : (6 : ℝ) ≤ Lℓ :=
      le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
    have hd_props := twoBCorCfgFamilyOf_dStar_props (a := a) (n₀ := n₀) hd₀ ha8
    have hvb := cfgTableVars_bounds_twoBOf (a := a) (n₀ := n₀) hd₀ ha8 hn0_le_n2
    have hD_eq : D = prmHMask a * d₀ := by dsimp [D, cfg]; rw [hd_props.1]; rfl
    have hd4_nat : 4 ≤ d₀ := by rcases hd₀ with rfl | rfl <;> omega
    have hD_pos : 1 ≤ D := by
      rw [hD_eq]; exact Nat.mul_pos (by have := prmHMask_ge_ten ha8; omega) (by omega)
    have hD_le_32clog : D ≤ 32 * Nat.clog 2 a := hd_props.2.2.2.2.1
    have hmMax_ge : 2 ^ a ≤ mMax :=
      (show 2 ^ a ≤ n₀ + 2 ^ a + cfg.r_maj by omega).trans (le_max_left _ _)
    have hmMax_le : mMax ≤ (2 ^ a) ^ 3 :=
      max_le hvb.2.1.1 (max_le hvb.2.1.2.1 hvb.2.1.2.2)
    have hD_ge_4Lℓ : 4 * Lℓ ≤ (D : ℝ) := by
      have ha_le_pow_h : a ≤ 2 ^ (prmHMask a) := by
        unfold prmHMask
        have ha_L : a ≤ prmLSum a := by
          unfold prmLSum
          have h4a : 4 * a ≤ a ^ 3 := by
            have ha2 : 64 ≤ a * a := Nat.mul_le_mul ha8 ha8
            calc 4 * a = a * 4 := mul_comm 4 a
              _ ≤ a * (a * a) := Nat.mul_le_mul_left a (by omega)
              _ = a ^ 3 := by ring
          omega
        exact ha_L.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 3)))
      have hℓ_pow : ℓ ≤ (2 : ℝ) ^ (prmHMask a : ℝ) := by
        refine (hℓ_le_a.trans (by exact_mod_cast ha_le_pow_h : (a : ℝ) ≤ ((2 ^ prmHMask a : ℕ) : ℝ))).trans_eq ?_
        rw [Real.rpow_natCast]; push_cast; rfl
      have hLℓ_h : Lℓ ≤ (prmHMask a : ℝ) := logb_two_le_of_le_rpow (by linarith) hℓ_pow
      have hd4_r : (4 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd4_nat
      have hm_nn : (0 : ℝ) ≤ (prmHMask a : ℝ) := Nat.cast_nonneg _
      rw [hD_eq]; push_cast; nlinarith
    have hM2a_ge : (2 : ℝ) ^ (ℓ * Lℓ) ≤ (rmDim D (2 ^ a) : ℝ) := by
      let k := a - a / 2
      have hk32 : 32 ≤ k := by dsimp [k]; omega
      have hD_2k : D ≤ 2 ^ k := by
        have hc_le_a : Nat.clog 2 a ≤ a :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have h64k : D ≤ 64 * k := (hD_le_32clog.trans (Nat.mul_le_mul_left 32 hc_le_a)).trans
          (by dsimp [k]; omega)
        have hk4 : 64 * k ≤ k ^ 4 := by
          have hk2 : 1024 ≤ k * k := Nat.mul_le_mul hk32 hk32
          calc 64 * k = k * 64 := mul_comm _ _
            _ ≤ k * (k * k) := Nat.mul_le_mul_left k (by omega)
            _ ≤ (k * (k * k)) * k := Nat.le_mul_of_pos_right _ (by omega)
            _ = k ^ 4 := by ring
        exact (h64k.trans hk4).trans (pow_four_le_two_pow (by omega : 16 ≤ k))
      have hD_pow : D * 2 ^ (a / 2) ≤ 2 ^ a := by
        calc
          D * 2 ^ (a / 2) ≤ 2 ^ k * 2 ^ (a / 2) := Nat.mul_le_mul_right _ hD_2k
          _ = 2 ^ a := by rw [← pow_add]; congr 1; dsimp [k]; omega
      have hDm : D ≤ 2 ^ a := by
        have : 1 ≤ 2 ^ (a / 2) := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have hrat : ((2 : ℝ) ^ ((a / 2 : ℕ) : ℝ)) ≤ ((2 ^ a : ℕ) : ℝ) / (D : ℝ) := by
        rw [Real.rpow_natCast, le_div_iff₀ (by exact_mod_cast hD_pos)]
        have : ((D * 2 ^ (a / 2) : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hD_pow
        refine le_trans (le_of_eq (by push_cast; ring)) this
      have h1 := (pow_le_pow_left₀ (by positivity) hrat D).trans (div_pow_le_rmDim hD_pos hDm)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((a / 2 : ℕ) : ℝ)) D, ← Real.rpow_mul (by norm_num)] at h1
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans h1
      have ha3 : ℓ / 3 ≤ ((a / 2 : ℕ) : ℝ) := by
        have hnat : a ≤ 3 * (a / 2) := by omega
        have hr : (a : ℝ) ≤ 3 * ((a / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      nlinarith [hD_ge_4Lℓ, hLℓ6, hℓ64]
    have hM_ge : (2 : ℝ) ^ (ℓ * Lℓ) ≤ (M : ℝ) :=
      hM2a_ge.trans (by exact_mod_cast rmDim_mono_m D hmMax_ge)
    have hlo_gate : (2 : ℝ) ^ ((1 : ℝ) * (ℓ * Lℓ)) ≤ (schemeTwoB.gateEvalTime lam L : ℝ) := by
      have hM_le_gate : M ≤ schemeTwoB.gateEvalTime lam L := by
        dsimp [schemeTwoB, mkLeveledHEScheme]
        change M ≤ 6 * 2 ^ a * M
        exact Nat.le_mul_of_pos_left M (Nat.succ_le_of_lt (by positivity))
      rw [one_mul]
      exact hM_ge.trans (by exact_mod_cast hM_le_gate)
    have hM_le_M2 : M ≤ M ^ 2 := by
      rw [sq]
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · simp [hM0]
      · exact Nat.le_mul_of_pos_left M hMpos
    have hlo_kg : ((L : ℝ) + 1) * (2 : ℝ) ^ ((1 : ℝ) * (ℓ * Lℓ)) ≤ (schemeTwoB.keygenTime lam L : ℝ) := by
      have hnat : (L + 1) * M ≤ schemeTwoB.keygenTime lam L := by
        dsimp [schemeTwoB, mkLeveledHEScheme]
        change (L + 1) * M ≤ n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2
        have h1 : (L + 1) * M ≤ (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2 := by
          calc (L + 1) * M = ((L + 1) * 1 * 1) * M := by ring
            _ ≤ ((3 * L + 1) * 2 ^ a * (cfg.L_sum + 1)) * M ^ 2 :=
              Nat.mul_le_mul
                (Nat.mul_le_mul
                  (Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by decide)))
                  (Nat.succ_pos _))
                hM_le_M2
        exact h1.trans (Nat.le_add_left _ _)
      rw [one_mul]
      refine (mul_le_mul_of_nonneg_left hM_ge (by positivity)).trans ?_
      have hr : (((L + 1) * M : ℕ) : ℝ) ≤ (schemeTwoB.keygenTime lam L : ℝ) := by exact_mod_cast hnat
      exact (le_of_eq (by push_cast; ring)).trans hr
    have hevk_bnds := levelEvk_and_fullEvk_bitLen_bounds a n₀ L cfg
    have hlo_lev_evk : (2 : ℝ) ^ (ℓ * Lℓ) ≤ ((instBitEncodingLevelEvk a n₀ cfg).bitLen : ℝ) :=
      hM2a_ge.trans (by exact_mod_cast hevk_bnds.1)
    have hlo_full_evk : ((L : ℝ) + 1) * (2 : ℝ) ^ (ℓ * Lℓ) ≤ ((schemeTwoB.bitEVK lam L).bitLen : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hM2a_ge (by positivity)).trans ?_
      have hr : (((L + 1) * rmDim D (2 ^ a) : ℕ) : ℝ) ≤
          ((instBitEncodingFullLeveledEvk a n₀ cfg L).bitLen : ℝ) := by exact_mod_cast hevk_bnds.2.2.1
      exact (le_of_eq (by push_cast; ring)).trans hr
    have hfull_le_pad : ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ≤ (schemeTwoB.evkBitLen lam L : ℝ) := by
      exact_mod_cast hevk_bnds.2.2.2
    have hD_le_128Lℓ : (D : ℝ) ≤ 128 * Lℓ := by
      let k_ℓ := Nat.ceil Lℓ
      have hk_le : (k_ℓ : ℝ) ≤ 2 * Lℓ := by
        have := Nat.ceil_lt_add_one (show 0 ≤ Lℓ by linarith)
        dsimp [k_ℓ]; linarith
      have ha_pow : a ≤ 2 ^ (2 * k_ℓ) := by
        have hℓ_pow : ℓ ≤ (2 : ℝ) ^ (k_ℓ : ℝ) :=
          le_rpow_of_logb_two_le (by linarith) (Nat.le_ceil Lℓ)
        have har : (a : ℝ) ≤ ((2 ^ (2 * k_ℓ) : ℕ) : ℝ) := by
          calc
            (a : ℝ) ≤ 3 * ℓ := ha_le_3ℓ
            _ ≤ ℓ ^ 2 := by nlinarith
            _ ≤ ((2 : ℝ) ^ (k_ℓ : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hℓ_pow 2
            _ = ((2 ^ (2 * k_ℓ) : ℕ) : ℝ) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (k_ℓ : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
                rw [show (k_ℓ : ℝ) * ((2 : ℕ) : ℝ) = ((2 * k_ℓ : ℕ) : ℝ) by push_cast; ring,
                    Real.rpow_natCast]
                push_cast; rfl
        exact_mod_cast har
      have hcl_le : Nat.clog 2 a ≤ 2 * k_ℓ :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha_pow
      have hD_nat : D ≤ 64 * k_ℓ := (hD_le_32clog.trans (Nat.mul_le_mul_left 32 hcl_le)).trans_eq (by ring)
      have hD_r : (D : ℝ) ≤ 64 * (k_ℓ : ℝ) := by exact_mod_cast hD_nat
      linarith
    have hM_le : M ≤ 2 ^ (4 * a * D) := by
      have h2m : 2 * mMax ≤ 2 ^ (4 * a) := by
        calc 2 * mMax ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_le
          _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
          _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        M ≤ (2 * mMax) ^ D :=
          rmDim_le_two_mul_pow D (Nat.le_trans (Nat.one_le_pow _ _ (by decide)) hmMax_ge)
        _ ≤ (2 ^ (4 * a)) ^ D := Nat.pow_le_pow_left h2m D
        _ = 2 ^ (4 * a * D) := (pow_mul 2 (4 * a) D).symm
    have hexp_3200 : ((8 * a * D + 6 * a : ℕ) : ℝ) ≤ (3200 : ℝ) * (ℓ * Lℓ) := by
      push_cast
      have h1 : (a : ℝ) * (D : ℝ) ≤ (3 * ℓ) * (128 * Lℓ) :=
        mul_le_mul ha_le_3ℓ hD_le_128Lℓ (Nat.cast_nonneg _) (by linarith)
      have h2 : 6 * (a : ℝ) ≤ 3 * (ℓ * Lℓ) := by nlinarith
      linarith
    have hhi_gate : (schemeTwoB.gateEvalTime lam L : ℝ) ≤ (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) := by
      have hnat : schemeTwoB.gateEvalTime lam L ≤ 2 ^ (8 * a * D + 6 * a) := by
        dsimp [schemeTwoB, mkLeveledHEScheme]
        change 6 * 2 ^ a * M ≤ _
        calc
          6 * 2 ^ a * M ≤ 2 ^ 3 * 2 ^ a * 2 ^ (4 * a * D) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl) hM_le
          _ = 2 ^ (3 + a + 4 * a * D) := by simp only [← pow_add]
          _ ≤ 2 ^ (8 * a * D + 6 * a) := by
            have h1 : 3 + a ≤ 6 * a := by omega
            have h2 : 4 * (a * D) ≤ 8 * (a * D) := Nat.mul_le_mul_right _ (by decide)
            refine Nat.pow_le_pow_right (by decide) ?_
            calc 3 + a + 4 * a * D = 4 * (a * D) + (3 + a) := by ring
              _ ≤ 8 * (a * D) + 6 * a := Nat.add_le_add h2 h1
              _ = 8 * a * D + 6 * a := by ring
      calc
        (schemeTwoB.gateEvalTime lam L : ℝ) ≤ ((2 ^ (8 * a * D + 6 * a) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        _ = (2 : ℝ) ^ ((8 * a * D + 6 * a : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_3200
    have hhi_evk : (schemeTwoB.evkBitLen lam L : ℝ) ≤
        ((L : ℝ) + 1) * (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) := by
      have hnat : schemeTwoB.evkBitLen lam L ≤ (L + 1) * schemeTwoB.gateEvalTime lam L := by
        dsimp [schemeTwoB, mkLeveledHEScheme]
        change (3 * L + 1) * 2 * 2 ^ a * M ≤ (L + 1) * (6 * 2 ^ a * M)
        calc
          (3 * L + 1) * 2 * 2 ^ a * M = ((3 * L + 1) * 2) * (2 ^ a * M) := by ring
          _ ≤ ((L + 1) * 6) * (2 ^ a * M) := Nat.mul_le_mul_right _ (by omega)
          _ = (L + 1) * (6 * 2 ^ a * M) := by ring
      have hr : (schemeTwoB.evkBitLen lam L : ℝ) ≤ ((L : ℝ) + 1) * (schemeTwoB.gateEvalTime lam L : ℝ) := by
        have : (schemeTwoB.evkBitLen lam L : ℝ) ≤ (((L + 1) * schemeTwoB.gateEvalTime lam L : ℕ) : ℝ) := by
          exact_mod_cast hnat
        exact this.trans_eq (by push_cast; ring)
      exact hr.trans (mul_le_mul_of_nonneg_left hhi_gate (by positivity))
    have hhi_kg : (schemeTwoB.keygenTime lam L : ℝ) ≤
        ((L : ℝ) + 1) * (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) := by
      have hnat : schemeTwoB.keygenTime lam L ≤ (L + 1) * 2 ^ (8 * a * D + 6 * a) := by
        dsimp [schemeTwoB, mkLeveledHEScheme]
        change n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤ _
        have ht1 : n₀ * (n₀ + 2 ^ a) ≤ 2 ^ (8 * a * D + 4 * a) := by
          have hn0_2a : n₀ ≤ 2 ^ (2 * a) := by simpa [← pow_mul, mul_comm] using hn0_le_n2
          calc
            n₀ * (n₀ + 2 ^ a) ≤ 2 ^ (2 * a) * (2 ^ (2 * a) + 2 ^ (2 * a)) :=
              Nat.mul_le_mul hn0_2a
                (Nat.add_le_add hn0_2a (Nat.pow_le_pow_right (by decide) (by omega)))
            _ = 2 ^ (4 * a + 1) := by rw [← two_mul, ← pow_succ', ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (8 * a * D + 4 * a) := by
              have hD1 : 1 ≤ a * D :=
                Nat.mul_pos (by omega) hD_pos
              refine Nat.pow_le_pow_right (by decide) ?_
              calc 4 * a + 1 ≤ 4 * a + 8 * (a * D) := Nat.add_le_add_left (by omega) _
                _ = 8 * a * D + 4 * a := by ring
        have hLs_2a : cfg.L_sum + 1 ≤ 2 ^ a := by
          have h1 := prmLSum_le_cube (by omega : 2 ≤ a)
          exact ((Nat.add_le_add_right h1 1).trans
            (partA_exp_bounds (dL := 0) (dAdv := 0) ha8).2.2.2.1).trans
            (pow_four_le_two_pow (Nat.le_trans (by decide : 16 ≤ 64) ha64))
        have ht2 : 2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤ 2 ^ (8 * a * D + 4 * a) := by
          have hM2 : M ^ 2 ≤ 2 ^ (8 * a * D) := by
            calc M ^ 2 ≤ (2 ^ (4 * a * D)) ^ 2 := Nat.pow_le_pow_left hM_le 2
              _ = 2 ^ (8 * a * D) := by rw [← pow_mul]; congr 1; ring
          calc
            2 ^ a * (cfg.L_sum + 1) * M ^ 2 ≤ 2 ^ a * 2 ^ a * 2 ^ (8 * a * D) :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hLs_2a) hM2
            _ = 2 ^ (2 * a + 8 * a * D) := by simp only [← pow_add]; congr 1; omega
            _ ≤ 2 ^ (8 * a * D + 4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
        calc
          n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * 2 ^ a * (cfg.L_sum + 1) * M ^ 2
            = n₀ * (n₀ + 2 ^ a) + (3 * L + 1) * (2 ^ a * (cfg.L_sum + 1) * M ^ 2) := by ring
          _ ≤ 1 * 2 ^ (8 * a * D + 4 * a) + (3 * L + 1) * 2 ^ (8 * a * D + 4 * a) :=
              Nat.add_le_add (by simpa using ht1) (Nat.mul_le_mul_left _ ht2)
          _ = (3 * L + 2) * 2 ^ (8 * a * D + 4 * a) := by ring
          _ ≤ ((L + 1) * 4) * 2 ^ (8 * a * D + 4 * a) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (L + 1) * (4 * 2 ^ (8 * a * D + 4 * a)) := by ring
          _ = (L + 1) * 2 ^ (8 * a * D + 4 * a + 2) := by
              congr 1; rw [show 4 = 2 ^ 2 by norm_num, mul_comm, ← pow_add]
          _ ≤ (L + 1) * 2 ^ (8 * a * D + 6 * a) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        (schemeTwoB.keygenTime lam L : ℝ) ≤ (((L + 1) * 2 ^ (8 * a * D + 6 * a) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        _ = ((L : ℝ) + 1) * (2 : ℝ) ^ ((8 * a * D + 6 * a : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.rpow_natCast]; push_cast; rfl
        _ ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_3200) (by positivity)
    have hhi_lev_evk : ((instBitEncodingLevelEvk a n₀ cfg).bitLen : ℝ) ≤
        (2 : ℝ) ^ ((3200 : ℝ) * (ℓ * Lℓ)) :=
      (by exact_mod_cast hevk_bnds.2.1 : ((instBitEncodingLevelEvk a n₀ cfg).bitLen : ℝ) ≤
          (schemeTwoB.gateEvalTime lam L : ℝ)).trans hhi_gate
    exact ⟨hlo_gate, hhi_gate, hlo_kg, hhi_kg,
      ⟨hlo_lev_evk, hhi_lev_evk, hlo_full_evk, hfull_le_pad, hhi_evk⟩⟩
  refine ⟨?_, ?_, ?_,
    fun lam hlam L => (hservBin lam hlam L).2.2.2.2,
    fun lam hlam L => (hservTwoB lam hlam L).2.2.2.2,
    hcorr⟩
  · -- (1) `RelaxedLeveledHESpec schemeBin (fun lam => (Real.logb 2 lam)^2) 𝓜`:
    refine ⟨?_, hclient_poly, ?_, ?_⟩
    · intro dL dS
      let errFn (lam : ℕ) : ℝ :=
        if lam < T then 1 else ((9 * lam ^ dS + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048))
      refine ⟨errFn, errFn, hneg_corr dS, hneg_corr dS, fun lam L μ hμ _ C hC b => ?_⟩
      by_cases hlt : lam < T
      · dsimp [errFn]; rw [if_pos hlt]
        exact ⟨FinDist.prob_le_one _ _, FinDist.prob_le_one _ _⟩
      · dsimp [errFn]; rw [if_neg hlt]
        refine ⟨?_, ?_⟩
        · refine (hfreshBin lam (Nat.le_of_not_lt hlt) L (b ⟨0, by omega⟩)).trans ?_
          have h2 : (2 : ℝ) ≤ ((9 * lam ^ dS + 3 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ 9 * lam ^ dS + 3 by omega)
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by norm_num) _)
        · refine (hcorr lam (Nat.le_of_not_lt hlt) L μ hμ C b).1.trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
          exact_mod_cast (show 9 * C.size + 3 ≤ 9 * lam ^ dS + 3 by omega)
    · refine ⟨1, 900, T, by decide, by decide, fun lam hlam L => ?_⟩
      obtain ⟨h1, h2, h3, h4, _⟩ := hservBin lam hlam L
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    · -- IND-CPA for `schemeBin`:
      refine hindCpa_partA binCorCfgFamily fun a n₀ ha hn₀ => ?_
      have hd := binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha
      have hv := cfgTableVars_bounds_bin (a := a) (n₀ := n₀) ha hn₀
      have hhm : (binCorCfgFamily a n₀).h_mask = prmHMask a := by
        rw [binCorCfgFamily_of_ge_eight ha]; rfl
      have hLs : (binCorCfgFamily a n₀).L_sum = prmLSum a := by
        rw [binCorCfgFamily_of_ge_eight ha]; rfl
      exact ⟨⟨hd.1, by omega, hd.2.2.1⟩, hhm, hLs, hd.2.2.2.1.trans (by omega), hv.2.2⟩
  · -- (2) `RelaxedLeveledHESpec schemeTwoB (fun lam => log₂ lam * log₂ log₂ lam) 𝓜`:
    have hclient_twoB :
        ∃ (C_cl d_cl : ℕ), ∀ lam L : ℕ, 1 ≤ lam →
          schemeTwoB.pkBitLen lam L ≤ C_cl * lam ^ d_cl ∧
          schemeTwoB.encTime lam L ≤ C_cl * lam ^ d_cl ∧
          schemeTwoB.decFreshTime lam L ≤ C_cl * lam ^ d_cl ∧
          schemeTwoB.ctEvalBitLen lam L ≤ C_cl * lam ^ d_cl ∧
          schemeTwoB.decTime lam L ≤ C_cl * lam ^ d_cl := hclient_poly
    refine ⟨?_, hclient_twoB, ?_, ?_⟩
    · intro dL dS
      let errFn (lam : ℕ) : ℝ :=
        if lam < T then 1 else ((9 * lam ^ dS + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(r * (lam : ℝ) / 2048))
      refine ⟨errFn, errFn, hneg_corr dS, hneg_corr dS, fun lam L μ hμ _ C hC b => ?_⟩
      by_cases hlt : lam < T
      · dsimp [errFn]; rw [if_pos hlt]
        exact ⟨FinDist.prob_le_one _ _, FinDist.prob_le_one _ _⟩
      · dsimp [errFn]; rw [if_neg hlt]
        refine ⟨?_, ?_⟩
        · refine (hfreshTwoB lam (Nat.le_of_not_lt hlt) L (b ⟨0, by omega⟩)).trans ?_
          have h2 : (2 : ℝ) ≤ ((9 * lam ^ dS + 3 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ 9 * lam ^ dS + 3 by omega)
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by norm_num) _)
        · refine (hcorr lam (Nat.le_of_not_lt hlt) L μ hμ C b).2.trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
          exact_mod_cast (show 9 * C.size + 3 ≤ 9 * lam ^ dS + 3 by omega)
    · refine ⟨1, 3200, U, by decide, by decide, fun lam hlam L => ?_⟩
      obtain ⟨h1, h2, h3, h4, _⟩ := hservTwoB lam hlam L
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    · -- IND-CPA for `schemeTwoB`:
      refine hindCpa_partA (twoBCorCfgFamilyOf d₀ hd₀) fun a n₀ ha hn₀ => ?_
      have hd := twoBCorCfgFamilyOf_dStar_props (a := a) (n₀ := n₀) hd₀ ha
      have hv := cfgTableVars_bounds_twoBOf (a := a) (n₀ := n₀) hd₀ ha hn₀
      have hc_le : Nat.clog 2 a ≤ a :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
      exact ⟨⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩, rfl, rfl,
             hd.2.2.2.2.1.trans (Nat.mul_le_mul_left 32 hc_le), hv.2.2⟩
  · -- (3) Two-sided `Θ(λ log₂ λ)` evaluated ciphertext bit-length bound for `lam ≥ 256`:
    intro lam hlam L
    obtain ⟨_, _, hlow, hhi, _, _, _⟩ := aPartA_asymptotics.2.1 lam hlam
    dsimp [schemeBin, schemeTwoB, mkLeveledHEScheme]
    push_cast at hlow hhi ⊢
    exact ⟨by linarith only [hlow], by linarith only [hhi], rfl⟩


theorem cor_fhe_cpa_part_a_of_bounds {N : ℕ → ℕ} (hN : PartADimensionBounds N)
    (hpos : ∀ l, 1 ≤ N l) (𝓜 : CompModel)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartAConclusion N hpos 𝓜 d₀ hd₀ := by
  simpa only [one_mul] using partA_window_spec hN.window hpos 𝓜 hLPN hPRM d₀ hd₀

/-- Corollary 7.6(a) for every outer dimension of order λ² above the internal
dimension. The same positive linear exponent works for both encodings. -/
theorem cor_fhe_cpa_part_a_theta {N : ℕ → ℕ}
    (hgt : ∀ l, 2 ^ aPartA l < N l)
    (h : Asymptotics.IsTheta Filter.atTop (fun l => (N l : ℝ)) (fun l => (l : ℝ)^2))
    (𝓜 : CompModel) (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜) :
    ∃ T U : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ d₀ (hd₀ : d₀ = 4 ∨ d₀ = 8),
      let hpos : ∀ l, 1 ≤ N l := fun l => Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) (hgt l))
      PartAConclusionAt N hpos 𝓜 d₀ hd₀ T U (fun l => r*l) ∧
      PartACircuitErrorAt N hpos d₀ hd₀ T (fun l => r*l) := by
  obtain ⟨T, U, K, r, hw⟩ := partA_window_of_theta hgt h
  exact ⟨T, U, r, hw.pos, fun d hd =>
    ⟨partA_window_spec hw _ 𝓜 hLPN hPRM d hd, partA_error_window hw _ d hd⟩⟩

theorem cor_fhe_cpa_part_a (𝓜 : CompModel)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜)
    (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    PartAConclusion n₀PartA hn₀PartA_pos 𝓜 d₀ hd₀ :=
  cor_fhe_cpa_part_a_of_bounds partA_default_bounds hn₀PartA_pos 𝓜 hLPN hPRM d₀ hd₀

/-! ## Corollary 7.6(b) & Informal Theorems 3–4: Complexity-Leveraged Leveled HE and Multi-Hop FHE -/

lemma superlog_of_sqrt_log_lb {aFn : ℕ → ℕ} {c₀ : ℝ} {lam_a : ℕ} (hc₀ : 0 < c₀)
    (ha : ∀ lam ≥ lam_a, c₀ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ))
    {η_c : ℝ} (hη : 0 < η_c) :
    ∀ K : ℝ, 0 < K → ∃ lam₂ : ℕ, ∀ lam ≥ lam₂,
      K * Real.logb 2 (lam : ℝ) ≤ η_c * ((aFn lam : ℝ) ^ 3) := by
  intro K hK
  let R := K / (η_c * c₀ ^ 3)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let mK : ℕ := max 4 (Nat.ceil (R ^ 2) + 1)
  refine ⟨max lam_a (2 ^ mK), fun lam hlam => ?_⟩
  have hla : lam_a ≤ lam := (le_max_left _ _).trans hlam
  have h2m : 2 ^ mK ≤ lam := (le_max_right _ _).trans hlam
  let ℓ := Real.logb 2 (lam : ℝ)
  have hm_ℓ : (mK : ℝ) ≤ ℓ := by
    refine le_logb_two_of_rpow_le ?_
    rw [Real.rpow_natCast]; exact_mod_cast h2m
  have hℓ_nn : 0 ≤ ℓ := by
    have : (4 : ℝ) ≤ (mK : ℝ) := by exact_mod_cast (le_max_left 4 _)
    linarith
  have hR2_ℓ : R ^ 2 ≤ ℓ := by
    have h1 : R ^ 2 ≤ (mK : ℝ) :=
      (Nat.le_ceil (R ^ 2)).trans
        (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 4 _)))
    exact h1.trans hm_ℓ
  have hR_sqrt : R ≤ Real.sqrt ℓ := by
    rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_le_sqrt hR2_ℓ
  have ha_lb := ha lam hla
  have hcube : (c₀ * Real.sqrt ℓ) ^ 3 ≤ (aFn lam : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) ha_lb 3
  have hsqrt_cube : (c₀ * Real.sqrt ℓ) ^ 3 = c₀ ^ 3 * ℓ * Real.sqrt ℓ := by
    have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ_nn
    calc
      (c₀ * Real.sqrt ℓ) ^ 3 = c₀ ^ 3 * (Real.sqrt ℓ * Real.sqrt ℓ) * Real.sqrt ℓ := by ring
      _ = c₀ ^ 3 * ℓ * Real.sqrt ℓ := by rw [hsq]
  calc
    K * ℓ = (η_c * c₀ ^ 3 * ℓ) * R := by
      dsimp [R]; field_simp [(show η_c * c₀ ^ 3 ≠ 0 by positivity)]
    _ ≤ (η_c * c₀ ^ 3 * ℓ) * Real.sqrt ℓ :=
      mul_le_mul_of_nonneg_left hR_sqrt (by positivity)
    _ = η_c * (c₀ ^ 3 * ℓ * Real.sqrt ℓ) := by ring
    _ = η_c * (c₀ * Real.sqrt ℓ) ^ 3 := by rw [hsqrt_cube]
    _ ≤ η_c * (aFn lam : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hcube hη.le

/-- The numerical closure estimates shared by the leveled and multi-hop regimes. -/
def ReuseParameters
    (aFn : ℕ → ℕ)
    (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
    (kmFn knFn : ℕ → ℕ)
    (specFn : ∀ lam : ℕ,
      EncodingCorrectnessSpec (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2))
        8 4 (kmFn lam) (knFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ))
    (sFn : ℕ → TableOp → ℕ) (κFn : ℕ → ℕ) (lam_u : ℕ) : Prop :=
  ∀ lam ≥ lam_u,
      65537 ≤ aFn lam ∧
      (∀ op, 1 ≤ sFn lam op) ∧
      (∀ op, sFn lam op ≤ min ((specFn lam).k_op op) (2 ^ (aFn lam))) ∧
      (∀ op, sFn lam op ≤ Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) op * ((2 ^ (aFn lam) : ℕ) : ℝ))) ∧
      1 ≤ κFn lam ∧
      ((aFn lam : ℝ) ^ 3) ≤ (κFn lam : ℝ) ∧
      let n : ℕ := 2 ^ (aFn lam)
      let n₀ : ℕ := n ^ 2
      let cfg := cfgFamily (aFn lam) n₀
      let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
      let p := ermRate cfg.h_mask cfg.L_sum
      maxGateLookupErr n (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
        (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) ∧
      maxUnivTableErr n T_ev (κFn lam) (specFn lam).N_op (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
        (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) ∧
      (2 : ℝ) ^ (κFn lam : ℝ) *
        (2 * (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
              Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * (n : ℝ))) +
         2 * gateLookupErr n (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref) ≤
        6 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3))

set_option maxHeartbeats 1600000 in
/-- **Unified Master Theorem for Complexity-Leveraged Parameter Regimes (`Corollary 7.6(b)`):**
Given any internal dimension schedule `aFn : ℕ → ℕ` (`n = 2^{aFn λ}`, `n₀ = n²`, `8 ≤ aFn λ`)
and configuration family `cfgFamily` such that `aFn λ = Ω(√(log₂ λ))`, `n, M = poly(λ)`,
`2n = λ^{o(1)}`, and the universal closure quantities decay as `O(2^{-a(λ)³})`:
1. Under Assumptions 3.4 & 4.2, `mkLeveledHEScheme` satisfies Definition 3.5 (`LeveledHESpec`),
   `mkLinearLeveledHEScheme` (`SchemeLHE`) satisfies `LinearLeveledHESpec`, `|sk| = poly(λ)`
   independent of `L`, `|ct_eval| = λ^{o(1)}`, and fixed evaluation keys satisfy reused-key
   adaptive universal closure (`LeveledKeyGood`, `Informal Theorem 3(i)`);
2. Under Assumptions 3.4 & 6.6(1) (`CircPRMAssumption1`), `mkCyclicFHEScheme` (`SchemeFHE`)
   satisfies `MultiHopFHESpec`, `|ct_eval| = λ^{o(1)}`, and adaptive `t`-hop correctness across
   arbitrary polynomial multi-hop evaluation chains (`Informal Theorem 4`);
3. Under Assumptions 3.4 & 6.6(2) (`CircPRMAssumption2`), `mkBootFHEScheme` (`SchemeBoot`)
   satisfies `MultiHopFHESpec`, `|ct_eval| = λ^{o(1)}`, and adaptive `t`-hop correctness across
   arbitrary polynomial multi-hop evaluation chains (`Informal Theorem 4`). -/
theorem leveraged_regime_master (𝓜 : CompModel)
    (aFn : ℕ → ℕ)
    (ha8 : ∀ lam, 8 ≤ aFn lam)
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
    (hcfg_props : ∀ a n₀ : ℕ, 8 ≤ a → n₀ ≤ (2 ^ a) ^ 2 →
      (Even (cfgFamily a n₀).dStar ∧ 4 ≤ (cfgFamily a n₀).dStar ∧ (cfgFamily a n₀).dStar ≤ a) ∧
      (cfgFamily a n₀).h_mask = prmHMask a ∧ (cfgFamily a n₀).L_sum = prmLSum a ∧
      (n₀ + 2 ^ a + (cfgFamily a n₀).r_maj ≤ (2 ^ a) ^ 3 ∧
       (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + (cfgFamily a n₀).r_maj ≤ (2 ^ a) ^ 3 ∧
       (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + (cfgFamily a n₀).r_nand ≤ (2 ^ a) ^ 3) ∧
      (∀ m, IsCfgTableVarCount (cfgFamily a n₀) m →
        2 ^ a + prmHMask a * (cfgFamily a n₀).dStar ≤ m ∧ m ≤ (2 ^ a) ^ 3))
    (huniv_bnds : ReuseParameters aFn cfgFamily kmFn knFn specFn sFn κFn lam_u) :
    let n₀Fn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) ^ 2
    let ha1 : ∀ lam, 1 ≤ aFn lam := fun lam => Nat.le_trans (by decide) (ha8 lam)
    let hn₀_pos : ∀ lam, 1 ≤ n₀Fn lam := fun lam =>
      Nat.one_le_pow 2 (2 ^ aFn lam) (Nat.one_le_pow _ 2 (by decide))
    let cfgFn (lam : ℕ) := cfgFamily (aFn lam) (n₀Fn lam)
    let schLevel := mkLeveledHEScheme aFn n₀Fn hn₀_pos cfgFn
    let schLin := mkLinearLeveledHEScheme aFn n₀Fn hn₀_pos cfgFn
    let schCyclic := mkCyclicFHEScheme aFn n₀Fn hn₀_pos cfgFn
    let schBoot := mkBootFHEScheme aFn n₀Fn ha1 hn₀_pos cfgFn
    -- (1) Leveled schemes (`SchemeLevel` / `SchemeLevelTwoB` & `SchemeLHE`):
    (SubexpLowNoiseLPNAssumption 𝓜 → QuasiPolyPRMLPNAssumption 𝓜 →
      LeveledHESpec schLevel 𝓜 ∧
      LinearLeveledHESpec schLin 𝓜 ∧
      (∃ C_sk d_sk : ℕ, ∀ lam : ℕ, 1 ≤ lam →
        n₀Fn lam * 2 ^ (aFn lam) + (2 ^ (aFn lam)) ^ 2 ≤ C_sk * lam ^ d_sk) ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
        (schLevel.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dL dS : ℕ, ∃ errKey errReuse : ℕ → ℝ,
        IsNegligible errKey ∧ IsNegligible errReuse ∧
        ∀ (lam L : ℕ), L ≤ lam ^ dL →
          let n : ℕ := 2 ^ (aFn lam)
          let n₀ : ℕ := n₀Fn lam
          let cfg := cfgFn lam
          let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
          let p := ermRate cfg.h_mask cfg.L_sum
          let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                          Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * (n : ℝ))
          let errRef := gateLookupErr n (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref
          let eps_in := (2 : ℝ) ^ (κFn lam : ℝ) * (2 * errFresh + 2 * errRef)
          let epsOp := univTableErr n T_ev (κFn lam) (specFn lam).N_op (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ)
          (leveledKeyGen (hn₀_pos lam) cfg L).prob
            (fun q => ¬ LeveledKeyGood (hn₀_pos lam) cfg (3 / 16 : ℝ) (15 / 64 : ℝ)
              eps_in (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤ errKey lam ∧
          ∀ q, LeveledKeyGood (hn₀_pos lam) cfg (3 / 16 : ℝ) (15 / 64 : ℝ)
              eps_in (epsOp .ref) (epsOp .xor) (epsOp .nand) q →
            ∀ {μ : ℕ} (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
              ∀ (b : Fin μ → F2),
                ((FinDist.piFin fun i => encDist (hn₀_pos lam) q.1 (b i)).bind fun cts =>
                  leveledEval cfg q.2.1 C cts).prob
                    (fun ct_C => decWithKey q.2.2.2 ct_C ≠ C.eval b) ≤ errReuse lam)) ∧
    -- (2) Unleveled 2-circular FHE (`SchemeFHE` under Assumptions 3.4 & 6.6(1)):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 cfgFamily 𝓜 →
      MultiHopFHESpec schCyclic 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (schCyclic.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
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
              errAdapt lam)) ∧
    -- (3) Unleveled bootstrapped FHE (`SchemeBoot` under Assumptions 3.4 & 6.6(2)):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 cfgFamily 𝓜 →
      MultiHopFHESpec schBoot 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (schBoot.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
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
              errAdapt lam)) := by
  dsimp only
  let n₀Fn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) ^ 2
  let ha1 : ∀ lam, 1 ≤ aFn lam := fun lam => Nat.le_trans (by decide) (ha8 lam)
  let hn₀_pos : ∀ lam, 1 ≤ n₀Fn lam := fun lam =>
    Nat.one_le_pow 2 (2 ^ aFn lam) (Nat.one_le_pow _ 2 (by decide))
  let cfgFn (lam : ℕ) := cfgFamily (aFn lam) (n₀Fn lam)
  let schLevel := mkLeveledHEScheme aFn n₀Fn hn₀_pos cfgFn
  let schLin := mkLinearLeveledHEScheme aFn n₀Fn hn₀_pos cfgFn
  let schCyclic := mkCyclicFHEScheme aFn n₀Fn hn₀_pos cfgFn
  let schBoot := mkBootFHEScheme aFn n₀Fn ha1 hn₀_pos cfgFn
  obtain ⟨c₀, lam_a, hc₀, ha_lb⟩ := ha_super
  obtain ⟨C_M, d_M, lam_M, hCM1, hM_bnds⟩ := hM_poly
  -- Master negligibility generator for `C_p * lam ^ B * 2 ^ (-η_c * aFn(lam)^3)`:
  have hneg_master : ∀ (C_p B lam₁ : ℕ) (η_c : ℝ), 0 < η_c →
      IsNegligible (fun lam =>
        if lam < max 2 lam₁ then (1 : ℝ)
        else ((C_p * lam ^ B : ℕ) : ℝ) * (2 : ℝ) ^ (-η_c * ((aFn lam : ℝ) ^ 3))) := by
    intro C_p B lam₁ η_c hη_c
    refine isNegligible_ite_one (max 2 lam₁) (fun _ _ => by positivity) ?_
    refine isNegligible_of_superlog_exp (B + C_p) (max 2 lam₁)
      (fun lam => η_c * ((aFn lam : ℝ) ^ 3)) ?_
      (superlog_of_sqrt_log_lb hc₀ ha_lb hη_c)
    intro lam hlam
    have h2 : 2 ≤ lam := (le_max_left _ _).trans hlam
    refine ⟨by positivity, ?_⟩
    rw [neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
    have hpow : C_p ≤ lam ^ C_p := by
      calc C_p ≤ 2 ^ C_p := Nat.lt_two_pow_self.le
        _ ≤ lam ^ C_p := Nat.pow_le_pow_left h2 C_p
    have hnat : C_p * lam ^ B ≤ lam ^ (B + C_p) := by
      calc C_p * lam ^ B ≤ lam ^ C_p * lam ^ B := Nat.mul_le_mul_right _ hpow
        _ = lam ^ (B + C_p) := by rw [← pow_add, add_comm]
    exact_mod_cast hnat
  -- Unified polynomial runtime & size bounds for all `lam ≥ 1`:
  let MFn (lam : ℕ) : ℕ :=
    rmDim ((cfgFn lam).h_mask * (cfgFn lam).dStar) (cfgMaxVars (cfgFn lam))
  let baseUnit (lam : ℕ) : ℕ :=
    let n := 2 ^ (aFn lam)
    let n₀ := n₀Fn lam
    let M := MFn lam
    n₀ * (n₀ + n) + n₀ * n + n ^ 2 + 2 * n +
      n * ((cfgFn lam).L_sum + 1) * M ^ 2 +
      (3 * (bootDepth (aFn lam) + 1) + 7) * n * ((cfgFn lam).L_sum + 1) * M ^ 2 +
      n ^ 4 + (90 * n ^ 2 + 1) * 8 * n * M + 4 * (n₀ + n + 1) ^ 3
  have hbase_asymp : ∀ lam ≥ max 1 lam_M, baseUnit lam ≤ (900 * C_M ^ 8) * lam ^ (8 * d_M) := by
    intro lam hlam
    have h1 : 1 ≤ lam := (le_max_left _ _).trans hlam
    have hM : lam_M ≤ lam := (le_max_right _ _).trans hlam
    obtain ⟨hn_K, hM_K⟩ := hM_bnds lam hM
    let K := C_M * lam ^ d_M
    have hK1 : 1 ≤ K := Nat.mul_pos hCM1 (Nat.one_le_pow d_M lam h1)
    let a := aFn lam
    let n := 2 ^ a
    let n₀ := n ^ 2
    let M := MFn lam
    have hn1 : 1 ≤ n := Nat.one_le_pow _ 2 (by decide)
    have hK_le : ∀ r ≤ 8, K ^ r ≤ K ^ 8 := fun r hr => Nat.pow_le_pow_right hK1 hr
    have hn_le : n ≤ K := hn_K
    have hM_le : M ≤ K := hM_K
    have hn0_le : n₀ ≤ K ^ 2 := Nat.pow_le_pow_left hn_le 2
    have hbd_le : bootDepth a ≤ K := (bootDepth_le_pow (ha8 lam)).trans hn_le
    have hLs_le : (cfgFn lam).L_sum + 1 ≤ 2 * K ^ 3 := by
      have hLs_eq : (cfgFn lam).L_sum = prmLSum a :=
        (hcfg_props a n₀ (ha8 lam) le_rfl).2.2.1
      rw [hLs_eq]
      have ha_n : a ≤ n := Nat.lt_two_pow_self.le
      have ha3 : prmLSum a ≤ K ^ 3 :=
        (prmLSum_le_cube (by have := ha8 lam; omega)).trans
          (Nat.pow_le_pow_left (ha_n.trans hn_le) 3)
      have h1K3 : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K hK1
      omega
    have ht_enc : n₀ * (n₀ + n) ≤ 2 * K ^ 8 := by
      have : n₀ * (n₀ + n) ≤ K ^ 2 * (K ^ 2 + K ^ 2) :=
        Nat.mul_le_mul hn0_le (Nat.add_le_add hn0_le (hn_le.trans (by nlinarith)))
      exact (this.trans_eq (by ring)).trans (Nat.mul_le_mul_left 2 (hK_le 4 (by decide)))
    have ht_sk : n₀ * n + n ^ 2 ≤ 2 * K ^ 8 := by
      have h1' : n₀ * n ≤ K ^ 3 := (Nat.mul_le_mul hn0_le hn_le).trans_eq (by ring)
      have h2' : n ^ 2 ≤ K ^ 2 := hn0_le
      have h38 := hK_le 3 (by decide)
      have h28 := hK_le 2 (by decide)
      omega
    have ht_ct : 2 * n ≤ 2 * K ^ 8 :=
      Nat.mul_le_mul_left 2 (hn_le.trans (by simpa using hK_le 1 (by decide)))
    have ht_kg1 : n * ((cfgFn lam).L_sum + 1) * M ^ 2 ≤ 2 * K ^ 8 := by
      calc
        n * ((cfgFn lam).L_sum + 1) * M ^ 2
          ≤ K * (2 * K ^ 3) * K ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hn_le hLs_le) (Nat.pow_le_pow_left hM_le 2)
        _ = 2 * K ^ 6 := by ring
        _ ≤ 2 * K ^ 8 := Nat.mul_le_mul_left 2 (hK_le 6 (by decide))
    have ht_bootkg : (3 * (bootDepth a + 1) + 7) * n * ((cfgFn lam).L_sum + 1) * M ^ 2 ≤
        26 * K ^ 8 := by
      have h1' : 3 * (bootDepth a + 1) + 7 ≤ 13 * K := by omega
      calc
        (3 * (bootDepth a + 1) + 7) * n * ((cfgFn lam).L_sum + 1) * M ^ 2
          = (3 * (bootDepth a + 1) + 7) * ((n * ((cfgFn lam).L_sum + 1)) * M ^ 2) := by ring
        _ ≤ (13 * K) * ((K * (2 * K ^ 3)) * K ^ 2) :=
            Nat.mul_le_mul h1'
              (Nat.mul_le_mul (Nat.mul_le_mul hn_le hLs_le)
                (Nat.pow_le_pow_left hM_le 2))
        _ = 26 * K ^ 7 := by ring
        _ ≤ 26 * K ^ 8 := Nat.mul_le_mul_left 26 (hK_le 7 (by decide))
    have ht_n4 : n ^ 4 ≤ K ^ 8 := (Nat.pow_le_pow_left hn_le 4).trans (hK_le 4 (by decide))
    have ht_bootg : (90 * n ^ 2 + 1) * 8 * n * M ≤ 728 * K ^ 4 := by
      have h1' : 90 * n ^ 2 + 1 ≤ 91 * K ^ 2 := by
        have : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK1
        nlinarith [hn0_le]
      calc
        (90 * n ^ 2 + 1) * 8 * n * M ≤ (91 * K ^ 2) * 8 * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1' le_rfl) hn_le) hM_le
        _ = 728 * K ^ 4 := by ring
    -- Wait: `728 + 108 + ... ≤ 900`! Let's check `4 * (n₀ + n + 1)^3 ≤ 108 * K^6 ≤ 108 * K^8`:
    have ht_ov : 4 * (n₀ + n + 1) ^ 3 ≤ 108 * K ^ 8 := by
      have h1' : n₀ + n + 1 ≤ 3 * K ^ 2 := by
        have : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK1
        have : K ≤ K ^ 2 := by nlinarith
        omega
      calc
        4 * (n₀ + n + 1) ^ 3 ≤ 4 * (3 * K ^ 2) ^ 3 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1' 3)
        _ = 108 * K ^ 6 := by ring
        _ ≤ 108 * K ^ 8 := Nat.mul_le_mul_left 108 (hK_le 6 (by decide))
    have ht_bootg8 : (90 * n ^ 2 + 1) * 8 * n * M ≤ 728 * K ^ 8 :=
      ht_bootg.trans (Nat.mul_le_mul_left 728 (hK_le 4 (by decide)))
    have hK8_eq : K ^ 8 = C_M ^ 8 * lam ^ (8 * d_M) := by
      dsimp [K]; rw [Nat.mul_pow, ← pow_mul, mul_comm d_M 8]
    calc
      baseUnit lam ≤ 900 * K ^ 8 := by
        change n₀ * (n₀ + n) + n₀ * n + n ^ 2 + 2 * n +
          n * ((cfgFn lam).L_sum + 1) * M ^ 2 +
          (3 * (bootDepth a + 1) + 7) * n * ((cfgFn lam).L_sum + 1) * M ^ 2 +
          n ^ 4 + (90 * n ^ 2 + 1) * 8 * n * M + 4 * (n₀ + n + 1) ^ 3 ≤ 900 * K ^ 8
        linarith only [ht_enc, ht_sk, ht_ct, ht_kg1, ht_bootkg, ht_n4, ht_bootg8, ht_ov]
      _ = (900 * C_M ^ 8) * lam ^ (8 * d_M) := by rw [hK8_eq]; ring
  obtain ⟨C_base, hC_base1, hC_base⟩ := eventually_poly_to_all hbase_asymp
  let d_pol := 8 * d_M
  -- Threshold helper: given any `N_a : ℕ`, there exists `lam_thr` such that `∀ lam ≥ lam_thr`, `N_a ≤ aFn lam` and `N_a ≤ 2^(aFn lam)`:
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
  -- Monotonicity `M_lin ≤ MFn lam`:
  have hMlin_le : ∀ lam : ℕ,
      rmDim ((cfgFn lam).h_mask * (cfgFn lam).dStar)
        (max (n₀Fn lam + 2 ^ (aFn lam) + (cfgFn lam).r_maj)
             ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_maj)) ≤
      MFn lam := by
    intro lam
    refine rmDim_mono_m _ (max_le (le_max_left _ _) ?_)
    exact (le_max_left _ _).trans (le_max_right _ _)
  -- Fresh error bound `errFresh ≤ 2 * 2 ^ (-aFn(lam)^3)` for `lam ≥ lam_u`:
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
      calc 400 * (aFn lam) ^ 3 ≤ (aFn lam) * (aFn lam) ^ 3 :=
          Nat.mul_le_mul_right _ (by omega)
        _ = (aFn lam) ^ 4 := by ring
        _ ≤ 2 ^ (aFn lam) := ha4
    have h400r : (400 : ℝ) * ((aFn lam : ℝ) ^ 3) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by
      have : ((400 * (aFn lam) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by exact_mod_cast h400
      exact (le_of_eq (by push_cast; ring)).trans this
    linarith
  let errFreshFHE (lam : ℕ) : ℝ :=
    if lam < max 2 lam_u then 1
    else ((2 * lam ^ 0 : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
  have herrFreshFHE_neg : IsNegligible errFreshFHE := hneg_master 2 0 lam_u 1 (by norm_num)
  have hpk_fresh_le : ∀ (lam : ℕ) (b₀ : F2),
      ((pkKeyGenDist (n₀Fn lam) (2 ^ (aFn lam)) (hn₀_pos lam)).bind fun ⟨pk, S_init⟩ =>
        (encDist (hn₀_pos lam) pk b₀).map fun ct₁ => (S_init, ct₁)).prob
        (fun q => decWithKey q.1 q.2 ≠ b₀) ≤ errFreshFHE lam := by
    intro lam b₀
    by_cases hlt : lam < max 2 lam_u
    · dsimp [errFreshFHE]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
    · dsimp [errFreshFHE]; rw [if_neg hlt]
      have hlu : lam_u ≤ lam := (le_max_right 2 lam_u).trans (Nat.le_of_not_lt hlt)
      obtain ⟨_, hs_pos, hs_k, hs_fl, _, _, _, _, _⟩ := huniv_bnds lam hlu
      have htc := thm_correctness (hn₀_pos lam) (specFn lam)
        (by norm_num : (0 : ℝ) < 3 / 100)
        (fresh_margin_three_hundredths (ha8 lam))
        (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl
      refine ((FinDist.prob_mono _ fun q hne => Or.inr hne).trans (htc.1 b₀)).trans ?_
      exact (herrFresh_cube lam hlu).trans_eq (by simp only [neg_one_mul])
  refine ⟨?_, ?_, ?_⟩
  · -- ========================================================================
    -- Branch (1): Leveled schemes (`schLevel`, `schLin`, `|sk|`, `λ^{o(1)}`, `LeveledKeyGood`)
    -- ========================================================================
    intro hLPN hPRM
    -- Shared leveled correctness bound for `lam ≥ max 2 lam_u`:
    have hlev_corr : ∀ (dS : ℕ),
        ∃ errFreshFn errEvalFn : ℕ → ℝ,
          IsNegligible errFreshFn ∧ IsNegligible errEvalFn ∧
          ∀ (lam L μ : ℕ) (hμ : 1 ≤ μ),
            ∀ (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
              ∀ (b : Fin μ → F2),
                ((schLevel.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
                  schLevel.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
                    (fun p => schLevel.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) ≤ errFreshFn lam ∧
                ((schLevel.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
                  (FinDist.piFin fun i => schLevel.enc pk (b i)).bind fun cts =>
                    (schLevel.eval evk C cts).map fun ctC => (sk, ctC)).prob
                    (fun p => schLevel.decEval p.1 p.2 ≠ C.eval b) ≤ errEvalFn lam := by
      intro dS
      let errFr (lam : ℕ) : ℝ :=
        if lam < max 2 lam_u then 1
        else ((2 * lam ^ 0 : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
      let errEv (lam : ℕ) : ℝ :=
        if lam < max 2 lam_u then 1
        else ((12 * lam ^ dS : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
      refine ⟨errFr, errEv,
        hneg_master 2 0 lam_u 1 (by norm_num),
        hneg_master 12 dS lam_u 1 (by norm_num), ?_⟩
      intro lam L μ hμ C hC b
      by_cases hlt : lam < max 2 lam_u
      · dsimp [errFr, errEv]; rw [if_pos hlt, if_pos hlt]
        exact ⟨FinDist.prob_le_one _ _, FinDist.prob_le_one _ _⟩
      · dsimp [errFr, errEv]; rw [if_neg hlt, if_neg hlt]
        have hge := Nat.le_of_not_lt hlt
        have h2 : 2 ≤ lam := (le_max_left _ _).trans hge
        have hlu : lam_u ≤ lam := (le_max_right _ _).trans hge
        obtain ⟨_, hs_pos, hs_k, hs_fl, _, _, hgate_le, _, _⟩ := huniv_bnds lam hlu
        have htc := thm_correctness (hn₀_pos lam) (specFn lam)
          (by norm_num : (0 : ℝ) < 3 / 100)
          (fresh_margin_three_hundredths (ha8 lam))
          (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl
        have hfr_cube := herrFresh_cube lam hlu
        refine ⟨?_, ?_⟩
        · -- Fresh ciphertext decryption:
          have hfeq :
              ((schLevel.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
                schLevel.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
                (fun p => schLevel.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) =
              ((pkKeyGenDist (n₀Fn lam) (2 ^ (aFn lam)) (hn₀_pos lam)).bind fun ⟨pk, S_init⟩ =>
                (encDist (hn₀_pos lam) pk (b ⟨0, by omega⟩)).map fun ct₁ => (S_init, ct₁)).prob
                (fun q => decWithKey q.1 q.2 ≠ b ⟨0, by omega⟩) := by
            dsimp [schLevel, mkLeveledHEScheme]
            rw [← leveled_fresh_dist_eq (L := L) (hn₀_pos lam) (cfgFn lam) (b ⟨0, by omega⟩)]
            unfold FinDist.prob
            simp only [FinDist.expect_bind, FinDist.expect_map]
          rw [hfeq]
          refine ((FinDist.prob_mono _ fun q hne => Or.inr hne).trans (htc.1 _)).trans ?_
          refine hfr_cube.trans_eq ?_
          simp only [neg_one_mul]
        · -- Evaluated circuit decryption:
          obtain ⟨μ', _hμ'1, hμ'le, emb, C', hsz, _, hev_b, hlev_eq, _, _⟩ :=
            LayeredCircuit.exists_active_compaction hμ C
          let b' : Fin μ' → F2 := fun k => b (emb k)
          have hdeq :
              ((schLevel.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun i => schLevel.enc pk (b i)).bind fun cts =>
                  (schLevel.eval evk C cts).map fun ctC => (sk, ctC)) =
              ((leveledKeyGen (hn₀_pos lam) (cfgFn lam) L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun k => encDist (hn₀_pos lam) pk (b' k)).bind fun cts' =>
                  (leveledEval (cfgFn lam) evk C' cts').map fun ctC => (sk, ctC)) := by
            dsimp [schLevel, mkLeveledHEScheme]
            refine congrArg (FinDist.bind _) (funext fun q => ?_)
            rcases q with ⟨pk, evk, sk⟩
            simp_rw [hlev_eq (cfgFn lam) evk]
            rw [← piFin_map_embedding (fun i => encDist (hn₀_pos lam) pk (b i)) emb,
              finDist_map_bind_sec]
          have hprob_eq :
              ((schLevel.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun i => schLevel.enc pk (b i)).bind fun cts =>
                  (schLevel.eval evk C cts).map fun ctC => (sk, ctC)).prob
                (fun p => schLevel.decEval p.1 p.2 ≠ C.eval b) =
              ((leveledKeyGen (hn₀_pos lam) (cfgFn lam) L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun k => encDist (hn₀_pos lam) pk (b' k)).bind fun cts' =>
                  (leveledEval (cfgFn lam) evk C' cts').map fun ctC => (sk, ctC)).prob
                (fun p => decWithKey p.1.2 p.2 ≠ C'.eval b') :=
            congrArg₂ FinDist.prob hdeq (funext fun p => by
              dsimp only [schLevel, mkLeveledHEScheme]
              rw [hev_b b])
          rw [hprob_eq]
          refine (htc.2 C' b').trans ?_
          have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
            Real.rpow_nonneg (by norm_num) _
          have hcnt : 3 * μ' + 3 * C'.size ≤ 12 * lam ^ dS := by
            have : 1 ≤ lam ^ dS := Nat.one_le_pow dS lam (by omega)
            omega
          calc
            (μ' : ℝ) * _ + ((3 * C'.size + μ' : ℕ) : ℝ) * _
              ≤ (μ' : ℝ) * (2 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3))) +
                  ((3 * C'.size + μ' : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hfr_cube (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left hgate_le (Nat.cast_nonneg _))
            _ = (((3 * μ' + 3 * C'.size : ℕ) : ℝ)) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
                push_cast; ring
            _ ≤ ((12 * lam ^ dS : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3)) := by
                rw [neg_one_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) hpos2
    -- Shared IND-CPA bound for `schLevel` and `schLin`:
    have hlev_indcpa : ∀ (sch : LeveledHEScheme),
        (∀ (lam L : ℕ) (D : FinDist.Distinguisher (sch.PK lam L × sch.EVK lam L × sch.CT0 lam L)),
          𝓜.Admissible D →
          let eps := FinDist.adv (indCpaDist sch lam L 1) (indCpaDist sch lam L 0) D.acc
          ExistsPRMDistinguisher (cfgFn lam) 𝓜 (D.time + indCpaSimOverhead (cfgFn lam) L)
            (eps / (4 * ((2 * L + 1 : ℕ) : ℝ))) ∨
          ExistsDLPNDistinguisher (hn₀_pos lam) (2 ^ (aFn lam)) 𝓜
            (D.time + indCpaSimOverhead (cfgFn lam) L) eps) →
        ∀ (dL dAdv : ℕ),
          ∃ advBound : ℕ → ℝ, IsNegligible advBound ∧
            ∀ (lam L : ℕ), L ≤ lam ^ dL →
              ∀ D : FinDist.Distinguisher (sch.PK lam L × sch.EVK lam L × sch.CT0 lam L),
                𝓜.Admissible D →
                D.time ≤ lam ^ dAdv →
                FinDist.adv (indCpaDist sch lam L 1) (indCpaDist sch lam L 0) D.acc ≤ advBound lam := by
      intro sch hdich_of dL dAdv
      obtain ⟨ε₀, η₀, hε₀, _, hη₀, hLpnB⟩ := hLPN
      obtain ⟨η, n_min, hη, _, hPrmB⟩ := hPRM 3 (by decide)
      obtain ⟨a₀, hrpow⟩ := rpow_eps_ge_cube hε₀
      obtain ⟨lam_thr, hthr⟩ := hex_a_ge (max 16 (max a₀ n_min))
      let lam₁ := max 2 lam_thr
      let C_P : ℕ := 12 + 32 * C_base
      let C_T : ℕ := 2 + 12 * C_base
      let d_tot : ℕ := 2 * dL + dAdv + 2 * d_pol + 2
      let C_prod : ℕ := C_P * C_T
      let advFn (lam : ℕ) : ℝ :=
        if lam < max 2 lam₁ then 1
        else ((C_prod * lam ^ d_tot : ℕ) : ℝ) *
          (2 : ℝ) ^ (-min η η₀ * ((aFn lam : ℝ) ^ 3))
      refine ⟨advFn, hneg_master C_prod d_tot lam₁ (min η η₀) (lt_min hη hη₀), ?_⟩
      intro lam L hL D hAdmD hDT
      by_cases hlt : lam < max 2 lam₁
      · dsimp [advFn]; rw [if_pos hlt]; exact adv_le_one_sec _ _ D
      · dsimp [advFn]; rw [if_neg hlt]
        have hge := Nat.le_of_not_lt hlt
        have hlam1 : 1 ≤ lam := by omega
        have hlt_thr : lam_thr ≤ lam :=
          (le_max_right 2 lam_thr).trans ((le_max_right 2 lam₁).trans hge)
        obtain ⟨ha_max, h2a_max⟩ := hthr lam hlt_thr
        have ha16 : 16 ≤ aFn lam := (le_max_left 16 _).trans ha_max
        have ha0_le : a₀ ≤ aFn lam := ((le_max_left a₀ n_min).trans (le_max_right 16 _)).trans ha_max
        have hnmin_2a : n_min ≤ 2 ^ (aFn lam) :=
          ((le_max_right a₀ n_min).trans (le_max_right 16 _)).trans h2a_max
        have hn_le_n0 : 2 ^ (aFn lam) ≤ n₀Fn lam := by
          dsimp [n₀Fn]
          have : 1 ≤ 2 ^ (aFn lam) := Nat.one_le_pow _ 2 (by decide)
          nlinarith
        obtain ⟨hd_p, hhm, hLs, _, hm_bnds⟩ := hcfg_props (aFn lam) (n₀Fn lam) (ha8 lam) le_rfl
        have hbnd := indCpa_dichotomy_bound (hn₀_pos lam) hη hη₀ ha16 ha0_le hnmin_2a
          hn_le_n0 hrpow hd_p hhm hLs hm_bnds
          (fun c hc mVec hm =>
            hPrmB (aFn lam) (cfgFn lam).dStar c hnmin_2a hd_p.1 hd_p.2.1 hd_p.2.2 hc mVec hm)
          (fun N hN => hLpnB (n₀Fn lam) N (hn₀_pos lam) hN)
          (hdich_of lam L D hAdmD)
        refine hbnd.trans ?_
        -- Bound `(4 * (2 * L + 1) + 16 * (2^a + 1)) * (D.time + indCpaSimOverhead + 1) ≤ C_prod * lam ^ d_tot`:
        have hb_unit := hC_base lam hlam1
        have h2a_le : 2 ^ (aFn lam) ≤ C_base * lam ^ d_pol := by
          have : 2 ^ (aFn lam) ≤ baseUnit lam := by dsimp [baseUnit]; omega
          exact this.trans hb_unit
        have hov_le : indCpaSimOverhead (cfgFn lam) L ≤ 12 * C_base * lam ^ (dL + d_pol) := by
          unfold indCpaSimOverhead
          have hkg1 : 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤ baseUnit lam := by
            dsimp [baseUnit]; omega
          have hrest : (2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3 ≤ baseUnit lam := by
            dsimp [baseUnit]; omega
          have h1L : 1 ≤ lam ^ dL := Nat.one_le_pow dL lam hlam1
          calc
            (3 * L + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 +
                (2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3
              = (3 * L + 7) * (2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) +
                ((2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3) := by ring
            _ ≤ (3 * L + 7) * baseUnit lam + baseUnit lam :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hkg1) hrest
            _ = (3 * L + 8) * baseUnit lam := by ring
            _ ≤ (12 * lam ^ dL) * (C_base * lam ^ d_pol) :=
                Nat.mul_le_mul (by omega : 3 * L + 8 ≤ 12 * lam ^ dL) hb_unit
            _ = 12 * C_base * lam ^ (dL + d_pol) := by rw [pow_add]; ring
        have hP_le : 4 * (2 * L + 1) + 16 * (2 ^ (aFn lam) + 1) ≤ C_P * lam ^ (dL + d_pol) := by
          have h1 : 4 * (2 * L + 1) ≤ 12 * lam ^ dL := by
            have : 1 ≤ lam ^ dL := Nat.one_le_pow dL lam hlam1
            omega
          have h2 : 16 * (2 ^ (aFn lam) + 1) ≤ 32 * C_base * lam ^ d_pol := by
            have hC1 : 1 ≤ C_base * lam ^ d_pol :=
              Nat.mul_pos hC_base1 (Nat.one_le_pow d_pol lam hlam1)
            calc 16 * (2 ^ (aFn lam) + 1)
                ≤ 32 * (C_base * lam ^ d_pol) := by omega
              _ = 32 * C_base * lam ^ d_pol := (mul_assoc 32 C_base _).symm
          have hd1 : lam ^ dL ≤ lam ^ (dL + d_pol) := Nat.pow_le_pow_right hlam1 (by omega)
          have hd2 : lam ^ d_pol ≤ lam ^ (dL + d_pol) := Nat.pow_le_pow_right hlam1 (by omega)
          calc
            4 * (2 * L + 1) + 16 * (2 ^ (aFn lam) + 1)
              ≤ 12 * lam ^ (dL + d_pol) + 32 * C_base * lam ^ (dL + d_pol) :=
                Nat.add_le_add
                  (h1.trans (Nat.mul_le_mul_left _ hd1))
                  (h2.trans (Nat.mul_le_mul_left _ hd2))
            _ = C_P * lam ^ (dL + d_pol) := by dsimp [C_P]; ring
        have hT_le : D.time + indCpaSimOverhead (cfgFn lam) L + 1 ≤
            C_T * lam ^ (dAdv + dL + d_pol) := by
          have hd1 : lam ^ dAdv ≤ lam ^ (dAdv + dL + d_pol) :=
            Nat.pow_le_pow_right hlam1 (by omega)
          have hd2 : lam ^ (dL + d_pol) ≤ lam ^ (dAdv + dL + d_pol) :=
            Nat.pow_le_pow_right hlam1 (by omega)
          have h1pos : 1 ≤ lam ^ (dAdv + dL + d_pol) := Nat.one_le_pow _ lam hlam1
          calc
            D.time + indCpaSimOverhead (cfgFn lam) L + 1
              ≤ lam ^ (dAdv + dL + d_pol) +
                12 * C_base * lam ^ (dAdv + dL + d_pol) +
                lam ^ (dAdv + dL + d_pol) :=
                Nat.add_le_add
                  (Nat.add_le_add (hDT.trans hd1)
                    (hov_le.trans (Nat.mul_le_mul_left _ hd2))) h1pos
            _ = C_T * lam ^ (dAdv + dL + d_pol) := by dsimp [C_T]; ring
        have hprod_nat :
            (4 * (2 * L + 1) + 16 * (2 ^ (aFn lam) + 1)) *
              (D.time + indCpaSimOverhead (cfgFn lam) L + 1) ≤
            C_prod * lam ^ d_tot := by
          calc
            _ ≤ (C_P * lam ^ (dL + d_pol)) * (C_T * lam ^ (dAdv + dL + d_pol)) :=
                Nat.mul_le_mul hP_le hT_le
            _ = C_prod * lam ^ ((dL + d_pol) + (dAdv + dL + d_pol)) := by
                dsimp [C_prod]; rw [pow_add]; ring
            _ ≤ C_prod * lam ^ d_tot :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlam1 (by dsimp [d_tot]; omega))
        have hprod_r :
            (4 * ((2 * L + 1 : ℕ) : ℝ) + 16 * ((2 ^ (aFn lam) + 1 : ℕ) : ℝ)) *
              (((D.time + indCpaSimOverhead (cfgFn lam) L : ℕ) : ℝ) + 1) ≤
            ((C_prod * lam ^ d_tot : ℕ) : ℝ) := by
          exact_mod_cast hprod_nat
        have hcast_cube : ((aFn lam ^ 3 : ℕ) : ℝ) = (aFn lam : ℝ) ^ 3 := by push_cast; rfl
        rw [hcast_cube]
        exact mul_le_mul_of_nonneg_right hprod_r (Real.rpow_nonneg (by norm_num) _)
    -- Efficiency & compactness bounds for `schLevel` and `schLin`:
    have hct_poly : ∀ lam L : ℕ, 1 ≤ lam →
        schLevel.ctEvalBitLen lam L ≤ C_base * lam ^ d_pol ∧
        schLevel.decTime lam L ≤ C_base * lam ^ d_pol := by
      intro lam L hlam1
      have hb := hC_base lam hlam1
      have hct_u : schLevel.ctEvalBitLen lam L ≤ baseUnit lam := by
        dsimp [schLevel, mkLeveledHEScheme, baseUnit, MFn, n₀Fn]; omega
      have hdec_u : schLevel.decTime lam L ≤ baseUnit lam := by
        dsimp [schLevel, mkLeveledHEScheme, baseUnit, MFn, n₀Fn]; omega
      exact ⟨hct_u.trans hb, hdec_u.trans hb⟩
    have hef_poly : ∀ lam L : ℕ, 1 ≤ lam →
        schLevel.keygenTime lam L ≤ (4 * C_base) * (lam + L + 1) ^ (d_pol + 1) ∧
        schLevel.encTime lam L ≤ (4 * C_base) * lam ^ (d_pol + 1) ∧
        schLevel.decFreshTime lam L ≤ (4 * C_base) * lam ^ (d_pol + 1) ∧
        schLevel.gateEvalTime lam L ≤ (4 * C_base) * (lam + L + 1) ^ (d_pol + 1) := by
      intro lam L hlam1
      have hb := hC_base lam hlam1
      have hlam_le : lam ^ d_pol ≤ (lam + L + 1) ^ d_pol :=
        Nat.pow_le_pow_left (by omega) d_pol
      have hlam_d1 : lam ^ d_pol ≤ lam ^ (d_pol + 1) :=
        Nat.pow_le_pow_right hlam1 (Nat.le_succ _)
      have hlamL_d1 : lam ^ d_pol ≤ (lam + L + 1) ^ (d_pol + 1) :=
        hlam_d1.trans (Nat.pow_le_pow_left (by omega) _)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hkg : schLevel.keygenTime lam L ≤ (3 * L + 2) * baseUnit lam := by
          have h1 : n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) ≤ baseUnit lam := by
            dsimp [baseUnit]; omega
          have h2 : 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤ baseUnit lam := by
            dsimp [baseUnit]; omega
          dsimp [schLevel, mkLeveledHEScheme]
          change n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
            (3 * L + 1) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤ _
          calc
            n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
                (3 * L + 1) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2
              = n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
                (3 * L + 1) * (2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) := by ring
            _ ≤ baseUnit lam + (3 * L + 1) * baseUnit lam :=
                Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
            _ = (3 * L + 2) * baseUnit lam := by ring
        calc
          schLevel.keygenTime lam L ≤ (3 * L + 2) * (C_base * lam ^ d_pol) :=
            hkg.trans (Nat.mul_le_mul_left _ hb)
          _ = C_base * ((3 * L + 2) * lam ^ d_pol) := by ring
          _ ≤ C_base * ((4 * (lam + L + 1)) * (lam + L + 1) ^ d_pol) :=
            Nat.mul_le_mul_left C_base (Nat.mul_le_mul (by omega) hlam_le)
          _ = (4 * C_base) * (lam + L + 1) ^ (d_pol + 1) := by rw [pow_succ']; ring
      · have henc : schLevel.encTime lam L ≤ baseUnit lam := by
          dsimp [schLevel, mkLeveledHEScheme, baseUnit, MFn, n₀Fn]; omega
        calc
          schLevel.encTime lam L ≤ C_base * lam ^ d_pol := henc.trans hb
          _ ≤ (4 * C_base) * lam ^ (d_pol + 1) :=
            Nat.mul_le_mul (by omega) hlam_d1
      · have hdf : schLevel.decFreshTime lam L ≤ baseUnit lam := by
          dsimp [schLevel, mkLeveledHEScheme, baseUnit, MFn, n₀Fn]; omega
        calc
          schLevel.decFreshTime lam L ≤ C_base * lam ^ d_pol := hdf.trans hb
          _ ≤ (4 * C_base) * lam ^ (d_pol + 1) :=
            Nat.mul_le_mul (by omega) hlam_d1
      · have hge : schLevel.gateEvalTime lam L ≤ baseUnit lam := by
          have h1 : 6 * 2 ^ (aFn lam) * MFn lam ≤
              (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _
                (show 6 ≤ (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 by omega))
          have h2 : (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam ≤ baseUnit lam := by
            dsimp [baseUnit]; omega
          exact h1.trans h2
        calc
          schLevel.gateEvalTime lam L ≤ C_base * lam ^ d_pol := hge.trans hb
          _ ≤ (4 * C_base) * (lam + L + 1) ^ (d_pol + 1) :=
            Nat.mul_le_mul (by omega) hlamL_d1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `LeveledHESpec schLevel 𝓜`:
      exact ⟨fun _dL dS =>
        let ⟨e1, e2, h1, h2, hc⟩ := hlev_corr dS
        ⟨e1, e2, h1, h2, fun lam L μ hμ _ C hC b => hc lam L μ hμ C hC b⟩,
        ⟨C_base, d_pol, hct_poly⟩,
        ⟨4 * C_base, d_pol + 1, hef_poly⟩,
        hlev_indcpa schLevel (fun lam L D hAdmD => (thm_ind_cpa (hn₀_pos lam) (cfgFn lam) L 𝓜).2.1 D hAdmD)⟩
    · -- `LinearLeveledHESpec schLin 𝓜`:
      refine ⟨?_, ⟨C_base, d_pol, hct_poly⟩, ?_,
        hlev_indcpa schLin (fun lam L D hAdmD => (thm_ind_cpa (hn₀_pos lam) (cfgFn lam) L 𝓜).2.2.1 D hAdmD)⟩
      · intro _dL dS
        obtain ⟨e1, e2, h1, h2, hc⟩ := hlev_corr dS
        refine ⟨e1, e2, h1, h2, fun lam L μ hμ _ C hLin hC b => ?_⟩
        obtain ⟨hc1, hc2⟩ := hc lam L μ hμ C hC b
        have hfeq :
            ((schLin.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
              schLin.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
              (fun p => schLin.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) =
            ((schLevel.keygen lam L).bind fun ⟨pk, _evk, sk⟩ =>
              schLevel.enc pk (b ⟨0, by omega⟩) |>.map fun ct₁ => (sk, ct₁)).prob
              (fun p => schLevel.decFresh p.1 p.2 ≠ b ⟨0, by omega⟩) := by
          dsimp [schLin, schLevel, mkLinearLeveledHEScheme, mkLeveledHEScheme]
          have h1' := linearLeveled_fresh_dist_eq (hn₀_pos lam) (cfgFn lam) (L := L) (b ⟨0, by omega⟩)
          have h2' := leveled_fresh_dist_eq (hn₀_pos lam) (cfgFn lam) (L := L) (b ⟨0, by omega⟩)
          have hmap1 :
              ((linearLeveledKeyGen (hn₀_pos lam) (cfgFn lam) L).bind fun ⟨pk, _evk, sk⟩ =>
                (encDist (hn₀_pos lam) pk (b ⟨0, by omega⟩)).map fun ct₁ => (sk, ct₁)).prob
                (fun p => decWithKey p.1.1 p.2 ≠ b ⟨0, by omega⟩) =
              ((linearLeveledKeyGen (hn₀_pos lam) (cfgFn lam) L).bind fun ⟨pk, _evk, sk⟩ =>
                (encDist (hn₀_pos lam) pk (b ⟨0, by omega⟩)).map fun ct₁ => (sk.1, ct₁)).prob
                (fun p => decWithKey p.1 p.2 ≠ b ⟨0, by omega⟩) := by
            unfold FinDist.prob; simp only [FinDist.expect_bind, FinDist.expect_map]
          have hmap2 :
              ((leveledKeyGen (hn₀_pos lam) (cfgFn lam) L).bind fun ⟨pk, _evk, sk⟩ =>
                (encDist (hn₀_pos lam) pk (b ⟨0, by omega⟩)).map fun ct₁ => (sk, ct₁)).prob
                (fun p => decWithKey p.1.1 p.2 ≠ b ⟨0, by omega⟩) =
              ((leveledKeyGen (hn₀_pos lam) (cfgFn lam) L).bind fun ⟨pk, _evk, sk⟩ =>
                (encDist (hn₀_pos lam) pk (b ⟨0, by omega⟩)).map fun ct₁ => (sk.1, ct₁)).prob
                (fun p => decWithKey p.1 p.2 ≠ b ⟨0, by omega⟩) := by
            unfold FinDist.prob; simp only [FinDist.expect_bind, FinDist.expect_map]
          rw [hmap1, hmap2, h1', h2']
        have heveq :
            ((schLin.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => schLin.enc pk (b i)).bind fun cts =>
                (schLin.eval evk C cts).map fun ctC => (sk, ctC)) =
            ((schLevel.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
              (FinDist.piFin fun i => schLevel.enc pk (b i)).bind fun cts =>
                (schLevel.eval evk C cts).map fun ctC => (sk, ctC)) :=
          linearLeveled_eval_dist_eq (hn₀_pos lam) (cfgFn lam) hLin b
        have hdec : schLin.decEval (lam := lam) (L := L) = schLevel.decEval (lam := lam) (L := L) := rfl
        rw [hfeq, heveq, hdec]
        exact ⟨hc1, hc2⟩
      · refine ⟨4 * C_base, d_pol + 1, fun lam L hlam1 => ?_⟩
        obtain ⟨hk, he, hdf, hg⟩ := hef_poly lam L hlam1
        have hm := hMlin_le lam
        have hkg_le : schLin.keygenTime lam L ≤ schLevel.keygenTime lam L := by
          dsimp [schLin, schLevel, mkLinearLeveledHEScheme, mkLeveledHEScheme]
          refine Nat.add_le_add_left ?_ _
          exact Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (by omega : L + 1 ≤ 3 * L + 1) le_rfl) le_rfl)
            (Nat.pow_le_pow_left hm 2)
        have hge_le : schLin.gateEvalTime lam L ≤ schLevel.gateEvalTime lam L := by
          dsimp [schLin, schLevel, mkLinearLeveledHEScheme, mkLeveledHEScheme]
          exact Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2 ≤ 6) le_rfl) hm
        exact ⟨hkg_le.trans hk, he, hdf, hge_le.trans hg⟩
    · -- `|sk| = poly(λ)` independent of `L`:
      refine ⟨C_base, d_pol, fun lam hlam1 => ?_⟩
      have hb := hC_base lam hlam1
      have h1 : n₀Fn lam * 2 ^ (aFn lam) + (2 ^ (aFn lam)) ^ 2 ≤ baseUnit lam := by
        dsimp [baseUnit]; omega
      exact h1.trans hb
    · -- `|ct_eval| = λ^{o(1)}`:
      intro ε hε
      obtain ⟨lam₀, h₀⟩ := hct_subpoly ε hε
      exact ⟨lam₀, fun lam hlam _L => h₀ lam hlam⟩
    · -- Reused-key adaptive leveled universal closure (`LeveledKeyGood`):
      intro dL dS
      let errKey (lam : ℕ) : ℝ :=
        if lam < max 2 lam_u then 1
        else ((4 * lam ^ dL : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
      let errReuse (lam : ℕ) : ℝ :=
        if lam < max 2 lam_u then 1
        else ((21 * lam ^ dS : ℕ) : ℝ) * (2 : ℝ) ^ (-1 * ((aFn lam : ℝ) ^ 3))
      refine ⟨errKey, errReuse,
        hneg_master 4 dL lam_u 1 (by norm_num),
        hneg_master 21 dS lam_u 1 (by norm_num), ?_⟩
      intro lam L hL
      by_cases hlt : lam < max 2 lam_u
      · refine ⟨?_, fun _ _ _ _ _ _ _ => ?_⟩
        · dsimp [errKey]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
        · dsimp [errReuse]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
      · have hge := Nat.le_of_not_lt hlt
        have hlam1 : 1 ≤ lam := by omega
        have hlu : lam_u ≤ lam := (le_max_right _ _).trans hge
        obtain ⟨_, hs_pos, hs_k, hs_fl, hκ1, hκ_ge, _, hmaxU_le, heps_in_le⟩ := huniv_bnds lam hlu
        have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
          Real.rpow_nonneg (by norm_num) _
        refine ⟨?_, ?_⟩
        · dsimp [errKey]; rw [if_neg hlt, neg_one_mul]
          have hkg := leveledKeyGood_prob_not_le (L := L) (hn₀_pos lam) (specFn lam)
            (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
            (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl hκ1
          refine hkg.trans ?_
          have hL4 : 3 * L + 1 ≤ 4 * lam ^ dL := by
            have : 1 ≤ lam ^ dL := Nat.one_le_pow dL lam hlam1
            omega
          exact mul_le_mul (by exact_mod_cast hL4)
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hκ_ge))
            (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
        · intro q hq μ hμ C hC b
          dsimp [errReuse]; rw [if_neg hlt, neg_one_mul]
          have hev := leveledEval_prob_of_leveledKeyGood (hn₀_pos lam) (specFn lam)
            (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
            (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl hκ1 hq hμ C b
          refine hev.trans ?_
          have h1dS : 1 ≤ lam ^ dS := Nat.one_le_pow dS lam hlam1
          have h21 : 6 * (2 * C.size + 1) + 3 * C.size ≤ 21 * lam ^ dS := by omega
          calc
            ((2 * C.size + 1 : ℕ) : ℝ) * _ + 3 * (C.size : ℝ) * _
              ≤ ((2 * C.size + 1 : ℕ) : ℝ) * (6 * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3))) +
                  3 * (C.size : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
                add_le_add
                  (mul_le_mul_of_nonneg_left heps_in_le (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_left hmaxU_le (by positivity))
            _ = (((6 * (2 * C.size + 1) + 3 * C.size : ℕ) : ℝ)) *
                  (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by push_cast; ring
            _ ≤ ((21 * lam ^ dS : ℕ) : ℝ) * (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast h21) hpos2
  · -- ========================================================================
    -- Branch (2): Unleveled 2-Circular FHE (`SchemeFHE` under Assumptions 3.4 & 6.6(1))
    -- ========================================================================
    intro hLPN hCirc1
    -- First prove adaptive `t`-hop universal correctness:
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
      refine ⟨errAd, hneg_master 18 dSum lam_u 1 (by norm_num), ?_⟩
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
        have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
          Real.rpow_nonneg (by norm_num) _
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
    refine ⟨⟨?_, ?_, ?_⟩, ?_, hadapt_cyc⟩
    · -- Fresh & 2-hop correctness in `MultiHopFHESpec` from `hpk_fresh_le` and `hadapt_cyc`:
      intro dSize
      obtain ⟨errAd, herrAd, hAd⟩ := hadapt_cyc (dSize + 2) 2 dSize
      refine ⟨errFreshFHE, fun lam => if lam < 3 then 1 else errAd lam,
        herrFreshFHE_neg,
        isNegligible_ite_one 3 (fun lam _ => by
          have hp := FinDist.prob_nonneg
            ((cyclicFHEKeyGen (hn₀_pos lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀_pos lam) pk b).bind (evalRef (cfgFn lam) evk.K_in))
                (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                (decWithKey sk.2) Fin.elim0 Fin.elim0 (.done : AdaptiveMultiHop _ 0 0 0 0))
            (fun ok => ok = false)
          exact hp.trans (hAd lam 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (fun _ _ => .done))) herrAd, ?_, ?_⟩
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
          unfold FinDist.prob
          simp only [FinDist.expect_bind, FinDist.expect_map]
        rw [hfeq]
        exact hpk_fresh_le lam b₀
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
            calc
              μ' ≤ 2 * C₁.size + 1 := hμ'le
              _ ≤ 3 * lam ^ dSize := by omega
              _ ≤ lam ^ 2 * lam ^ dSize := Nat.mul_le_mul_right _ h3
              _ = lam ^ (dSize + 2) := by rw [← pow_add, add_comm]
          have h2_bnd : 2 ≤ lam ^ 2 := by
            calc 2 ≤ 3 * 3 := by decide
              _ ≤ lam * lam := Nat.mul_le_mul (by omega) (by omega)
              _ = lam ^ 2 := (sq lam).symm
          have htot_bnd : C₁'.size + (C₂.size + 0) ≤ lam ^ dSize := by rw [hsz1]; omega
          -- Equate 2-hop probability on `(C₁, C₂, b)` to compacted `(C₁', C₂, b')`, then apply `twoHop_prob_le_execAdaptiveMultiHop`:
          rw [FinDist.prob_bind]
          have hpt : ∀ q : PubKey (n₀Fn lam) (2 ^ (aFn lam)) ×
              CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) ×
              FullSecKey (n₀Fn lam) (2 ^ (aFn lam)),
              (((FinDist.piFin fun i =>
                  (schCyclic.enc q.1 (b i)).bind (schCyclic.inConvert q.2.1)).bind fun cts =>
                (schCyclic.evalHop q.2.1 C₁ cts).bind fun ct₁ =>
                  (schCyclic.evalHop q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (q.2.2, ct₁, ct₂)).prob
                (fun p => schCyclic.decEval p.1 p.2.1 ≠ C₁.eval b ∨
                          schCyclic.decEval p.1 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b))) =
              (((FinDist.piFin fun k =>
                  (encDist (hn₀_pos lam) q.1 (b' k)).bind (evalRef (cfgFn lam) q.2.1.K_in)).bind fun cts' =>
                (cyclicEvalHop (cfgFn lam) q.2.1 C₁' cts').bind fun ct₁ =>
                  (cyclicEvalHop (cfgFn lam) q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (ct₁, ct₂)).prob
                (fun p => decWithKey q.2.2.2 p.1 ≠ C₁'.eval b' ∨
                          decWithKey q.2.2.2 p.2 ≠ C₂.eval (fun _ => C₁'.eval b'))) := by
            intro q
            dsimp [schCyclic, mkCyclicFHEScheme]
            simp_rw [hcyc1 (cfgFn lam) q.2.1]
            rw [← piFin_map_embedding
              (fun i => (encDist (hn₀_pos lam) q.1 (b i)).bind (evalRef (cfgFn lam) q.2.1.K_in)) emb,
              finDist_map_bind_sec, ← hev1 b]
            unfold FinDist.prob
            simp only [FinDist.expect_bind, FinDist.expect_map]
            rfl
          obtain ⟨prog, hprog⟩ := twoHop_prob_le_execAdaptiveMultiHop
            (CTEval := Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) C₁' C₂ b'
          have hexp_le :
              (schCyclic.keygen lam).expect
                (fun q =>
                  (((FinDist.piFin fun i =>
                      (schCyclic.enc q.1 (b i)).bind (schCyclic.inConvert q.2.1)).bind fun cts =>
                    (schCyclic.evalHop q.2.1 C₁ cts).bind fun ct₁ =>
                      (schCyclic.evalHop q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (q.2.2, ct₁, ct₂)).prob
                    (fun p => schCyclic.decEval p.1 p.2.1 ≠ C₁.eval b ∨
                              schCyclic.decEval p.1 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b)))) ≤
              ((cyclicFHEKeyGen (hn₀_pos lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
                execAdaptiveMultiHop
                  (fun bit => (encDist (hn₀_pos lam) pk bit).bind (evalRef (cfgFn lam) evk.K_in))
                  (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                  (decWithKey sk.2) Fin.elim0 Fin.elim0 prog).prob (fun ok => ok = false) := by
            rw [FinDist.prob_bind]
            dsimp [schCyclic, mkCyclicFHEScheme] at hpt ⊢
            refine FinDist.expect_mono _ fun q => ?_
            rw [hpt q]
            exact hprog
              (fun bit => (encDist (hn₀_pos lam) q.1 bit).bind (evalRef (cfgFn lam) q.2.1.K_in))
              (fun {arity L} C inCts => cyclicEvalHop (cfgFn lam) q.2.1 C inCts)
              (decWithKey q.2.2.2)
          exact hexp_le.trans (hAd lam μ' 2 (C₁'.size + (C₂.size + 0))
            hμ'_bnd h2_bnd htot_bnd (fun _ _ => prog))
    · -- Polynomial efficiency of `schCyclic`:
      refine ⟨C_base, d_pol, fun lam hlam1 => ?_⟩
      have hb := hC_base lam hlam1
      have hkg_u : schCyclic.keygenTime lam ≤ baseUnit lam := by
        have h7 : 7 * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤
            (3 * (bootDepth (aFn lam) + 1) + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        dsimp [schCyclic, mkCyclicFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn] at h7 ⊢
        omega
      have henc_u : schCyclic.encTime lam ≤ baseUnit lam := by
        dsimp [schCyclic, mkCyclicFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      have hge_u : schCyclic.gateEvalTime lam ≤ baseUnit lam := by
        have h8 : 8 * 2 ^ (aFn lam) * MFn lam ≤
            (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _
              (show 8 ≤ (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 by omega))
        have h8b : (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam ≤ baseUnit lam := by
          dsimp [baseUnit]; omega
        exact h8.trans h8b
      have hct_u : schCyclic.ctEvalBitLen lam ≤ baseUnit lam := by
        dsimp [schCyclic, mkCyclicFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      have hdf_u : schCyclic.decFreshTime lam ≤ baseUnit lam := by
        dsimp [schCyclic, mkCyclicFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      have hdec_u : schCyclic.decTime lam ≤ baseUnit lam := by
        dsimp [schCyclic, mkCyclicFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      exact ⟨hct_u.trans hb, hkg_u.trans hb, henc_u.trans hb, hdf_u.trans hb, hdec_u.trans hb, hge_u.trans hb⟩
    · -- IND-CPA security of `schCyclic`:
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
        else ((C_prod * lam ^ d_tot : ℕ) : ℝ) *
          (2 : ℝ) ^ (-min η η₀ * ((aFn lam : ℝ) ^ 3))
      refine ⟨advFn, hneg_master C_prod d_tot lam₁ (min η η₀) (lt_min hη hη₀), ?_⟩
      intro lam D hAdmD hDT
      by_cases hlt : lam < max 2 lam₁
      · dsimp [advFn]; rw [if_pos hlt]; exact adv_le_one_sec _ _ D
      · dsimp [advFn]; rw [if_neg hlt]
        have hge := Nat.le_of_not_lt hlt
        have hlam1 : 1 ≤ lam := by omega
        have hlt_thr : lam_thr ≤ lam :=
          (le_max_right 2 lam_thr).trans ((le_max_right 2 lam₁).trans hge)
        obtain ⟨ha_max, h2a_max⟩ := hthr lam hlt_thr
        have ha16 : 16 ≤ aFn lam := (le_max_left 16 _).trans ha_max
        have ha0_le : a₀ ≤ aFn lam := ((le_max_left a₀ n_min).trans (le_max_right 16 _)).trans ha_max
        have hnmin_2a : n_min ≤ 2 ^ (aFn lam) :=
          ((le_max_right a₀ n_min).trans (le_max_right 16 _)).trans h2a_max
        have hn_le_n0 : 2 ^ (aFn lam) ≤ n₀Fn lam := by
          dsimp [n₀Fn]
          have : 1 ≤ 2 ^ (aFn lam) := Nat.one_le_pow _ 2 (by decide)
          nlinarith
        obtain ⟨hd_p, _, _, hv3, _⟩ := hcfg_props (aFn lam) (n₀Fn lam) (ha8 lam) le_rfl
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
            refine hAc.trans ((hCircB (aFn lam) (n₀Fn lam) hnmin_2a hd_p.1 hd_p.2.1 hd_p.2.2
              hv3.1 hv3.2.1 hv3.2.2 D_circ hAdm_circ).trans ?_)
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
            have : (D_circ.time : ℝ) ≤ ((D.time + indCpaSimOverhead (cfgFn lam) 2 : ℕ) : ℝ) := by
              exact_mod_cast hTc
            linarith
          · exact Or.inr hdlpn
        have hbnd := fhe_dichotomy_bound (hn₀_pos lam) hη hη₀ ha16 ha0_le hn_le_n0 hrpow hd_p.2.1
          (fun N hN => hLpnB (n₀Fn lam) N (hn₀_pos lam) hN) hdich_fhe
        refine hbnd.trans ?_
        have hb_unit := hC_base lam hlam1
        have hov_le : indCpaSimOverhead (cfgFn lam) 2 ≤ 14 * C_base * lam ^ d_pol := by
          unfold indCpaSimOverhead
          have h1 : 13 * (2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) +
              ((2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3) ≤
              14 * baseUnit lam := by
            dsimp [baseUnit]; omega
          calc
            (3 * 2 + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 +
                (2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3
              = 13 * (2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2) +
                ((2 ^ (aFn lam)) ^ 4 + 4 * (n₀Fn lam + 2 ^ (aFn lam) + 1) ^ 3) := by ring
            _ ≤ 14 * baseUnit lam := h1
            _ ≤ 14 * (C_base * lam ^ d_pol) := Nat.mul_le_mul_left 14 hb_unit
            _ = 14 * C_base * lam ^ d_pol := by ring
        have hP_le : 4 + 16 * (2 ^ (aFn lam) + 1) ≤ C_P * lam ^ d_pol := by
          have h2a_le : 2 ^ (aFn lam) ≤ C_base * lam ^ d_pol :=
            (show 2 ^ (aFn lam) ≤ baseUnit lam by dsimp [baseUnit]; omega).trans hb_unit
          have h1pos : 1 ≤ lam ^ d_pol := Nat.one_le_pow d_pol lam hlam1
          have hCpos : 1 ≤ C_base * lam ^ d_pol := Nat.mul_pos hC_base1 h1pos
          calc
            4 + 16 * (2 ^ (aFn lam) + 1)
              ≤ 4 * lam ^ d_pol + 32 * (C_base * lam ^ d_pol) := by omega
            _ = C_P * lam ^ d_pol := by dsimp [C_P]; ring
        have hT_le : D.time + indCpaSimOverhead (cfgFn lam) 2 + 1 ≤
            C_T * lam ^ (dAdv + d_pol) := by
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
            (4 + 16 * (2 ^ (aFn lam) + 1)) *
              (D.time + indCpaSimOverhead (cfgFn lam) 2 + 1) ≤
            C_prod * lam ^ d_tot := by
          calc
            _ ≤ (C_P * lam ^ d_pol) * (C_T * lam ^ (dAdv + d_pol)) :=
                Nat.mul_le_mul hP_le hT_le
            _ = C_prod * lam ^ (d_pol + (dAdv + d_pol)) := by
                dsimp [C_prod]; rw [pow_add]; ring
            _ ≤ C_prod * lam ^ d_tot :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlam1 (by dsimp [d_tot]; omega))
        have hprod_r :
            (4 + 16 * ((2 ^ (aFn lam) + 1 : ℕ) : ℝ)) *
              (((D.time + indCpaSimOverhead (cfgFn lam) 2 : ℕ) : ℝ) + 1) ≤
            ((C_prod * lam ^ d_tot : ℕ) : ℝ) := by
          exact_mod_cast hprod_nat
        have hcast_cube : ((aFn lam ^ 3 : ℕ) : ℝ) = (aFn lam : ℝ) ^ 3 := by push_cast; rfl
        rw [hcast_cube]
        exact mul_le_mul_of_nonneg_right hprod_r (Real.rpow_nonneg (by norm_num) _)
    · -- `|ct_eval| = λ^{o(1)}` for `schCyclic`:
      exact hct_subpoly
  · -- ========================================================================
    -- Branch (3): Unleveled Bootstrapped FHE (`SchemeBoot` under Assumptions 3.4 & 6.6(2))
    -- ========================================================================
    intro hLPN hCirc2
    -- First prove adaptive `t`-hop universal correctness for `SchemeBoot`:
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
      refine ⟨errAd, hneg_master C_ad dSum lam_bu 1 (by norm_num), ?_⟩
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
        obtain ⟨_, hhm, hLs, _, _⟩ := hcfg_props (aFn lam) (n₀Fn lam) (ha8 lam) le_rfl
        have hp_le_mid : ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum ≤ 3 / 16 := by
          rw [hhm, hLs]
          linarith [ermRate_calib_lt (ha8 lam)]
        have hun := ((thm_univ_closure (hn₀_pos lam) (specFn lam)
          (by norm_num : (0 : ℝ) < 3 / 100) (fresh_margin_three_hundredths (ha8 lam))
          (by norm_num) (by norm_num) (sFn lam) hs_pos hs_k hs_fl hκ1).2.2.2.2
          (ha1 lam) hp_le_mid).2 strategy
        refine hun.trans ?_
        have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
          Real.rpow_nonneg (by norm_num) _
        have hκ_pow : (2 : ℝ) ^ (-(κFn lam : ℝ)) ≤ (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hκ_ge)
        have hbk_tail :
            (((2 ^ (aFn lam) * 2 ^ (aFn lam) : ℕ) : ℝ)) *
              Real.exp (-2 * ((3 / 16 : ℝ) - ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) ^ 2 *
                ((2 ^ (aFn lam) : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-((aFn lam : ℝ) ^ 3)) := by
          rw [hhm, hLs]
          exact bootKey_tail_le_cube ha65
        let n := 2 ^ (aFn lam)
        let K := C_M * lam ^ d_M
        have hK1 : 1 ≤ K := Nat.mul_pos hCM1 (Nat.one_le_pow d_M lam hlam1)
        have hbd_K : bootDepth (aFn lam) ≤ K := (bootDepth_le_pow (ha8 lam)).trans hn_K
        have hdec_K : maxDecCircuitSize (aFn lam) (ha1 lam) ≤ 90 * K ^ 2 := by
          calc
            maxDecCircuitSize (aFn lam) (ha1 lam)
              ≤ 90 * (n * n) := maxDecCircuitSize_le (aFn lam) (ha1 lam)
            _ ≤ 90 * (K * K) := Nat.mul_le_mul_left 90 (Nat.mul_le_mul hn_K hn_K)
            _ = 90 * K ^ 2 := by ring
        have hpref_nat :
            (3 * (bootDepth (aFn lam) + 1) + 1) + 1 + 6 * μ +
              (3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot + μ * bootDepth (aFn lam)) ≤
            C_ad * lam ^ dSum := by
          have h1d : 1 ≤ lam ^ (dIn + dHops + dSize) := Nat.one_le_pow _ lam hlam1
          have hμ_d : μ ≤ lam ^ (dIn + dHops + dSize) :=
            hμ.trans (Nat.pow_le_pow_right hlam1 (by omega))
          have hC_d : C_tot ≤ lam ^ (dIn + dHops + dSize) :=
            hC.trans (Nat.pow_le_pow_right hlam1 (by omega))
          have hK_K2 : K ≤ K ^ 2 := by nlinarith
          have h1_K2 : 1 ≤ K ^ 2 := by nlinarith
          have hstep1 : 3 * (bootDepth (aFn lam) + 1) + 2 ≤ 8 * K ^ 2 * lam ^ (dIn + dHops + dSize) := by
            have : 3 * (bootDepth (aFn lam) + 1) + 2 ≤ 8 * K ^ 2 := by omega
            calc 3 * (bootDepth (aFn lam) + 1) + 2 ≤ (8 * K ^ 2) * 1 := by omega
              _ ≤ (8 * K ^ 2) * lam ^ (dIn + dHops + dSize) :=
                Nat.mul_le_mul_left (8 * K ^ 2) h1d
          have hstep2 : 6 * μ ≤ 6 * K ^ 2 * lam ^ (dIn + dHops + dSize) := by
            calc 6 * μ = 6 * 1 * μ := by ring
              _ ≤ 6 * K ^ 2 * lam ^ (dIn + dHops + dSize) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 6 h1_K2) hμ_d
          have hstep3 : 3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot ≤
              273 * K ^ 2 * lam ^ (dIn + dHops + dSize) := by
            have : 3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) ≤ 273 * K ^ 2 := by omega
            exact Nat.mul_le_mul this hC_d
          have hstep4 : μ * bootDepth (aFn lam) ≤ K ^ 2 * lam ^ (dIn + dHops + dSize) := by
            calc μ * bootDepth (aFn lam) = bootDepth (aFn lam) * μ := mul_comm _ _
              _ ≤ K ^ 2 * lam ^ (dIn + dHops + dSize) :=
                Nat.mul_le_mul (hbd_K.trans hK_K2) hμ_d
          have hK2_eq : K ^ 2 * lam ^ (dIn + dHops + dSize) = C_M ^ 2 * lam ^ dSum := by
            dsimp [K, dSum]
            rw [Nat.mul_pow, ← pow_mul, mul_comm d_M 2, mul_assoc, ← pow_add]
            congr 2; omega
          calc
            (3 * (bootDepth (aFn lam) + 1) + 1) + 1 + 6 * μ +
                (3 * (maxDecCircuitSize (aFn lam) (ha1 lam) + 1) * C_tot + μ * bootDepth (aFn lam))
              ≤ (8 + 6 + 273 + 1) * (K ^ 2 * lam ^ (dIn + dHops + dSize)) := by
                have := Nat.add_le_add (Nat.add_le_add hstep1 hstep2) (Nat.add_le_add hstep3 hstep4)
                linarith only [this]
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
    refine ⟨⟨?_, ?_, ?_⟩, ?_, hadapt_boot⟩
    · -- Fresh & 2-hop correctness in `MultiHopFHESpec` for `schBoot` from `hpk_fresh_le` and `hadapt_boot`:
      intro dSize
      obtain ⟨errAd, herrAd, hAd⟩ := hadapt_boot (dSize + 2) 2 dSize
      refine ⟨errFreshFHE, fun lam => if lam < 3 then 1 else errAd lam,
        herrFreshFHE_neg,
        isNegligible_ite_one 3 (fun lam _ => by
          have hp := FinDist.prob_nonneg
            ((bootFHEKeyGen (hn₀_pos lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀_pos lam) pk b).bind (bootInConvert (cfgFn lam) evk))
                (fun C inCts => bootEvalHop (ha1 lam) (cfgFn lam) evk C inCts)
                (decWithKey sk.2) Fin.elim0 Fin.elim0 (.done : AdaptiveMultiHop _ 0 0 0 0))
            (fun ok => ok = false)
          exact hp.trans (hAd lam 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (fun _ _ => .done))) herrAd, ?_, ?_⟩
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
          unfold FinDist.prob
          simp only [FinDist.expect_bind, FinDist.expect_map]
        rw [hfeq]
        exact hpk_fresh_le lam b₀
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
            calc
              μ' ≤ 2 * C₁.size + 1 := hμ'le
              _ ≤ 3 * lam ^ dSize := by omega
              _ ≤ lam ^ 2 * lam ^ dSize := Nat.mul_le_mul_right _ h3
              _ = lam ^ (dSize + 2) := by rw [← pow_add, add_comm]
          have h2_bnd : 2 ≤ lam ^ 2 := by
            calc 2 ≤ 3 * 3 := by decide
              _ ≤ lam * lam := Nat.mul_le_mul (by omega) (by omega)
              _ = lam ^ 2 := (sq lam).symm
          have htot_bnd : C₁'.size + (C₂.size + 0) ≤ lam ^ dSize := by rw [hsz1]; omega
          rw [FinDist.prob_bind]
          have hpt : ∀ q : PubKey (n₀Fn lam) (2 ^ (aFn lam)) ×
              BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) ×
              FullSecKey (n₀Fn lam) (2 ^ (aFn lam)),
              (((FinDist.piFin fun i =>
                  (schBoot.enc q.1 (b i)).bind (schBoot.inConvert q.2.1)).bind fun cts =>
                (schBoot.evalHop q.2.1 C₁ cts).bind fun ct₁ =>
                  (schBoot.evalHop q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (q.2.2, ct₁, ct₂)).prob
                (fun p => schBoot.decEval p.1 p.2.1 ≠ C₁.eval b ∨
                          schBoot.decEval p.1 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b))) =
              (((FinDist.piFin fun k =>
                  (encDist (hn₀_pos lam) q.1 (b' k)).bind (bootInConvert (cfgFn lam) q.2.1)).bind fun cts' =>
                (bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C₁' cts').bind fun ct₁ =>
                  (bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (ct₁, ct₂)).prob
                (fun p => decWithKey q.2.2.2 p.1 ≠ C₁'.eval b' ∨
                          decWithKey q.2.2.2 p.2 ≠ C₂.eval (fun _ => C₁'.eval b'))) := by
            intro q
            dsimp [schBoot, mkBootFHEScheme]
            simp_rw [hboot1 (ha1 lam) (cfgFn lam) q.2.1]
            rw [← piFin_map_embedding
              (fun i => (encDist (hn₀_pos lam) q.1 (b i)).bind (bootInConvert (cfgFn lam) q.2.1)) emb,
              finDist_map_bind_sec, ← hev1 b]
            unfold FinDist.prob
            simp only [FinDist.expect_bind, FinDist.expect_map]
            rfl
          obtain ⟨prog, hprog⟩ := twoHop_prob_le_execAdaptiveMultiHop
            (CTEval := Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) C₁' C₂ b'
          have hexp_le :
              (schBoot.keygen lam).expect
                (fun q =>
                  (((FinDist.piFin fun i =>
                      (schBoot.enc q.1 (b i)).bind (schBoot.inConvert q.2.1)).bind fun cts =>
                    (schBoot.evalHop q.2.1 C₁ cts).bind fun ct₁ =>
                      (schBoot.evalHop q.2.1 C₂ (fun _ => ct₁)).map fun ct₂ => (q.2.2, ct₁, ct₂)).prob
                    (fun p => schBoot.decEval p.1 p.2.1 ≠ C₁.eval b ∨
                              schBoot.decEval p.1 p.2.2 ≠ C₂.eval (fun _ => C₁.eval b)))) ≤
              ((bootFHEKeyGen (hn₀_pos lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
                execAdaptiveMultiHop
                  (fun bit => (encDist (hn₀_pos lam) pk bit).bind (bootInConvert (cfgFn lam) evk))
                  (fun C inCts => bootEvalHop (ha1 lam) (cfgFn lam) evk C inCts)
                  (decWithKey sk.2) Fin.elim0 Fin.elim0 prog).prob (fun ok => ok = false) := by
            rw [FinDist.prob_bind]
            dsimp [schBoot, mkBootFHEScheme] at hpt ⊢
            refine FinDist.expect_mono _ fun q => ?_
            rw [hpt q]
            exact hprog
              (fun bit => (encDist (hn₀_pos lam) q.1 bit).bind (bootInConvert (cfgFn lam) q.2.1))
              (fun {arity L} C inCts => bootEvalHop (ha1 lam) (cfgFn lam) q.2.1 C inCts)
              (decWithKey q.2.2.2)
          exact hexp_le.trans (hAd lam μ' 2 (C₁'.size + (C₂.size + 0))
            hμ'_bnd h2_bnd htot_bnd (fun _ _ => prog))
    · -- Polynomial efficiency of `schBoot`:
      refine ⟨C_base, d_pol, fun lam hlam1 => ?_⟩
      have hb := hC_base lam hlam1
      have hkg_u : schBoot.keygenTime lam ≤ baseUnit lam := by
        have hkg : (3 * (bootDepth (aFn lam) + 1) + 1) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 ≤
            (3 * (bootDepth (aFn lam) + 1) + 7) * 2 ^ (aFn lam) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        dsimp [schBoot, mkBootFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn] at hkg ⊢
        omega
      have henc_u : schBoot.encTime lam ≤ baseUnit lam := by
        dsimp [schBoot, mkBootFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      have hge_u : schBoot.gateEvalTime lam ≤ baseUnit lam := by
        have hge : (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 6 * 2 ^ (aFn lam) * MFn lam ≤
            (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 8 * 2 ^ (aFn lam) * MFn lam :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by decide)))
        dsimp [schBoot, mkBootFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn] at hge ⊢
        omega
      have hct_u : schBoot.ctEvalBitLen lam ≤ baseUnit lam := by
        dsimp [schBoot, mkBootFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      have hdf_u : schBoot.decFreshTime lam ≤ baseUnit lam := by
        dsimp [schBoot, mkBootFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      have hdec_u : schBoot.decTime lam ≤ baseUnit lam := by
        dsimp [schBoot, mkBootFHEScheme, baseUnit, MFn, cfgMaxVars, n₀Fn]; omega
      exact ⟨hct_u.trans hb, hkg_u.trans hb, henc_u.trans hb, hdf_u.trans hb, hdec_u.trans hb, hge_u.trans hb⟩
    · -- IND-CPA security of `schBoot`:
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
        else ((C_prod * lam ^ d_tot : ℕ) : ℝ) *
          (2 : ℝ) ^ (-min η η₀ * ((aFn lam : ℝ) ^ 3))
      refine ⟨advFn, hneg_master C_prod d_tot lam₁ (min η η₀) (lt_min hη hη₀), ?_⟩
      intro lam D hAdmD hDT
      by_cases hlt : lam < max 2 lam₁
      · dsimp [advFn]; rw [if_pos hlt]; exact adv_le_one_sec _ _ D
      · dsimp [advFn]; rw [if_neg hlt]
        have hge := Nat.le_of_not_lt hlt
        have hlam1 : 1 ≤ lam := by omega
        have hlt_thr : lam_thr ≤ lam :=
          (le_max_right 2 lam_thr).trans ((le_max_right 2 lam₁).trans hge)
        obtain ⟨ha_max, h2a_max⟩ := hthr lam hlt_thr
        have ha16 : 16 ≤ aFn lam := (le_max_left 16 _).trans ha_max
        have ha0_le : a₀ ≤ aFn lam := ((le_max_left a₀ n_min).trans (le_max_right 16 _)).trans ha_max
        have hnmin_2a : n_min ≤ 2 ^ (aFn lam) :=
          ((le_max_right a₀ n_min).trans (le_max_right 16 _)).trans h2a_max
        have hn_le_n0 : 2 ^ (aFn lam) ≤ n₀Fn lam := by
          dsimp [n₀Fn]
          have : 1 ≤ 2 ^ (aFn lam) := Nat.one_le_pow _ 2 (by decide)
          nlinarith
        obtain ⟨hd_p, _, _, hv3, _⟩ := hcfg_props (aFn lam) (n₀Fn lam) (ha8 lam) le_rfl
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
            refine hAc.trans ((hCircB (aFn lam) (n₀Fn lam) hnmin_2a hd_p.1 hd_p.2.1 hd_p.2.2
              hv3.1 hv3.2.1 hv3.2.2 D_circ hAdm_circ).trans ?_)
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
            have : (D_circ.time : ℝ) ≤ ((D.time + indCpaSimOverhead (cfgFn lam) Lb1 : ℕ) : ℝ) := by
              exact_mod_cast hTc
            linarith
          · exact Or.inr hdlpn
        have hbnd := fhe_dichotomy_bound (hn₀_pos lam) hη hη₀ ha16 ha0_le hn_le_n0 hrpow hd_p.2.1
          (fun N hN => hLpnB (n₀Fn lam) N (hn₀_pos lam) hN) hdich_fhe
        refine hbnd.trans ?_
        have hb_unit := hC_base lam hlam1
        have hov_le : indCpaSimOverhead (cfgFn lam) Lb1 ≤ C_base * lam ^ d_pol := by
          have : indCpaSimOverhead (cfgFn lam) Lb1 ≤ baseUnit lam := by
            unfold indCpaSimOverhead
            dsimp [baseUnit, MFn, n₀Fn, Lb1]; omega
          exact this.trans hb_unit
        have hP_le : 4 + 16 * (2 ^ (aFn lam) + 1) ≤ C_P * lam ^ d_pol := by
          have h2a_le : 2 ^ (aFn lam) ≤ C_base * lam ^ d_pol :=
            (show 2 ^ (aFn lam) ≤ baseUnit lam by dsimp [baseUnit]; omega).trans hb_unit
          have h1pos : 1 ≤ lam ^ d_pol := Nat.one_le_pow d_pol lam hlam1
          have hCpos : 1 ≤ C_base * lam ^ d_pol := Nat.mul_pos hC_base1 h1pos
          calc
            4 + 16 * (2 ^ (aFn lam) + 1)
              ≤ 4 * lam ^ d_pol + 32 * (C_base * lam ^ d_pol) := by omega
            _ = C_P * lam ^ d_pol := by dsimp [C_P]; ring
        have hT_le : D.time + indCpaSimOverhead (cfgFn lam) Lb1 + 1 ≤
            C_T * lam ^ (dAdv + d_pol) := by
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
            (4 + 16 * (2 ^ (aFn lam) + 1)) *
              (D.time + indCpaSimOverhead (cfgFn lam) Lb1 + 1) ≤
            C_prod * lam ^ d_tot := by
          calc
            _ ≤ (C_P * lam ^ d_pol) * (C_T * lam ^ (dAdv + d_pol)) :=
                Nat.mul_le_mul hP_le hT_le
            _ = C_prod * lam ^ (d_pol + (dAdv + d_pol)) := by
                dsimp [C_prod]; rw [pow_add]; ring
            _ ≤ C_prod * lam ^ d_tot :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlam1 (by dsimp [d_tot]; omega))
        have hprod_r :
            (4 + 16 * ((2 ^ (aFn lam) + 1 : ℕ) : ℝ)) *
              (((D.time + indCpaSimOverhead (cfgFn lam) Lb1 : ℕ) : ℝ) + 1) ≤
            ((C_prod * lam ^ d_tot : ℕ) : ℝ) := by
          exact_mod_cast hprod_nat
        have hcast_cube : ((aFn lam ^ 3 : ℕ) : ℝ) = (aFn lam : ℝ) ^ 3 := by push_cast; rfl
        rw [hcast_cube]
        exact mul_le_mul_of_nonneg_right hprod_r (Real.rpow_nonneg (by norm_num) _)
    · -- `|ct_eval| = λ^{o(1)}` for `schBoot`:
      exact hct_subpoly

/-! ### Instantiations: Corollary 7.6(b)(i), Corollary 7.6(b)(ii), Corollary 7.6, and Informal Theorems 3–4 -/

/-- Parameter `a(λ) = max(8, ⌈c₁ √(log₂ λ)⌉)` of Corollary 7.6(b)(i) (`security.tex`). -/
def aPartB1 (c₁ : ℝ) (lam : ℕ) : ℕ :=
  max 8 (if lam < 4 then 0 else Nat.ceil (c₁ * Real.sqrt (Real.logb 2 (lam : ℝ))))

/-- Parameter `n₀(λ) = (2^{a(λ)})² = n²` of Corollary 7.6(b)(i) (`security.tex`). -/
def n₀PartB1 (c₁ : ℝ) (lam : ℕ) : ℕ :=
  (2 ^ (aPartB1 c₁ lam)) ^ 2

lemma haPartB1_ge8 (c₁ : ℝ) (lam : ℕ) : 8 ≤ aPartB1 c₁ lam := le_max_left 8 _
lemma haPartB1_pos (c₁ : ℝ) (lam : ℕ) : 1 ≤ aPartB1 c₁ lam :=
  Nat.le_trans (by decide) (haPartB1_ge8 c₁ lam)
lemma hn₀PartB1_pos (c₁ : ℝ) (lam : ℕ) : 1 ≤ n₀PartB1 c₁ lam :=
  Nat.one_le_pow 2 _ (Nat.one_le_pow _ 2 (by decide))

set_option maxHeartbeats 1600000 in
/-- Growth and closure for the parameter schedule in Corollary 7.6(b)(1). -/
theorem partB1_reuse_parameters {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let aFn := aPartB1 c₁
    let n₀Fn := n₀PartB1 c₁
    (∃ l₀ : ℕ, ∀ lam ≥ l₀, c₁ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ)) ∧
    ∃ lam_u : ℕ, ReuseParameters aFn binCorCfgFamily
      (fun lam => kMajCalib (aFn lam))
      (fun lam => kNandCalib (aFn lam))
      (fun lam => binCorSpec (n₀ := n₀Fn lam) (haPartB1_ge8 c₁ lam))
      (fun lam _ => (2 ^ (aFn lam)) / (8 * aFn lam))
      (fun lam => (2 ^ (aFn lam)) / ((aFn lam) ^ 2))
      lam_u := by
  intro aFn n₀Fn
  have ha_lb4 : ∀ (lam : ℕ), 4 ≤ lam → c₁ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ) := by
    intro lam h4
    dsimp [aFn, aPartB1]
    rw [if_neg (by omega)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 8 _)
  let m_u : ℕ := max 4 (Nat.ceil ((65537 / c₁) ^ 2) + 1)
  let lam_u : ℕ := 2 ^ m_u
  refine ⟨⟨4, ha_lb4⟩, lam_u, ?_⟩
  unfold ReuseParameters
  intro lam hlu
  have h4 : 4 ≤ lam :=
    Nat.le_trans (by decide : 4 ≤ 2 ^ 4)
      ((Nat.pow_le_pow_right (by decide) (le_max_left 4 _)).trans hlu)
  have hm_ℓ : (m_u : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
    refine le_logb_two_of_rpow_le ?_
    rw [Real.rpow_natCast]; exact_mod_cast hlu
  have hR2 : (65537 / c₁) ^ 2 ≤ Real.logb 2 (lam : ℝ) :=
    ((Nat.le_ceil _).trans
      (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 4 _)))).trans hm_ℓ
  have hR_sq : 65537 / c₁ ≤ Real.sqrt (Real.logb 2 (lam : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 65537 / c₁)]
    exact Real.sqrt_le_sqrt hR2
  have ha65_r : (65537 : ℝ) ≤ (aFn lam : ℝ) := by
    calc (65537 : ℝ) = c₁ * (65537 / c₁) := by field_simp [hc₁.ne']
      _ ≤ c₁ * Real.sqrt (Real.logb 2 (lam : ℝ)) := mul_le_mul_of_nonneg_left hR_sq hc₁.le
      _ ≤ (aFn lam : ℝ) := ha_lb4 lam h4
  have ha65 : 65537 ≤ aFn lam := by exact_mod_cast ha65_r
  let a := aFn lam
  let n := 2 ^ a
  let n₀ := n ^ 2
  have ha8' : 8 ≤ a := haPartB1_ge8 c₁ lam
  have hs_val := coarse_s_op_valid (n₀ := n₀) ha8'
  have hbm := bin_maxUnivTableErr_le (a := a) ha65
  have ha5 : a ^ 5 ≤ n := pow_five_le_two_pow (by omega : 32 ≤ a)
  have hκ_cube : a ^ 3 ≤ n / (a ^ 2) := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < a ^ 2)]
    calc a ^ 3 * a ^ 2 = a ^ 5 := by ring
      _ ≤ n := ha5
  have h4096_cube : (a : ℝ) ^ 3 ≤ (n : ℝ) / (4096 * (a : ℝ)) := by
    have hnat : a ^ 3 * (4096 * a) ≤ n := by
      calc a ^ 3 * (4096 * a) ≤ a ^ 3 * (a * a) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right a (by omega))
        _ = a ^ 5 := by ring
        _ ≤ n := ha5
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4096 * (a : ℝ))]
    have : ((a ^ 3 * (4096 * a) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    exact (le_of_eq (by push_cast; ring)).trans this
  have hs25_ge : (a : ℝ) ^ 3 ≤ (((n / (8 * a) : ℕ) : ℝ) / 25) := by
    have hs1 : 1 ≤ n / (8 * a) := hs_val.1 .ref
    have hmod : n % (8 * a) < 8 * a := Nat.mod_lt n (by omega)
    have hn16 : n ≤ 16 * a * (n / (8 * a)) := by
      have h8 : 8 * a ≤ (8 * a) * (n / (8 * a)) := by
        calc 8 * a = (8 * a) * 1 := (mul_one _).symm
          _ ≤ (8 * a) * (n / (8 * a)) := Nat.mul_le_mul_left _ hs1
      calc n = (8 * a) * (n / (8 * a)) + n % (8 * a) := (Nat.div_add_mod n (8 * a)).symm
        _ ≤ (8 * a) * (n / (8 * a)) + (8 * a) * (n / (8 * a)) :=
          Nat.add_le_add_left ((le_of_lt hmod).trans h8) _
        _ = 16 * a * (n / (8 * a)) := by ring
    have hn16r : (n : ℝ) ≤ 16 * (a : ℝ) * ((n / (8 * a) : ℕ) : ℝ) := by
      have : (n : ℝ) ≤ ((16 * a * (n / (8 * a)) : ℕ) : ℝ) := by exact_mod_cast hn16
      exact this.trans_eq (by push_cast; ring)
    have h400 : (n : ℝ) / (400 * (a : ℝ)) ≤ ((n / (8 * a) : ℕ) : ℝ) / 25 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 400 * (a : ℝ)) (by norm_num)]
      nlinarith
    have h4096_400 : (n : ℝ) / (4096 * (a : ℝ)) ≤ (n : ℝ) / (400 * (a : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    exact (h4096_cube.trans h4096_400).trans h400
  have hhm : (binCorCfgFamily a n₀).h_mask = prmHMask a := by
    rw [binCorCfgFamily_of_ge_eight ha8']; rfl
  have hLs : (binCorCfgFamily a n₀).L_sum = prmLSum a := by
    rw [binCorCfgFamily_of_ge_eight ha8']; rfl
  refine ⟨ha65, hs_val.1, hs_val.2.1, hs_val.2.2.2, hbm.1, ?_, ?_, ?_, ?_⟩
  · have : ((a ^ 3 : ℕ) : ℝ) ≤ ((n / (a ^ 2) : ℕ) : ℝ) := by exact_mod_cast hκ_cube
    exact (le_of_eq (by push_cast; rfl)).trans this
  · rw [hhm, hLs]
    exact (coarse_maxGateLookupErr_le ha8').trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hs25_ge))
  · rw [hhm, hLs]
    have h800 : (a : ℝ) ^ 3 ≤ (n : ℝ) / (800 * (a : ℝ)) :=
      h4096_cube.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith))
    exact hbm.2.1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h800))
  · rw [hhm, hLs]
    have hexp_cmp :
        Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * (n : ℝ)) ≤
          Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; nlinarith)
    have hlhs_le :
        (2 : ℝ) ^ (((n / (a ^ 2) : ℕ) : ℝ)) *
          (2 * (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * (n : ℝ))) +
           2 * gateLookupErr n (fun _ => n / (8 * a))
             (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref) ≤
        (2 : ℝ) ^ (((n / (a ^ 2) : ℕ) : ℝ)) *
          (2 * (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                Real.exp (-2 * (1 / 64 : ℝ) ^ 2 * (n : ℝ))) +
           2 * gateLookupErr n (fun _ => n / (8 * a))
             (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      exact add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp_cmp) (by norm_num))
        le_rfl
    exact (hlhs_le.trans hbm.2.2).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h4096_cube))
        (by norm_num))

set_option maxHeartbeats 1600000 in
/-- **Corollary 7.6(b)(i) (`cor_fhe_cpa_part_b1`, `security.tex`, `cor:fhe-cpa`(b)(i)):**
Under binary index encoding with `a = max(8, ⌈c₁ √(log₂ λ)⌉)` (`c₁ > 0`), `n₀ = n²`, and
`κ = ⌊n / log₂² n⌋`:
- Under Assumptions 3.4 & 4.2, `SchemeLevel` satisfies Definition 3.5 (`LeveledHESpec`),
  `SchemeLHE` satisfies `LinearLeveledHESpec` on depth-`L` `𝔽₂`-linear circuits, `|sk| = poly(λ)`
  independent of `L`, fixed evaluation keys satisfy reused-key adaptive universal closure, and
  evaluated ciphertexts have `2n = 2^{Θ(√(log₂ λ))} = λ^{o(1)}` bits;
- If Assumption 6.6(1) (`CircPRMAssumption1`) also holds, `SchemeFHE` satisfies `MultiHopFHESpec`
  and adaptive multi-hop correctness across any polynomial evaluation chain;
- If Assumption 6.6(2) (`CircPRMAssumption2`) also holds, `SchemeBoot` satisfies `MultiHopFHESpec`
  and adaptive multi-hop correctness across any polynomial evaluation chain. -/
theorem cor_fhe_cpa_part_b1 (𝓜 : CompModel) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let aFn := aPartB1 c₁
    let n₀Fn := n₀PartB1 c₁
    let cfgFn (lam : ℕ) := binCorCfgFamily (aFn lam) (n₀Fn lam)
    let schLevel := mkLeveledHEScheme aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
    let schLin := mkLinearLeveledHEScheme aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
    let schCyclic := mkCyclicFHEScheme aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
    let schBoot := mkBootFHEScheme aFn n₀Fn (haPartB1_pos c₁) (hn₀PartB1_pos c₁) cfgFn
    let sFn (lam : ℕ) : TableOp → ℕ := fun _ => (2 ^ (aFn lam)) / (8 * aFn lam)
    let κFn (lam : ℕ) : ℕ := (2 ^ (aFn lam)) / ((aFn lam) ^ 2)
    let specFn (lam : ℕ) := binCorSpec (n₀ := n₀Fn lam) (haPartB1_ge8 c₁ lam)
    -- Two-sided `2^{Θ(√(log₂ λ))} = λ^{o(1)}` ciphertext bit-length bound:
    ((∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
      (2 : ℝ) ^ (c₁ * Real.sqrt (Real.logb 2 (lam : ℝ))) ≤ (schLevel.ctEvalBitLen lam L : ℝ) ∧
      (schLevel.ctEvalBitLen lam L : ℝ) ≤
        (2 : ℝ) ^ ((c₁ + 10) * Real.sqrt (Real.logb 2 (lam : ℝ)))) ∧
     (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
      (schLevel.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε)) ∧
    -- Leveled schemes (`SchemeLevel`, `SchemeLHE`, `|sk|`, reused-key universal closure):
    (SubexpLowNoiseLPNAssumption 𝓜 → QuasiPolyPRMLPNAssumption 𝓜 →
      LeveledHESpec schLevel 𝓜 ∧
      LinearLeveledHESpec schLin 𝓜 ∧
      (∃ C_sk d_sk : ℕ, ∀ lam : ℕ, 1 ≤ lam →
        n₀Fn lam * 2 ^ (aFn lam) + (2 ^ (aFn lam)) ^ 2 ≤ C_sk * lam ^ d_sk) ∧
      (∀ dL dS : ℕ, ∃ errKey errReuse : ℕ → ℝ,
        IsNegligible errKey ∧ IsNegligible errReuse ∧
        ∀ (lam L : ℕ), L ≤ lam ^ dL →
          let n : ℕ := 2 ^ (aFn lam)
          let n₀ : ℕ := n₀Fn lam
          let cfg := cfgFn lam
          let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
          let p := ermRate cfg.h_mask cfg.L_sum
          let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                          Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * (n : ℝ))
          let errRef := gateLookupErr n (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref
          let eps_in := (2 : ℝ) ^ (κFn lam : ℝ) * (2 * errFresh + 2 * errRef)
          let epsOp := univTableErr n T_ev (κFn lam) (specFn lam).N_op (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ)
          (leveledKeyGen (hn₀PartB1_pos c₁ lam) cfg L).prob
            (fun q => ¬ LeveledKeyGood (hn₀PartB1_pos c₁ lam) cfg (3 / 16 : ℝ) (15 / 64 : ℝ)
              eps_in (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤ errKey lam ∧
          ∀ q, LeveledKeyGood (hn₀PartB1_pos c₁ lam) cfg (3 / 16 : ℝ) (15 / 64 : ℝ)
              eps_in (epsOp .ref) (epsOp .xor) (epsOp .nand) q →
            ∀ {μ : ℕ} (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
              ∀ (b : Fin μ → F2),
                ((FinDist.piFin fun i => encDist (hn₀PartB1_pos c₁ lam) q.1 (b i)).bind fun cts =>
                  leveledEval cfg q.2.1 C cts).prob
                    (fun ct_C => decWithKey q.2.2.2 ct_C ≠ C.eval b) ≤ errReuse lam)) ∧
    -- `SchemeFHE` under Assumptions 3.4 & 6.6(1):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 binCorCfgFamily 𝓜 →
      MultiHopFHESpec schCyclic 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (schCyclic.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
              CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
              AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
            ((cyclicFHEKeyGen (hn₀PartB1_pos c₁ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB1_pos c₁ lam) pk b).bind (evalRef (cfgFn lam) evk.K_in))
                (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) ∧
    -- `SchemeBoot` under Assumptions 3.4 & 6.6(2):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 binCorCfgFamily 𝓜 →
      MultiHopFHESpec schBoot 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (schBoot.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
              BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
              AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
            ((bootFHEKeyGen (hn₀PartB1_pos c₁ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB1_pos c₁ lam) pk b).bind (bootInConvert (cfgFn lam) evk))
                (fun C inCts => bootEvalHop (haPartB1_pos c₁ lam) (cfgFn lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) := by
  dsimp only
  let aFn := aPartB1 c₁
  let n₀Fn := n₀PartB1 c₁
  -- Upper & lower asymptotic bounds on `aPartB1 c₁ lam`:
  have ha_lb4 : ∀ (lam : ℕ), 4 ≤ lam → c₁ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ) := by
    intro lam h4
    dsimp [aFn, aPartB1]
    rw [if_neg (by omega)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 8 _)
  have ha_ub64 : ∀ (lam : ℕ), 2 ^ 64 ≤ lam →
      (aFn lam : ℝ) ≤ (c₁ + 1) * Real.sqrt (Real.logb 2 (lam : ℝ)) ∧
      8 ≤ Real.sqrt (Real.logb 2 (lam : ℝ)) := by
    intro lam h64
    let ℓ := Real.logb 2 (lam : ℝ)
    have hℓ64 : (64 : ℝ) ≤ ℓ := by
      refine le_logb_two_of_rpow_le ?_
      have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
      exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ (((2 ^ 64 : ℕ) : ℝ))) this
    have hsq8 : (8 : ℝ) ≤ Real.sqrt ℓ := by
      have : (8 : ℝ) = Real.sqrt 64 := by
        rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt hℓ64
    refine ⟨?_, hsq8⟩
    dsimp [aFn, aPartB1]
    have hnot4 : ¬ lam < 4 := by
      have : 4 ≤ 2 ^ 64 := by decide
      omega
    rw [if_neg hnot4]
    push_cast
    refine max_le (by nlinarith) ?_
    have := Nat.ceil_lt_add_one (show 0 ≤ c₁ * Real.sqrt ℓ by positivity)
    linarith
  -- Two-sided `2^{Θ(√(log₂ λ))}` and sub-polynomial `λ^{o(1)}` ciphertext bounds:
  have hct_2sided : ∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ _L : ℕ,
      (2 : ℝ) ^ (c₁ * Real.sqrt (Real.logb 2 (lam : ℝ))) ≤ ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ∧
      ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((c₁ + 10) * Real.sqrt (Real.logb 2 (lam : ℝ))) := by
    intro lam h64 _L
    have h4 : 4 ≤ lam := Nat.le_trans (by decide : 4 ≤ 2 ^ 64) h64
    have hlb := ha_lb4 lam h4
    obtain ⟨hub, hsq8⟩ := ha_ub64 lam h64
    have hrew : ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) = (2 : ℝ) ^ ((aFn lam : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
      push_cast; ring
    rw [hrew]
    exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlb]),
           Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hub, hsq8])⟩
  have hct_subpoly : ∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ≤ (lam : ℝ) ^ ε := by
    intro ε hε
    let R := (c₁ + 10) / ε
    let mR := max 64 (Nat.ceil (R ^ 2) + 1)
    refine ⟨2 ^ mR, fun lam hlam => ?_⟩
    have h64 : 2 ^ 64 ≤ lam :=
      (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2 ^ 64) h64)
    let ℓ := Real.logb 2 (lam : ℝ)
    have hm_ℓ : (mR : ℝ) ≤ ℓ := by
      refine le_logb_two_of_rpow_le ?_
      rw [Real.rpow_natCast]; exact_mod_cast hlam
    have hR2 : R ^ 2 ≤ ℓ :=
      ((Nat.le_ceil (R ^ 2)).trans
        (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 64 _)))).trans hm_ℓ
    have hR_sq : R ≤ Real.sqrt ℓ := by
      rw [← Real.sqrt_sq (by dsimp [R]; positivity : (0 : ℝ) ≤ R)]
      exact Real.sqrt_le_sqrt hR2
    have hℓ_nn : 0 ≤ ℓ := by
      have : (64 : ℝ) ≤ (mR : ℝ) := by exact_mod_cast (le_max_left 64 _)
      linarith
    have hexp_le : (c₁ + 10) * Real.sqrt ℓ ≤ ℓ * ε := by
      have hsq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ_nn
      have h1 : c₁ + 10 ≤ ε * Real.sqrt ℓ := by
        have := mul_le_mul_of_nonneg_left hR_sq hε.le
        dsimp [R] at this
        rwa [mul_div_cancel₀ _ hε.ne'] at this
      calc
        (c₁ + 10) * Real.sqrt ℓ ≤ (ε * Real.sqrt ℓ) * Real.sqrt ℓ :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt ℓ * Real.sqrt ℓ) * ε := by ring
        _ = ℓ * ε := by rw [hsq]
    refine (hct_2sided lam h64 0).2.trans ?_
    calc
      (2 : ℝ) ^ ((c₁ + 10) * Real.sqrt ℓ) ≤ (2 : ℝ) ^ (ℓ * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (lam : ℝ) ^ ε := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos]
  -- `hM_poly` for `binCorCfgFamily`:
  have hM_poly : ∃ (C_M d_M lam_M : ℕ), 1 ≤ C_M ∧
      ∀ lam ≥ lam_M,
        2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
        rmDim ((binCorCfgFamily (aFn lam) (n₀Fn lam)).h_mask *
               (binCorCfgFamily (aFn lam) (n₀Fn lam)).dStar)
          (cfgMaxVars (binCorCfgFamily (aFn lam) (n₀Fn lam))) ≤ C_M * lam ^ d_M := by
    let d_M : ℕ := Nat.ceil (48 * (c₁ + 1) ^ 2) + 1
    refine ⟨1, d_M, 2 ^ 64, le_rfl, fun lam h64 => ?_⟩
    have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2 ^ 64) h64)
    let a := aFn lam
    let n₀ := n₀Fn lam
    let cfg := binCorCfgFamily a n₀
    let ℓ := Real.logb 2 (lam : ℝ)
    obtain ⟨hub, hsq8⟩ := ha_ub64 lam h64
    have hℓ_nn : 0 ≤ ℓ := by
      have : (64 : ℝ) ≤ ℓ := by
        refine le_logb_two_of_rpow_le ?_
        have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
        exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ (((2 ^ 64 : ℕ) : ℝ))) this
      linarith
    have ha8' : 8 ≤ a := haPartB1_ge8 c₁ lam
    have hd_p := binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8'
    have hvb := cfgTableVars_bounds_bin (a := a) (n₀ := n₀) ha8' le_rfl
    have hmMax_ge1 : 1 ≤ cfgMaxVars cfg :=
      Nat.le_trans (Nat.one_le_pow _ 2 (by decide))
        ((show 2 ^ a ≤ n₀ + 2 ^ a + cfg.r_maj by omega).trans (le_max_left _ _))
    have hmMax_le : cfgMaxVars cfg ≤ (2 ^ a) ^ 3 :=
      max_le hvb.2.1.1 (max_le hvb.2.1.2.1 hvb.2.1.2.2)
    have hM_48 : rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ≤ 2 ^ (48 * a ^ 2) := by
      have h2m : 2 * cfgMaxVars cfg ≤ 2 ^ (4 * a) := by
        calc 2 * cfgMaxVars cfg ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_le
          _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
          _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
          ≤ (2 * cfgMaxVars cfg) ^ (cfg.h_mask * cfg.dStar) := rmDim_le_two_mul_pow _ hmMax_ge1
        _ ≤ (2 ^ (4 * a)) ^ (12 * a) :=
          (Nat.pow_le_pow_left h2m _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hd_p.2.2.2.1)
        _ = 2 ^ (48 * a ^ 2) := by rw [← pow_mul]; congr 1; ring
    have h48_pow : 2 ^ (48 * a ^ 2) ≤ 1 * lam ^ d_M := by
      rw [one_mul]
      have hexp : ((48 * a ^ 2 : ℕ) : ℝ) ≤ ℓ * (d_M : ℝ) := by
        have hsq : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ_nn
        have ha2 : (a : ℝ) ^ 2 ≤ (c₁ + 1) ^ 2 * ℓ := by
          calc (a : ℝ) ^ 2 ≤ ((c₁ + 1) * Real.sqrt ℓ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hub 2
            _ = (c₁ + 1) ^ 2 * (Real.sqrt ℓ ^ 2) := by ring
            _ = (c₁ + 1) ^ 2 * ℓ := by rw [hsq]
        have hd : 48 * (c₁ + 1) ^ 2 ≤ (d_M : ℝ) := by
          dsimp [d_M]; push_cast
          linarith [Nat.le_ceil (48 * (c₁ + 1) ^ 2)]
        push_cast
        nlinarith
      have hr : ((2 ^ (48 * a ^ 2) : ℕ) : ℝ) ≤ ((lam ^ d_M : ℕ) : ℝ) := by
        calc
          ((2 ^ (48 * a ^ 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((48 * a ^ 2 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ (ℓ * (d_M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = ((lam ^ d_M : ℕ) : ℝ) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos,
                Real.rpow_natCast]
            push_cast; rfl
      exact_mod_cast hr
    have hn_48 : 2 ^ a ≤ 2 ^ (48 * a ^ 2) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact ⟨hn_48.trans h48_pow, hM_48.trans h48_pow⟩
  obtain ⟨_, lam_u, huniv⟩ := partB1_reuse_parameters hc₁
  -- Invoke `leveraged_regime_master`:
  have hmaster := leveraged_regime_master 𝓜
    aFn (haPartB1_ge8 c₁) binCorCfgFamily
    (fun lam => kMajCalib (aFn lam))
    (fun lam => kNandCalib (aFn lam))
    (fun lam => binCorSpec (n₀ := n₀Fn lam) (haPartB1_ge8 c₁ lam))
    (fun lam _ => (2 ^ (aFn lam)) / (8 * aFn lam))
    (fun lam => (2 ^ (aFn lam)) / ((aFn lam) ^ 2))
    lam_u
    ⟨c₁, 4, hc₁, ha_lb4⟩
    hM_poly
    hct_subpoly
    (fun a n₀ ha hn₀ => by
      have hd := binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha
      have hv := cfgTableVars_bounds_bin (a := a) (n₀ := n₀) ha hn₀
      have hhm : (binCorCfgFamily a n₀).h_mask = prmHMask a := by
        rw [binCorCfgFamily_of_ge_eight ha]; rfl
      have hLs : (binCorCfgFamily a n₀).L_sum = prmLSum a := by
        rw [binCorCfgFamily_of_ge_eight ha]; rfl
      exact ⟨⟨hd.1, by omega, hd.2.2.1⟩, hhm, hLs, hv.2.1, hv.2.2⟩)
    huniv
  exact ⟨⟨hct_2sided, fun ε hε =>
    let ⟨lam₀, h₀⟩ := hct_subpoly ε hε
    ⟨lam₀, fun lam hlam _L => h₀ lam hlam⟩⟩,
    fun hL hP =>
      let ⟨h1, h2, h3, _, h5⟩ := hmaster.1 hL hP
      ⟨h1, h2, h3, h5⟩,
    hmaster.2.1,
    hmaster.2.2⟩

/-- Parameter `a(λ) = max(9, ⌈c₂ log₂ λ / log₂ log₂ λ⌉)` of Corollary 7.6(b)(ii)
(`security.tex`, `cor:fhe-cpa`(b)(ii)). -/
def aPartB2 (c₂ : ℝ) (lam : ℕ) : ℕ :=
  max 9 (if lam < 16 then 0
    else Nat.ceil (c₂ * Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ))))

/-- Parameter `n₀(λ) = (2^{a(λ)})² = n²` of Corollary 7.6(b)(ii) (`cor:fhe-cpa`(b)(ii)). -/
def n₀PartB2 (c₂ : ℝ) (lam : ℕ) : ℕ :=
  (2 ^ (aPartB2 c₂ lam)) ^ 2

lemma haPartB2_ge9 (c₂ : ℝ) (lam : ℕ) : 9 ≤ aPartB2 c₂ lam := le_max_left 9 _
lemma haPartB2_ge8 (c₂ : ℝ) (lam : ℕ) : 8 ≤ aPartB2 c₂ lam :=
  Nat.le_trans (by decide) (haPartB2_ge9 c₂ lam)
lemma haPartB2_pos (c₂ : ℝ) (lam : ℕ) : 1 ≤ aPartB2 c₂ lam :=
  Nat.le_trans (by decide) (haPartB2_ge9 c₂ lam)
lemma hn₀PartB2_pos (c₂ : ℝ) (lam : ℕ) : 1 ≤ n₀PartB2 c₂ lam :=
  Nat.one_le_pow 2 _ (Nat.one_le_pow _ 2 (by decide))

/-- The fresh contribution to the two-block entry bound, with both exponents from
Corollary 7.6(b)(ii). Here the initial dimension is `n²`. -/
def twoBFreshErr (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(208 / 10000 : ℝ) * n) + (2 : ℝ) ^ (-(44 / 10000 : ℝ) * n)

/-- The entry allowance in `UniversalClosure` with the sharper fresh tail. -/
def twoBEntryErr (a : ℕ) : ℝ :=
  let n : ℕ := 2 ^ a
  let cfg := twoBCorCfgFamily a (n ^ 2)
  let κ := Nat.floor ((2 / 1000 : ℝ) * (n : ℝ))
  let r := gateLookupErr n (fun _ => 3 * 2 ^ (a - 5)) (ermRate cfg.h_mask cfg.L_sum)
    8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref
  (2 : ℝ) ^ (κ : ℝ) * (2 * twoBFreshErr n + 2 * r)

/-- Corollary 7.6(b)(ii), quantitative correctness. The same fresh tail is used
in the encryption experiment, the transcript guarantees and the entry allowance. -/
theorem cor_fhe_cpa_part_b2_entry {a : ℕ} (ha : 9 ≤ a) (hn₀ : 1 ≤ (2 ^ a) ^ 2) :
    let n : ℕ := 2 ^ a
    let cfg := twoBCorCfgFamily a (n ^ 2)
    let spec := twoBCorSpec a (n ^ 2)
    let s : TableOp → ℕ := fun _ => 3 * 2 ^ (a - 5)
    let κ := Nat.floor ((2 / 1000 : ℝ) * (n : ℝ))
    let p := ermRate cfg.h_mask cfg.L_sum
    FreshTail hn₀ n (3 / 16) (twoBFreshErr n) ∧
    UniversalClosure hn₀ spec s κ (twoBFreshErr n) ∧
    maxUnivTableErr n 511 κ spec.N_op s p 8 4 (3 / 16) (15 / 64) ≤
      (2 : ℝ) ^ (-(14 / 1000 : ℝ) * n) ∧
    0 ≤ twoBEntryErr a ∧
    twoBEntryErr a ≤ 6 * (2 : ℝ) ^ (-(2 / 1000 : ℝ) * n) := by
  intro n cfg spec s κ p
  have hn : 512 ≤ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have hrn : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := twoB_s_op_valid (n₀ := n ^ 2) ha
  have hk : 1 ≤ κ := Nat.le_floor (by push_cast; linarith)
  have hf : FreshTail hn₀ n (3 / 16) (twoBFreshErr n) :=
    freshEncryptValid_sharp (by omega) hn₀
  have hu := twoB_maxUnivTableErr_le (n₀ := n ^ 2) ha
  have hFpos : 0 < twoBFreshErr n := by unfold twoBFreshErr; positivity
  refine ⟨hf, thm_univ_closure_of_fresh hn₀ spec (by norm_num) hFpos hf
    (by norm_num) (by norm_num) s hs.1 hs.2.1 hs.2.2 hk, hu, ?_⟩
  have hp : 0 ≤ ermRate (prmHMask a) (prmLSum a) :=
    ermRate_nonneg (by have := prmHMask_ge_ten (show 8 ≤ a by omega); omega) (prmLSum a)
  have hrate : 0 ≤ tableOpRate p 8 4 (3 / 16) (15 / 64) .ref := by
    dsimp [tableOpRate, pRefRate]
    exact add_nonneg hp (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))
  let r := gateLookupErr n s p 8 4 (3 / 16) (15 / 64) .ref
  have hr0 : 0 ≤ r := by dsimp only [r, gateLookupErr]; positivity
  have href : r ≤ (2 : ℝ) ^ (-(14 / 1000 : ℝ) * n) :=
    (gateLookupErr_le_univTableErr n 511 κ spec.N_op s p 8 4 (3 / 16) (15 / 64)
      .ref hrate (hs.2.2 .ref)).trans ((le_max_left _ _).trans hu)
  let u := (2 : ℝ) ^ (-(4 / 1000 : ℝ) * n)
  have hF : twoBFreshErr n ≤ u + u := by
    unfold twoBFreshErr u
    exact add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hr : r ≤ u :=
    href.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hk' : (κ : ℝ) ≤ 2 / 1000 * (n : ℝ) := Nat.floor_le (by positivity)
  let B := (2 : ℝ) ^ (κ : ℝ) * (2 * twoBFreshErr n + 2 * r)
  refine ⟨show 0 ≤ B by unfold B; positivity, ?_⟩
  calc
    B ≤ (2 : ℝ) ^ (κ : ℝ) * (6 * u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 6 * ((2 : ℝ) ^ (κ : ℝ) * u) := by ring
    _ ≤ _ := by
      unfold u
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)

/-- The entry estimate along the two-block schedule, in the paper's big-O notation. -/
theorem cor_fhe_cpa_part_b2_entry_bigO (c₂ : ℝ) :
    (fun lam => twoBEntryErr (aPartB2 c₂ lam)) =O[Filter.atTop]
      (fun lam => (2 : ℝ) ^ (-(2 / 1000 : ℝ) * ((2 ^ aPartB2 c₂ lam : ℕ) : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (6 : ℝ)
  refine Filter.Eventually.of_forall fun lam => ?_
  have h := (cor_fhe_cpa_part_b2_entry (haPartB2_ge9 c₂ lam) (hn₀PartB2_pos c₂ lam)).2.2.2
  rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg (by positivity)]
  exact h.2

/-- Growth bounds shared by the two-block entry and scheme estimates. -/
private lemma partB2_param_bounds {c₂ : ℝ} (hc₂ : 0 < c₂) :
    let aFn := aPartB2 c₂
    ∀ (lam : ℕ), 2 ^ 64 ≤ lam →
    let ℓ := Real.logb 2 (lam : ℝ)
    let Lℓ := Real.logb 2 ℓ
    64 ≤ ℓ ∧ 6 ≤ Lℓ ∧ 8 ≤ Real.sqrt ℓ ∧ Real.sqrt ℓ ≤ ℓ / Lℓ ∧
    c₂ * Real.sqrt ℓ ≤ (aFn lam : ℝ) ∧
    c₂ * (ℓ / Lℓ) ≤ (aFn lam : ℝ) ∧
    (aFn lam : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := by
  intro aFn lam h64
  dsimp only
  let ℓ := Real.logb 2 (lam : ℝ)
  let Lℓ := Real.logb 2 ℓ
  have hℓ64 : (64 : ℝ) ≤ ℓ := by
    refine le_logb_two_of_rpow_le ?_
    have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
    exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ (((2 ^ 64 : ℕ) : ℝ))) this
  have hLℓ6 : (6 : ℝ) ≤ Lℓ :=
    le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
  have hsq8 : (8 : ℝ) ≤ Real.sqrt ℓ := by
    have : (8 : ℝ) = Real.sqrt 64 := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; exact Real.sqrt_le_sqrt hℓ64
  have hLℓ_sq : Lℓ ≤ Real.sqrt ℓ := logb_two_le_sqrt hℓ64
  have hsq_rat : Real.sqrt ℓ ≤ ℓ / Lℓ := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < Lℓ)]
    calc
      Real.sqrt ℓ * Lℓ ≤ Real.sqrt ℓ * Real.sqrt ℓ :=
        mul_le_mul_of_nonneg_left hLℓ_sq (Real.sqrt_nonneg _)
      _ = ℓ := Real.mul_self_sqrt (by linarith)
  have hnot16 : ¬ lam < 16 := by
    have : 16 ≤ 2 ^ 64 := by decide
    omega
  have ha_rat_lb : c₂ * (ℓ / Lℓ) ≤ (aFn lam : ℝ) := by
    dsimp [aFn, aPartB2]
    rw [if_neg hnot16, ← mul_div_assoc]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 9 _)
  have ha_sq_lb : c₂ * Real.sqrt ℓ ≤ (aFn lam : ℝ) :=
    (mul_le_mul_of_nonneg_left hsq_rat hc₂.le).trans ha_rat_lb
  have ha_rat_ub : (aFn lam : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := by
    have hrat8 : (8 : ℝ) ≤ ℓ / Lℓ := by linarith
    have h80 : (80 : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := by
      calc (80 : ℝ) = 10 * 8 := by norm_num
        _ ≤ (c₂ + 10) * (ℓ / Lℓ) :=
          mul_le_mul (by linarith only [hc₂]) hrat8 (by norm_num) (by linarith only [hc₂])
    dsimp [aFn, aPartB2]
    rw [if_neg hnot16]
    push_cast
    change max (9 : ℝ) ((Nat.ceil (c₂ * ℓ / Lℓ) : ℝ)) ≤ (c₂ + 10) * (ℓ / Lℓ)
    refine max_le (by linarith only [h80]) ?_
    have hc_nn : 0 ≤ c₂ * ℓ / Lℓ := by positivity
    have hcl : (Nat.ceil (c₂ * ℓ / Lℓ) : ℝ) ≤ c₂ * (ℓ / Lℓ) + 1 :=
      (Nat.ceil_lt_add_one hc_nn).le.trans_eq (by ring)
    calc (Nat.ceil (c₂ * ℓ / Lℓ) : ℝ) ≤ c₂ * (ℓ / Lℓ) + 1 := hcl
      _ ≤ c₂ * (ℓ / Lℓ) + 10 * (ℓ / Lℓ) := by linarith only [hrat8]
      _ = (c₂ + 10) * (ℓ / Lℓ) := by ring
  exact ⟨hℓ64, hLℓ6, hsq8, hsq_rat, ha_sq_lb, ha_rat_lb, ha_rat_ub⟩

/-- Corollary 7.6(b)(ii). The same entry allowance used in the transcript
guarantees is negligible along every positive two-block schedule. -/
theorem cor_fhe_cpa_part_b2_entry_negligible {c₂ : ℝ} (hc₂ : 0 < c₂) :
    IsNegligible (fun lam => twoBEntryErr (aPartB2 c₂ lam)) := by
  have hlb : ∀ (lam : ℕ), 2 ^ 64 ≤ lam →
      c₂ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aPartB2 c₂ lam : ℝ) :=
    fun lam hl => (partB2_param_bounds hc₂ lam hl).2.2.2.2.1
  refine isNegligible_of_superlog_exp 1 6
    (fun lam => (1 / 4000 : ℝ) * (aPartB2 c₂ lam : ℝ) ^ 3) ?_
    (superlog_of_sqrt_log_lb hc₂ hlb (by norm_num))
  intro lam hl
  let a := aPartB2 c₂ lam
  have ha : 9 ≤ a := haPartB2_ge9 c₂ lam
  have hcube : a ^ 3 ≤ 8 * 2 ^ a := by
    by_cases ht : 16 ≤ a
    · have h := (Nat.pow_le_pow_right (show 1 ≤ a by omega)
          (by decide : 3 ≤ 4)).trans (pow_four_le_two_pow ht)
      omega
    · have h₁ := Nat.pow_le_pow_left (show a ≤ 16 by omega) 3
      have h₂ := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
      omega
  have hcube' : (a : ℝ) ^ 3 ≤ 8 * ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hcube
  have h := (cor_fhe_cpa_part_b2_entry ha (hn₀PartB2_pos c₂ lam)).2.2.2
  refine ⟨h.1, h.2.trans ?_⟩
  rw [pow_one]
  refine mul_le_mul (by exact_mod_cast hl) ?_ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hcube']

set_option maxHeartbeats 1600000 in
/-- Growth and closure for the parameter schedule in Corollary 7.6(b)(2). -/
theorem partB2_reuse_parameters {c₂ : ℝ} (hc₂ : 0 < c₂) :
    let aFn := aPartB2 c₂
    let n₀Fn := n₀PartB2 c₂
    (∃ l₀ : ℕ, ∀ lam ≥ l₀, c₂ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ)) ∧
    ∃ lam_u : ℕ, ReuseParameters aFn twoBCorCfgFamily
      (fun lam => 2 ^ (aFn lam))
      (fun lam => 2 ^ (aFn lam))
      (fun lam => twoBCorSpec (aFn lam) (n₀Fn lam))
      (fun lam _ => 3 * (2 ^ (aFn lam - 5)))
      (fun lam => Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)))
      lam_u := by
  intro aFn n₀Fn
  have ha_bnds64 := partB2_param_bounds hc₂
  let m_u : ℕ := max 64 (Nat.ceil ((65537 / c₂) ^ 2) + 1)
  let lam_u : ℕ := 2 ^ m_u
  refine ⟨⟨2 ^ 64, fun lam hl => (ha_bnds64 lam hl).2.2.2.2.1⟩, lam_u, ?_⟩
  unfold ReuseParameters
  intro lam hlu
  have h64 : 2 ^ 64 ≤ lam :=
    (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlu
  have hm_ℓ : (m_u : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
    refine le_logb_two_of_rpow_le ?_
    rw [Real.rpow_natCast]; exact_mod_cast hlu
  have hR2 : (65537 / c₂) ^ 2 ≤ Real.logb 2 (lam : ℝ) :=
    ((Nat.le_ceil _).trans
      (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 64 _)))).trans hm_ℓ
  have hR_sq : 65537 / c₂ ≤ Real.sqrt (Real.logb 2 (lam : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 65537 / c₂)]
    exact Real.sqrt_le_sqrt hR2
  have ha65_r : (65537 : ℝ) ≤ (aFn lam : ℝ) := by
    calc (65537 : ℝ) = c₂ * (65537 / c₂) := by field_simp [hc₂.ne']
      _ ≤ c₂ * Real.sqrt (Real.logb 2 (lam : ℝ)) := mul_le_mul_of_nonneg_left hR_sq hc₂.le
      _ ≤ (aFn lam : ℝ) := (ha_bnds64 lam h64).2.2.2.2.1
  have ha65 : 65537 ≤ aFn lam := by exact_mod_cast ha65_r
  let a := aFn lam
  let n := 2 ^ a
  let n₀ := n ^ 2
  have ha9' : 9 ≤ a := haPartB2_ge9 c₂ lam
  have ha8' : 8 ≤ a := haPartB2_ge8 c₂ lam
  have hs_val := twoB_s_op_valid (n₀ := n₀) ha9'
  have hu_2b := twoB_maxUnivTableErr_le (a := a) (n₀ := n₀) ha9'
  have ha4 : a ^ 4 ≤ n := pow_four_le_two_pow (by omega : 16 ≤ a)
  have h2000 : 2000 * (a ^ 3 + 1) ≤ n := by
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
    calc 2000 * (a ^ 3 + 1) ≤ 4000 * a ^ 3 := by omega
      _ ≤ a * a ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = a ^ 4 := by ring
      _ ≤ n := ha4
  have h2000_r : (a : ℝ) ^ 3 + 1 ≤ (n : ℝ) / 2000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)]
    have : ((2000 * (a ^ 3 + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2000
    exact (le_of_eq (by push_cast; ring)).trans this
  have hκ_ge_cube : a ^ 3 ≤ Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) := by
    refine Nat.le_floor ?_
    have : ((a ^ 3 : ℕ) : ℝ) = (a : ℝ) ^ 3 := by push_cast; rfl
    rw [this]; linarith
  have hTev_511 : 2 ^ ((twoBCorCfgFamily a n₀).dStar + 1) - 1 = 511 := by
    rw [twoBCorCfgFamily_dStar ha8']; norm_num
  have hp_nn : 0 ≤ ermRate (prmHMask a) (prmLSum a) :=
    ermRate_nonneg (by have := prmHMask_ge_ten ha8'; omega) (prmLSum a)
  have hrate_nn : ∀ op : TableOp,
      0 ≤ tableOpRate (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op := by
    intro op
    cases op
    · dsimp [tableOpRate, pRefRate]
      exact add_nonneg hp_nn (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))
    · dsimp [tableOpRate, pXorRate]
      exact add_nonneg hp_nn (mul_nonneg (by norm_num)
        (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)))
    · dsimp [tableOpRate, pNandRate]
      exact add_nonneg hp_nn (mul_nonneg (by norm_num)
        (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)))
  have hgate_u : ∀ op : TableOp,
      gateLookupErr n (fun _ => 3 * (2 ^ (a - 5)))
        (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤
      (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) := by
    intro op
    refine (gateLookupErr_le_univTableErr n 511
      (Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)))
      (twoBCorSpec a n₀).N_op (fun _ => 3 * (2 ^ (a - 5)))
      (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op
      (hrate_nn op) (hs_val.2.2 op)).trans ?_
    have hle_max :
        univTableErr n 511 (Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)))
          (twoBCorSpec a n₀).N_op (fun _ => 3 * (2 ^ (a - 5)))
          (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) op ≤
        maxUnivTableErr n 511 (Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)))
          (twoBCorSpec a n₀).N_op (fun _ => 3 * (2 ^ (a - 5)))
          (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) := by
      unfold maxUnivTableErr
      cases op
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact hle_max.trans hu_2b
  have h14_cube : (2 : ℝ) ^ (-(14 / 1000 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ (-((a : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hk : 1 ≤ Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)) := by
    have h512 : 512 ≤ 2 ^ (aFn lam) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha9'
    have hr : (512 : ℝ) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by exact_mod_cast h512
    apply Nat.le_floor; push_cast at hr ⊢; linarith
  refine ⟨ha65, hs_val.1, hs_val.2.1, hs_val.2.2, hk, ?_, ?_, ?_, ?_⟩
  · have : ((a ^ 3 : ℕ) : ℝ) ≤ ((Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) : ℕ) : ℝ) := by
      exact_mod_cast hκ_ge_cube
    exact (le_of_eq (by push_cast; rfl)).trans this
  · unfold maxGateLookupErr
    exact max_le ((hgate_u .ref).trans h14_cube)
      (max_le ((hgate_u .xor).trans h14_cube) ((hgate_u .nand).trans h14_cube))
  · rw [hTev_511]
    exact hu_2b.trans h14_cube
  · have hfr := errFresh_three_hundredths_le a
    have href25 :
        gateLookupErr n (fun _ => 3 * (2 ^ (a - 5)))
          (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref ≤
        (2 : ℝ) ^ (-(25 / 10000 : ℝ) * (n : ℝ)) :=
      (hgate_u .ref).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith))
    have hκ_le : ((Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) : ℕ) : ℝ) ≤ (2 / 1000 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    calc
      (2 : ℝ) ^ (((Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) : ℕ) : ℝ)) *
          (2 * _ + 2 * _)
        ≤ (2 : ℝ) ^ ((2 / 1000 : ℝ) * (n : ℝ)) *
            (6 * (2 : ℝ) ^ (-(25 / 10000 : ℝ) * (n : ℝ))) := by
          refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ_le) ?_ ?_
            (Real.rpow_nonneg (by norm_num) _)
          · exact (add_le_add
              (mul_le_mul_of_nonneg_left hfr (by norm_num))
              (mul_le_mul_of_nonneg_left href25 (by norm_num))).trans_eq (by ring)
          · have hg0 : 0 ≤ gateLookupErr n (fun _ => 3 * (2 ^ (a - 5)))
                (ermRate (prmHMask a) (prmLSum a)) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref := by
              unfold gateLookupErr
              have hd : (0 : ℝ) <
                  (((Nat.floor (tableOpDelta (3 / 16 : ℝ) (15 / 64 : ℝ) .ref * (n : ℝ)) + 1).choose
                    (3 * (2 ^ (a - 5))) : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le (hs_val.2.2 .ref)))
              exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hrate_nn .ref) _)) hd.le
            positivity
      _ = 6 * ((2 : ℝ) ^ ((2 / 1000 : ℝ) * (n : ℝ)) *
            (2 : ℝ) ^ (-(25 / 10000 : ℝ) * (n : ℝ))) := by ring
      _ = 6 * (2 : ℝ) ^ (-((n : ℝ) / 2000)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 2; ring
      _ ≤ 6 * (2 : ℝ) ^ (-((a : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            (by norm_num)

set_option maxHeartbeats 1600000 in
/-- **Corollary 7.6(b)(ii) (`cor_fhe_cpa_part_b2`, `security.tex`, `cor:fhe-cpa`(b)(ii)):**
Under two-block one-hot index encoding with `a = max(9, ⌈c₂ log₂ λ / log₂ log₂ λ⌉)` (`c₂ > 0`),
`d*_{2blk} = 8`, `n₀ = n²`, and `κ = ⌊0.002 n⌋ ≥ 1`:
- `ε_univ ≤ 2^{-0.014 n}` holds for every `λ`;
- Under Assumptions 3.4 & 4.2, `SchemeLevelTwoB` satisfies Definition 3.5 (`LeveledHESpec`),
  two-block `SchemeLHE` satisfies `LinearLeveledHESpec`, `|sk| = poly(λ)` independent of `L`,
  fixed evaluation keys satisfy reused-key adaptive universal closure, and evaluated ciphertexts
  have `2n = 2^{Θ(log₂ λ / log₂ log₂ λ)} = λ^{o(1)}` bits;
- If Assumption 6.6(1) (`CircPRMAssumption1`) also holds, two-block `SchemeFHE` satisfies
  `MultiHopFHESpec` and adaptive multi-hop correctness across any polynomial evaluation chain;
- If Assumption 6.6(2) (`CircPRMAssumption2`) also holds, two-block `SchemeBoot` satisfies
  `MultiHopFHESpec` and adaptive multi-hop correctness across any polynomial evaluation chain. -/
theorem cor_fhe_cpa_part_b2 (𝓜 : CompModel) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    let aFn := aPartB2 c₂
    let n₀Fn := n₀PartB2 c₂
    let cfgFn (lam : ℕ) := twoBCorCfgFamily (aFn lam) (n₀Fn lam)
    let schLevel := mkLeveledHEScheme aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
    let schLin := mkLinearLeveledHEScheme aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
    let schCyclic := mkCyclicFHEScheme aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
    let schBoot := mkBootFHEScheme aFn n₀Fn (haPartB2_pos c₂) (hn₀PartB2_pos c₂) cfgFn
    let sFn (lam : ℕ) : TableOp → ℕ := fun _ => 3 * (2 ^ (aFn lam - 5))
    let κFn (lam : ℕ) : ℕ := Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ))
    let specFn (lam : ℕ) := twoBCorSpec (aFn lam) (n₀Fn lam)
    -- `d*_{2blk} = 8`, `κ ≥ 1`, `ε_univ ≤ 2^{-0.014 n}`, and `2^{Θ(log₂ λ / log₂ log₂ λ)} = λ^{o(1)}` ciphertexts:
    ((∀ lam : ℕ,
      (cfgFn lam).dStar = 8 ∧
      1 ≤ κFn lam ∧
      maxUnivTableErr (2 ^ (aFn lam)) 511 (κFn lam) (specFn lam).N_op (sFn lam)
        (ermRate (prmHMask (aFn lam)) (prmLSum (aFn lam))) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
        (2 : ℝ) ^ (-(14 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ))) ∧
     (∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
      (2 : ℝ) ^ (c₂ * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ≤
        (schLevel.ctEvalBitLen lam L : ℝ) ∧
      (schLevel.ctEvalBitLen lam L : ℝ) ≤
        (2 : ℝ) ^ ((c₂ + 11) * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ))))) ∧
     (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
      (schLevel.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε)) ∧
    -- Leveled schemes (`SchemeLevelTwoB`, two-block `SchemeLHE`, `|sk|`, reused-key closure):
    (SubexpLowNoiseLPNAssumption 𝓜 → QuasiPolyPRMLPNAssumption 𝓜 →
      LeveledHESpec schLevel 𝓜 ∧
      LinearLeveledHESpec schLin 𝓜 ∧
      (∃ C_sk d_sk : ℕ, ∀ lam : ℕ, 1 ≤ lam →
        n₀Fn lam * 2 ^ (aFn lam) + (2 ^ (aFn lam)) ^ 2 ≤ C_sk * lam ^ d_sk) ∧
      (∀ dL dS : ℕ, ∃ errKey errReuse : ℕ → ℝ,
        IsNegligible errKey ∧ IsNegligible errReuse ∧
        ∀ (lam L : ℕ), L ≤ lam ^ dL →
          let n : ℕ := 2 ^ (aFn lam)
          let n₀ : ℕ := n₀Fn lam
          let cfg := cfgFn lam
          let T_ev : ℕ := 2 ^ (cfg.dStar + 1) - 1
          let p := ermRate cfg.h_mask cfg.L_sum
          let errFresh := Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀ : ℝ)) +
                          Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * (n : ℝ))
          let errRef := gateLookupErr n (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref
          let eps_in := (2 : ℝ) ^ (κFn lam : ℝ) * (2 * errFresh + 2 * errRef)
          let epsOp := univTableErr n T_ev (κFn lam) (specFn lam).N_op (sFn lam) p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ)
          (leveledKeyGen (hn₀PartB2_pos c₂ lam) cfg L).prob
            (fun q => ¬ LeveledKeyGood (hn₀PartB2_pos c₂ lam) cfg (3 / 16 : ℝ) (15 / 64 : ℝ)
              eps_in (epsOp .ref) (epsOp .xor) (epsOp .nand) q) ≤ errKey lam ∧
          ∀ q, LeveledKeyGood (hn₀PartB2_pos c₂ lam) cfg (3 / 16 : ℝ) (15 / 64 : ℝ)
              eps_in (epsOp .ref) (epsOp .xor) (epsOp .nand) q →
            ∀ {μ : ℕ} (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
              ∀ (b : Fin μ → F2),
                ((FinDist.piFin fun i => encDist (hn₀PartB2_pos c₂ lam) q.1 (b i)).bind fun cts =>
                  leveledEval cfg q.2.1 C cts).prob
                    (fun ct_C => decWithKey q.2.2.2 ct_C ≠ C.eval b) ≤ errReuse lam)) ∧
    -- Two-block `SchemeFHE` under Assumptions 3.4 & 6.6(1):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 twoBCorCfgFamily 𝓜 →
      MultiHopFHESpec schCyclic 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (schCyclic.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
              CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
              AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
            ((cyclicFHEKeyGen (hn₀PartB2_pos c₂ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB2_pos c₂ lam) pk b).bind (evalRef (cfgFn lam) evk.K_in))
                (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) ∧
    -- Two-block `SchemeBoot` under Assumptions 3.4 & 6.6(2):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 twoBCorCfgFamily 𝓜 →
      MultiHopFHESpec schBoot 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (schBoot.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
              BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
              AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
            ((bootFHEKeyGen (hn₀PartB2_pos c₂ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB2_pos c₂ lam) pk b).bind (bootInConvert (cfgFn lam) evk))
                (fun C inCts => bootEvalHop (haPartB2_pos c₂ lam) (cfgFn lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) := by
  dsimp only
  let aFn := aPartB2 c₂
  let n₀Fn := n₀PartB2 c₂
  have ha_bnds64 := partB2_param_bounds hc₂
  -- Pointwise `d* = 8`, `1 ≤ κ`, and `ε_univ ≤ 2^{-0.014 n}` for EVERY `lam`:
  have hpt_props : ∀ lam : ℕ,
      (twoBCorCfgFamily (aFn lam) (n₀Fn lam)).dStar = 8 ∧
      1 ≤ Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)) ∧
      maxUnivTableErr (2 ^ (aFn lam)) 511
        (Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)))
        (twoBCorSpec (aFn lam) (n₀Fn lam)).N_op
        (fun _ => 3 * (2 ^ (aFn lam - 5)))
        (ermRate (prmHMask (aFn lam)) (prmLSum (aFn lam))) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
        (2 : ℝ) ^ (-(14 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)) := by
    intro lam
    have ha9 := haPartB2_ge9 c₂ lam
    have hn512 : (512 : ℝ) ≤ ((2 ^ (aFn lam) : ℕ) : ℝ) := by
      have : 512 ≤ 2 ^ (aFn lam) := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ (aFn lam) := Nat.pow_le_pow_right (by decide) ha9
      exact_mod_cast this
    refine ⟨twoBCorCfgFamily_dStar (haPartB2_ge8 c₂ lam),
            Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ _ by linarith)),
            twoB_maxUnivTableErr_le (n₀ := n₀Fn lam) ha9⟩
  -- Two-sided `2^{Θ(log₂ λ / log₂ log₂ λ)}` and sub-polynomial `λ^{o(1)}` ciphertext bounds:
  have hct_2sided : ∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ _L : ℕ,
      (2 : ℝ) ^ (c₂ * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ≤
        ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ∧
      ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((c₂ + 11) * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) := by
    intro lam h64 _L
    obtain ⟨_, _, hsq8, hsq_rat, _, hlb, hub⟩ := ha_bnds64 lam h64
    have h1_rat : (1 : ℝ) ≤ Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)) := by
      linarith
    have hrew : ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) = (2 : ℝ) ^ ((aFn lam : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]
      push_cast; ring
    rw [hrew]
    exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
           Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩
  have hct_subpoly : ∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      ((2 * 2 ^ (aFn lam) : ℕ) : ℝ) ≤ (lam : ℝ) ^ ε := by
    intro ε hε
    let k_ε : ℕ := max 7 (Nat.ceil ((c₂ + 11) / ε) + 1)
    let m_ε : ℕ := 2 ^ k_ε
    refine ⟨2 ^ m_ε, fun lam hlam => ?_⟩
    have hm64 : 64 ≤ m_ε := by
      dsimp [m_ε]
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k_ε := Nat.pow_le_pow_right (by decide)
            (Nat.le_trans (by decide : 6 ≤ 7) (le_max_left 7 _))
    have h64 : 2 ^ 64 ≤ lam := (Nat.pow_le_pow_right (by decide) hm64).trans hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2 ^ 64) h64)
    let ℓ := Real.logb 2 (lam : ℝ)
    let Lℓ := Real.logb 2 ℓ
    have hm_ℓ : (m_ε : ℝ) ≤ ℓ := by
      refine le_logb_two_of_rpow_le ?_
      rw [Real.rpow_natCast]; exact_mod_cast hlam
    have hk_Lℓ : (k_ε : ℝ) ≤ Lℓ := by
      refine le_logb_two_of_rpow_le ?_
      have : (2 : ℝ) ^ (k_ε : ℝ) = (m_ε : ℝ) := by
        dsimp [m_ε]; rw [Real.rpow_natCast]; push_cast; rfl
      linarith
    have hratio : (c₂ + 11) / ε ≤ Lℓ :=
      ((Nat.le_ceil _).trans
        (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 7 _)))).trans hk_Lℓ
    have hLℓ_pos : 0 < Lℓ := by
      have : (7 : ℝ) ≤ (k_ε : ℝ) := by exact_mod_cast (le_max_left 7 _)
      linarith
    have hexp_le : (c₂ + 11) * (ℓ / Lℓ) ≤ ℓ * ε := by
      have h1 : c₂ + 11 ≤ ε * Lℓ := by
        have := mul_le_mul_of_nonneg_left hratio hε.le
        rwa [mul_div_cancel₀ _ hε.ne'] at this
      rw [← mul_div_assoc, div_le_iff₀ hLℓ_pos]
      have hℓ_nn : 0 ≤ ℓ := by
        have : (64 : ℝ) ≤ (m_ε : ℝ) := by exact_mod_cast hm64
        linarith
      nlinarith
    refine (hct_2sided lam h64 0).2.trans ?_
    calc
      (2 : ℝ) ^ ((c₂ + 11) * (ℓ / Lℓ)) ≤ (2 : ℝ) ^ (ℓ * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (lam : ℝ) ^ ε := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos]
  -- `hM_poly` for `twoBCorCfgFamily`:
  have hM_poly : ∃ (C_M d_M lam_M : ℕ), 1 ≤ C_M ∧
      ∀ lam ≥ lam_M,
        2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
        rmDim ((twoBCorCfgFamily (aFn lam) (n₀Fn lam)).h_mask *
               (twoBCorCfgFamily (aFn lam) (n₀Fn lam)).dStar)
          (cfgMaxVars (twoBCorCfgFamily (aFn lam) (n₀Fn lam))) ≤ C_M * lam ^ d_M := by
    let m_M : ℕ := max 64 (Nat.ceil ((c₂ + 10) ^ 2) + 1)
    let d_M : ℕ := Nat.ceil (512 * (c₂ + 10)) + 1
    refine ⟨1, d_M, 2 ^ m_M, le_rfl, fun lam hlam => ?_⟩
    have h64 : 2 ^ 64 ≤ lam :=
      (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2 ^ 64) h64)
    let a := aFn lam
    let n₀ := n₀Fn lam
    let cfg := twoBCorCfgFamily a n₀
    let D := cfg.h_mask * cfg.dStar
    let ℓ := Real.logb 2 (lam : ℝ)
    let Lℓ := Real.logb 2 ℓ
    obtain ⟨hℓ64, hLℓ6, _, _, _, _, hub⟩ := ha_bnds64 lam h64
    have hm_ℓ : (m_M : ℝ) ≤ ℓ := by
      refine le_logb_two_of_rpow_le ?_
      rw [Real.rpow_natCast]; exact_mod_cast hlam
    have hc2_sq : (c₂ + 10) ^ 2 ≤ ℓ :=
      ((Nat.le_ceil _).trans
        (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 64 _)))).trans hm_ℓ
    have hc2_sqrt : c₂ + 10 ≤ Real.sqrt ℓ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c₂ + 10)]
      exact Real.sqrt_le_sqrt hc2_sq
    have ha_ℓ2 : (a : ℝ) ≤ ℓ ^ 2 := by
      have h1 : ℓ / Lℓ ≤ ℓ := div_le_self (by linarith) (by linarith)
      have hsq_le_ℓ : Real.sqrt ℓ ≤ ℓ := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ℓ := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ ℓ by linarith)]
      calc
        (a : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := hub
        _ ≤ Real.sqrt ℓ * ℓ := mul_le_mul hc2_sqrt h1 (by positivity) (Real.sqrt_nonneg _)
        _ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hsq_le_ℓ (by linarith)
        _ = ℓ ^ 2 := (sq ℓ).symm
    have ha8' : 8 ≤ a := haPartB2_ge8 c₂ lam
    have hd_p := twoBCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8'
    have hvb := cfgTableVars_bounds_twoB (a := a) (n₀ := n₀) ha8' le_rfl
    have hD_le_128 : (D : ℝ) ≤ 128 * Lℓ := by
      let k_ℓ := Nat.ceil Lℓ
      have hk_le : (k_ℓ : ℝ) ≤ 2 * Lℓ := by
        have := Nat.ceil_lt_add_one (show 0 ≤ Lℓ by linarith)
        dsimp [k_ℓ]; linarith
      have ha_pow : a ≤ 2 ^ (2 * k_ℓ) := by
        have hℓ_pow : ℓ ≤ (2 : ℝ) ^ (k_ℓ : ℝ) :=
          le_rpow_of_logb_two_le (by linarith) (Nat.le_ceil Lℓ)
        have har : (a : ℝ) ≤ ((2 ^ (2 * k_ℓ) : ℕ) : ℝ) := by
          calc
            (a : ℝ) ≤ ℓ ^ 2 := ha_ℓ2
            _ ≤ ((2 : ℝ) ^ (k_ℓ : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hℓ_pow 2
            _ = ((2 ^ (2 * k_ℓ) : ℕ) : ℝ) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (k_ℓ : ℝ)) 2, ← Real.rpow_mul (by norm_num),
                  show (k_ℓ : ℝ) * ((2 : ℕ) : ℝ) = ((2 * k_ℓ : ℕ) : ℝ) by push_cast; ring,
                  Real.rpow_natCast]
                push_cast; rfl
        exact_mod_cast har
      have hcl_le : Nat.clog 2 a ≤ 2 * k_ℓ :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha_pow
      have hD_nat : D ≤ 64 * k_ℓ :=
        (hd_p.2.2.2.2.1.trans (Nat.mul_le_mul_left 32 hcl_le)).trans_eq (by ring)
      have hD_r : (D : ℝ) ≤ 64 * (k_ℓ : ℝ) := by exact_mod_cast hD_nat
      linarith
    have hmMax_ge1 : 1 ≤ cfgMaxVars cfg :=
      Nat.le_trans (Nat.one_le_pow _ 2 (by decide))
        ((show 2 ^ a ≤ n₀ + 2 ^ a + cfg.r_maj by omega).trans (le_max_left _ _))
    have hmMax_le : cfgMaxVars cfg ≤ (2 ^ a) ^ 3 :=
      max_le hvb.2.1.1 (max_le hvb.2.1.2.1 hvb.2.1.2.2)
    have hM_4aD : rmDim D (cfgMaxVars cfg) ≤ 2 ^ (4 * a * D) := by
      have h2m : 2 * cfgMaxVars cfg ≤ 2 ^ (4 * a) := by
        calc 2 * cfgMaxVars cfg ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_le
          _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
          _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        rmDim D (cfgMaxVars cfg) ≤ (2 * cfgMaxVars cfg) ^ D := rmDim_le_two_mul_pow D hmMax_ge1
        _ ≤ (2 ^ (4 * a)) ^ D := Nat.pow_le_pow_left h2m D
        _ = 2 ^ (4 * a * D) := (pow_mul 2 (4 * a) D).symm
    have h4aD_pow : 2 ^ (4 * a * D) ≤ 1 * lam ^ d_M := by
      rw [one_mul]
      have hexp : ((4 * a * D : ℕ) : ℝ) ≤ ℓ * (d_M : ℝ) := by
        have h1 : (a : ℝ) * (D : ℝ) ≤ ((c₂ + 10) * (ℓ / Lℓ)) * (128 * Lℓ) :=
          mul_le_mul hub hD_le_128 (Nat.cast_nonneg _) (by positivity)
        have h2 : ((c₂ + 10) * (ℓ / Lℓ)) * (128 * Lℓ) = 128 * (c₂ + 10) * ℓ := by
          field_simp [(show Lℓ ≠ 0 by linarith)]
        have hd : 512 * (c₂ + 10) ≤ (d_M : ℝ) := by
          dsimp [d_M]; push_cast
          linarith [Nat.le_ceil (512 * (c₂ + 10))]
        push_cast
        nlinarith
      have hr : ((2 ^ (4 * a * D) : ℕ) : ℝ) ≤ ((lam ^ d_M : ℕ) : ℝ) := by
        calc
          ((2 ^ (4 * a * D) : ℕ) : ℝ) = (2 : ℝ) ^ ((4 * a * D : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
          _ ≤ (2 : ℝ) ^ (ℓ * (d_M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = ((lam ^ d_M : ℕ) : ℝ) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos,
                Real.rpow_natCast]
            push_cast; rfl
      exact_mod_cast hr
    have hD_pos : 1 ≤ D := by
      dsimp [D, cfg]; rw [hd_p.1]
      change 1 ≤ prmHMask a * 8
      have := prmHMask_ge_ten ha8'; omega
    have hn_4aD : 2 ^ a ≤ 2 ^ (4 * a * D) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact ⟨hn_4aD.trans h4aD_pow, hM_4aD.trans h4aD_pow⟩
  obtain ⟨_, lam_u, huniv⟩ := partB2_reuse_parameters hc₂
  have hmaster := leveraged_regime_master 𝓜
    aFn (haPartB2_ge8 c₂) twoBCorCfgFamily
    (fun lam => 2 ^ (aFn lam))
    (fun lam => 2 ^ (aFn lam))
    (fun lam => twoBCorSpec (aFn lam) (n₀Fn lam))
    (fun lam _ => 3 * (2 ^ (aFn lam - 5)))
    (fun lam => Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)))
    lam_u
    ⟨c₂, 2 ^ 64, hc₂, fun lam h64 => (ha_bnds64 lam h64).2.2.2.2.1⟩
    hM_poly
    hct_subpoly
    (fun a n₀ ha hn₀ => by
      have hd := twoBCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha
      have hv := cfgTableVars_bounds_twoB (a := a) (n₀ := n₀) ha hn₀
      exact ⟨⟨hd.2.1, hd.2.2.1, hd.2.2.2.1⟩, rfl, rfl, hv.2.1, hv.2.2⟩)
    huniv
  exact ⟨⟨hpt_props, hct_2sided, fun ε hε =>
    let ⟨lam₀, h₀⟩ := hct_subpoly ε hε
    ⟨lam₀, fun lam hlam _L => h₀ lam hlam⟩⟩,
    fun hL hP =>
      let ⟨h1, h2, h3, _, h5⟩ := hmaster.1 hL hP
      ⟨h1, h2, h3, h5⟩,
    hmaster.2.1,
    hmaster.2.2⟩

/-- Reused-key adaptive universal closure specification (`Informal Theorem 3(i)` & `Theorem 7.3`):
with probability `1 - negl(λ)` over `(pk, evk, sk) ← KeyGen(1^λ, 1^L)`, the generated key triple
satisfies `LeveledKeyGood`, and conditioned on ANY fixed key triple satisfying `LeveledKeyGood`,
every polynomial-size circuit `C` of depth `L` and plaintext vector `b` (even chosen adaptively
from `(pk, evk)`) evaluates to `C(b)` except with `negl(λ)` probability. -/
def LeveledReusedKeySpec
    (aFn n₀Fn : ℕ → ℕ) (hn₀ : ∀ lam, 1 ≤ n₀Fn lam)
    (cfgFn : ∀ lam, EncodingConfig (aFn lam) (n₀Fn lam))
    (kmFn knFn : ℕ → ℕ)
    (specFn : ∀ lam, EncodingCorrectnessSpec (cfgFn lam) 8 4 (kmFn lam) (knFn lam)
      (3 / 16 : ℝ) (15 / 64 : ℝ))
    (sFn : ℕ → TableOp → ℕ) (κFn : ℕ → ℕ) : Prop :=
  ∀ dL dS : ℕ, ∃ errKey errReuse : ℕ → ℝ,
    IsNegligible errKey ∧ IsNegligible errReuse ∧
    ∀ (lam L : ℕ), L ≤ lam ^ dL →
      (leveledKeyGen (hn₀ lam) (cfgFn lam) L).prob
        (fun q => ¬ LeveledKeyGood (hn₀ lam) (cfgFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ)
          ((2 : ℝ) ^ (κFn lam : ℝ) *
            (2 * (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀Fn lam : ℝ)) +
                  Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * ((2 ^ (aFn lam) : ℕ) : ℝ))) +
             2 * gateLookupErr (2 ^ (aFn lam)) (sFn lam)
               (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref))
          (univTableErr (2 ^ (aFn lam)) (2 ^ ((cfgFn lam).dStar + 1) - 1) (κFn lam) (specFn lam).N_op
            (sFn lam) (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref)
          (univTableErr (2 ^ (aFn lam)) (2 ^ ((cfgFn lam).dStar + 1) - 1) (κFn lam) (specFn lam).N_op
            (sFn lam) (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .xor)
          (univTableErr (2 ^ (aFn lam)) (2 ^ ((cfgFn lam).dStar + 1) - 1) (κFn lam) (specFn lam).N_op
            (sFn lam) (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .nand) q) ≤
        errKey lam ∧
      ∀ q, LeveledKeyGood (hn₀ lam) (cfgFn lam) (3 / 16 : ℝ) (15 / 64 : ℝ)
          ((2 : ℝ) ^ (κFn lam : ℝ) *
            (2 * (Real.exp (-(7 / 1152 : ℝ) * Real.sqrt (n₀Fn lam : ℝ)) +
                  Real.exp (-2 * (3 / 100 : ℝ) ^ 2 * ((2 ^ (aFn lam) : ℕ) : ℝ))) +
             2 * gateLookupErr (2 ^ (aFn lam)) (sFn lam)
               (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref))
          (univTableErr (2 ^ (aFn lam)) (2 ^ ((cfgFn lam).dStar + 1) - 1) (κFn lam) (specFn lam).N_op
            (sFn lam) (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref)
          (univTableErr (2 ^ (aFn lam)) (2 ^ ((cfgFn lam).dStar + 1) - 1) (κFn lam) (specFn lam).N_op
            (sFn lam) (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .xor)
          (univTableErr (2 ^ (aFn lam)) (2 ^ ((cfgFn lam).dStar + 1) - 1) (κFn lam) (specFn lam).N_op
            (sFn lam) (ermRate (cfgFn lam).h_mask (cfgFn lam).L_sum) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .nand) q →
        ∀ {μ : ℕ} (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L), C.size ≤ lam ^ dS →
          ∀ (b : Fin μ → F2),
            ((FinDist.piFin fun i => encDist (hn₀ lam) q.1 (b i)).bind fun cts =>
              leveledEval (cfgFn lam) q.2.1 C cts).prob
                (fun ct_C => decWithKey q.2.2.2 ct_C ≠ C.eval b) ≤ errReuse lam

/-- **Corollary 7.6 (Asymptotic Parameter Regimes, `cor:fhe-cpa`, `security.tex`):**
Bundles Part (a) (polynomial-dimension relaxed efficiency for `SchemeLevel` and `SchemeLevelTwoB`,
including two-sided ciphertext and evaluation-key bit-length bounds), Part (b)(i)
(complexity-leveraged binary index encoding for every `c₁ > 0`, including reused-key closure and
adaptive multi-hop FHE correctness), and Part (b)(ii) (complexity-leveraged two-block one-hot index
encoding for every `c₂ > 0`, including reused-key closure and adaptive multi-hop FHE correctness). -/
theorem cor_fhe_cpa (𝓜 : CompModel) :
    (SubexpLowNoiseLPNAssumption 𝓜 → QuasiPolyPRMLPNAssumption 𝓜 →
      ∀ (d₀ : ℕ) (hd₀ : d₀ = 4 ∨ d₀ = 8),
      let schemeBin := mkLeveledHEScheme aPartA n₀PartA hn₀PartA_pos
        (fun lam => binCorCfgFamily (aPartA lam) (n₀PartA lam))
      let schemeTwoB := mkLeveledHEScheme aPartA n₀PartA hn₀PartA_pos
        (fun lam => twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (n₀PartA lam))
      RelaxedLeveledHESpec schemeBin (fun lam => (Real.logb 2 (lam : ℝ)) ^ 2) 𝓜 ∧
      RelaxedLeveledHESpec schemeTwoB
        (fun lam => Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) 𝓜 ∧
      (∀ (lam : ℕ), 256 ≤ lam → ∀ L : ℕ,
        2 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ≤ (schemeBin.ctEvalBitLen lam L : ℝ) ∧
        (schemeBin.ctEvalBitLen lam L : ℝ) ≤ 4 * (lam : ℝ) * Real.logb 2 (lam : ℝ) ∧
        schemeTwoB.ctEvalBitLen lam L = schemeBin.ctEvalBitLen lam L) ∧
      (∀ (lam : ℕ), 65536 ≤ lam → ∀ L : ℕ,
        (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2) ≤
          ((instBitEncodingLevelEvk (aPartA lam) (n₀PartA lam)
              (binCorCfgFamily (aPartA lam) (n₀PartA lam))).bitLen : ℝ) ∧
        ((instBitEncodingLevelEvk (aPartA lam) (n₀PartA lam)
            (binCorCfgFamily (aPartA lam) (n₀PartA lam))).bitLen : ℝ) ≤
          (2 : ℝ) ^ ((900 : ℝ) * (Real.logb 2 (lam : ℝ)) ^ 2) ∧
        ((L : ℝ) + 1) * (2 : ℝ) ^ ((Real.logb 2 (lam : ℝ)) ^ 2) ≤
          ((schemeBin.bitEVK lam L).bitLen : ℝ) ∧
        ((schemeBin.bitEVK lam L).bitLen : ℝ) ≤ (schemeBin.evkBitLen lam L : ℝ) ∧
        (schemeBin.evkBitLen lam L : ℝ) ≤
          ((L : ℝ) + 1) * (2 : ℝ) ^ ((900 : ℝ) * (Real.logb 2 (lam : ℝ)) ^ 2)) ∧
      (∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
        (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) ≤
          ((instBitEncodingLevelEvk (aPartA lam) (n₀PartA lam)
              (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (n₀PartA lam))).bitLen : ℝ) ∧
        ((instBitEncodingLevelEvk (aPartA lam) (n₀PartA lam)
            (twoBCorCfgFamilyOf d₀ hd₀ (aPartA lam) (n₀PartA lam))).bitLen : ℝ) ≤
          (2 : ℝ) ^ ((3200 : ℝ) * (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ)))) ∧
        ((L : ℝ) + 1) *
          (2 : ℝ) ^ (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))) ≤
          ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ∧
        ((schemeTwoB.bitEVK lam L).bitLen : ℝ) ≤ (schemeTwoB.evkBitLen lam L : ℝ) ∧
        (schemeTwoB.evkBitLen lam L : ℝ) ≤
          ((L : ℝ) + 1) *
            (2 : ℝ) ^ ((3200 : ℝ) * (Real.logb 2 (lam : ℝ) * Real.logb 2 (Real.logb 2 (lam : ℝ))))) ∧
      (∀ (lam : ℕ), 65536 ≤ lam → ∀ (L μ : ℕ) (_hμ : 1 ≤ μ) (C : LayeredCircuit μ L) (b : Fin μ → F2),
        ((schemeBin.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => schemeBin.enc pk (b i)).bind fun cts =>
            (schemeBin.eval evk C cts).map fun ctC => (sk, ctC)).prob
          (fun p => schemeBin.decEval p.1 p.2 ≠ C.eval b) ≤
          ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-((lam : ℝ) / 2048)) ∧
        ((schemeTwoB.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
          (FinDist.piFin fun i => schemeTwoB.enc pk (b i)).bind fun cts =>
            (schemeTwoB.eval evk C cts).map fun ctC => (sk, ctC)).prob
          (fun p => schemeTwoB.decEval p.1 p.2 ≠ C.eval b) ≤
          ((9 * C.size + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-((lam : ℝ) / 2048)))) ∧
    (∀ (c₁ : ℝ), 0 < c₁ →
      let aFn := aPartB1 c₁
      let n₀Fn := n₀PartB1 c₁
      let cfgFn (lam : ℕ) := binCorCfgFamily (aFn lam) (n₀Fn lam)
      let schLevel := mkLeveledHEScheme aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
      let schLin := mkLinearLeveledHEScheme aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
      let schCyclic := mkCyclicFHEScheme aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
      let schBoot := mkBootFHEScheme aFn n₀Fn (haPartB1_pos c₁) (hn₀PartB1_pos c₁) cfgFn
      ((∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
        (2 : ℝ) ^ (c₁ * Real.sqrt (Real.logb 2 (lam : ℝ))) ≤ (schLevel.ctEvalBitLen lam L : ℝ) ∧
        (schLevel.ctEvalBitLen lam L : ℝ) ≤
          (2 : ℝ) ^ ((c₁ + 10) * Real.sqrt (Real.logb 2 (lam : ℝ)))) ∧
       (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
        (schLevel.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε)) ∧
      (SubexpLowNoiseLPNAssumption 𝓜 → QuasiPolyPRMLPNAssumption 𝓜 →
        LeveledHESpec schLevel 𝓜 ∧ LinearLeveledHESpec schLin 𝓜 ∧
        (∃ C_sk d_sk : ℕ, ∀ lam : ℕ, 1 ≤ lam →
          n₀Fn lam * 2 ^ (aFn lam) + (2 ^ (aFn lam)) ^ 2 ≤ C_sk * lam ^ d_sk) ∧
        LeveledReusedKeySpec aFn n₀Fn (hn₀PartB1_pos c₁) cfgFn
          (fun lam => kMajCalib (aFn lam)) (fun lam => kNandCalib (aFn lam))
          (fun lam => binCorSpec (n₀ := n₀Fn lam) (haPartB1_ge8 c₁ lam))
          (fun lam _ => (2 ^ (aFn lam)) / (8 * aFn lam))
          (fun lam => (2 ^ (aFn lam)) / ((aFn lam) ^ 2))) ∧
      (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 binCorCfgFamily 𝓜 →
        MultiHopFHESpec schCyclic 𝓜 ∧
        (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          (schCyclic.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
        (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
          IsNegligible errAdapt ∧
          ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
            ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
                CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
                AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
              ((cyclicFHEKeyGen (hn₀PartB1_pos c₁ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
                execAdaptiveMultiHop
                  (fun b => (encDist (hn₀PartB1_pos c₁ lam) pk b).bind (evalRef (cfgFn lam) evk.K_in))
                  (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                  (decWithKey sk.2)
                  Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
                errAdapt lam)) ∧
      (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 binCorCfgFamily 𝓜 →
        MultiHopFHESpec schBoot 𝓜 ∧
        (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          (schBoot.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
        (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
          IsNegligible errAdapt ∧
          ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
            ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
                BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
                AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
              ((bootFHEKeyGen (hn₀PartB1_pos c₁ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
                execAdaptiveMultiHop
                  (fun b => (encDist (hn₀PartB1_pos c₁ lam) pk b).bind (bootInConvert (cfgFn lam) evk))
                  (fun C inCts => bootEvalHop (haPartB1_pos c₁ lam) (cfgFn lam) evk C inCts)
                  (decWithKey sk.2)
                  Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
                errAdapt lam))) ∧
    (∀ (c₂ : ℝ), 0 < c₂ →
      let aFn := aPartB2 c₂
      let n₀Fn := n₀PartB2 c₂
      let cfgFn (lam : ℕ) := twoBCorCfgFamily (aFn lam) (n₀Fn lam)
      let schLevel := mkLeveledHEScheme aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
      let schLin := mkLinearLeveledHEScheme aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
      let schCyclic := mkCyclicFHEScheme aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
      let schBoot := mkBootFHEScheme aFn n₀Fn (haPartB2_pos c₂) (hn₀PartB2_pos c₂) cfgFn
      ((∀ lam : ℕ, (cfgFn lam).dStar = 8 ∧
        1 ≤ Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)) ∧
        maxUnivTableErr (2 ^ (aFn lam)) 511
          (Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)))
          (twoBCorSpec (aFn lam) (n₀Fn lam)).N_op
          (fun _ => 3 * (2 ^ (aFn lam - 5)))
          (ermRate (prmHMask (aFn lam)) (prmLSum (aFn lam))) 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) ≤
          (2 : ℝ) ^ (-(14 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ))) ∧
       (∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
        (2 : ℝ) ^ (c₂ * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ≤
          (schLevel.ctEvalBitLen lam L : ℝ) ∧
        (schLevel.ctEvalBitLen lam L : ℝ) ≤
          (2 : ℝ) ^ ((c₂ + 11) * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ))))) ∧
       (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
        (schLevel.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε)) ∧
      (SubexpLowNoiseLPNAssumption 𝓜 → QuasiPolyPRMLPNAssumption 𝓜 →
        LeveledHESpec schLevel 𝓜 ∧ LinearLeveledHESpec schLin 𝓜 ∧
        (∃ C_sk d_sk : ℕ, ∀ lam : ℕ, 1 ≤ lam →
          n₀Fn lam * 2 ^ (aFn lam) + (2 ^ (aFn lam)) ^ 2 ≤ C_sk * lam ^ d_sk) ∧
        LeveledReusedKeySpec aFn n₀Fn (hn₀PartB2_pos c₂) cfgFn
          (fun lam => 2 ^ (aFn lam)) (fun lam => 2 ^ (aFn lam))
          (fun lam => twoBCorSpec (aFn lam) (n₀Fn lam))
          (fun lam _ => 3 * (2 ^ (aFn lam - 5)))
          (fun lam => Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aFn lam) : ℕ) : ℝ)))) ∧
      (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 twoBCorCfgFamily 𝓜 →
        MultiHopFHESpec schCyclic 𝓜 ∧
        (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          (schCyclic.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
        (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
          IsNegligible errAdapt ∧
          ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
            ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
                CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
                AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
              ((cyclicFHEKeyGen (hn₀PartB2_pos c₂ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
                execAdaptiveMultiHop
                  (fun b => (encDist (hn₀PartB2_pos c₂ lam) pk b).bind (evalRef (cfgFn lam) evk.K_in))
                  (fun C inCts => cyclicEvalHop (cfgFn lam) evk C inCts)
                  (decWithKey sk.2)
                  Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
                errAdapt lam)) ∧
      (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 twoBCorCfgFamily 𝓜 →
        MultiHopFHESpec schBoot 𝓜 ∧
        (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
          (schBoot.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
        (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
          IsNegligible errAdapt ∧
          ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
            ∀ strategy : PubKey (n₀Fn lam) (2 ^ (aFn lam)) →
                BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam) →
                AdaptiveMultiHop (Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))) 0 μ t C_tot,
              ((bootFHEKeyGen (hn₀PartB2_pos c₂ lam) (cfgFn lam)).bind fun ⟨pk, evk, sk⟩ =>
                execAdaptiveMultiHop
                  (fun b => (encDist (hn₀PartB2_pos c₂ lam) pk b).bind (bootInConvert (cfgFn lam) evk))
                  (fun C inCts => bootEvalHop (haPartB2_pos c₂ lam) (cfgFn lam) evk C inCts)
                  (decWithKey sk.2)
                  Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
                errAdapt lam))) := by
  refine ⟨fun hL hP => cor_fhe_cpa_part_a 𝓜 hL hP, ?_, ?_⟩
  · intro c₁ hc₁
    exact cor_fhe_cpa_part_b1 𝓜 hc₁
  · intro c₂ hc₂
    exact cor_fhe_cpa_part_b2 𝓜 hc₂

/-- **Informal Theorem 3 (One-Hop Leveled Homomorphic Encryption, `ithm:lhe`, `intro.tex`):**
Under `Assumption 3.4` (`SubexpLowNoiseLPNAssumption 𝓜`) and `Assumption 4.2`
(`QuasiPolyPRMLPNAssumption 𝓜`), without any circular security assumption, there exist public-key
one-hop leveled homomorphic encryption schemes over `𝔽₂` (`SchemeLevel` under binary index encoding
and `SchemeLevelTwoB` under two-block one-hot index encoding) satisfying:
(i) fresh, evaluated, and reused-key adaptive correctness (`1 - negl(λ)`),
(ii) IND-CPA security against `poly(λ)`-time `𝓜`-admissible adversaries,
(iii) sub-polynomial `2^{Θ(√(log₂ λ))} = λ^{o(1)}` and `2^{Θ(log₂ λ / log₂ log₂ λ)} = λ^{o(1)}`
      evaluated ciphertexts independent of `L` and `|C|`, and
(iv) `poly(λ, L)` `KeyGen`, `poly(λ)` `Enc`, `Dec`, and `|sk|` independent of `L`, and
     `|C| · poly(λ, L)` `Eval`. -/
theorem ithm_lhe (𝓜 : CompModel)
    (hLPN : SubexpLowNoiseLPNAssumption 𝓜)
    (hPRM : QuasiPolyPRMLPNAssumption 𝓜) :
    let aBin := aPartB1 1
    let n₀Bin := n₀PartB1 1
    let cfgBin (lam : ℕ) := binCorCfgFamily (aBin lam) (n₀Bin lam)
    let schBin := mkLeveledHEScheme aBin n₀Bin (hn₀PartB1_pos 1) cfgBin
    let aTwoB := aPartB2 1
    let n₀TwoB := n₀PartB2 1
    let cfgTwoB (lam : ℕ) := twoBCorCfgFamily (aTwoB lam) (n₀TwoB lam)
    let schTwoB := mkLeveledHEScheme aTwoB n₀TwoB (hn₀PartB2_pos 1) cfgTwoB
    LeveledHESpec schBin 𝓜 ∧
    LeveledHESpec schTwoB 𝓜 ∧
    -- `|sk| = poly(λ)` independent of `L` for both schemes:
    (∃ C_sk d_sk : ℕ, ∀ lam : ℕ, 1 ≤ lam →
      n₀Bin lam * 2 ^ (aBin lam) + (2 ^ (aBin lam)) ^ 2 ≤ C_sk * lam ^ d_sk ∧
      n₀TwoB lam * 2 ^ (aTwoB lam) + (2 ^ (aTwoB lam)) ^ 2 ≤ C_sk * lam ^ d_sk) ∧
    -- Sub-polynomial evaluated ciphertext lengths `2^{Θ(√(log₂ λ))} = λ^{o(1)}` and `2^{Θ(log₂ λ / log₂ log₂ λ))} = λ^{o(1)}`:
    (∀ (lam : ℕ), 2 ^ 64 ≤ lam → ∀ L : ℕ,
      (2 : ℝ) ^ (1 * Real.sqrt (Real.logb 2 (lam : ℝ))) ≤ (schBin.ctEvalBitLen lam L : ℝ) ∧
      (schBin.ctEvalBitLen lam L : ℝ) ≤
        (2 : ℝ) ^ ((1 + 10 : ℝ) * Real.sqrt (Real.logb 2 (lam : ℝ))) ∧
      (2 : ℝ) ^ (1 * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ)))) ≤
        (schTwoB.ctEvalBitLen lam L : ℝ) ∧
      (schTwoB.ctEvalBitLen lam L : ℝ) ≤
        (2 : ℝ) ^ ((1 + 11 : ℝ) * (Real.logb 2 (lam : ℝ) / Real.logb 2 (Real.logb 2 (lam : ℝ))))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ L : ℕ,
      (schBin.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε ∧
      (schTwoB.ctEvalBitLen lam L : ℝ) ≤ (lam : ℝ) ^ ε) ∧
    -- Reused-key adaptive universal closure (`Informal Theorem 3(i)`) for both schemes:
    LeveledReusedKeySpec aBin n₀Bin (hn₀PartB1_pos 1) cfgBin
      (fun lam => kMajCalib (aBin lam))
      (fun lam => kNandCalib (aBin lam))
      (fun lam => binCorSpec (n₀ := n₀Bin lam) (haPartB1_ge8 1 lam))
      (fun lam _ => (2 ^ (aBin lam)) / (8 * aBin lam))
      (fun lam => (2 ^ (aBin lam)) / ((aBin lam) ^ 2)) ∧
    LeveledReusedKeySpec aTwoB n₀TwoB (hn₀PartB2_pos 1) cfgTwoB
      (fun lam => 2 ^ (aTwoB lam))
      (fun lam => 2 ^ (aTwoB lam))
      (fun lam => twoBCorSpec (aTwoB lam) (n₀TwoB lam))
      (fun lam _ => 3 * (2 ^ (aTwoB lam - 5)))
      (fun lam => Nat.floor ((2 / 1000 : ℝ) * ((2 ^ (aTwoB lam) : ℕ) : ℝ))) := by
  dsimp only [LeveledReusedKeySpec]
  have hb1 := cor_fhe_cpa_part_b1 𝓜 (c₁ := 1) (by norm_num)
  have hb2 := cor_fhe_cpa_part_b2 𝓜 (c₂ := 1) (by norm_num)
  obtain ⟨hlev1, _, ⟨C₁, d₁, hsk1⟩, hreuse1⟩ := hb1.2.1 hLPN hPRM
  obtain ⟨hlev2, _, ⟨C₂, d₂, hsk2⟩, hreuse2⟩ := hb2.2.1 hLPN hPRM
  refine ⟨hlev1, hlev2, ?_, ?_, ?_, hreuse1, hreuse2⟩
  · refine ⟨C₁ + C₂, d₁ + d₂, fun lam hlam1 => ?_⟩
    have hd1 : lam ^ d₁ ≤ lam ^ (d₁ + d₂) := Nat.pow_le_pow_right hlam1 (by omega)
    have hd2 : lam ^ d₂ ≤ lam ^ (d₁ + d₂) := Nat.pow_le_pow_right hlam1 (by omega)
    exact ⟨(hsk1 lam hlam1).trans (Nat.mul_le_mul (by omega) hd1),
           (hsk2 lam hlam1).trans (Nat.mul_le_mul (by omega) hd2)⟩
  · intro lam h64 L
    exact ⟨(hb1.1.1 lam h64 L).1, (hb1.1.1 lam h64 L).2,
           (hb2.1.2.1 lam h64 L).1, (hb2.1.2.1 lam h64 L).2⟩
  · intro ε hε
    obtain ⟨l₁, hl₁⟩ := hb1.1.2 ε hε
    obtain ⟨l₂, hl₂⟩ := hb2.1.2.2 ε hε
    exact ⟨max l₁ l₂, fun lam hlam L =>
      ⟨hl₁ lam ((le_max_left _ _).trans hlam) L,
       hl₂ lam ((le_max_right _ _).trans hlam) L⟩⟩

/-- **Informal Theorem 4 (Multi-Hop Fully Homomorphic Encryption, `ithm:fhe`, `intro.tex`):**
Under `Assumption 3.4` (`SubexpLowNoiseLPNAssumption 𝓜`) and `Assumption 6.6(1)`
(`CircPRMAssumption1 _ 𝓜`) for `SchemeFHE` — or `Assumption 6.6(2)` (`CircPRMAssumption2 _ 𝓜`)
for `SchemeBoot` — under either binary or two-block index encoding, there exists a public-key
multi-hop FHE scheme over `𝔽₂` satisfying `MultiHopFHESpec _ 𝓜`, `λ^{o(1)}`-bit evaluated
ciphertexts independent of circuit size and cumulative depth, and joint correctness `1 - negl(λ)`
across any polynomial sequence of adaptive multi-hop evaluations. -/
theorem ithm_fhe (𝓜 : CompModel) :
    let aBin := aPartB1 1
    let n₀Bin := n₀PartB1 1
    let cfgBin (lam : ℕ) := binCorCfgFamily (aBin lam) (n₀Bin lam)
    let cycBin := mkCyclicFHEScheme aBin n₀Bin (hn₀PartB1_pos 1) cfgBin
    let bootBin := mkBootFHEScheme aBin n₀Bin (haPartB1_pos 1) (hn₀PartB1_pos 1) cfgBin
    let aTwoB := aPartB2 1
    let n₀TwoB := n₀PartB2 1
    let cfgTwoB (lam : ℕ) := twoBCorCfgFamily (aTwoB lam) (n₀TwoB lam)
    let cycTwoB := mkCyclicFHEScheme aTwoB n₀TwoB (hn₀PartB2_pos 1) cfgTwoB
    let bootTwoB := mkBootFHEScheme aTwoB n₀TwoB (haPartB2_pos 1) (hn₀PartB2_pos 1) cfgTwoB
    -- (1) Binary `SchemeFHE` under Assumptions 3.4 & 6.6(1):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 binCorCfgFamily 𝓜 →
      MultiHopFHESpec cycBin 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (cycBin.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Bin lam) (2 ^ (aBin lam)) →
              CyclicFHEEvk (aBin lam) (n₀Bin lam) (cfgBin lam) →
              AdaptiveMultiHop (Ct (2 ^ (aBin lam)) (2 ^ (aBin lam))) 0 μ t C_tot,
            ((cyclicFHEKeyGen (hn₀PartB1_pos 1 lam) (cfgBin lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB1_pos 1 lam) pk b).bind (evalRef (cfgBin lam) evk.K_in))
                (fun C inCts => cyclicEvalHop (cfgBin lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) ∧
    -- (2) Binary `SchemeBoot` under Assumptions 3.4 & 6.6(2):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 binCorCfgFamily 𝓜 →
      MultiHopFHESpec bootBin 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (bootBin.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀Bin lam) (2 ^ (aBin lam)) →
              BootFHEEvk (aBin lam) (n₀Bin lam) (cfgBin lam) →
              AdaptiveMultiHop (Ct (2 ^ (aBin lam)) (2 ^ (aBin lam))) 0 μ t C_tot,
            ((bootFHEKeyGen (hn₀PartB1_pos 1 lam) (cfgBin lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB1_pos 1 lam) pk b).bind (bootInConvert (cfgBin lam) evk))
                (fun C inCts => bootEvalHop (haPartB1_pos 1 lam) (cfgBin lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) ∧
    -- (3) Two-block `SchemeFHE` under Assumptions 3.4 & 6.6(1):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption1 twoBCorCfgFamily 𝓜 →
      MultiHopFHESpec cycTwoB 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (cycTwoB.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀TwoB lam) (2 ^ (aTwoB lam)) →
              CyclicFHEEvk (aTwoB lam) (n₀TwoB lam) (cfgTwoB lam) →
              AdaptiveMultiHop (Ct (2 ^ (aTwoB lam)) (2 ^ (aTwoB lam))) 0 μ t C_tot,
            ((cyclicFHEKeyGen (hn₀PartB2_pos 1 lam) (cfgTwoB lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB2_pos 1 lam) pk b).bind (evalRef (cfgTwoB lam) evk.K_in))
                (fun C inCts => cyclicEvalHop (cfgTwoB lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) ∧
    -- (4) Two-block `SchemeBoot` under Assumptions 3.4 & 6.6(2):
    (SubexpLowNoiseLPNAssumption 𝓜 → CircPRMAssumption2 twoBCorCfgFamily 𝓜 →
      MultiHopFHESpec bootTwoB 𝓜 ∧
      (∀ ε : ℝ, 0 < ε → ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
        (bootTwoB.ctEvalBitLen lam : ℝ) ≤ (lam : ℝ) ^ ε) ∧
      (∀ dIn dHops dSize : ℕ, ∃ errAdapt : ℕ → ℝ,
        IsNegligible errAdapt ∧
        ∀ (lam μ t C_tot : ℕ), μ ≤ lam ^ dIn → t ≤ lam ^ dHops → C_tot ≤ lam ^ dSize →
          ∀ strategy : PubKey (n₀TwoB lam) (2 ^ (aTwoB lam)) →
              BootFHEEvk (aTwoB lam) (n₀TwoB lam) (cfgTwoB lam) →
              AdaptiveMultiHop (Ct (2 ^ (aTwoB lam)) (2 ^ (aTwoB lam))) 0 μ t C_tot,
            ((bootFHEKeyGen (hn₀PartB2_pos 1 lam) (cfgTwoB lam)).bind fun ⟨pk, evk, sk⟩ =>
              execAdaptiveMultiHop
                (fun b => (encDist (hn₀PartB2_pos 1 lam) pk b).bind (bootInConvert (cfgTwoB lam) evk))
                (fun C inCts => bootEvalHop (haPartB2_pos 1 lam) (cfgTwoB lam) evk C inCts)
                (decWithKey sk.2)
                Fin.elim0 Fin.elim0 (strategy pk evk)).prob (fun ok => ok = false) ≤
              errAdapt lam)) :=
  let hb1 := cor_fhe_cpa_part_b1 𝓜 (c₁ := 1) (by norm_num)
  let hb2 := cor_fhe_cpa_part_b2 𝓜 (c₂ := 1) (by norm_num)
  ⟨hb1.2.2.1, hb1.2.2.2, hb2.2.2.1, hb2.2.2.2⟩






section AlignmentAdditions
open scoped BigOperators
open Finset Filter

/-! ### 2. Linear-Circuit Padding & Balanced Binary XOR Tree Compiler (`Security.lean`, `construction.tex:126`) -/

lemma isLinear_padOne {μ L : ℕ} {C : LayeredCircuit μ L} (hC : C.IsLinear) :
    C.padOne.IsLinear := by
  have hno : ∀ (t : ℕ) (ht : t < L) (j' : Fin (C.width (⟨t, ht⟩ : Fin L).succ)) i₀ i₁,
      C.gates ⟨t, ht⟩ j' = .nandGate i₀ i₁ → False := by
    intro t ht j' i₀ i₁ hEq
    have hl := hC ⟨t, ht⟩ j'
    rw [hEq] at hl
    exact hl
  intro τ j
  dsimp only [LayeredCircuit.padOne]
  split_ifs with h
  · dsimp only
    split
    · trivial
    · trivial
    · rename_i heq
      exact hno τ.1 h _ _ _ heq
  · trivial

lemma isLinear_padAdd {μ L' : ℕ} {C : LayeredCircuit μ L'} (hC : C.IsLinear) :
    ∀ k : ℕ, (C.padAdd k).IsLinear
  | 0 => hC
  | k + 1 => isLinear_padOne (isLinear_padAdd hC k)

lemma isLinear_castDepth {μ L₁ L₂ : ℕ} (h : L₁ = L₂) {C : LayeredCircuit μ L₁}
    (hC : C.IsLinear) : (C.castDepth h).IsLinear := by
  subst h; exact hC

lemma isLinear_padToDepth {μ L' L : ℕ} (hL : L' ≤ L) {C : LayeredCircuit μ L'}
    (hC : C.IsLinear) : (C.padToDepth hL).IsLinear :=
  isLinear_castDepth _ (isLinear_padAdd hC (L - L'))

/-- Padding and total-evaluation-cost consequence of `LinearLeveledHESpec`:
every `𝔽₂`-linear circuit `C : LayeredCircuit μ L'` of depth `L' ≤ L` evaluates via `C.padToDepth hL'`
with negligible error, and `scheme.circuitEvalTime lam L μ (C.padToDepth hL').size` is bounded by
`C_tot * (lam + L + μ + C.size + 1) ^ d_tot`. -/
theorem linearLeveledHESpec_pad_and_circuitEvalTime {scheme : LeveledHEScheme} {𝓜 : CompModel}
    (hspec : LinearLeveledHESpec scheme 𝓜) :
    (∀ (dL dS : ℕ),
      ∃ errEval : ℕ → ℝ, IsNegligible errEval ∧
        ∀ (lam L L' μ : ℕ) (_hμ : 1 ≤ μ) (hL' : L' ≤ L), L ≤ lam ^ dL →
          ∀ (C : LayeredCircuit μ L'), C.IsLinear → C.size ≤ lam ^ dS →
            ∀ (b : Fin μ → F2),
              ((scheme.keygen lam L).bind fun ⟨pk, evk, sk⟩ =>
                (FinDist.piFin fun i => scheme.enc pk (b i)).bind fun cts =>
                  (scheme.eval evk (C.padToDepth hL') cts).map fun ctC => (sk, ctC)).prob
                  (fun p => scheme.decEval p.1 p.2 ≠ C.eval b) ≤ errEval lam) ∧
    (∃ (C_tot d_tot : ℕ), ∀ (lam L L' μ : ℕ) (hL' : L' ≤ L) (C : LayeredCircuit μ L'), 1 ≤ lam →
      scheme.circuitEvalTime lam L μ (C.padToDepth hL').size ≤
        C_tot * (lam + L + μ + C.size + 1) ^ d_tot) := by
  refine ⟨?_, ?_⟩
  · intro dL dS
    obtain ⟨_, err1, _, herr1, hcorr1⟩ := hspec.1 dL (dS + dL + 1)
    let errPad (lam : ℕ) : ℝ := if lam < 2 then 1 else err1 lam
    refine ⟨errPad, ?_, fun lam L L' μ hμ hL' hL C hLin hS b => ?_⟩
    · intro c
      obtain ⟨lam₀, h₀⟩ := herr1 c
      refine ⟨max 2 lam₀, fun lam hlam => ?_⟩
      dsimp [errPad]; rw [if_neg (by omega)]
      exact h₀ lam ((le_max_right 2 lam₀).trans hlam)
    · by_cases hlt : lam < 2
      · dsimp [errPad]; rw [if_pos hlt]; exact FinDist.prob_le_one _ _
      · dsimp [errPad]; rw [if_neg hlt]
        have h2 : 2 ≤ lam := by omega
        have hlam1 : 1 ≤ lam := by omega
        have hpad_size : (C.padToDepth hL').size ≤ lam ^ (dS + dL + 1) := by
          rw [LayeredCircuit.size_padToDepth]
          have hd1 : lam ^ dS ≤ lam ^ (dS + dL) := Nat.pow_le_pow_right hlam1 (by omega)
          have hd2 : lam ^ dL ≤ lam ^ (dS + dL) := Nat.pow_le_pow_right hlam1 (by omega)
          calc
            C.size + (L - L') ≤ lam ^ dS + lam ^ dL := Nat.add_le_add hS ((Nat.sub_le L L').trans hL)
            _ ≤ lam ^ (dS + dL) + lam ^ (dS + dL) := Nat.add_le_add hd1 hd2
            _ = 2 * lam ^ (dS + dL) := (two_mul _).symm
            _ ≤ lam * lam ^ (dS + dL) := Nat.mul_le_mul_right _ h2
            _ = lam ^ (dS + dL + 1) := by rw [pow_succ, mul_comm]
        have hev := (hcorr1 lam L μ hμ hL (C.padToDepth hL')
          (isLinear_padToDepth hL' hLin) hpad_size b).2
        rwa [LayeredCircuit.eval_padToDepth] at hev
  · obtain ⟨C_ef, d_ef, hef⟩ := hspec.2.2.1
    refine ⟨2 * C_ef, d_ef + 1, fun lam L L' μ hL' C hlam => ?_⟩
    dsimp [LeveledHEScheme.circuitEvalTime]
    rw [LayeredCircuit.size_padToDepth]
    let B := lam + L + μ + C.size + 1
    have hg : scheme.gateEvalTime lam L ≤ C_ef * B ^ d_ef :=
      (hef lam L hlam).2.2.2.trans
        (Nat.mul_le_mul_left C_ef (Nat.pow_le_pow_left (by dsimp [B]; omega) d_ef))
    have hm : μ + (C.size + (L - L')) + 1 ≤ 2 * B := by dsimp [B]; omega
    calc
      (μ + (C.size + (L - L')) + 1) * scheme.gateEvalTime lam L
        ≤ (2 * B) * (C_ef * B ^ d_ef) := Nat.mul_le_mul hm hg
      _ = 2 * C_ef * B ^ (d_ef + 1) := by rw [pow_succ]; ring

private def prependWidth {m' k : ℕ} (m : ℕ) (C : LayeredCircuit m' k) : Fin ((k + 1) + 1) → ℕ
  | ⟨0, _⟩ => m
  | ⟨t + 1, ht⟩ => C.width ⟨t, by omega⟩

private def prependLayer {m m' k : ℕ}
    (gates0 : Fin m' → GateOp m) (C : LayeredCircuit m' k) :
    LayeredCircuit m (k + 1) where
  width := prependWidth m C
  width_zero := rfl
  width_last_pos := C.width_last_pos
  gates
    | ⟨0, _⟩ => fun j => gates0 (Fin.cast C.width_zero j)
    | ⟨t + 1, ht⟩ => C.gates ⟨t, by omega⟩
  outWire := C.outWire

private lemma layerVals_prependLayer {m m' k : ℕ}
    (gates0 : Fin m' → GateOp m) (C : LayeredCircuit m' k) (inp : Fin m → F2) :
    ∀ (t : ℕ) (ht : t < k + 1),
      (prependLayer gates0 C).layerVals inp ⟨t + 1, Nat.succ_lt_succ ht⟩ =
        C.layerVals (fun j => LayeredCircuit.evalGate inp (gates0 j)) ⟨t, ht⟩
  | 0, _ => by
      ext j
      conv_lhs => unfold LayeredCircuit.layerVals
      conv_rhs => unfold LayeredCircuit.layerVals
      dsimp only [prependLayer]
      unfold LayeredCircuit.layerVals
      rfl
  | t + 1, ht => by
      have ih := layerVals_prependLayer gates0 C inp t (by omega)
      ext j
      conv_lhs => unfold LayeredCircuit.layerVals
      conv_rhs => unfold LayeredCircuit.layerVals
      rw [ih]
      rfl

private lemma eval_prependLayer {m m' k : ℕ}
    (gates0 : Fin m' → GateOp m) (C : LayeredCircuit m' k) (inp : Fin m → F2) :
    (prependLayer gates0 C).eval inp =
      C.eval (fun j => LayeredCircuit.evalGate inp (gates0 j)) :=
  congrFun (layerVals_prependLayer gates0 C inp k (Nat.lt_succ_self k)) C.outWire

private lemma size_prependLayer {m m' k : ℕ}
    (gates0 : Fin m' → GateOp m) (C : LayeredCircuit m' k) :
    (prependLayer gates0 C).size = m' + C.size := by
  unfold LayeredCircuit.size
  rw [Fin.sum_univ_succ]
  have h0 : (prependLayer gates0 C).width (0 : Fin (k + 1)).succ = m' := C.width_zero
  have hs : ∀ τ : Fin k, (prependLayer gates0 C).width τ.succ.succ = C.width τ.succ :=
    fun _ => rfl
  rw [h0]
  simp_rw [hs]

private lemma isLinear_prependLayer {m m' k : ℕ}
    {gates0 : Fin m' → GateOp m} {C : LayeredCircuit m' k}
    (hg : ∀ j, (gates0 j).IsLinear) (hC : C.IsLinear) :
    (prependLayer gates0 C).IsLinear := by
  intro τ
  rcases τ with ⟨_ | t, ht⟩
  · intro j; exact hg (Fin.cast C.width_zero j)
  · intro j; exact hC ⟨t, by omega⟩ j

private def pairXorGates (m : ℕ) (j : Fin ((m + 1) / 2)) : GateOp m :=
  if h : 2 * j.1 + 1 < m then
    .xorGate ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, h⟩
  else
    .pass ⟨2 * j.1, by omega⟩

private lemma isLinear_pairXorGates (m : ℕ) (j : Fin ((m + 1) / 2)) :
    (pairXorGates m j).IsLinear := by
  dsimp [pairXorGates]
  split_ifs <;> trivial

private lemma sum_evalGate_pairXorGates :
    ∀ (m : ℕ) (inp : Fin m → F2),
      (∑ j : Fin ((m + 1) / 2), LayeredCircuit.evalGate inp (pairXorGates m j)) =
        ∑ i : Fin m, inp i
  | 0, _ => by simp
  | 1, inp => by
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp [pairXorGates, LayeredCircuit.evalGate]
  | m + 2, inp => by
      have hdiv : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      let e : Fin ((m + 1) / 2 + 1) ≃ Fin ((m + 2 + 1) / 2) := finCongr hdiv.symm
      have hsum_e :
          (∑ j : Fin ((m + 2 + 1) / 2), LayeredCircuit.evalGate inp (pairXorGates (m + 2) j)) =
          (LayeredCircuit.evalGate inp (pairXorGates (m + 2) (e 0))) +
            ∑ j' : Fin ((m + 1) / 2),
              LayeredCircuit.evalGate inp (pairXorGates (m + 2) (e j'.succ)) := by
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      rw [hsum_e]
      have h0 :
          LayeredCircuit.evalGate inp (pairXorGates (m + 2) (e 0)) =
            inp 0 + inp (Fin.succ 0) := by
        have h0v : (e 0).1 = 0 := rfl
        dsimp only [pairXorGates]
        rw [dif_pos (by omega : 2 * (e 0).1 + 1 < m + 2)]
        dsimp only [LayeredCircuit.evalGate]
        have hi0 : (⟨2 * (e 0).1, by omega⟩ : Fin (m + 2)) = 0 := by ext; simp [h0v]
        have hi1 : (⟨2 * (e 0).1 + 1, by omega⟩ : Fin (m + 2)) = Fin.succ 0 := by ext; simp [h0v]
        rw [hi0, hi1]
      have hsucc : ∀ j' : Fin ((m + 1) / 2),
          LayeredCircuit.evalGate inp (pairXorGates (m + 2) (e j'.succ)) =
            LayeredCircuit.evalGate (fun i : Fin m => inp i.succ.succ) (pairXorGates m j') := by
        intro j'
        have hval : (e j'.succ).1 = j'.1 + 1 := rfl
        dsimp only [pairXorGates]
        by_cases hlt : 2 * j'.1 + 1 < m
        · rw [dif_pos (by omega : 2 * (e j'.succ).1 + 1 < m + 2), dif_pos hlt]
          rfl
        · rw [dif_neg (by omega : ¬ (2 * (e j'.succ).1 + 1 < m + 2)), dif_neg hlt]
          rfl
      simp_rw [h0, hsucc, sum_evalGate_pairXorGates m (fun i => inp i.succ.succ)]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc]

private def xorTreeOfPow : ∀ (k m : ℕ), 1 ≤ m → m ≤ 2 ^ k → LayeredCircuit m k
  | 0, m, hm1, _ =>
      { width := fun _ => m
        width_zero := rfl
        width_last_pos := hm1
        gates := fun τ => Fin.elim0 τ
        outWire := ⟨0, hm1⟩ }
  | k + 1, m, _hm1, hmk =>
      let m' := (m + 1) / 2
      have hm'1 : 1 ≤ m' := by dsimp [m']; omega
      have hm'k : m' ≤ 2 ^ k := by
        dsimp [m']
        rw [pow_succ'] at hmk
        omega
      prependLayer (pairXorGates m) (xorTreeOfPow k m' hm'1 hm'k)

private lemma xorTreeOfPow_props :
    ∀ (k m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ 2 ^ k),
      (xorTreeOfPow k m hm1 hmk).IsLinear ∧
      (xorTreeOfPow k m hm1 hmk).size ≤ 2 * (m - 1) + k ∧
      ∀ inp : Fin m → F2, (xorTreeOfPow k m hm1 hmk).eval inp = ∑ i : Fin m, inp i
  | 0, m, hm1, hmk => by
      have hm_eq : m = 1 := by simp at hmk; omega
      subst hm_eq
      refine ⟨fun τ => Fin.elim0 τ, by simp [xorTreeOfPow, LayeredCircuit.size], fun inp => ?_⟩
      rw [Fin.sum_univ_one]
      dsimp only [LayeredCircuit.eval, xorTreeOfPow]
      unfold LayeredCircuit.layerVals
      rfl
  | k + 1, m, hm1, hmk => by
      let m' := (m + 1) / 2
      have hm'1 : 1 ≤ m' := by dsimp [m']; omega
      have hm'k : m' ≤ 2 ^ k := by dsimp [m']; rw [pow_succ'] at hmk; omega
      obtain ⟨hlin, hsz, hev⟩ := xorTreeOfPow_props k m' hm'1 hm'k
      refine ⟨isLinear_prependLayer (isLinear_pairXorGates m) hlin, ?_, fun inp => ?_⟩
      · rw [xorTreeOfPow, size_prependLayer]
        dsimp [m'] at hsz ⊢
        omega
      · rw [xorTreeOfPow, eval_prependLayer, hev, sum_evalGate_pairXorGates]

private def remapGateOpB5 {w w' : ℕ} (f : Fin w → Fin w') : GateOp w → GateOp w'
  | .pass i => .pass (f i)
  | .xorGate i₀ i₁ => .xorGate (f i₀) (f i₁)
  | .nandGate i₀ i₁ => .nandGate (f i₀) (f i₁)

private def pullInputsWidth {m k : ℕ} (B : ℕ) (C : LayeredCircuit m (k + 1)) :
    Fin ((k + 1) + 1) → ℕ
  | ⟨0, _⟩ => B
  | ⟨t + 1, ht⟩ => C.width ⟨t + 1, ht⟩

private def pullInputsCircuit {B m : ℕ} (hB : 1 ≤ B) (sel : Fin m → Fin B) :
    ∀ {k : ℕ}, LayeredCircuit m k → LayeredCircuit B k
  | 0, C =>
      { width := fun _ => B
        width_zero := rfl
        width_last_pos := hB
        gates := fun τ => Fin.elim0 τ
        outWire := sel (Fin.cast C.width_zero C.outWire) }
  | _ + 1, C =>
      { width := pullInputsWidth B C
        width_zero := rfl
        width_last_pos := C.width_last_pos
        gates
          | ⟨0, h0⟩ => fun j =>
              remapGateOpB5 (fun i => sel (Fin.cast C.width_zero i)) (C.gates ⟨0, h0⟩ j)
          | ⟨t + 1, ht⟩ => C.gates ⟨t + 1, ht⟩
        outWire := C.outWire }

private lemma pullInputsCircuit_props {B m : ℕ} (hB : 1 ≤ B) (sel : Fin m → Fin B) :
    ∀ {k : ℕ} (C : LayeredCircuit m k),
      (C.IsLinear → (pullInputsCircuit hB sel C).IsLinear) ∧
      (pullInputsCircuit hB sel C).size = C.size ∧
      ∀ x : Fin B → F2, (pullInputsCircuit hB sel C).eval x = C.eval (fun i => x (sel i))
  | 0, C =>
      ⟨fun _ τ => Fin.elim0 τ,
       by simp [pullInputsCircuit, LayeredCircuit.size],
       fun _ => by
         unfold LayeredCircuit.eval pullInputsCircuit
         conv_lhs => unfold LayeredCircuit.layerVals
         conv_rhs => unfold LayeredCircuit.layerVals
         rfl⟩
  | k + 1, C => by
      refine ⟨?_, ?_, ?_⟩
      · intro hLin τ
        rcases τ with ⟨_ | t, ht⟩
        · intro j
          have h0 : (C.gates ⟨0, ht⟩ j).IsLinear := hLin ⟨0, ht⟩ j
          dsimp only [pullInputsCircuit]
          rcases hg : C.gates ⟨0, ht⟩ j with i | ⟨i₀, i₁⟩ | ⟨i₀, i₁⟩
          · trivial
          · trivial
          · rw [hg] at h0; exact h0
        · intro j; exact hLin ⟨t + 1, ht⟩ j
      · rfl
      · intro x
        have hlay : ∀ (t : ℕ) (ht : t < k + 1),
            (pullInputsCircuit hB sel C).layerVals x ⟨t + 1, Nat.succ_lt_succ ht⟩ =
              C.layerVals (fun i => x (sel i)) ⟨t + 1, Nat.succ_lt_succ ht⟩ := by
          intro t
          induction t with
          | zero =>
              intro ht
              ext j
              conv_lhs => unfold LayeredCircuit.layerVals
              conv_rhs => unfold LayeredCircuit.layerVals
              dsimp only [pullInputsCircuit]
              conv_lhs => unfold LayeredCircuit.layerVals
              conv_rhs => unfold LayeredCircuit.layerVals
              cases C.gates ⟨0, ht⟩ j <;> rfl
          | succ t ih =>
              intro ht
              ext j
              conv_lhs => unfold LayeredCircuit.layerVals
              conv_rhs => unfold LayeredCircuit.layerVals
              rw [ih (by omega)]
              rfl
        exact congrFun (hlay k (Nat.lt_succ_self k)) C.outWire

/-- Balanced binary XOR tree on `B ≥ 1` inputs of exact depth `L = ⌈log₂ B⌉ = Nat.clog 2 B`,
size `≤ 3 * B`, `IsLinear`, computing `∑ i : Fin B, x i` (`construction.tex:126`). -/
def balancedXorTree {B : ℕ} (hB : 1 ≤ B) : LayeredCircuit B (Nat.clog 2 B) :=
  xorTreeOfPow (Nat.clog 2 B) B hB (Nat.le_pow_clog (by decide : 1 < 2) B)

/-- Compile any non-zero `B`-input `𝔽₂`-linear form `x ↦ ∑ i : Fin B, c i * x i` (`∃ i, c i ≠ 0`)
into a balanced binary XOR tree `LayeredCircuit B (Nat.clog 2 B)` of exact depth `L = ⌈log₂ B⌉`
and size `≤ 3 * B` (`construction.tex:126`). -/
def compileLinearForm {B : ℕ} (hB : 1 ≤ B) (c : Fin B → F2) (hc : ∃ i, c i ≠ 0) :
    LayeredCircuit B (Nat.clog 2 B) :=
  let S : Finset (Fin B) := Finset.univ.filter (fun i => c i ≠ 0)
  have hS_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr (let ⟨i₀, hi₀⟩ := hc; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩)
  have hS_le : S.card ≤ B := (Finset.card_le_univ S).trans_eq (Fintype.card_fin B)
  have hclog : Nat.clog 2 S.card ≤ Nat.clog 2 B := Nat.clog_mono_right 2 hS_le
  let eS : {i // i ∈ S} ≃ Fin S.card := S.equivFin
  let sel : Fin S.card → Fin B := fun k => (eS.symm k).1
  (pullInputsCircuit hB sel (balancedXorTree hS_pos)).padToDepth hclog

theorem compileLinearForm_spec {B : ℕ} (hB : 1 ≤ B) (c : Fin B → F2) (hc : ∃ i, c i ≠ 0) :
    (compileLinearForm hB c hc).IsLinear ∧
    (compileLinearForm hB c hc).size ≤ 3 * B ∧
    (∀ x : Fin B → F2, (compileLinearForm hB c hc).eval x = ∑ i : Fin B, c i * x i) ∧
    -- Arbitrary (possibly zero) linear form compiles in depth `max 1 (Nat.clog 2 B)` and size `≤ 3 * B`:
    (∀ c' : Fin B → F2, ∃ C : LayeredCircuit B (max 1 (Nat.clog 2 B)),
      C.IsLinear ∧ C.size ≤ 3 * B ∧ ∀ x : Fin B → F2, C.eval x = ∑ i : Fin B, c' i * x i) := by
  have hclogB_le : Nat.clog 2 B ≤ B :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  have hcore : ∀ (c' : Fin B → F2) (hc' : ∃ i, c' i ≠ 0),
      (compileLinearForm hB c' hc').IsLinear ∧
      (compileLinearForm hB c' hc').size ≤ 2 * (B - 1) + Nat.clog 2 B ∧
      ∀ x : Fin B → F2, (compileLinearForm hB c' hc').eval x = ∑ i : Fin B, c' i * x i := by
    intro c' hc'
    let S : Finset (Fin B) := Finset.univ.filter (fun i => c' i ≠ 0)
    have hS_pos : 1 ≤ S.card :=
      Finset.card_pos.mpr (let ⟨i₀, hi₀⟩ := hc'; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩)
    have hS_le : S.card ≤ B := (Finset.card_le_univ S).trans_eq (Fintype.card_fin B)
    have hclog : Nat.clog 2 S.card ≤ Nat.clog 2 B := Nat.clog_mono_right 2 hS_le
    let eS : {i // i ∈ S} ≃ Fin S.card := S.equivFin
    let sel : Fin S.card → Fin B := fun k => (eS.symm k).1
    obtain ⟨hT_lin, hT_sz, hT_ev⟩ :=
      xorTreeOfPow_props (Nat.clog 2 S.card) S.card hS_pos (Nat.le_pow_clog (by decide : 1 < 2) S.card)
    obtain ⟨hP_lin, hP_sz, hP_ev⟩ := pullInputsCircuit_props hB sel (balancedXorTree hS_pos)
    refine ⟨isLinear_padToDepth hclog (hP_lin hT_lin), ?_, ?_⟩
    · change ((pullInputsCircuit hB sel (balancedXorTree hS_pos)).padToDepth hclog).size ≤ _
      rw [LayeredCircuit.size_padToDepth, hP_sz]
      change (xorTreeOfPow _ _ _ _).size + (Nat.clog 2 B - Nat.clog 2 S.card) ≤ _
      omega
    · intro x
      change ((pullInputsCircuit hB sel (balancedXorTree hS_pos)).padToDepth hclog).eval x = _
      rw [LayeredCircuit.eval_padToDepth, hP_ev,
        show balancedXorTree hS_pos = xorTreeOfPow _ _ _ _ from rfl, hT_ev]
      have hsum_S : (∑ k : Fin S.card, x (sel k)) = ∑ i ∈ S, x i := by
        rw [← Finset.sum_attach S]
        exact Equiv.sum_comp eS.symm (fun z => x z.1)
      rw [hsum_S]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hne : c' i ≠ 0 := (Finset.mem_filter.mp hi).2
        rcases f2_eq_zero_or_one (c' i) with h0 | h1
        · exact (hne h0).elim
        · rw [h1, one_mul]
      · intro i _ hnot
        have h0 : c' i = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [h0, zero_mul]
  obtain ⟨hc_lin, hc_sz, hc_ev⟩ := hcore c hc
  refine ⟨hc_lin, by omega, hc_ev, fun c' => ?_⟩
  by_cases hc' : ∃ i, c' i ≠ 0
  · obtain ⟨hl', hs', he'⟩ := hcore c' hc'
    refine ⟨(compileLinearForm hB c' hc').padToDepth (le_max_right 1 _),
      isLinear_padToDepth (le_max_right 1 _) hl', ?_, fun x => ?_⟩
    · rw [LayeredCircuit.size_padToDepth]
      by_cases hB2 : 2 ≤ B
      · have hcl1 : 1 ≤ Nat.clog 2 B := by
          by_contra h0
          have hle0 : Nat.clog 2 B ≤ 0 := by omega
          have := (Nat.le_pow_clog (by decide : 1 < 2) B).trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) hle0)
          omega
        omega
      · have hB1_eq : B = 1 := by omega
        subst hB1_eq
        simp only [Nat.clog_one_right] at hs' ⊢
        omega
    · rw [LayeredCircuit.eval_padToDepth]
      exact he' x
  · push Not at hc'
    let C0 : LayeredCircuit B 1 :=
      { width
          | ⟨0, _⟩ => B
          | ⟨_ + 1, _⟩ => 1
        width_zero := rfl
        width_last_pos := Nat.zero_lt_one
        gates
          | ⟨0, _⟩ => fun _ => .xorGate ⟨0, hB⟩ ⟨0, hB⟩
        outWire := ⟨0, Nat.zero_lt_one⟩ }
    refine ⟨C0.padToDepth (le_max_left 1 _), ?_, ?_, ?_⟩
    · refine isLinear_padToDepth (le_max_left 1 _) ?_
      intro τ; rcases τ with ⟨_ | t, ht⟩
      · intro _; trivial
      · omega
    · rw [LayeredCircuit.size_padToDepth]
      have hC0_sz : C0.size = 1 := by
        unfold LayeredCircuit.size; rw [Fin.sum_univ_one]; rfl
      rw [hC0_sz]
      omega
    · intro x
      rw [LayeredCircuit.eval_padToDepth]
      have hev0 : C0.eval x = x ⟨0, hB⟩ + x ⟨0, hB⟩ := by
        unfold LayeredCircuit.eval
        unfold LayeredCircuit.layerVals
        dsimp only [C0, LayeredCircuit.evalGate]
        unfold LayeredCircuit.layerVals
        rfl
      rw [hev0, f2_add_self]
      symm
      exact Finset.sum_eq_zero fun i _ => by rw [hc' i, zero_mul]


/-! ### 4. Two-Block Gate Lookup Bounds (`a ≥ 8`) & `Λ` Growth (`Security.lean`, `security.tex:141`) -/

private lemma choose_div_choose_eq_prod_b5 {n M : ℕ} :
    ∀ (s : ℕ), s ≤ M →
      ((n.choose s : ℝ)) / ((M.choose s : ℝ)) =
        ∏ u ∈ Finset.range s, (((n - u : ℕ) : ℝ) / ((M - u : ℕ) : ℝ))
  | 0, _ => by simp
  | s + 1, hs1 => by
      have hs : s ≤ M := by omega
      rw [Finset.prod_range_succ, ← choose_div_choose_eq_prod_b5 s hs]
      have hn_id : (n.choose (s + 1) : ℝ) =
          (((n - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (n.choose s : ℝ) := by
        have hreal : ((n.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
            ((n.choose s : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq n s
        have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hs_pos.ne']
        linarith only [hreal]
      have hM_id : (M.choose (s + 1) : ℝ) =
          (((M - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * (M.choose s : ℝ) := by
        have hreal : ((M.choose (s + 1) : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) =
            ((M.choose s : ℕ) : ℝ) * ((M - s : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq M s
        have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hs_pos.ne']
        linarith only [hreal]
      have hMs_pos : (0 : ℝ) < ((M - s : ℕ) : ℝ) := by
        have : 0 < M - s := by omega
        exact_mod_cast this
      have hMc_pos : (0 : ℝ) < (M.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
      have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      rw [hn_id, hM_id]
      field_simp [hMs_pos.ne', hMc_pos.ne', hs_pos.ne']

private lemma prod_range_mul_blocks_b5 (f : ℕ → ℝ) (m : ℕ) :
    ∀ B : ℕ,
      (∏ u ∈ Finset.range (B * m), f u) =
        ∏ b ∈ Finset.range B, ∏ r ∈ Finset.range m, f (b * m + r)
  | 0 => by simp
  | B + 1 => by
      rw [Nat.succ_mul, Finset.prod_range_add, prod_range_mul_blocks_b5 f m B,
        Finset.prod_range_succ]

private lemma trap_subblock_sq_le {A B m : ℕ} (hB2 : 2 ≤ B) (hBA : B ≤ A) (hm1 : 1 ≤ m)
    {q : ℝ} (hq0 : 0 ≤ q) :
    (∏ r ∈ Finset.range m,
      ((((A * m - r : ℕ) : ℝ) / ((B * m - r : ℕ) : ℝ)) * q)) ^ 2 ≤
      ((((A : ℝ) / (B : ℝ)) * (((A - 1 : ℕ) : ℝ) / ((B - 1 : ℕ) : ℝ))) * q ^ 2) ^ m := by
  let g (r : ℕ) : ℝ := (((A * m - r : ℕ) : ℝ) / ((B * m - r : ℕ) : ℝ)) * q
  let U : ℝ := (((A : ℝ) / (B : ℝ)) * (((A - 1 : ℕ) : ℝ) / ((B - 1 : ℕ) : ℝ))) * q ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by
    have : 0 < B - 1 := by omega
    exact_mod_cast this
  have hA1_eq : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
  have hB1_eq : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
  have hg_pair : ∀ r : ℕ, r ≤ m → g r * g (m - r) ≤ U := by
    intro r hrm
    have hrBm : r ≤ B * m := by nlinarith only [hB2, hrm]
    have hmrBm : m - r ≤ B * m :=
      (Nat.sub_le m r).trans (Nat.le_mul_of_pos_left m (by omega))
    have hrAm : r ≤ A * m := hrBm.trans (Nat.mul_le_mul_right m hBA)
    have hmrAm : m - r ≤ A * m := hmrBm.trans (Nat.mul_le_mul_right m hBA)
    have hd1 : (0 : ℝ) < ((B * m - r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by nlinarith only [hB2, hm1, hrm]))
    have hd2 : (0 : ℝ) < ((B * m - (m - r) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by
        have hle : m - r ≤ m := Nat.sub_le m r
        nlinarith only [hB2, hm1, hle]))
    dsimp [g, U]
    rw [show ((((A * m - r : ℕ) : ℝ) / ((B * m - r : ℕ) : ℝ)) * q) *
        ((((A * m - (m - r) : ℕ) : ℝ) / ((B * m - (m - r) : ℕ) : ℝ)) * q) =
      ((((A * m - r : ℕ) : ℝ) / ((B * m - r : ℕ) : ℝ)) *
        (((A * m - (m - r) : ℕ) : ℝ) / ((B * m - (m - r) : ℕ) : ℝ))) * q ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg q)
    rw [div_mul_div_comm, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hd1 hd2) (mul_pos hB_pos hB1_pos)]
    rw [Nat.cast_sub hrAm, Nat.cast_sub hmrAm, Nat.cast_sub hrBm, Nat.cast_sub hmrBm,
      Nat.cast_sub hrm, hA1_eq, hB1_eq]
    push_cast
    have hid :
        ((A : ℝ) * ((A : ℝ) - 1)) *
          (((B : ℝ) * (m : ℝ) - (r : ℝ)) * ((B : ℝ) * (m : ℝ) - ((m : ℝ) - (r : ℝ)))) -
        (((A : ℝ) * (m : ℝ) - (r : ℝ)) * ((A : ℝ) * (m : ℝ) - ((m : ℝ) - (r : ℝ)))) *
          ((B : ℝ) * ((B : ℝ) - 1)) =
        (r : ℝ) * ((m : ℝ) - (r : ℝ)) * (((A : ℝ) - (B : ℝ)) * ((A : ℝ) + (B : ℝ) - 1)) := by
      ring
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
    have hBA_r : (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hBA
    have hB2_r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
    have hnn : 0 ≤ (r : ℝ) * ((m : ℝ) - (r : ℝ)) * (((A : ℝ) - (B : ℝ)) * ((A : ℝ) + (B : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith only [hr_le]))
        (mul_nonneg (by linarith only [hBA_r]) (by linarith only [hBA_r, hB2_r]))
    linarith only [hid, hnn]
  have hg00 : g 0 * g 0 ≤ U := by
    have hpair0 := hg_pair 0 (Nat.zero_le m)
    have hg0_le_gm : g 0 ≤ g m := by
      dsimp [g]
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have hd0 : (0 : ℝ) < ((B * m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm1)
      have hdm : (0 : ℝ) < ((B * m - m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by nlinarith only [hB2, hm1]))
      rw [div_le_div_iff₀ hd0 hdm,
        Nat.cast_sub (show m ≤ A * m by nlinarith only [hB2, hBA, hm1]),
        Nat.cast_sub (show m ≤ B * m by nlinarith only [hB2, hm1])]
      push_cast
      have hid0 : ((A : ℝ) * (m : ℝ) - (m : ℝ)) * ((B : ℝ) * (m : ℝ)) -
          ((A : ℝ) * (m : ℝ)) * ((B : ℝ) * (m : ℝ) - (m : ℝ)) =
          ((A : ℝ) - (B : ℝ)) * (m : ℝ) ^ 2 := by ring
      have hBA_r : (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hBA
      have hnn0 : 0 ≤ ((A : ℝ) - (B : ℝ)) * (m : ℝ) ^ 2 :=
        mul_nonneg (by linarith only [hBA_r]) (sq_nonneg _)
      linarith only [hid0, hnn0]
    have hg0_nn : 0 ≤ g 0 := by dsimp [g]; positivity
    exact (mul_le_mul_of_nonneg_left hg0_le_gm hg0_nn).trans (by simpa using hpair0)
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 m := by simp
  have hrev : (∏ r ∈ Finset.Ico 1 m, g r) = ∏ r ∈ Finset.Ico 1 m, g (m - r) :=
    Finset.prod_bij (fun r _ => m - r)
      (fun r hr => by simp only [Finset.mem_Ico] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun r hr => ⟨m - r, by simp only [Finset.mem_Ico] at hr ⊢; omega,
        by simp only [Finset.mem_Ico] at hr; omega⟩)
      (fun r hr => by congr 1; simp only [Finset.mem_Ico] at hr; omega)
  change (∏ r ∈ Finset.range m, g r) ^ 2 ≤ U ^ m
  rw [sq, hsplit, Finset.prod_insert h0_not]
  conv_lhs => rhs; rw [hrev]
  rw [show (g 0 * ∏ r ∈ Finset.Ico 1 m, g r) * (g 0 * ∏ r ∈ Finset.Ico 1 m, g (m - r)) =
      (g 0 * g 0) * ((∏ r ∈ Finset.Ico 1 m, g r) * (∏ r ∈ Finset.Ico 1 m, g (m - r))) by ring,
    ← Finset.prod_mul_distrib]
  have hIco_le : (∏ r ∈ Finset.Ico 1 m, (g r * g (m - r))) ≤ U ^ (m - 1) := by
    calc
      (∏ r ∈ Finset.Ico 1 m, (g r * g (m - r)))
        ≤ ∏ _r ∈ Finset.Ico 1 m, U :=
          Finset.prod_le_prod
            (fun r _ => mul_nonneg (by dsimp [g]; positivity) (by dsimp [g]; positivity))
            (fun r hr => hg_pair r (by simp only [Finset.mem_Ico] at hr; omega))
      _ = U ^ (m - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  calc
    (g 0 * g 0) * ∏ r ∈ Finset.Ico 1 m, (g r * g (m - r))
      ≤ U * U ^ (m - 1) :=
        mul_le_mul hg00 hIco_le
          (Finset.prod_nonneg fun r _ =>
            mul_nonneg (by dsimp [g]; positivity) (by dsimp [g]; positivity))
          (by dsimp [U]; positivity)
    _ = U ^ m := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]

private lemma trap24_choose_bound {D_op M pw twoE m : ℕ} {q Kinv : ℝ}
    (hm1 : 1 ≤ m) (h24 : 24 < D_op) (hD256 : D_op ≤ 256) (hDM : D_op * m ≤ M)
    (hq0 : 0 ≤ q) (hK0 : 0 ≤ Kinv) (hpw : 1 ≤ pw)
    (hP2 :
      (∏ b ∈ Finset.range 24,
        ((((256 - b : ℕ) : ℝ) / ((D_op - b : ℕ) : ℝ)) *
          (((256 - (b + 1) : ℕ) : ℝ) / ((D_op - (b + 1) : ℕ) : ℝ)) * q ^ 2)) ≤ Kinv)
    (hKpw : Kinv ^ pw ≤ ((1 / 2 : ℝ)) ^ twoE) :
    (((256 * m).choose (24 * m) : ℝ) * q ^ (24 * m)) / ((M.choose (24 * m) : ℝ)) ≤
      (2 : ℝ) ^ (-((twoE : ℝ) / ((512 * pw : ℕ) : ℝ)) * ((256 * m : ℕ) : ℝ)) := by
  have hsM : 24 * m ≤ M := (Nat.mul_le_mul_right m h24.le).trans hDM
  rw [mul_div_right_comm, choose_div_choose_eq_prod_b5 (24 * m) hsM]
  have hq_prod : q ^ (24 * m) = ∏ _u ∈ Finset.range (24 * m), q := by simp
  rw [hq_prod, ← Finset.prod_mul_distrib, prod_range_mul_blocks_b5 _ m 24]
  let lhs := ∏ b ∈ Finset.range 24, ∏ r ∈ Finset.range m,
    ((((256 * m - (b * m + r) : ℕ) : ℝ) / ((M - (b * m + r) : ℕ) : ℝ)) * q)
  have hlhs_nn : 0 ≤ lhs :=
    Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  let P2 := ∏ b ∈ Finset.range 24,
    ((((256 - b : ℕ) : ℝ) / ((D_op - b : ℕ) : ℝ)) *
      (((256 - (b + 1) : ℕ) : ℝ) / ((D_op - (b + 1) : ℕ) : ℝ)) * q ^ 2)
  have hsq_le : lhs ^ 2 ≤ P2 ^ m := by
    dsimp [lhs, P2]
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_le_prod
      (fun _ _ => sq_nonneg _)
      (fun b hb => ?_)
    have hb24 : b < 24 := Finset.mem_range.mp hb
    have hstep1 :
        (∏ r ∈ Finset.range m,
          ((((256 * m - (b * m + r) : ℕ) : ℝ) / ((M - (b * m + r) : ℕ) : ℝ)) * q)) ≤
        ∏ r ∈ Finset.range m,
          (((((256 - b) * m - r : ℕ) : ℝ) / (((D_op - b) * m - r : ℕ) : ℝ)) * q) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun r hr => ?_
      have hr_lt : r < m := Finset.mem_range.mp hr
      have hnum_eq : 256 * m - (b * m + r) = (256 - b) * m - r := by
        rw [Nat.sub_mul]; omega
      have hden_eq : D_op * m - (b * m + r) = (D_op - b) * m - r := by
        rw [Nat.sub_mul]; omega
      rw [hnum_eq, ← hden_eq]
      refine mul_le_mul_of_nonneg_right ?_ hq0
      have hu_lt : b * m + r < D_op * m := by
        calc b * m + r < b * m + m := Nat.add_lt_add_left hr_lt _
          _ = (b + 1) * m := by ring
          _ ≤ D_op * m := Nat.mul_le_mul_right m (by omega)
      have hd_pos : (0 : ℝ) < ((D_op * m - (b * m + r) : ℕ) : ℝ) := by
        have : 0 < D_op * m - (b * m + r) := Nat.sub_pos_of_lt hu_lt
        exact_mod_cast this
      have hle_den : ((D_op * m - (b * m + r) : ℕ) : ℝ) ≤ ((M - (b * m + r) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right hDM (b * m + r)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos hle_den
    have h1 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hstep1 2
    have h2 := trap_subblock_sq_le (A := 256 - b) (B := D_op - b) (m := m)
      (by omega) (by omega) hm1 hq0
    have hsubA : 256 - b - 1 = 256 - (b + 1) := by omega
    have hsubB : D_op - b - 1 = D_op - (b + 1) := by omega
    rw [hsubA, hsubB] at h2
    exact h1.trans h2
  have hlhs_2pw : lhs ^ (2 * pw) ≤ ((1 / 2 : ℝ)) ^ (twoE * m) := by
    rw [pow_mul, pow_mul ((1 / 2 : ℝ)) twoE m]
    calc
      (lhs ^ 2) ^ pw ≤ (P2 ^ m) ^ pw :=
        pow_le_pow_left₀ (sq_nonneg _) hsq_le pw
      _ = (P2 ^ pw) ^ m := by rw [← pow_mul, mul_comm m pw, pow_mul]
      _ ≤ (Kinv ^ pw) ^ m :=
        pow_le_pow_left₀ (pow_nonneg (Finset.prod_nonneg fun _ _ => by positivity) _)
          (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hP2 pw) m
      _ ≤ (((1 / 2 : ℝ)) ^ twoE) ^ m :=
        pow_le_pow_left₀ (pow_nonneg hK0 pw) hKpw m
  have hrhs_pow :
      ((2 : ℝ) ^ (-((twoE : ℝ) / ((512 * pw : ℕ) : ℝ)) * ((256 * m : ℕ) : ℝ))) ^ (2 * pw) =
        ((1 / 2 : ℝ)) ^ (twoE * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hpw_pos : (0 : ℝ) < (pw : ℝ) := by exact_mod_cast hpw
    have hexp :
        (-((twoE : ℝ) / ((512 * pw : ℕ) : ℝ)) * ((256 * m : ℕ) : ℝ)) * ((2 * pw : ℕ) : ℝ) =
          -((twoE * m : ℕ) : ℝ) := by
      push_cast
      field_simp [hpw_pos.ne']
      ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  by_contra hgt
  push Not at hgt
  have hgt_pow :
      ((2 : ℝ) ^ (-((twoE : ℝ) / ((512 * pw : ℕ) : ℝ)) * ((256 * m : ℕ) : ℝ))) ^ (2 * pw) <
        lhs ^ (2 * pw) :=
    pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by norm_num) _) (by omega)
  rw [hrhs_pow] at hgt_pow
  linarith only [hlhs_2pw, hgt_pow]

/-- **Explicit Numerical Gate-Lookup & Universal-Closure Exponent Bounds**
(`security.tex:141`, Corollary 7.6(b)(ii) proof):
1. For every `a ≥ 8` (`n = 2^a`, `s = 3n / 32`, `p = ermRate (prmHMask a) (prmLSum a)`):
   - `gateLookupErr ... .nand ≤ 2^{-0.0230 n}`
   - `gateLookupErr ... .ref  ≤ 2^{-0.0226 n}`
   - `gateLookupErr ... .xor  ≤ 2^{-0.0504 n}`
2. For every `a ≥ 9` (`n = 2^a`, `κ = ⌊0.002 n⌋`):
   `1 ≤ κ` and `(4n + κ) / 511 < 0.0083 n`. -/
theorem cor_fhe_cpa_part_b2_lookup_bounds :
    (∀ {a : ℕ}, 8 ≤ a →
      let n : ℕ := 2 ^ a
      let s : TableOp → ℕ := fun _ => 3 * (2 ^ (a - 5))
      let p := ermRate (prmHMask a) (prmLSum a)
      gateLookupErr n s p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .nand ≤
        (2 : ℝ) ^ (-(230 / 10000 : ℝ) * (n : ℝ)) ∧
      gateLookupErr n s p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .ref ≤
        (2 : ℝ) ^ (-(226 / 10000 : ℝ) * (n : ℝ)) ∧
      gateLookupErr n s p 8 4 (3 / 16 : ℝ) (15 / 64 : ℝ) .xor ≤
        (2 : ℝ) ^ (-(504 / 10000 : ℝ) * (n : ℝ))) ∧
    (∀ {a : ℕ}, 9 ≤ a →
      let n : ℕ := 2 ^ a
      let κ : ℕ := Nat.floor ((2 / 1000 : ℝ) * (n : ℝ))
      1 ≤ κ ∧ (((4 * n + κ : ℕ) : ℝ) / 511) < (83 / 10000 : ℝ) * (n : ℝ)) := by
  have hP2_ref :
      (∏ b ∈ Finset.range 24,
        ((((256 - b : ℕ) : ℝ) / ((48 - b : ℕ) : ℝ)) *
          (((256 - (b + 1) : ℕ) : ℝ) / ((48 - (b + 1) : ℕ) : ℝ)) * (12245 / 100000 : ℝ) ^ 2)) ≤
        (1 / 3110 : ℝ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hP2_xor :
      (∏ b ∈ Finset.range 24,
        ((((256 - b : ℕ) : ℝ) / ((60 - b : ℕ) : ℝ)) *
          (((256 - (b + 1) : ℕ) : ℝ) / ((60 - (b + 1) : ℕ) : ℝ)) * (13405 / 100000 : ℝ) ^ 2)) ≤
        (1 / 60500000 : ℝ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  have hP2_nand :
      (∏ b ∈ Finset.range 24,
        ((((256 - b : ℕ) : ℝ) / ((60 - b : ℕ) : ℝ)) *
          (((256 - (b + 1) : ℕ) : ℝ) / ((60 - (b + 1) : ℕ) : ℝ)) * (16415 / 100000 : ℝ) ^ 2)) ≤
        (1 / 3625 : ℝ) := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num
  refine ⟨?_, ?_⟩
  · intro a ha
    dsimp only
    let m : ℕ := 2 ^ (a - 8)
    have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
    have hn_eq : 2 ^ a = 256 * m := by
      dsimp [m]
      have hsplit : a = 8 + (a - 8) := by omega
      conv_lhs => rw [hsplit, pow_add]
      norm_num
    have hs_eq : 3 * (2 ^ (a - 5)) = 24 * m := by
      dsimp [m]
      have hsplit : a - 5 = 3 + (a - 8) := by omega
      rw [hsplit, pow_add]
      ring
    have hrates := calibrated_rates_lt ha
    have hp_nn : 0 ≤ ermRate (prmHMask a) (prmLSum a) :=
      ermRate_nonneg (by have := prmHMask_ge_ten ha; omega) (prmLSum a)
    have hM48 : 48 * m ≤ Nat.floor ((3 / 16 : ℝ) * ((2 ^ a : ℕ) : ℝ)) + 1 := by
      have h1 : ((48 * m : ℕ) : ℝ) ≤ (3 / 16 : ℝ) * ((2 ^ a : ℕ) : ℝ) := by
        rw [hn_eq]; push_cast; linarith
      exact Nat.le_succ_of_le (Nat.le_floor h1)
    have hM60 : 60 * m ≤ Nat.floor ((15 / 64 : ℝ) * ((2 ^ a : ℕ) : ℝ)) + 1 := by
      have h1 : ((60 * m : ℕ) : ℝ) ≤ (15 / 64 : ℝ) * ((2 ^ a : ℕ) : ℝ) := by
        rw [hn_eq]; push_cast; linarith
      exact Nat.le_succ_of_le (Nat.le_floor h1)
    refine ⟨?_, ?_, ?_⟩
    · -- `.nand ≤ 2^{-0.0230 n}` (`59 / 2560 ≥ 230 / 10000`):
      unfold gateLookupErr
      dsimp only [tableOpRate, tableOpDelta]
      have hp0 : 0 ≤ pNandRate (ermRate (prmHMask a) (prmLSum a)) 4 (3 / 16 : ℝ) :=
        add_nonneg hp_nn (mul_nonneg (by norm_num)
          (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)))
      have hden_pos : (0 : ℝ) < (((Nat.floor ((15 / 64 : ℝ) * ((2 ^ a : ℕ) : ℝ)) + 1).choose (24 * m) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos ((Nat.mul_le_mul_right m (by decide : 24 ≤ 60)).trans hM60))
      rw [hs_eq]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hrates.2.2.2.le _) (Nat.cast_nonneg _))
        hden_pos.le).trans ?_
      have hb := trap24_choose_bound (D_op := 60) (pw := 5) (twoE := 59) hm1
        (by decide) (by decide) hM60 (by norm_num) (by norm_num) (by decide) hP2_nand (by norm_num)
      rw [← hn_eq] at hb
      refine hb.trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact mul_le_mul_of_nonneg_right (by push_cast; norm_num) (Nat.cast_nonneg _)
    · -- `.ref ≤ 2^{-0.0226 n}` (`58 / 2560 ≥ 226 / 10000`):
      unfold gateLookupErr
      dsimp only [tableOpRate, tableOpDelta]
      have hp0 : 0 ≤ pRefRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ) :=
        add_nonneg hp_nn (majFailProb_nonneg (by decide) (by norm_num) (by norm_num))
      have hden_pos : (0 : ℝ) < (((Nat.floor ((3 / 16 : ℝ) * ((2 ^ a : ℕ) : ℝ)) + 1).choose (24 * m) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos ((Nat.mul_le_mul_right m (by decide : 24 ≤ 48)).trans hM48))
      rw [hs_eq]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hrates.2.1.le _) (Nat.cast_nonneg _))
        hden_pos.le).trans ?_
      have hb := trap24_choose_bound (D_op := 48) (pw := 5) (twoE := 58) hm1
        (by decide) (by decide) hM48 (by norm_num) (by norm_num) (by decide) hP2_ref (by norm_num)
      rw [← hn_eq] at hb
      refine hb.trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact mul_le_mul_of_nonneg_right (by push_cast; norm_num) (Nat.cast_nonneg _)
    · -- `.xor ≤ 2^{-0.0504 n}` (`155 / 3072 ≥ 504 / 10000`):
      unfold gateLookupErr
      dsimp only [tableOpRate, tableOpDelta]
      have hp0 : 0 ≤ pXorRate (ermRate (prmHMask a) (prmLSum a)) 8 (15 / 64 : ℝ) :=
        add_nonneg hp_nn (mul_nonneg (by norm_num)
          (majFailProb_nonneg (by decide) (by norm_num) (by norm_num)))
      have hden_pos : (0 : ℝ) < (((Nat.floor ((15 / 64 : ℝ) * ((2 ^ a : ℕ) : ℝ)) + 1).choose (24 * m) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos ((Nat.mul_le_mul_right m (by decide : 24 ≤ 60)).trans hM60))
      rw [hs_eq]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hrates.2.2.1.le _) (Nat.cast_nonneg _))
        hden_pos.le).trans ?_
      have hb := trap24_choose_bound (D_op := 60) (pw := 6) (twoE := 155) hm1
        (by decide) (by decide) hM60 (by norm_num) (by norm_num) (by decide) hP2_xor (by norm_num)
      rw [← hn_eq] at hb
      refine hb.trans ?_
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      exact mul_le_mul_of_nonneg_right (by push_cast; norm_num) (Nat.cast_nonneg _)
  · intro a ha
    dsimp only
    let n : ℕ := 2 ^ a
    have hn512 : (512 : ℝ) ≤ (n : ℝ) := by
      have : 512 ≤ n := by
        calc 512 = 2 ^ 9 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
      exact_mod_cast this
    have hκ1 : 1 ≤ Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) :=
      Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ _ by linarith only [hn512]))
    have hκ_le : (Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) : ℝ) ≤ (2 / 1000 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    refine ⟨hκ1, ?_⟩
    change (((4 * n + Nat.floor ((2 / 1000 : ℝ) * (n : ℝ)) : ℕ) : ℝ) / 511) <
      (83 / 10000 : ℝ) * (n : ℝ)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hn512, hκ_le]

/-- **Two-Sided `Θ` Growth of `Λ_{\mathrm{bin}}` and `Λ_{\mathrm{2blk}}` in Corollary 7.6(b)**
(`security.tex:141`):
1. Along `a = aPartB1 c₁` (`c₁ > 0`), `prmLambdaReal a dStar_bin = Θ(log₂² λ / log₂ log₂ λ)`;
2. Along `a = aPartB2 c₂` (`c₂ > 0`), `prmLambdaReal a dStar_2blk = Θ(log₂³ λ / (log₂ log₂ λ)³)`. -/
theorem partB_lambda_growth {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Asymptotics.IsTheta Filter.atTop
      (fun lam : ℕ =>
        prmLambdaReal (aPartB1 c₁ lam)
          (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar)
      (fun lam : ℕ =>
        (Real.logb 2 (lam : ℝ)) ^ 2 / Real.logb 2 (Real.logb 2 (lam : ℝ))) ∧
    Asymptotics.IsTheta Filter.atTop
      (fun lam : ℕ =>
        prmLambdaReal (aPartB2 c₂ lam)
          (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar)
      (fun lam : ℕ =>
        (Real.logb 2 (lam : ℝ)) ^ 3 / (Real.logb 2 (Real.logb 2 (lam : ℝ))) ^ 3) := by
  have hLambda_eq_of_ge32 : ∀ {a dStar : ℕ}, 32 ≤ a → dStar ≤ a →
      prmLambdaReal a dStar = ((prmLSum a * dStar : ℕ) : ℝ) := by
    intro a dStar ha32 hda
    unfold prmLambdaReal
    refine min_eq_left ?_
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    rw [le_div_iff₀ ha_pos]
    have hL : prmLSum a ≤ a ^ 3 := prmLSum_le_cube (by omega)
    have hprod : prmLSum a * dStar * a ≤ 2 ^ a := by
      calc
        prmLSum a * dStar * a ≤ a ^ 3 * a * a :=
          Nat.mul_le_mul_right a (Nat.mul_le_mul hL hda)
        _ = a ^ 5 := by ring
        _ ≤ 2 ^ a := pow_five_le_two_pow ha32
    have hr : ((prmLSum a * dStar * a : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hprod
    exact (le_of_eq (by push_cast; ring)).trans hr
  have hLSum_bnds : ∀ {a : ℕ}, 8 ≤ a →
      (a : ℝ) ^ 3 / 4 ≤ (prmLSum a : ℝ) ∧ (prmLSum a : ℝ) ≤ (a : ℝ) ^ 3 := by
    intro a ha8
    refine ⟨?_, by exact_mod_cast prmLSum_le_cube (show 2 ≤ a by omega)⟩
    unfold prmLSum
    have h1 : a ^ 3 ≤ 4 * ((a ^ 3 + 3) / 4) := by omega
    have h1r : ((a ^ 3 : ℕ) : ℝ) ≤ 4 * ((((a ^ 3 + 3) / 4 : ℕ) : ℝ)) := by exact_mod_cast h1
    push_cast at h1r
    linarith only [h1r]
  refine ⟨?_, ?_⟩
  · -- Part 1: `Λ_bin(λ) = Θ(log₂² λ / log₂ log₂ λ)`:
    let m_cut : ℕ := max 64 (Nat.ceil ((64 / c₁) ^ 2 + (1 / c₁) ^ 4 + (c₁ + 1) ^ 2) + 1)
    let lam_cut : ℕ := 2 ^ m_cut
    have hbnd : ∀ lam ≥ lam_cut,
        (c₁ ^ 4 / 4) * ((Real.logb 2 (lam : ℝ)) ^ 2 / Real.logb 2 (Real.logb 2 (lam : ℝ))) ≤
          prmLambdaReal (aPartB1 c₁ lam)
            (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar ∧
        prmLambdaReal (aPartB1 c₁ lam)
            (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar ≤
          (48 * (c₁ + 1) ^ 4) *
            ((Real.logb 2 (lam : ℝ)) ^ 2 / Real.logb 2 (Real.logb 2 (lam : ℝ))) := by
      intro lam hlam
      let a := aPartB1 c₁ lam
      let n₀ := n₀PartB1 c₁ lam
      let dStar := (binCorCfgFamily a n₀).dStar
      let ℓ := Real.logb 2 (lam : ℝ)
      let Lℓ := Real.logb 2 ℓ
      have hm_ℓ : (m_cut : ℝ) ≤ ℓ := by
        refine le_logb_two_of_rpow_le ?_
        rw [Real.rpow_natCast]; exact_mod_cast hlam
      have hℓ64 : (64 : ℝ) ≤ ℓ := by
        have : (64 : ℝ) ≤ (m_cut : ℝ) := by exact_mod_cast (le_max_left 64 _)
        linarith only [this, hm_ℓ]
      have hLℓ6 : (6 : ℝ) ≤ Lℓ :=
        le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
      have hsq8 : (8 : ℝ) ≤ Real.sqrt ℓ := by
        have : (8 : ℝ) = Real.sqrt 64 := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]; exact Real.sqrt_le_sqrt hℓ64
      have hnot4 : ¬ lam < 4 := by
        have h64_lam : 2 ^ 64 ≤ lam :=
          (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
        have : 4 ≤ 2 ^ 64 := by decide
        omega
      have ha_lb : c₁ * Real.sqrt ℓ ≤ (a : ℝ) := by
        dsimp [a, aPartB1]; rw [if_neg hnot4]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 8 _)
      have ha_ub : (a : ℝ) ≤ (c₁ + 1) * Real.sqrt ℓ := by
        dsimp [a, aPartB1]; rw [if_neg hnot4]; push_cast
        refine max_le (by nlinarith only [hc₁, hsq8]) ?_
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ c₁ * Real.sqrt ℓ by positivity)
        linarith only [hceil, hsq8]
      have hR_ℓ : (64 / c₁) ^ 2 + (1 / c₁) ^ 4 + (c₁ + 1) ^ 2 ≤ ℓ :=
        ((Nat.le_ceil _).trans
          (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 64 _)))).trans hm_ℓ
      have ha64_r : (64 : ℝ) ≤ (a : ℝ) := by
        have h1 : (64 / c₁) ^ 2 ≤ ℓ := by
          have hp1 : 0 ≤ (1 / c₁) ^ 4 := by positivity
          have hp2 : 0 ≤ (c₁ + 1) ^ 2 := sq_nonneg _
          linarith only [hR_ℓ, hp1, hp2]
        have h2 : 64 / c₁ ≤ Real.sqrt ℓ := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 64 / c₁)]
          exact Real.sqrt_le_sqrt h1
        calc (64 : ℝ) = c₁ * (64 / c₁) := by field_simp [hc₁.ne']
          _ ≤ c₁ * Real.sqrt ℓ := mul_le_mul_of_nonneg_left h2 hc₁.le
          _ ≤ (a : ℝ) := ha_lb
      have ha64 : 64 ≤ a := by exact_mod_cast ha64_r
      have ha8 : 8 ≤ a := by omega
      have ha_le_ℓ : (a : ℝ) ≤ ℓ := by
        have h1 : (c₁ + 1) ^ 2 ≤ ℓ := by
          have hp1 : 0 ≤ (64 / c₁) ^ 2 := sq_nonneg _
          have hp2 : 0 ≤ (1 / c₁) ^ 4 := by positivity
          linarith only [hR_ℓ, hp1, hp2]
        have h2 : c₁ + 1 ≤ Real.sqrt ℓ := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c₁ + 1)]
          exact Real.sqrt_le_sqrt h1
        calc (a : ℝ) ≤ (c₁ + 1) * Real.sqrt ℓ := ha_ub
          _ ≤ Real.sqrt ℓ * Real.sqrt ℓ := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
          _ = ℓ := Real.mul_self_sqrt (by linarith only [hℓ64])
      have hloga_le : Real.logb 2 (a : ℝ) ≤ Lℓ :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) ha_le_ℓ
      have hloga_ge : Lℓ / 4 ≤ Real.logb 2 (a : ℝ) := by
        have h1 : (1 / c₁) ^ 4 ≤ ℓ := by
          have hp1 : 0 ≤ (64 / c₁) ^ 2 := sq_nonneg _
          have hp2 : 0 ≤ (c₁ + 1) ^ 2 := sq_nonneg _
          linarith only [hR_ℓ, hp1, hp2]
        have hc4 : (1 : ℝ) ≤ c₁ ^ 4 * ℓ := by
          have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ c₁ ^ 4 by positivity)
          have hid : c₁ ^ 4 * (1 / c₁) ^ 4 = 1 := by field_simp [hc₁.ne']
          linarith only [hmul, hid]
        have hsq_eq : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith only [hℓ64])
        have hℓ_le_a4 : ℓ ≤ (a : ℝ) ^ 4 := by
          calc
            ℓ = 1 * ℓ := (one_mul ℓ).symm
            _ ≤ (c₁ ^ 4 * ℓ) * ℓ := mul_le_mul_of_nonneg_right hc4 (by linarith only [hℓ64])
            _ = (c₁ * Real.sqrt ℓ) ^ 4 := by
                have : (c₁ * Real.sqrt ℓ) ^ 4 = c₁ ^ 4 * (Real.sqrt ℓ * Real.sqrt ℓ) *
                    (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
                rw [this, hsq_eq]
            _ ≤ (a : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) ha_lb 4
        have hlog4 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by linarith only [hℓ64]) hℓ_le_a4
        have hlog_pow : Real.logb 2 ((a : ℝ) ^ 4) = 4 * Real.logb 2 (a : ℝ) := by
          rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
          push_cast; ring
        rw [hlog_pow] at hlog4
        linarith only [hlog4]
      have hloga_pos : 0 < Real.logb 2 (a : ℝ) := by linarith only [hLℓ6, hloga_ge]
      -- Bounds on `prmHMask a`: `logb 2 a ≤ prmHMask a ≤ 8 * logb 2 a`:
      have hh_lo : Real.logb 2 (a : ℝ) ≤ (prmHMask a : ℝ) := by
        have hal : a ≤ prmLSum a := by
          unfold prmLSum
          have : 4 * a ≤ a ^ 3 := by
            calc 4 * a ≤ (8 * 8) * a := by omega
              _ ≤ (a * a) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul ha8 ha8)
              _ = a ^ 3 := by ring
          omega
        have hcl_le : Nat.clog 2 a ≤ prmHMask a :=
          (Nat.clog_mono_right 2 hal).trans (Nat.le_add_right _ 3)
        have hlog_cl : Real.logb 2 (a : ℝ) ≤ (Nat.clog 2 a : ℝ) := by
          apply logb_two_le_of_le_rpow (by positivity)
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a
        exact hlog_cl.trans (by exact_mod_cast hcl_le)
      have hh_hi : (prmHMask a : ℝ) ≤ 8 * Real.logb 2 (a : ℝ) := by
        have h4 := prmHMask_le_four_clog ha8
        have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < a by omega)
        have hcl1 : ((Nat.clog 2 a - 1 : ℕ) : ℝ) ≤ Real.logb 2 (a : ℝ) := by
          apply le_logb_two_of_rpow_le
          rw [Real.rpow_natCast]; exact_mod_cast hp.le
        have h1_log : (1 : ℝ) ≤ Real.logb 2 (a : ℝ) := by
          apply le_logb_two_of_rpow_le
          rw [Real.rpow_one]; exact_mod_cast (show 2 ≤ a by omega)
        have hcl_sub : (Nat.clog 2 a : ℝ) ≤ ((Nat.clog 2 a - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show Nat.clog 2 a ≤ Nat.clog 2 a - 1 + 1 by omega)
        have h4r : (prmHMask a : ℝ) ≤ 4 * (Nat.clog 2 a : ℝ) := by exact_mod_cast h4
        linarith only [h4r, hcl_sub, hcl1, h1_log]
      -- Bounds on `dStar`: `(a : ℝ) / Lℓ ≤ dStar ≤ 48 * (a : ℝ) / Lℓ`:
      have hd_p := binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8
      have hhm_eq : (binCorCfgFamily a n₀).h_mask = prmHMask a := by
        rw [binCorCfgFamily_of_ge_eight ha8]; rfl
      have h8a_hd : 8 * a ≤ prmHMask a * dStar := by
        have hd_eq : dStar = dStarCalib 8 a (prmHMask a) := by
          dsimp [dStar]; rw [binCorCfgFamily_of_ge_eight ha8]; rfl
        rw [hd_eq]; unfold dStarCalib
        let q := (8 * a + 1 + (2 * prmHMask a - 1)) / (2 * prmHMask a)
        have h10 : 10 ≤ prmHMask a := prmHMask_ge_ten ha8
        have hdiv := Nat.div_add_mod (8 * a + 1 + (2 * prmHMask a - 1)) (2 * prmHMask a)
        have hmod := Nat.mod_lt (8 * a + 1 + (2 * prmHMask a - 1)) (by omega : 0 < 2 * prmHMask a)
        change (2 * prmHMask a) * q + _ = _ at hdiv
        have h1 : 8 * a ≤ prmHMask a * (2 * q) := by
          have : 8 * a ≤ (2 * prmHMask a) * q := by omega
          linarith only [this]
        exact h1.trans (Nat.mul_le_mul_left _ (le_max_right 8 (2 * q)))
      have h12a_hd : prmHMask a * dStar ≤ 12 * a := by
        simpa [hhm_eq] using hd_p.2.2.2.1
      have hd_lo : (a : ℝ) / Lℓ ≤ (dStar : ℝ) := by
        have h8r : 8 * (a : ℝ) ≤ (prmHMask a : ℝ) * (dStar : ℝ) := by exact_mod_cast h8a_hd
        have hh_Lℓ : (prmHMask a : ℝ) ≤ 8 * Lℓ := hh_hi.trans (by linarith only [hloga_le])
        rw [div_le_iff₀ (by linarith only [hLℓ6] : (0 : ℝ) < Lℓ)]
        have hmul := mul_le_mul_of_nonneg_left hh_Lℓ (Nat.cast_nonneg dStar)
        linarith only [h8r, hmul]
      have hd_hi : (dStar : ℝ) ≤ 48 * (a : ℝ) / Lℓ := by
        have h12r : (prmHMask a : ℝ) * (dStar : ℝ) ≤ 12 * (a : ℝ) := by exact_mod_cast h12a_hd
        have hLℓ_h : Lℓ / 4 ≤ (prmHMask a : ℝ) := hloga_ge.trans hh_lo
        rw [le_div_iff₀ (by linarith only [hLℓ6] : (0 : ℝ) < Lℓ)]
        have hmul := mul_le_mul_of_nonneg_right hLℓ_h (Nat.cast_nonneg dStar)
        linarith only [h12r, hmul]
      rw [hLambda_eq_of_ge32 (by omega) hd_p.2.2.1]
      push_cast
      obtain ⟨hL_lo, hL_hi⟩ := hLSum_bnds ha8
      have hsq_eq : (Real.sqrt ℓ) ^ 4 = ℓ ^ 2 := by
        have h1 : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith only [hℓ64])
        calc (Real.sqrt ℓ) ^ 4 = (Real.sqrt ℓ * Real.sqrt ℓ) * (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
          _ = ℓ ^ 2 := by rw [h1]; ring
      refine ⟨?_, ?_⟩
      · have ha4_lo : c₁ ^ 4 * ℓ ^ 2 ≤ (a : ℝ) ^ 4 := by
          calc c₁ ^ 4 * ℓ ^ 2 = (c₁ * Real.sqrt ℓ) ^ 4 := by rw [mul_pow, hsq_eq]
            _ ≤ (a : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) ha_lb 4
        calc
          (c₁ ^ 4 / 4) * (ℓ ^ 2 / Lℓ) = (c₁ ^ 4 * ℓ ^ 2) / (4 * Lℓ) := by ring
          _ ≤ (a : ℝ) ^ 4 / (4 * Lℓ) :=
              div_le_div_of_nonneg_right ha4_lo (by linarith only [hLℓ6])
          _ = ((a : ℝ) ^ 3 / 4) * ((a : ℝ) / Lℓ) := by ring
          _ ≤ (prmLSum a : ℝ) * (dStar : ℝ) :=
              mul_le_mul hL_lo hd_lo (by positivity) (Nat.cast_nonneg _)
      · have ha4_hi : (a : ℝ) ^ 4 ≤ (c₁ + 1) ^ 4 * ℓ ^ 2 := by
          calc (a : ℝ) ^ 4 ≤ ((c₁ + 1) * Real.sqrt ℓ) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 4
            _ = (c₁ + 1) ^ 4 * ℓ ^ 2 := by rw [mul_pow, hsq_eq]
        calc
          (prmLSum a : ℝ) * (dStar : ℝ)
            ≤ (a : ℝ) ^ 3 * (48 * (a : ℝ) / Lℓ) :=
              mul_le_mul hL_hi hd_hi (Nat.cast_nonneg _) (by positivity)
          _ = (48 * (a : ℝ) ^ 4) / Lℓ := by ring
          _ ≤ (48 * ((c₁ + 1) ^ 4 * ℓ ^ 2)) / Lℓ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha4_hi (by norm_num)) (by linarith only [hLℓ6])
          _ = (48 * (c₁ + 1) ^ 4) * (ℓ ^ 2 / Lℓ) := by ring
    refine ⟨Asymptotics.IsBigO.of_bound (48 * (c₁ + 1) ^ 4) ?_,
            Asymptotics.IsBigO.of_bound (4 / c₁ ^ 4) ?_⟩
    · filter_upwards [eventually_ge_atTop lam_cut] with lam hlam
      obtain ⟨hlo, hhi⟩ := hbnd lam hlam
      have h64 : 2 ^ 64 ≤ lam :=
        (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
      have hℓ64 : (64 : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
        refine le_logb_two_of_rpow_le ?_
        have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
        exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ _) this
      have hLℓ6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 (lam : ℝ)) :=
        le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
      have hrat_nn : 0 ≤ (Real.logb 2 (lam : ℝ)) ^ 2 / Real.logb 2 (Real.logb 2 (lam : ℝ)) :=
        div_nonneg (sq_nonneg _) (by linarith only [hLℓ6])
      have hΛ_nn : 0 ≤ prmLambdaReal (aPartB1 c₁ lam)
          (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar :=
        (mul_nonneg (by positivity) hrat_nn).trans hlo
      rw [Real.norm_of_nonneg hΛ_nn, Real.norm_of_nonneg hrat_nn]
      exact hhi
    · filter_upwards [eventually_ge_atTop lam_cut] with lam hlam
      obtain ⟨hlo, _⟩ := hbnd lam hlam
      have h64 : 2 ^ 64 ≤ lam :=
        (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
      have hℓ64 : (64 : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
        refine le_logb_two_of_rpow_le ?_
        have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
        exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ _) this
      have hLℓ6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 (lam : ℝ)) :=
        le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
      have hrat_nn : 0 ≤ (Real.logb 2 (lam : ℝ)) ^ 2 / Real.logb 2 (Real.logb 2 (lam : ℝ)) :=
        div_nonneg (sq_nonneg _) (by linarith only [hLℓ6])
      have hΛ_nn : 0 ≤ prmLambdaReal (aPartB1 c₁ lam)
          (binCorCfgFamily (aPartB1 c₁ lam) (n₀PartB1 c₁ lam)).dStar :=
        (mul_nonneg (by positivity) hrat_nn).trans hlo
      rw [Real.norm_of_nonneg hrat_nn, Real.norm_of_nonneg hΛ_nn]
      have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 4 / c₁ ^ 4 by positivity)
      have hid : (4 / c₁ ^ 4) * (c₁ ^ 4 / 4) = 1 := by field_simp [hc₁.ne']
      rwa [← mul_assoc, hid, one_mul] at hmul
  · -- Part 2: `Λ_2blk(λ) = Θ(log₂³ λ / (log₂ log₂ λ)³)`:
    let m_cut2 : ℕ := max 64 (Nat.ceil ((32 / c₂) ^ 2) + 1)
    let lam_cut2 : ℕ := 2 ^ m_cut2
    have hbnd2 : ∀ lam ≥ lam_cut2,
        (2 * c₂ ^ 3) * ((Real.logb 2 (lam : ℝ)) ^ 3 / (Real.logb 2 (Real.logb 2 (lam : ℝ))) ^ 3) ≤
          prmLambdaReal (aPartB2 c₂ lam)
            (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar ∧
        prmLambdaReal (aPartB2 c₂ lam)
            (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar ≤
          (8 * (c₂ + 10) ^ 3) *
            ((Real.logb 2 (lam : ℝ)) ^ 3 / (Real.logb 2 (Real.logb 2 (lam : ℝ))) ^ 3) := by
      intro lam hlam
      let a := aPartB2 c₂ lam
      let n₀ := n₀PartB2 c₂ lam
      let ℓ := Real.logb 2 (lam : ℝ)
      let Lℓ := Real.logb 2 ℓ
      have hm_ℓ : (m_cut2 : ℝ) ≤ ℓ := by
        refine le_logb_two_of_rpow_le ?_
        rw [Real.rpow_natCast]; exact_mod_cast hlam
      have hℓ64 : (64 : ℝ) ≤ ℓ := by
        have : (64 : ℝ) ≤ (m_cut2 : ℝ) := by exact_mod_cast (le_max_left 64 _)
        linarith only [this, hm_ℓ]
      have hLℓ6 : (6 : ℝ) ≤ Lℓ :=
        le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
      have hLℓ_sq : Lℓ ≤ Real.sqrt ℓ := logb_two_le_sqrt hℓ64
      have hsq_rat : Real.sqrt ℓ ≤ ℓ / Lℓ := by
        rw [le_div_iff₀ (by linarith only [hLℓ6])]
        calc Real.sqrt ℓ * Lℓ ≤ Real.sqrt ℓ * Real.sqrt ℓ :=
            mul_le_mul_of_nonneg_left hLℓ_sq (Real.sqrt_nonneg _)
          _ = ℓ := Real.mul_self_sqrt (by linarith only [hℓ64])
      have hsq8 : (8 : ℝ) ≤ Real.sqrt ℓ := by
        have : (8 : ℝ) = Real.sqrt 64 := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]; exact Real.sqrt_le_sqrt hℓ64
      have h1_rat : (8 : ℝ) ≤ ℓ / Lℓ := hsq8.trans hsq_rat
      have hnot16 : ¬ lam < 16 := by
        have h64_lam : 2 ^ 64 ≤ lam :=
          (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
        have : 16 ≤ 2 ^ 64 := by decide
        omega
      have ha_lb : c₂ * (ℓ / Lℓ) ≤ (a : ℝ) := by
        dsimp [a, aPartB2]; rw [if_neg hnot16]
        rw [mul_div_assoc]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 9 _)
      have ha_ub : (a : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := by
        dsimp [a, aPartB2]; rw [if_neg hnot16]; push_cast
        refine max_le (by nlinarith only [hc₂, h1_rat]) ?_
        have hceil := Nat.ceil_lt_add_one
          (show 0 ≤ c₂ * ℓ / Lℓ by exact div_nonneg (mul_nonneg hc₂.le (by linarith only [hℓ64])) (by linarith only [hLℓ6]))
        rw [add_mul, ← mul_div_assoc]
        dsimp only [ℓ, Lℓ] at hceil h1_rat ⊢
        linarith only [hceil, h1_rat]
      have ha32_r : (32 : ℝ) ≤ (a : ℝ) := by
        have h1 : (32 / c₂) ^ 2 ≤ ℓ :=
          ((Nat.le_ceil _).trans
            (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 64 _)))).trans hm_ℓ
        have h2 : 32 / c₂ ≤ Real.sqrt ℓ := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 32 / c₂)]
          exact Real.sqrt_le_sqrt h1
        calc (32 : ℝ) = c₂ * (32 / c₂) := by field_simp [hc₂.ne']
          _ ≤ c₂ * Real.sqrt ℓ := mul_le_mul_of_nonneg_left h2 hc₂.le
          _ ≤ c₂ * (ℓ / Lℓ) := mul_le_mul_of_nonneg_left hsq_rat hc₂.le
          _ ≤ (a : ℝ) := ha_lb
      have ha32 : 32 ≤ a := by exact_mod_cast ha32_r
      have hd8 : (twoBCorCfgFamily a n₀).dStar = 8 := twoBCorCfgFamily_dStar (by omega)
      rw [hd8, hLambda_eq_of_ge32 ha32 (by omega)]
      push_cast
      obtain ⟨hL_lo, hL_hi⟩ := hLSum_bnds (show 8 ≤ a by omega)
      refine ⟨?_, ?_⟩
      · have hc_lo : c₂ ^ 3 * (ℓ ^ 3 / Lℓ ^ 3) ≤ (a : ℝ) ^ 3 := by
          calc c₂ ^ 3 * (ℓ ^ 3 / Lℓ ^ 3) = (c₂ * (ℓ / Lℓ)) ^ 3 := by rw [mul_pow, div_pow]
            _ ≤ (a : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) ha_lb 3
        linarith only [hL_lo, hc_lo]
      · have hc_hi : (a : ℝ) ^ 3 ≤ (c₂ + 10) ^ 3 * (ℓ ^ 3 / Lℓ ^ 3) := by
          calc (a : ℝ) ^ 3 ≤ ((c₂ + 10) * (ℓ / Lℓ)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) ha_ub 3
            _ = (c₂ + 10) ^ 3 * (ℓ ^ 3 / Lℓ ^ 3) := by rw [mul_pow, div_pow]
        linarith only [hL_hi, hc_hi]
    refine ⟨Asymptotics.IsBigO.of_bound (8 * (c₂ + 10) ^ 3) ?_,
            Asymptotics.IsBigO.of_bound (1 / (2 * c₂ ^ 3)) ?_⟩
    · filter_upwards [eventually_ge_atTop lam_cut2] with lam hlam
      obtain ⟨hlo, hhi⟩ := hbnd2 lam hlam
      have h64 : 2 ^ 64 ≤ lam :=
        (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
      have hℓ64 : (64 : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
        refine le_logb_two_of_rpow_le ?_
        have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
        exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ _) this
      have hLℓ6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 (lam : ℝ)) :=
        le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
      have hrat_nn : 0 ≤ (Real.logb 2 (lam : ℝ)) ^ 3 / (Real.logb 2 (Real.logb 2 (lam : ℝ))) ^ 3 :=
        div_nonneg (by positivity) (by positivity)
      have hΛ_nn : 0 ≤ prmLambdaReal (aPartB2 c₂ lam)
          (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar :=
        (mul_nonneg (by positivity) hrat_nn).trans hlo
      rw [Real.norm_of_nonneg hΛ_nn, Real.norm_of_nonneg hrat_nn]
      exact hhi
    · filter_upwards [eventually_ge_atTop lam_cut2] with lam hlam
      obtain ⟨hlo, _⟩ := hbnd2 lam hlam
      have h64 : 2 ^ 64 ≤ lam :=
        (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
      have hℓ64 : (64 : ℝ) ≤ Real.logb 2 (lam : ℝ) := by
        refine le_logb_two_of_rpow_le ?_
        have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
        exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ _) this
      have hLℓ6 : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 (lam : ℝ)) :=
        le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
      have hrat_nn : 0 ≤ (Real.logb 2 (lam : ℝ)) ^ 3 / (Real.logb 2 (Real.logb 2 (lam : ℝ))) ^ 3 :=
        div_nonneg (by positivity) (by positivity)
      have hΛ_nn : 0 ≤ prmLambdaReal (aPartB2 c₂ lam)
          (twoBCorCfgFamily (aPartB2 c₂ lam) (n₀PartB2 c₂ lam)).dStar :=
        (mul_nonneg (by positivity) hrat_nn).trans hlo
      rw [Real.norm_of_nonneg hrat_nn, Real.norm_of_nonneg hΛ_nn]
      have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 1 / (2 * c₂ ^ 3) by positivity)
      have hid : (1 / (2 * c₂ ^ 3)) * (2 * c₂ ^ 3) = 1 := by field_simp [hc₂.ne']
      rwa [← mul_assoc, hid, one_mul] at hmul


lemma finDist_map_bind_b5 {α β γ : Type*} (d : FinDist α) (f : α → β)
    (g : β → FinDist γ) :
    (d.map f).bind g = d.bind (fun a => g (f a)) := by
  ext c; simp only [FinDist.pmf_bind, FinDist.expect_map]

lemma neg_master_b5 {aFn : ℕ → ℕ} {c₀ : ℝ} {lam_a : ℕ} (hc₀ : 0 < c₀)
    (ha_lb : ∀ lam ≥ lam_a, c₀ * Real.sqrt (Real.logb 2 (lam : ℝ)) ≤ (aFn lam : ℝ))
    (C_p B lam₁ : ℕ) (η_c : ℝ) (hη_c : 0 < η_c) :
    IsNegligible (fun lam =>
      if lam < max 2 lam₁ then (1 : ℝ)
      else ((C_p * lam ^ B : ℕ) : ℝ) * (2 : ℝ) ^ (-η_c * ((aFn lam : ℝ) ^ 3))) := by
  refine isNegligible_ite_one (max 2 lam₁) (fun _ _ => by positivity) ?_
  refine isNegligible_of_superlog_exp (B + C_p) (max 2 lam₁)
    (fun lam => η_c * ((aFn lam : ℝ) ^ 3)) ?_
    (superlog_of_sqrt_log_lb hc₀ ha_lb hη_c)
  intro lam hlam
  have h2 : 2 ≤ lam := (le_max_left _ _).trans hlam
  refine ⟨by positivity, ?_⟩
  rw [neg_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
  have hpow : C_p ≤ lam ^ C_p :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 C_p)
  have hnat : C_p * lam ^ B ≤ lam ^ (B + C_p) := by
    calc C_p * lam ^ B ≤ lam ^ C_p * lam ^ B := Nat.mul_le_mul_right _ hpow
      _ = lam ^ (B + C_p) := by rw [← pow_add, add_comm]
  exact_mod_cast hnat

lemma baseUnit_poly_b5
    (aFn : ℕ → ℕ) (ha8 : ∀ lam, 8 ≤ aFn lam)
    (cfgFamily : ∀ a n₀ : ℕ, EncodingConfig a n₀)
    (hLs_eq_fn : ∀ lam, (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).L_sum = prmLSum (aFn lam))
    {C_M d_M lam_M : ℕ} (hCM1 : 1 ≤ C_M)
    (hM_bnds : ∀ lam ≥ lam_M,
      2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
      rmDim ((cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).h_mask *
             (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2)).dStar)
        (cfgMaxVars (cfgFamily (aFn lam) ((2 ^ (aFn lam)) ^ 2))) ≤ C_M * lam ^ d_M) :
    ∃ (C_base : ℕ), 1 ≤ C_base ∧ ∀ lam : ℕ, 1 ≤ lam →
      let n := 2 ^ (aFn lam)
      let n₀ := n ^ 2
      let cfg := cfgFamily (aFn lam) n₀
      let M := rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
      n₀ * (n₀ + n) + n₀ * n + n ^ 2 + 2 * n +
        n * (cfg.L_sum + 1) * M ^ 2 +
        (3 * (bootDepth (aFn lam) + 1) + 7) * n * (cfg.L_sum + 1) * M ^ 2 +
        n ^ 4 + (90 * n ^ 2 + 1) * 8 * n * M + 4 * (n₀ + n + 1) ^ 3 ≤
      C_base * lam ^ (8 * d_M) := by
  have hasymp : ∀ lam ≥ max 1 lam_M,
      (let n := 2 ^ (aFn lam)
       let n₀ := n ^ 2
       let cfg := cfgFamily (aFn lam) n₀
       let M := rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
       n₀ * (n₀ + n) + n₀ * n + n ^ 2 + 2 * n +
         n * (cfg.L_sum + 1) * M ^ 2 +
         (3 * (bootDepth (aFn lam) + 1) + 7) * n * (cfg.L_sum + 1) * M ^ 2 +
         n ^ 4 + (90 * n ^ 2 + 1) * 8 * n * M + 4 * (n₀ + n + 1) ^ 3) ≤
      (900 * C_M ^ 8) * lam ^ (8 * d_M) := by
    intro lam hlam
    have h1 : 1 ≤ lam := (le_max_left _ _).trans hlam
    obtain ⟨hn_le, hM_le⟩ := hM_bnds lam ((le_max_right _ _).trans hlam)
    let K := C_M * lam ^ d_M
    have hK1 : 1 ≤ K := Nat.mul_pos hCM1 (Nat.one_le_pow d_M lam h1)
    let a := aFn lam
    let n := 2 ^ a
    let n₀ := n ^ 2
    let cfg := cfgFamily a n₀
    let M := rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
    have hK_le : ∀ r ≤ 8, K ^ r ≤ K ^ 8 := fun r hr => Nat.pow_le_pow_right hK1 hr
    have hn0_le : n₀ ≤ K ^ 2 := Nat.pow_le_pow_left hn_le 2
    have hbd_le : bootDepth a ≤ K := (bootDepth_le_pow (ha8 lam)).trans hn_le
    have hLs_le : cfg.L_sum + 1 ≤ 2 * K ^ 3 := by
      dsimp [cfg, a, n₀, n]; rw [hLs_eq_fn lam]
      have ha3 : prmLSum (aFn lam) ≤ K ^ 3 :=
        (prmLSum_le_cube (by have := ha8 lam; omega)).trans
          (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans hn_le) 3)
      have h1K3 : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K hK1
      omega
    have ht_enc : n₀ * (n₀ + n) ≤ 2 * K ^ 8 := by
      have hK2 : K ≤ K ^ 2 := Nat.le_self_pow (by decide) K
      have : n₀ * (n₀ + n) ≤ K ^ 2 * (K ^ 2 + K ^ 2) :=
        Nat.mul_le_mul hn0_le (Nat.add_le_add hn0_le (hn_le.trans hK2))
      exact (this.trans_eq (by ring)).trans (Nat.mul_le_mul_left 2 (hK_le 4 (by decide)))
    have ht_sk : n₀ * n + n ^ 2 ≤ 2 * K ^ 8 := by
      have h1' : n₀ * n ≤ K ^ 3 := (Nat.mul_le_mul hn0_le hn_le).trans_eq (by ring)
      have h38 := hK_le 3 (by decide)
      have h28 := hK_le 2 (by decide)
      omega
    have ht_ct : 2 * n ≤ 2 * K ^ 8 :=
      Nat.mul_le_mul_left 2 (hn_le.trans (by simpa using hK_le 1 (by decide)))
    have ht_kg1 : n * (cfg.L_sum + 1) * M ^ 2 ≤ 2 * K ^ 8 := by
      calc n * (cfg.L_sum + 1) * M ^ 2 ≤ K * (2 * K ^ 3) * K ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hn_le hLs_le) (Nat.pow_le_pow_left hM_le 2)
        _ = 2 * K ^ 6 := by ring
        _ ≤ 2 * K ^ 8 := Nat.mul_le_mul_left 2 (hK_le 6 (by decide))
    have ht_bootkg : (3 * (bootDepth a + 1) + 7) * n * (cfg.L_sum + 1) * M ^ 2 ≤ 26 * K ^ 8 := by
      have h1' : 3 * (bootDepth a + 1) + 7 ≤ 13 * K := by omega
      calc
        (3 * (bootDepth a + 1) + 7) * n * (cfg.L_sum + 1) * M ^ 2
          = (3 * (bootDepth a + 1) + 7) * ((n * (cfg.L_sum + 1)) * M ^ 2) := by ring
        _ ≤ (13 * K) * ((K * (2 * K ^ 3)) * K ^ 2) :=
            Nat.mul_le_mul h1' (Nat.mul_le_mul (Nat.mul_le_mul hn_le hLs_le) (Nat.pow_le_pow_left hM_le 2))
        _ = 26 * K ^ 7 := by ring
        _ ≤ 26 * K ^ 8 := Nat.mul_le_mul_left 26 (hK_le 7 (by decide))
    have ht_n4 : n ^ 4 ≤ K ^ 8 := (Nat.pow_le_pow_left hn_le 4).trans (hK_le 4 (by decide))
    have ht_bootg8 : (90 * n ^ 2 + 1) * 8 * n * M ≤ 728 * K ^ 8 := by
      have h1' : 90 * n ^ 2 + 1 ≤ 91 * K ^ 2 := by
        have h1K : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK1
        have hn2 : n ^ 2 ≤ K ^ 2 := hn0_le
        omega
      calc (90 * n ^ 2 + 1) * 8 * n * M ≤ (91 * K ^ 2) * 8 * K * K :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1' le_rfl) hn_le) hM_le
        _ = 728 * K ^ 4 := by ring
        _ ≤ 728 * K ^ 8 := Nat.mul_le_mul_left 728 (hK_le 4 (by decide))
    have ht_ov : 4 * (n₀ + n + 1) ^ 3 ≤ 108 * K ^ 8 := by
      have h1' : n₀ + n + 1 ≤ 3 * K ^ 2 := by
        have h1K : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK1
        have hKK : K ≤ K ^ 2 := Nat.le_self_pow (by decide) K
        have hnK2 : n ≤ K ^ 2 := hn_le.trans hKK
        omega
      calc 4 * (n₀ + n + 1) ^ 3 ≤ 4 * (3 * K ^ 2) ^ 3 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1' 3)
        _ = 108 * K ^ 6 := by ring
        _ ≤ 108 * K ^ 8 := Nat.mul_le_mul_left 108 (hK_le 6 (by decide))
    have hK8_eq : K ^ 8 = C_M ^ 8 * lam ^ (8 * d_M) := by
      dsimp [K]; rw [Nat.mul_pow, ← pow_mul, mul_comm d_M 8]
    dsimp only
    calc
      n₀ * (n₀ + n) + n₀ * n + n ^ 2 + 2 * n +
          n * (cfg.L_sum + 1) * M ^ 2 +
          (3 * (bootDepth a + 1) + 7) * n * (cfg.L_sum + 1) * M ^ 2 +
          n ^ 4 + (90 * n ^ 2 + 1) * 8 * n * M + 4 * (n₀ + n + 1) ^ 3
        ≤ 900 * K ^ 8 := by
          linarith only [ht_enc, ht_sk, ht_ct, ht_kg1, ht_bootkg, ht_n4, ht_bootg8, ht_ov]
      _ = (900 * C_M ^ 8) * lam ^ (8 * d_M) := by rw [hK8_eq]; ring
  exact eventually_poly_to_all hasymp


lemma partB1_M_poly {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let aFn := aPartB1 c₁
    let n₀Fn := n₀PartB1 c₁
    ∃ (C_M d_M lam_M : ℕ), 1 ≤ C_M ∧
      ∀ lam ≥ lam_M,
        2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
        rmDim ((binCorCfgFamily (aFn lam) (n₀Fn lam)).h_mask *
               (binCorCfgFamily (aFn lam) (n₀Fn lam)).dStar)
          (cfgMaxVars (binCorCfgFamily (aFn lam) (n₀Fn lam))) ≤ C_M * lam ^ d_M := by
  dsimp only
  let d_M : ℕ := Nat.ceil (48 * (c₁ + 1) ^ 2) + 1
  refine ⟨1, d_M, 2 ^ 64, le_rfl, fun lam h64 => ?_⟩
  have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2 ^ 64) h64)
  let a := aPartB1 c₁ lam
  let n₀ := n₀PartB1 c₁ lam
  let cfg := binCorCfgFamily a n₀
  let ℓ := Real.logb 2 (lam : ℝ)
  have hℓ64 : (64 : ℝ) ≤ ℓ := by
    refine le_logb_two_of_rpow_le ?_
    have : (((2 ^ 64 : ℕ) : ℝ)) ≤ (lam : ℝ) := by exact_mod_cast h64
    exact le_trans (by norm_num : (2 : ℝ) ^ (64 : ℝ) ≤ _) this
  have hsq8 : (8 : ℝ) ≤ Real.sqrt ℓ := by
    have : (8 : ℝ) = Real.sqrt 64 := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; exact Real.sqrt_le_sqrt hℓ64
  have hub : (a : ℝ) ≤ (c₁ + 1) * Real.sqrt ℓ := by
    dsimp [a, aPartB1]
    have hnot4 : ¬ lam < 4 := by
      have : 4 ≤ 2 ^ 64 := by decide
      omega
    rw [if_neg hnot4]; push_cast
    refine max_le (by nlinarith only [hc₁, hsq8]) ?_
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ c₁ * Real.sqrt ℓ by positivity)
    linarith only [hceil, hsq8]
  have ha8 : 8 ≤ a := haPartB1_ge8 c₁ lam
  have hd_p := binCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8
  have hvb := cfgTableVars_bounds_bin (a := a) (n₀ := n₀) ha8 le_rfl
  have hmMax_ge1 : 1 ≤ cfgMaxVars cfg :=
    Nat.le_trans (Nat.one_le_pow _ 2 (by decide))
      ((show 2 ^ a ≤ n₀ + 2 ^ a + cfg.r_maj by omega).trans (le_max_left _ _))
  have hmMax_le : cfgMaxVars cfg ≤ (2 ^ a) ^ 3 :=
    max_le hvb.2.1.1 (max_le hvb.2.1.2.1 hvb.2.1.2.2)
  have hM_48 : rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg) ≤ 2 ^ (48 * a ^ 2) := by
    have h2m : 2 * cfgMaxVars cfg ≤ 2 ^ (4 * a) := by
      calc 2 * cfgMaxVars cfg ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_le
        _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
        _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      rmDim (cfg.h_mask * cfg.dStar) (cfgMaxVars cfg)
        ≤ (2 * cfgMaxVars cfg) ^ (cfg.h_mask * cfg.dStar) := rmDim_le_two_mul_pow _ hmMax_ge1
      _ ≤ (2 ^ (4 * a)) ^ (12 * a) :=
        (Nat.pow_le_pow_left h2m _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hd_p.2.2.2.1)
      _ = 2 ^ (48 * a ^ 2) := by rw [← pow_mul]; congr 1; ring
  have h48_pow : 2 ^ (48 * a ^ 2) ≤ 1 * lam ^ d_M := by
    rw [one_mul]
    have hexp : ((48 * a ^ 2 : ℕ) : ℝ) ≤ ℓ * (d_M : ℝ) := by
      have hsq : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith only [hℓ64])
      have ha2 : (a : ℝ) ^ 2 ≤ (c₁ + 1) ^ 2 * ℓ := by
        calc (a : ℝ) ^ 2 ≤ ((c₁ + 1) * Real.sqrt ℓ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hub 2
          _ = (c₁ + 1) ^ 2 * (Real.sqrt ℓ ^ 2) := by ring
          _ = (c₁ + 1) ^ 2 * ℓ := by rw [hsq]
      have hd : 48 * (c₁ + 1) ^ 2 ≤ (d_M : ℝ) := by
        dsimp [d_M]; push_cast; linarith [Nat.le_ceil (48 * (c₁ + 1) ^ 2)]
      push_cast; nlinarith only [ha2, hd, hℓ64]
    have hr : ((2 ^ (48 * a ^ 2) : ℕ) : ℝ) ≤ ((lam ^ d_M : ℕ) : ℝ) := by
      calc ((2 ^ (48 * a ^ 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((48 * a ^ 2 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (ℓ * (d_M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((lam ^ d_M : ℕ) : ℝ) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos,
                Real.rpow_natCast]
            push_cast; rfl
    exact_mod_cast hr
  have hn_48 : 2 ^ a ≤ 2 ^ (48 * a ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith only [ha8])
  exact ⟨hn_48.trans h48_pow, hM_48.trans h48_pow⟩

lemma partB2_M_poly {c₂ : ℝ} (hc₂ : 0 < c₂) :
    let aFn := aPartB2 c₂
    let n₀Fn := n₀PartB2 c₂
    ∃ (C_M d_M lam_M : ℕ), 1 ≤ C_M ∧
      ∀ lam ≥ lam_M,
        2 ^ (aFn lam) ≤ C_M * lam ^ d_M ∧
        rmDim ((twoBCorCfgFamily (aFn lam) (n₀Fn lam)).h_mask *
               (twoBCorCfgFamily (aFn lam) (n₀Fn lam)).dStar)
          (cfgMaxVars (twoBCorCfgFamily (aFn lam) (n₀Fn lam))) ≤ C_M * lam ^ d_M := by
  dsimp only
  let m_M : ℕ := max 64 (Nat.ceil ((c₂ + 10) ^ 2) + 1)
  let d_M : ℕ := Nat.ceil (512 * (c₂ + 10)) + 1
  refine ⟨1, d_M, 2 ^ m_M, le_rfl, fun lam hlam => ?_⟩
  have h64 : 2 ^ 64 ≤ lam := (Nat.pow_le_pow_right (by decide) (le_max_left 64 _)).trans hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2 ^ 64) h64)
  let a := aPartB2 c₂ lam
  let n₀ := n₀PartB2 c₂ lam
  let cfg := twoBCorCfgFamily a n₀
  let D := cfg.h_mask * cfg.dStar
  let ℓ := Real.logb 2 (lam : ℝ)
  let Lℓ := Real.logb 2 ℓ
  have hm_ℓ : (m_M : ℝ) ≤ ℓ := by
    refine le_logb_two_of_rpow_le ?_
    rw [Real.rpow_natCast]; exact_mod_cast hlam
  have hℓ64 : (64 : ℝ) ≤ ℓ := by
    have : (64 : ℝ) ≤ (m_M : ℝ) := by exact_mod_cast (le_max_left 64 _)
    linarith only [this, hm_ℓ]
  have hLℓ6 : (6 : ℝ) ≤ Lℓ :=
    le_logb_two_of_rpow_le (le_trans (by norm_num : (2 : ℝ) ^ (6 : ℝ) ≤ 64) hℓ64)
  have hsq_rat : Real.sqrt ℓ ≤ ℓ / Lℓ := by
    rw [le_div_iff₀ (by linarith only [hLℓ6])]
    calc Real.sqrt ℓ * Lℓ ≤ Real.sqrt ℓ * Real.sqrt ℓ :=
        mul_le_mul_of_nonneg_left (logb_two_le_sqrt hℓ64) (Real.sqrt_nonneg _)
      _ = ℓ := Real.mul_self_sqrt (by linarith only [hℓ64])
  have h1_rat : (8 : ℝ) ≤ ℓ / Lℓ := by
    have h8 : (8 : ℝ) ≤ Real.sqrt ℓ := by
      have : (8 : ℝ) = Real.sqrt 64 := by
        rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt hℓ64
    exact h8.trans hsq_rat
  have hub : (a : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := by
    dsimp [a, aPartB2]
    have hnot16 : ¬ lam < 16 := by
      have : 16 ≤ 2 ^ 64 := by decide
      omega
    rw [if_neg hnot16]; push_cast
    refine max_le (by nlinarith only [hc₂, h1_rat]) ?_
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ c₂ * ℓ / Lℓ by exact div_nonneg (mul_nonneg hc₂.le (by linarith only [hℓ64])) (by linarith only [hLℓ6]))
    rw [add_mul, ← mul_div_assoc]
    dsimp only [ℓ, Lℓ] at hceil h1_rat ⊢
    linarith only [hceil, h1_rat]
  have hc2_sq : (c₂ + 10) ^ 2 ≤ ℓ :=
    ((Nat.le_ceil _).trans (by exact_mod_cast ((Nat.le_succ _).trans (le_max_right 64 _)))).trans hm_ℓ
  have hc2_sqrt : c₂ + 10 ≤ Real.sqrt ℓ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c₂ + 10)]
    exact Real.sqrt_le_sqrt hc2_sq
  have ha_ℓ2 : (a : ℝ) ≤ ℓ ^ 2 := by
    have h1 : ℓ / Lℓ ≤ ℓ := div_le_self (by linarith only [hℓ64]) (by linarith only [hLℓ6])
    have hsq_le_ℓ : Real.sqrt ℓ ≤ ℓ := (by linarith only [hLℓ6] : (1 : ℝ) ≤ Lℓ) |> fun h =>
      hsq_rat.trans (div_le_self (by linarith only [hℓ64]) h)
    calc (a : ℝ) ≤ (c₂ + 10) * (ℓ / Lℓ) := hub
      _ ≤ Real.sqrt ℓ * ℓ := mul_le_mul hc2_sqrt h1 (by positivity) (Real.sqrt_nonneg _)
      _ ≤ ℓ * ℓ := mul_le_mul_of_nonneg_right hsq_le_ℓ (by linarith only [hℓ64])
      _ = ℓ ^ 2 := (sq ℓ).symm
  have ha8 : 8 ≤ a := haPartB2_ge8 c₂ lam
  have hd_p := twoBCorCfgFamily_dStar_props (a := a) (n₀ := n₀) ha8
  have hvb := cfgTableVars_bounds_twoB (a := a) (n₀ := n₀) ha8 le_rfl
  have hD_le_128 : (D : ℝ) ≤ 128 * Lℓ := by
    let k_ℓ := Nat.ceil Lℓ
    have hk_le : (k_ℓ : ℝ) ≤ 2 * Lℓ := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ Lℓ by linarith only [hLℓ6])
      dsimp [k_ℓ]; linarith only [hceil, hLℓ6]
    have ha_pow : a ≤ 2 ^ (2 * k_ℓ) := by
      have hℓ_pow : ℓ ≤ (2 : ℝ) ^ (k_ℓ : ℝ) :=
        le_rpow_of_logb_two_le (by linarith only [hℓ64]) (Nat.le_ceil Lℓ)
      have har : (a : ℝ) ≤ ((2 ^ (2 * k_ℓ) : ℕ) : ℝ) := by
        calc (a : ℝ) ≤ ℓ ^ 2 := ha_ℓ2
          _ ≤ ((2 : ℝ) ^ (k_ℓ : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith only [hℓ64]) hℓ_pow 2
          _ = ((2 ^ (2 * k_ℓ) : ℕ) : ℝ) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (k_ℓ : ℝ)) 2, ← Real.rpow_mul (by norm_num),
                show (k_ℓ : ℝ) * ((2 : ℕ) : ℝ) = ((2 * k_ℓ : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast]
              push_cast; rfl
      exact_mod_cast har
    have hcl_le : Nat.clog 2 a ≤ 2 * k_ℓ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ha_pow
    have hD_nat : D ≤ 64 * k_ℓ :=
      (hd_p.2.2.2.2.1.trans (Nat.mul_le_mul_left 32 hcl_le)).trans_eq (by ring)
    have hD_r : (D : ℝ) ≤ 64 * (k_ℓ : ℝ) := by exact_mod_cast hD_nat
    linarith only [hD_r, hk_le]
  have hmMax_ge1 : 1 ≤ cfgMaxVars cfg :=
    Nat.le_trans (Nat.one_le_pow _ 2 (by decide))
      ((show 2 ^ a ≤ n₀ + 2 ^ a + cfg.r_maj by omega).trans (le_max_left _ _))
  have hmMax_le : cfgMaxVars cfg ≤ (2 ^ a) ^ 3 :=
    max_le hvb.2.1.1 (max_le hvb.2.1.2.1 hvb.2.1.2.2)
  have hM_4aD : rmDim D (cfgMaxVars cfg) ≤ 2 ^ (4 * a * D) := by
    have h2m : 2 * cfgMaxVars cfg ≤ 2 ^ (4 * a) := by
      calc 2 * cfgMaxVars cfg ≤ 2 * (2 ^ a) ^ 3 := Nat.mul_le_mul_left 2 hmMax_le
        _ = 2 ^ (3 * a + 1) := by rw [← pow_mul, mul_comm a 3, ← pow_succ']
        _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by decide) (by omega)
    calc rmDim D (cfgMaxVars cfg) ≤ (2 * cfgMaxVars cfg) ^ D := rmDim_le_two_mul_pow D hmMax_ge1
      _ ≤ (2 ^ (4 * a)) ^ D := Nat.pow_le_pow_left h2m D
      _ = 2 ^ (4 * a * D) := (pow_mul 2 (4 * a) D).symm
  have h4aD_pow : 2 ^ (4 * a * D) ≤ 1 * lam ^ d_M := by
    rw [one_mul]
    have hexp : ((4 * a * D : ℕ) : ℝ) ≤ ℓ * (d_M : ℝ) := by
      have h1 : (a : ℝ) * (D : ℝ) ≤ ((c₂ + 10) * (ℓ / Lℓ)) * (128 * Lℓ) :=
        mul_le_mul hub hD_le_128 (Nat.cast_nonneg _) (by positivity)
      have h2 : ((c₂ + 10) * (ℓ / Lℓ)) * (128 * Lℓ) = 128 * (c₂ + 10) * ℓ := by
        field_simp [(show Lℓ ≠ 0 by linarith only [hLℓ6])]
      have hd : 512 * (c₂ + 10) ≤ (d_M : ℝ) := by
        dsimp [d_M]; push_cast; linarith [Nat.le_ceil (512 * (c₂ + 10))]
      push_cast; nlinarith only [h1, h2, hd, hℓ64]
    have hr : ((2 ^ (4 * a * D) : ℕ) : ℝ) ≤ ((lam ^ d_M : ℕ) : ℝ) := by
      calc ((2 ^ (4 * a * D) : ℕ) : ℝ) = (2 : ℝ) ^ ((4 * a * D : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (ℓ * (d_M : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((lam ^ d_M : ℕ) : ℝ) := by
            rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hlam_pos,
                Real.rpow_natCast]
            push_cast; rfl
    exact_mod_cast hr
  have hD_pos : 1 ≤ D := by
    dsimp [D, cfg]; rw [hd_p.1]
    change 1 ≤ prmHMask a * 8
    have := prmHMask_ge_ten ha8; omega
  have hn_4aD : 2 ^ a ≤ 2 ^ (4 * a * D) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hD_pos])
  exact ⟨hn_4aD.trans h4aD_pow, hM_4aD.trans h4aD_pow⟩


end AlignmentAdditions

end

end RMCompactHE
