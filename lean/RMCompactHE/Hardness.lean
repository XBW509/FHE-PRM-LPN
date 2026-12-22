/-
  RMCompactHE/Hardness.lean
  Section 4 Aggregator & Section 1 Informal Theorem 1 (`ithm_reductions`, `ithm:reductions`):
  Re-exports all Section 4 definitions and theorems (`HardnessDefs` + `SearchToDecision`)
  and bundles Informal Theorem 1 from Section 1.1.1 (`intro.tex`).
-/
import RMCompactHE.SearchToDecision

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-- **Informal Theorem 1 (Search-to-Decision and Restricted-Model Reductions,
`ithm:reductions`, Section 1.1.1 / Section 4).**
Bundles:
(i) Worst-case search to average-case single-column decision without `1/M` loss (Theorem 4.4)
    and `k`-column to single-column decision with loss `k` (Lemma 4.5);
(ii) Information-theoretic equivalence of the degree-`≤ d*` polynomial component (Corollary 4.7)
     and adaptive `(2^{d*+1} - 1)`-query point-evaluation access (Theorem 4.6) to standard
     binary LPN at noise rate `p = p(h_mask, L_sum)`. -/
theorem ithm_reductions
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) {c : ℕ} (hc : 1 ≤ c) (mVec : Fin c → ℕ)
    (dStar : ℕ) (hd : 1 ≤ dStar) (h_mask : ℕ) (hh : 2 ≤ h_mask)
    (L_sum : ℕ) (hL : 1 ≤ L_sum)
    (hm : ∀ ι : Fin c, h_mask * dStar ≤ mVec ι)
    (hM1 : (16 / (1 - 2 * ermRate h_mask L_sum) ^ 2) * (n : ℝ) ≤
      (rmDim dStar (mVec ⟨0, hc⟩) : ℝ))
    (eIdx : Fin (∑ ι : Fin c, rmDim dStar (mVec ι)) ≃
      (Σ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ dStar})) :
    let p := ermRate h_mask L_sum
    let T_ev := 2 ^ (dStar + 1) - 1
    let N_low := ∑ ι : Fin c, rmDim dStar (mVec ι)
    -- (i-a) Worst-case search to single-column average-case decision (Theorem 4.4)
    (∀ (D₁ : FinDist.Distinguisher (∀ ι : Fin c,
          CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1))
       {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
       ε ≤ FinDist.adv
         (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
         (DPRMLPNUnif n 1 mVec dStar h_mask) D₁.acc →
       ∀ s : Fin n → F2,
         (3 / 8 : ℝ) * ε - ((2 : ℝ) ^ n)⁻¹ ≤
           ((SPRMLPN n mVec dStar h_mask L_sum s).bind
             (prmLearn n hn hc mVec dStar h_mask L_sum ε hM1 D₁)).prob
             (fun sHat => sHat = s)) ∧
    -- (i-b) Multi-column to single-column decision with loss `k` (Lemma 4.5)
    (∀ (D_k : FinDist.Distinguisher (∀ ι : Fin c,
          CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)),
       let simAcc := colHybridSimAcc n k hk mVec dStar h_mask L_sum D_k.acc
       let D₁ := colHybridDistinguisher n k hk mVec dStar h_mask L_sum D_k
       (∀ chall, 0 ≤ simAcc chall ∧ simAcc chall ≤ 1) ∧
       (FinDist.adv
         (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
         (DPRMLPNUnif n 1 mVec dStar h_mask) simAcc =
       FinDist.adv
         (DPRMLPNReal n k mVec dStar h_mask L_sum)
         (DPRMLPNUnif n k mVec dStar h_mask) D_k.acc / (k : ℝ)) ∧
       (D₁.acc = simAcc ∧
        D₁.time = D_k.time + colHybridTimeOvhd n k mVec dStar h_mask ∧
        ∀ 𝓜 : CompModel, 𝓜.Admissible D_k → 𝓜.Admissible D₁)) ∧
    -- (ii-a) Low-degree `≤ d*` component isomorphism to standard binary LPN (Corollary 4.7)
    (∃ L : ∀ ι : Fin c,
        Matrix {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}
               {I : Finset (Fin (mVec ι)) // I.card ≤ dStar} F2,
       (∀ ι : Fin c, L ι * L ι = 1) ∧
       (DPRMLPNReal n k mVec dStar h_mask L_sum).map
         (fun M =>
           (Matrix.of (fun r i =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).1) (eIdx r).2 i),
            Matrix.of (fun r j =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).2) (eIdx r).2 j))) =
         MultiColDLPNReal n N_low k p
           (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum) ∧
       (DPRMLPNUnif n k mVec dStar h_mask).map
         (fun M =>
           (Matrix.of (fun r i =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).1) (eIdx r).2 i),
            Matrix.of (fun r j =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).2) (eIdx r).2 j))) =
         MultiColDLPNUnif n N_low k) ∧
    -- (ii-b) Bounded `(2^{d*+1} - 1)`-query point-evaluation equivalence to binary LPN (Theorem 4.6)
    (∀ {Out : Type} [DecidableEq Out]
       (dT : FinDist (EvalQueryTree c mVec n k Out)),
       (∀ T ∈ dT.pmf.support, T.RespectsBudget T_ev (fun _ => ∅)) →
       dT.bind (fun T => (DPRMLPNReal n k mVec dStar h_mask L_sum).map T.runOnTables) =
         dT.bind (fun T =>
           (MultiColDLPNReal n (c * T_ev) k p
             (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)).map T.runFromLPN) ∧
       dT.bind (fun T => (DPRMLPNUnif n k mVec dStar h_mask).map T.runOnTables) =
         dT.bind (fun T => (MultiColDLPNUnif n (c * T_ev) k).map T.runFromLPN)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D₁ ε hε0 hε1 hadv s
    exact (thm_search_to_decision n hn hc mVec dStar hd h_mask hh L_sum hL hm hM1
      D₁ hε0 hε1 hadv).2.2.2 s
  · intro D_k
    exact lem_column n k hk mVec dStar h_mask L_sum D_k
  · obtain ⟨hL_inv, hReal, hUnif⟩ := cor_low_deg_lpn n k mVec (dStar := dStar) hh L_sum eIdx
    exact ⟨_, fun ι => (hL_inv ι).2.2, hReal, hUnif⟩
  · intro Out _ dT hsupp
    exact thm_eval_query_rand n k mVec (dStar := dStar) hh L_sum dT hsupp


/-- Strengthened Informal Theorem 1 (`ithm:reductions`, `intro.tex:37` / Section 4):
bundles query complexity `O(n²/ε²)`, candidate list size `O(n/ε²)`, check-point count `N_chk ≤ M(d*, m₁)`,
single-query `CompModel` affine-pullback admissibility, `k`-column hybrid reduction, unit-triangular
self-inverse low-degree LPN isomorphism `L_ι`, and adaptive `(2^{d*+1} - 1)`-query equivalence. -/
theorem ithm_reductions_full
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) {c : ℕ} (hc : 1 ≤ c) (mVec : Fin c → ℕ)
    (dStar : ℕ) (hd : 1 ≤ dStar) (h_mask : ℕ) (hh : 2 ≤ h_mask)
    (L_sum : ℕ) (hL : 1 ≤ L_sum)
    (hm : ∀ ι : Fin c, h_mask * dStar ≤ mVec ι)
    (hM1 : (16 / (1 - 2 * ermRate h_mask L_sum) ^ 2) * (n : ℝ) ≤
      (rmDim dStar (mVec ⟨0, hc⟩) : ℝ))
    (eIdx : Fin (∑ ι : Fin c, rmDim dStar (mVec ι)) ≃
      (Σ ι : Fin c, {I : Finset (Fin (mVec ι)) // I.card ≤ dStar})) :
    let p := ermRate h_mask L_sum
    let T_ev := 2 ^ (dStar + 1) - 1
    let N_low := ∑ ι : Fin c, rmDim dStar (mVec ι)
    let ChallType := ∀ ι : Fin c, CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) 1
    -- (i-a) Full Theorem 4.4 quantitative bounds + worst-case recovery
    (∀ (D₁ : FinDist.Distinguisher ChallType)
       {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1),
       ε ≤ FinDist.adv
         (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
         (DPRMLPNUnif n 1 mVec dStar h_mask) D₁.acc →
       let t := glDim n ε
       (2 * n * Fintype.card (NZMask t) ≤ 8 * n * (Nat.ceil (16 * (n : ℝ) / ε ^ 2) + 1)) ∧
       (prmCheckCount n h_mask L_sum ≤ rmDim dStar (mVec ⟨0, hc⟩)) ∧
       (∀ I L, L ∈ (glCombinedDist (by omega : 1 ≤ n) D₁ t I).pmf.support →
         L.card ≤ 2 * 2 ^ t ∧ 2 * 2 ^ t ≤ 8 * (Nat.ceil (16 * (n : ℝ) / ε ^ 2) + 1)) ∧
       (∀ s : Fin n → F2,
         (3 / 8 : ℝ) * ε - ((2 : ℝ) ^ n)⁻¹ ≤
           ((SPRMLPN n mVec dStar h_mask L_sum s).bind
             (prmLearn n hn hc mVec dStar h_mask L_sum ε hM1 D₁)).prob
             (fun sHat => sHat = s))) ∧
    -- (i-a') Single-query `CompModel` affine-pullback admissibility of `buildPredChall`
    (∀ (v : Fin n → F2) (jStar : Fin n) (b : F2) (𝓜 : CompModel)
       (D₁ : FinDist.Distinguisher ChallType),
       𝓜.Admissible D₁ →
       𝓜.Admissible (pullDistinguisherPrelim D₁
         (fun I : ChallType =>
           ((FinDist.unifType (Fin n → F2)).prod
             (FinDist.unifType (∀ ι : Fin c, STDColVec (h_mask * dStar) (mVec ι)))).map
             (fun ω => buildPredChall (by omega : 1 ≤ n) v jStar
               (fun ι => ((I ι).1, fun K => (I ι).2 K 0)) b ω.1 ω.2))
         (BitEncoding.bitLen ChallType + 1))) ∧
    -- (i-b) Multi-column to single-column decision with loss `k` (Lemma 4.5)
    (∀ (D_k : FinDist.Distinguisher (∀ ι : Fin c,
          CoeffMat (h_mask * dStar) (mVec ι) n × CoeffMat (h_mask * dStar) (mVec ι) k)),
       let simAcc := colHybridSimAcc n k hk mVec dStar h_mask L_sum D_k.acc
       let D₁ := colHybridDistinguisher n k hk mVec dStar h_mask L_sum D_k
       (∀ chall, 0 ≤ simAcc chall ∧ simAcc chall ≤ 1) ∧
       (FinDist.adv
         (DPRMLPNReal n 1 mVec dStar h_mask L_sum)
         (DPRMLPNUnif n 1 mVec dStar h_mask) simAcc =
       FinDist.adv
         (DPRMLPNReal n k mVec dStar h_mask L_sum)
         (DPRMLPNUnif n k mVec dStar h_mask) D_k.acc / (k : ℝ)) ∧
       (D₁.acc = simAcc ∧
        D₁.time = D_k.time + colHybridTimeOvhd n k mVec dStar h_mask ∧
        ∀ 𝓜 : CompModel, 𝓜.Admissible D_k → 𝓜.Admissible D₁)) ∧
    -- (ii-a) Low-degree `≤ d*` component isomorphism to binary LPN with unit-triangular `L_ι` (Corollary 4.7)
    (∃ L : ∀ ι : Fin c,
        Matrix {J : Finset (Fin (mVec ι)) // J.card ≤ dStar}
               {I : Finset (Fin (mVec ι)) // I.card ≤ dStar} F2,
       (∀ ι : Fin c,
         (∀ I, L ι I I = 1) ∧
         (∀ J I, (J.1.card < I.1.card ∨ (J.1.card = I.1.card ∧ I ≠ J)) → L ι J I = 0) ∧
         L ι * L ι = 1) ∧
       (DPRMLPNReal n k mVec dStar h_mask L_sum).map
         (fun M =>
           (Matrix.of (fun r i =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).1) (eIdx r).2 i),
            Matrix.of (fun r j =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).2) (eIdx r).2 j))) =
         MultiColDLPNReal n N_low k p
           (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum) ∧
       (DPRMLPNUnif n k mVec dStar h_mask).map
         (fun M =>
           (Matrix.of (fun r i =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).1) (eIdx r).2 i),
            Matrix.of (fun r j =>
              (L (eIdx r).1 * lowDegCoeffMat (Nat.le_mul_of_pos_left dStar (by omega))
                (M (eIdx r).1).2) (eIdx r).2 j))) =
         MultiColDLPNUnif n N_low k) ∧
    -- (ii-b) Bounded `(2^{d*+1} - 1)`-query point-evaluation equivalence to binary LPN (Theorem 4.6)
    (∀ {Out : Type} [DecidableEq Out]
       (dT : FinDist (EvalQueryTree c mVec n k Out)),
       (∀ T ∈ dT.pmf.support, T.RespectsBudget T_ev (fun _ => ∅)) →
       dT.bind (fun T => (DPRMLPNReal n k mVec dStar h_mask L_sum).map T.runOnTables) =
         dT.bind (fun T =>
           (MultiColDLPNReal n (c * T_ev) k p
             (ermRate_nonneg (by omega) L_sum) (ermRate_le_one hh L_sum)).map T.runFromLPN) ∧
       dT.bind (fun T => (DPRMLPNUnif n k mVec dStar h_mask).map T.runOnTables) =
         dT.bind (fun T => (MultiColDLPNUnif n (c * T_ev) k).map T.runFromLPN)) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D₁ ε hε0 hε1 hadv
    have hstd := thm_search_to_decision n hn hc mVec dStar hd h_mask hh L_sum hL hm hM1
      D₁ hε0 hε1 hadv
    exact ⟨hstd.1, hstd.2.1,
      fun I L hsupp => ⟨hstd.2.2.1 I L hsupp, glDim_list_bound n hε0⟩, hstd.2.2.2⟩
  · intro v jStar b 𝓜 D₁ hAdm
    exact (isAffineBitKernel_buildPredChall (by omega) mVec (h_mask * dStar) v jStar b).2 𝓜 D₁ hAdm
  · intro D_k
    exact lem_column n k hk mVec dStar h_mask L_sum D_k
  · obtain ⟨hL_props, hReal, hUnif⟩ := cor_low_deg_lpn n k mVec (dStar := dStar) hh L_sum eIdx
    exact ⟨fun ι => (hammingBallMat dStar (mVec ι)).transpose, hL_props, hReal, hUnif⟩
  · intro Out _ dT hsupp
    exact thm_eval_query_rand n k mVec (dStar := dStar) hh L_sum dT hsupp


end RMCompactHE
