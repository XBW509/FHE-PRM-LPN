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

end RMCompactHE
