/-
  RMCompactHE/Cryptanalysis.lean
  Section 5 Umbrella Module & Informal Theorem 2 (`ithm:cryptanalysis`, `intro.tex`):
  Bundles:
  - Theorem 5.1 (`thm_top_linear_bound`, `thm:top-linear-bound`): top-degree linear-test bias bound
    `((h_mask - 1) 2^{-choose(2d*, d*)})^{L_sum}` and adaptive multi-column query bound;
  - Proposition 5.2 (`prop_zero_slice`, `prop:zero-slice`): product-codeword annihilator of degree
    `L_sum d*`, secret-invariant syzygy kernel dimension, statistical-distance bound `2^{-n/2}`,
    and codomain system dimension `M(D_ann + D*, m') ≥ 2^{L_sum d*}`;
  - Theorem 5.3 (`thm_flattening`, `thm:flattening`): low-degree noise attack, partial-derivative
    right-kernel isolation & secret recovery, and odd-`d*` Leibniz rank bound;
  - Theorem 5.4 (`thm_pfaffian_lpn`, `thm:pfaffian-lpn`): characteristic-two exterior divided-power
    `γ_{L_sum + 1}` annihilation, single-column `DPRMLPN` distinguisher, radius-`L_sum` support
    coverage, and exact degree-`L_sum` algebraic optimality.
-/
import RMCompactHE.AlgebraicAttacks

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-- **Informal Theorem 2** (`ithm:cryptanalysis`, Linear-Test Bias Bound and Algebraic Attacks;
Section 5, `intro.tex`):
Bundles:
- **(i) Top-degree linear tests** (`thm_top_linear_bound`): every nonzero `𝔽₂`-linear functional on
  `π_{D*}(E)` has bias in `[0, ((h_mask - 1) 2^{-choose(2d*, d*)})^{L_sum}]`, bounding any
  `q_lin`-query-per-column adaptive distinguisher with unbounded `Coeff(U)` preprocessing by
  `(c k / 2) 2^{q_lin} β_max`;
- **(ii) Annihilator syzygies** (`prop_zero_slice`): product-codeword annihilators in `RM(L_sum d*, m)`
  exist with probability `(1 - 2^{-h_mask})^{L_sum} ≥ 7/8` (`h_mask ≥ clog 2 L_sum + 3`), `dim ker(Φ_syz)`
  is invariant under secret shifts, has distinguishing advantage `≤ 2^{-n/2}` unless `m' > L_sum d*`
  and `M(D*, m') > n / 2`, and requires codomain dimension `M(L_sum d* + D*, m') ≥ 2^{L_sum d*}`
  whenever `L_sum d* < m'`;
- **(iii) Algebraic attacks outside our parameter regime** (`thm_flattening`, `thm_pfaffian_lpn`):
  odd-`d*` partial-derivative right-kernel secret recovery with rank bound
  `L_sum (d* + 1)^{h_mask} choose(s, r_0)^{h_mask}`, divided-power annihilation `γ_{L_sum + 1}(π_{D*}(E)) = 0`
  and single-column `DPRMLPN` distinguishing, and exact degree-`L_sum` optimality over `supp(Coeff(ERM))`. -/
theorem ithm_cryptanalysis
    (n : ℕ) {dStar m h_mask L_sum : ℕ}
    (hd : 1 ≤ dStar) (hh : 2 ≤ h_mask) (hL : 1 ≤ L_sum)
    (hm : h_mask * dStar ≤ m) :
    let DStar := h_mask * dStar
    let D_ann := L_sum * dStar
    let β_max := topBiasMax dStar h_mask L_sum
    -- (i) Top-degree linear tests and adaptive multi-column query bound
    ((∀ (ψ : ExtForm DStar m →ₗ[F2] F2), ψ ≠ 0 →
        0 ≤ (ERM dStar m h_mask L_sum).expect (fun E => charF2 (ψ (homogPart DStar E.1))) ∧
        (ERM dStar m h_mask L_sum).expect (fun E => charF2 (ψ (homogPart DStar E.1))) ≤ β_max) ∧
      (∀ (k q_lin : ℕ) {c : ℕ} (mVec : Fin c → ℕ), (∀ ι : Fin c, DStar ≤ mVec ι) →
        ∀ {Out : Type}
          (treeOfU : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n) →
            AdaptiveTopLinTree c mVec DStar k Out),
          (∀ U_mat, (treeOfU U_mat).RespectsBudget (fun _ _ => q_lin)) →
          ∀ (post : (∀ ι : Fin c, CoeffMat DStar (mVec ι) n) → Out → ℝ),
            (∀ U_mat out, 0 ≤ post U_mat out) →
            (∀ U_mat out, post U_mat out ≤ 1) →
            FinDist.adv
              (DPRMLPNReal n k mVec dStar h_mask L_sum)
              (DPRMLPNUnif n k mVec dStar h_mask)
              (fun M => post (fun ι => (M ι).1)
                ((treeOfU (fun ι' => (M ι').1)).run (fun ι j => topSliceCol (M ι).2 j))) ≤
            ((c * k : ℝ) / 2) * ((2 : ℝ) ^ q_lin) * β_max)) ∧
    -- (ii) Product-codeword annihilator syzygies and `2^{L_sum d*}` codomain system lower bound
    ((Nat.clog 2 L_sum + 3 ≤ h_mask →
        (7 / 8 : ℝ) ≤ (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum ∧
        (FinDist.unifType (Fin L_sum × Fin h_mask → RM dStar m)).prob
          (fun Q =>
            (∀ ν : Fin L_sum, ∃ τ : Fin h_mask, (Q (ν, τ)).1.eval 0 = 0) ∧
            ∃ gStar : RM D_ann m,
              gStar.1.eval 0 = 1 ∧ gStar.1 * (ermPolyFromFactors Q).1 = 0) =
          (1 - ((1 / 2 : ℝ) ^ h_mask)) ^ L_sum) ∧
      (2 * D_ann ≤ n →
        ∀ {m' : ℕ} (emb : Fin m' ↪ Fin m),
          (¬ (D_ann < m' ∧ n < 2 * rmDim DStar m') →
            ∀ {f : ℕ → ℝ}, (∀ d, 0 ≤ f d) → (∀ d, f d ≤ 1) →
              FinDist.adv
                (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum)
                (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask)
                (fun M => f (dimKerSyzygyFromMat D_ann emb (M 0))) ≤
              (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
          (D_ann < m' → 2 ^ D_ann ≤ rmDim (D_ann + DStar) m'))) ∧
    -- (iii-a) Odd-degree partial-derivative right-kernel attack & rank bound
    ((∀ {s_vars t : ℕ} (emb : Fin s_vars ↪ Fin m) (ht : t ≤ DStar),
        let R_s := flatteningRankBound s_vars dStar h_mask L_sum t
        (∀ Q : Fin L_sum × Fin h_mask → RM dStar m,
          matRankF2
            (catalecticant t ht
              (homogPart DStar (restrictPoly emb (ermPolyFromFactors Q).1))) ≤ R_s) ∧
        (R_s < s_vars.choose t →
          ∀ s : Fin n → F2,
            1 - (((2 : ℝ) ^ (n * s_vars.choose t + R_s)) + ((2 : ℝ) ^ n)) *
                  (((2 : ℝ) ^ ((s_vars - t).choose (DStar - t)))⁻¹) ≤
              ((FinDist.unifType (Fin n → RM DStar m)).prod
                (ERM dStar m h_mask L_sum)).prob
                (fun UE =>
                  let Y : RM DStar m :=
                    ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                     BoolPoly.isDegLe_add
                       (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                         BoolPoly.isDegLe_smul _ (UE.1 i).2)
                       UE.2.2⟩
                  flatteningRecover emb t ht UE.1 Y = s))) ∧
      (∀ {s_vars r₀ t : ℕ}, 2 * r₀ ≤ s_vars →
        flatteningRankBound s_vars (2 * r₀ + 1) h_mask L_sum t ≤
          L_sum * ((2 * r₀ + 1 + 1) ^ h_mask) * ((s_vars.choose r₀) ^ h_mask))) ∧
    -- (iii-b) Divided-power annihilation `γ_{L_sum + 1}`, distinguishing, & degree-`L_sum` optimality
    ((∀ Q : Fin L_sum × Fin h_mask → RM dStar m,
        gammaDiv (L_sum + 1) (homogPart DStar (ermPolyFromFactors Q).1) = 0) ∧
      (∀ S₀ : ℕ, (L_sum + 1) * DStar ≤ m →
        2 * S₀ * ((L_sum + 1) * DStar).choose DStar +
          (L_sum + 1) * DStar * m.choose (DStar - 1) ≤ m.choose DStar →
        ∃ K : Fin S₀ → {S : Finset (Fin m) // S.card = (L_sum + 1) * DStar},
          1 - ((2 : ℝ) ^ (∑ k ∈ Finset.Icc 1 (min (L_sum + 1) n), n.choose k)) *
                ((1 - (((2 : ℝ) ^ (L_sum + 1))⁻¹)) ^ S₀) ≤
            FinDist.adv
              (DPRMLPNReal n 1 (fun _ : Fin 1 => m) dStar h_mask L_sum)
              (DPRMLPNUnif n 1 (fun _ : Fin 1 => m) dStar h_mask)
              (divPowerDistinguisher (L_sum := L_sum) n K).acc) ∧
      (L_sum ≤ rmDim DStar m →
        ∀ (eIdx : {I : Finset (Fin m) // I.card ≤ DStar} ≃ Fin (rmDim DStar m))
          (P : BoolPoly (rmDim DStar m)),
          BoolPoly.IsDegLe L_sum P →
          (∀ v : {I : Finset (Fin m) // I.card ≤ DStar} → F2,
            0 < ((ERM dStar m h_mask L_sum).map (rmCoeffEquiv DStar m)).pmf v →
            P.eval (v ∘ eIdx.symm) = 0) →
          P = 0)) := by
  have h51 := thm_top_linear_bound hd hh hL
  have h52 := prop_zero_slice n hd hh hL hm
  have h53 := thm_flattening n
  have h54 := thm_pfaffian_lpn hd hh hL hm
  refine ⟨⟨fun ψ hψ => h51.1 hm ψ hψ,
           fun k q_lin {c} mVec hmV {Out} treeOfU hbud post hp0 hp1 =>
             h51.2.2 n k q_lin mVec hmV treeOfU hbud post hp0 hp1⟩,
          ⟨h52.2.2.2.1, h52.2.2.2.2.2⟩,
          ⟨fun {s_vars t} emb ht => ⟨(h53.2.1 emb ht).2.1, (h53.2.1 emb ht).2.2⟩,
           fun hs => h53.2.2 hs⟩,
          ⟨h54.2.2.1, (h54.2.2.2.1 n).2.2, h54.2.2.2.2.2⟩⟩


/-- Umbrella asymptotic parameter-regime bundle for Section 5 / Informal Theorem 2 (`Cryptanalysis.lean`). -/
theorem ithm_cryptanalysis_regimes :
    -- (i) Top-degree linear tests asymptotic & calibrated query lower bounds
    ((∀ (dStar h_mask L_sum c k q_lin : ℕ → ℕ) (mVec : ∀ n, Fin (c n) → ℕ)
        {θ : ℝ}, 0 < θ → θ < 1 →
        (∀ n, 1 ≤ dStar n ∧ 2 ≤ h_mask n ∧
          h_mask n ≤ 2 ^ ((2 * dStar n).choose (dStar n) - 1) ∧
          1 ≤ L_sum n ∧ 1 ≤ c n * k n ∧
          (∀ ι : Fin (c n), h_mask n * dStar n ≤ mVec n ι)) →
        (∀ B : ℝ, ∃ n₀, ∀ n ≥ n₀, B ≤ topLinExponent (dStar n) (h_mask n) (L_sum n)) →
        (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀,
          Real.logb 2 ((c n * k n : ℕ) : ℝ) ≤
            ε * topLinExponent (dStar n) (h_mask n) (L_sum n)) →
        (∀ n, (q_lin n : ℝ) ≤ θ * topLinExponent (dStar n) (h_mask n) (L_sum n)) →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          1 ≤ topLinExponent (dStar n) (h_mask n) (L_sum n) ∧
          ∀ {Out : Type}
            (treeOfU : (∀ ι : Fin (c n), CoeffMat (h_mask n * dStar n) (mVec n ι) n) →
              AdaptiveTopLinTree (c n) (mVec n) (h_mask n * dStar n) (k n) Out),
            (∀ U_mat, (treeOfU U_mat).RespectsBudget (fun _ _ => q_lin n)) →
            ∀ (post : (∀ ι : Fin (c n), CoeffMat (h_mask n * dStar n) (mVec n ι) n) → Out → ℝ),
              (∀ U_mat out, 0 ≤ post U_mat out) →
              (∀ U_mat out, post U_mat out ≤ 1) →
              FinDist.adv
                (DPRMLPNReal n (k n) (mVec n) (dStar n) (h_mask n) (L_sum n))
                (DPRMLPNUnif n (k n) (mVec n) (dStar n) (h_mask n))
                (fun M => post (fun ι => (M ι).1)
                  ((treeOfU (fun ι' => (M ι').1)).run (fun ι j => topSliceCol (M ι).2 j))) ≤
              (2 : ℝ) ^ (- ((1 - θ) / 2) * topLinExponent (dStar n) (h_mask n) (L_sum n))) ∧
     (∀ (dStar : ℕ → ℕ) {c_d θ : ℝ}, 0 < c_d → 0 < θ → θ < 1 →
        (∃ a₀ : ℕ, ∀ a ≥ a₀, c_d * (a : ℝ) / Real.logb 2 (a : ℝ) ≤ (dStar a : ℝ)) →
        ∃ a₁ : ℕ, ∀ a ≥ a₁,
          prmHMask a ≤ 2 ^ ((2 * dStar a).choose (dStar a) - 1) ∧
          ((2 ^ a : ℕ) : ℝ) ^ ((c_d / 2) / Real.logb 2 (a : ℝ)) ≤
            θ * topLinExponent (dStar a) (prmHMask a) (prmLSum a))) ∧
    -- (iii-a) Odd-`d*` partial-derivative flattening key-recovery regimes (a1), (a2), (b)
    ((∀ (r₀ h_mask : ℕ), 4 ≤ h_mask →
       ∀ (L_sum s_vars m : ℕ → ℕ) {c_s : ℝ}, 0 < c_s →
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, (L_sum n : ℝ) ≤ (n : ℝ) ^ ε) →
       (∀ n : ℕ, c_s * (n : ℝ) ≤ (s_vars n : ℝ) ∧ s_vars n ≤ m n) →
       let dStar := 2 * r₀ + 1
       let DStar := h_mask * dStar
       let t := DStar / 2 - 1
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
           flatteningRankBound (s_vars n) dStar h_mask (L_sum n) t < (s_vars n).choose t ∧
           (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
           ∀ s : Fin n → F2,
             1 - (2 : ℝ) ^ (-(1 : ℝ) * (n : ℝ)) ≤
               ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                 (ERM dStar (m n) h_mask (L_sum n))).prob
                 (fun UE =>
                   let Y : RM DStar (m n) :=
                     ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                      BoolPoly.isDegLe_add
                        (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                          BoolPoly.isDegLe_smul _ (UE.1 i).2)
                        UE.2.2⟩
                   flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s)) ∧
     (∀ (r₀ h_mask L_sum s_vars m : ℕ → ℕ)
        {c_h1 c_h2 C_D C_L c_s : ℝ},
        0 < c_h1 → c_h1 ≤ c_h2 → 0 < C_D → 0 ≤ C_L → 0 < c_s →
        (∃ n_init : ℕ, ∀ n ≥ n_init,
          c_h1 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (h_mask n : ℝ) ∧
          (h_mask n : ℝ) ≤ c_h2 * Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
          ((h_mask n * (2 * r₀ n + 1) : ℕ) : ℝ) ≤ C_D * Real.logb 2 (n : ℝ) ∧
          (L_sum n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ C_L ∧
          c_s * (n : ℝ) ≤ (s_vars n : ℝ) ∧ s_vars n ≤ m n) →
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          let dStar := 2 * r₀ n + 1
          let DStar := h_mask n * dStar
          let t := DStar / 2 - 1
          ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
            flatteningRankBound (s_vars n) dStar (h_mask n) (L_sum n) t < (s_vars n).choose t ∧
            (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
            ∀ s : Fin n → F2,
              1 - (2 : ℝ) ^ (-(1 : ℝ) * (n : ℝ)) ≤
                ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                  (ERM dStar (m n) (h_mask n) (L_sum n))).prob
                  (fun UE =>
                    let Y : RM DStar (m n) :=
                      ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                       BoolPoly.isDegLe_add
                         (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                           BoolPoly.isDegLe_smul _ (UE.1 i).2)
                         UE.2.2⟩
                    flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s)) ∧
     (∀ (r₀ : ℕ) (L_sum s_vars m : ℕ → ℕ) {ε_s : ℝ}, 0 < ε_s →
        (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀, (L_sum n : ℝ) ≤ (n : ℝ) ^ ε) →
        (∀ n : ℕ, ((3 * ((2 * r₀ + 1 : ℕ) : ℝ) + 1) / 2 + ε_s) * (n : ℝ) ≤ (s_vars n : ℝ) ∧
          s_vars n ≤ m n) →
        let dStar := 2 * r₀ + 1
        let DStar := 3 * dStar
        let t := DStar / 2
        ∃ n₀ : ℕ, ∀ n ≥ n₀,
          ∃ (hs_m : s_vars n ≤ m n) (ht_D : t ≤ DStar),
            flatteningRankBound (s_vars n) dStar 3 (L_sum n) t < (s_vars n).choose t ∧
            (s_vars n).choose (DStar - t) ≤ rmDim DStar (m n) ∧
            ∀ s : Fin n → F2,
              1 - (2 : ℝ) ^ (-(ε_s / 4) * (n : ℝ)) ≤
                ((FinDist.unifType (Fin n → RM DStar (m n))).prod
                  (ERM dStar (m n) 3 (L_sum n))).prob
                  (fun UE =>
                    let Y : RM DStar (m n) :=
                      ⟨(∑ i : Fin n, (s i) • (UE.1 i).1) + UE.2.1,
                       BoolPoly.isDegLe_add
                         (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
                           BoolPoly.isDegLe_smul _ (UE.1 i).2)
                         UE.2.2⟩
                    flatteningRecover (Fin.castLEEmb hs_m) t ht_D UE.1 Y = s))) ∧
    -- (iii-b) Divided-power `poly(M(D*, m))` distinguishing regime
    (∀ (dStar h_mask L_sum m : ℕ → ℕ) {c₀ c_m : ℝ}, 0 < c₀ → 0 < c_m →
       (∀ n, 1 ≤ dStar n ∧ 2 ≤ h_mask n ∧ 1 ≤ L_sum n ∧
         L_sum n ≤ (h_mask n * dStar n) / 3 ∧
         (L_sum n : ℝ) ≤ c₀ * Real.logb 2 ((m n : ℝ) / ((h_mask n * dStar n : ℕ) : ℝ)) ∧
         c_m * (n : ℝ) ≤ (m n : ℝ)) →
       (∀ ε : ℝ, 0 < ε → ∃ n₀, ∀ n ≥ n₀,
         ((h_mask n * dStar n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε) →
       ∃ n₀ : ℕ, ∀ n ≥ n₀,
         let DStar := h_mask n * dStar n
         let q := L_sum n + 1
         let N_mon := ∑ k ∈ Finset.Icc 1 (min q n), n.choose k
         let S₀ := 2 ^ q * (N_mon + n)
         q * DStar ≤ m n ∧
         2 * S₀ * (q * DStar).choose DStar + q * DStar * (m n).choose (DStar - 1) ≤
           (m n).choose DStar ∧
         N_mon ≤ rmDim DStar (m n) ∧
         2 ^ (q * DStar) ≤ (rmDim DStar (m n)) ^ (Nat.ceil c₀ + 2) ∧
         ∃ K : Fin S₀ → {S : Finset (Fin (m n)) // S.card = q * DStar},
           1 - (2 : ℝ) ^ (-(n : ℝ)) ≤
             FinDist.adv
               (DPRMLPNReal n 1 (fun _ : Fin 1 => m n) (dStar n) (h_mask n) (L_sum n))
               (DPRMLPNUnif n 1 (fun _ : Fin 1 => m n) (dStar n) (h_mask n))
               (divPowerDistinguisher (L_sum := L_sum n) n K).acc) :=
  ⟨thm_top_linear_asymptotic,
   thm_flattening_regimes,
   fun dStar h_mask L_sum m {_c₀ _c_m} hc₀ hc_m hp hDo =>
     thm_pfaffian_regime dStar h_mask L_sum m hc₀ hc_m hp hDo⟩


end RMCompactHE
