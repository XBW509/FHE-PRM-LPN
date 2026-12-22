/-
  RMCompactHE/Construction.lean
  Section 6 (Homomorphic Encryption from Product Reed–Muller LPN):
  - Section 6.1 (`subsec:ct-crs`): Repetition-code ciphertext invariant `ValidCt`, sparse-LPN
    public-key encryption `encDist`, majority decryption `decWithKey`, zero-cost complement
    `complementCt`, and `DPRMLPN`-masked key-switching tables `KeySwitchKey` (`eq:table-def`).
  - Section 6.2 (`subsec:unary-xor`): Refresh and XOR gate polynomials `F_ref`, `F_xor` (`eq:fxor`),
    and Proposition 6.1 (`prop_xor_deg`, `prop:xor-deg`) establishing exact degree `h_maj * a + 1`.
  - Section 6.3 (`subsec:nand-deg`): Shared-randomness NAND gate polynomial `F_nand` (`eq:fnand`),
    Lemma 6.2 (`lem_pigeonhole_deg`, `lem:pigeonhole-deg`), even factor degree `dStarCalib` (`eq:dstar`),
    Proposition 6.3 (`prop_maj_deg_lb`, `prop:maj-deg-lb`) proving the `a - log₂(1/δ) - 1` degree
    lower bound under uniform full-cube randomness, and Proposition 6.4 (`prop_two_block`,
    `prop:two-block`) formalizing two-block one-hot index encoding.
  - Section 6.4 (`subsec:full-scheme`): Algorithms 1 & 2 (`SchemeLevel`, `SchemeLevelTwoB`,
    `SchemeLHE`, `SchemeFHE`) and Assumption 6.6(1) (`CircPRMAssumption1`, `def:circ-prm`).
    (Proposition 6.5, `SchemeBoot`, and Assumption 6.6(2) are formalized in `WallaceBoot.lean`.)
-/
import RMCompactHE.SchemeDefs
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## Section 6.1: Ciphertext Invariant, Encryption, Decryption, and Key Switching -/

private lemma fin_natAdd_inj {m n : ℕ} {a b : Fin n}
    (h : Fin.natAdd m a = Fin.natAdd m b) : a = b :=
  Fin.ext (by simpa using congrArg Fin.val h)

private lemma ite_congr_iff_c {P Q : Prop} [Decidable P] [Decidable Q]
    {α : Type*} {a b : α} (hiff : P ↔ Q) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases h : P
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hq => h (hiff.mpr hq))]

private lemma finset_prod_add_expand_c {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (s : Finset ι) (f g : ι → R) :
    (∏ x ∈ s, (f x + g x)) =
      ∑ t ∈ s.powerset, (∏ x ∈ t, f x) * (∏ x ∈ s \ t, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
      have hinj : ∀ u₁ ∈ s.powerset, ∀ u₂ ∈ s.powerset,
          insert a u₁ = insert a u₂ → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have ha₁ : a ∉ u₁ := fun h => ha (Finset.mem_powerset.mp hu₁ h)
        have ha₂ : a ∉ u₂ := fun h => ha (Finset.mem_powerset.mp hu₂ h)
        have := congrArg (fun X => X.erase a) hEq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [Finset.sum_union hdisj, Finset.sum_image hinj, add_mul,
        Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        have hsdiff : insert a s \ t = insert a (s \ t) :=
          Finset.insert_sdiff_of_notMem s hat
        rw [hsdiff, Finset.prod_insert (fun h => ha (Finset.sdiff_subset h))]
        ring
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        have hsdiff : insert a s \ insert a t = s \ t := by
          ext x; by_cases hxa : x = a <;> simp [hxa, ha]
        rw [Finset.prod_insert hat, hsdiff]
        ring

/-- Ciphertext pair `ct = (u, v) ∈ 𝔽₂^{n_in} × 𝔽₂^n`. -/
abbrev Ct (n_in n : ℕ) :=
  (Fin n_in → F2) × (Fin n → F2)

/-- Noisy repetition-code phase vector `y_S(ct) = v + Sᵀ u ∈ 𝔽₂^n` (`eq:phase-inv`). -/
def ctPhase {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (ct : Ct n_in n) : Fin n → F2 :=
  fun j => ct.2 j + (S.transpose.mulVec ct.1) j

/-- Ciphertext error vector `e_S(ct, b) = y_S(ct) + b 𝟏_n` over `𝔽₂`. -/
def ctError {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (b : F2) (ct : Ct n_in n) :
    Fin n → F2 :=
  fun j => ctPhase S ct j + b

lemma ctPhase_eq_bit_add_error {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2)
    (b : F2) (ct : Ct n_in n) (j : Fin n) :
    ctPhase S ct j = b + ctError S b ct j := by
  unfold ctError
  rw [add_comm b, add_assoc, f2_add_self, add_zero]

/-- Repetition-code ciphertext validity predicate `ct ∈ 𝒱_δ(S, b)` (`eq:phase-inv`):
`y_S(ct) = b 𝟏_n + e` with `wt(e) ≤ δ n`. -/
def ValidCt (δ : ℝ) {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (b : F2)
    (ct : Ct n_in n) : Prop :=
  (wt (ctError S b ct) : ℝ) ≤ δ * (n : ℝ)

lemma validCt_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) {n_in n : ℕ}
    (S : Matrix (Fin n_in) (Fin n) F2) (b : F2) {ct : Ct n_in n}
    (hv : ValidCt δ₁ S b ct) : ValidCt δ₂ S b ct :=
  hv.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))

/-- Trivial zero ciphertext `(0, 0) ∈ 𝒱_δ(S, 0)` for every `δ ≥ 0`. -/
def zeroCt (n_in n : ℕ) : Ct n_in n := (0, 0)

lemma ctPhase_zeroCt {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) :
    ctPhase S (zeroCt n_in n) = 0 := by
  ext j; simp [ctPhase, zeroCt]

lemma validCt_zeroCt {δ : ℝ} (hδ : 0 ≤ δ) {n_in n : ℕ}
    (S : Matrix (Fin n_in) (Fin n) F2) :
    ValidCt δ S 0 (zeroCt n_in n) := by
  unfold ValidCt ctError
  have h0 : (fun j => ctPhase S (zeroCt n_in n) j + 0) = 0 := by
    rw [ctPhase_zeroCt]; ext j; simp
  rw [h0]
  have hwt0 : wt (0 : Fin n → F2) = 0 := by simp [wt]
  rw [hwt0, Nat.cast_zero]
  exact mul_nonneg hδ (Nat.cast_nonneg n)

/-- Zero-cost output complement `(u, v) ↦ (u, v + 𝟏_n)` converting `NAND` to `AND`
with identical error vector (`construction.tex`). -/
def complementCt {n_in n : ℕ} (ct : Ct n_in n) : Ct n_in n :=
  (ct.1, fun j => ct.2 j + 1)

lemma ctError_complementCt {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2)
    (b : F2) (ct : Ct n_in n) :
    ctError S (1 + b) (complementCt ct) = ctError S b ct := by
  ext j
  unfold ctError ctPhase complementCt
  dsimp only
  have h11 : (1 : F2) + 1 = 0 := by decide
  calc
    (ct.2 j + 1) + S.transpose.mulVec ct.1 j + (1 + b)
      = (1 + 1) + (ct.2 j + S.transpose.mulVec ct.1 j + b) := by ring
    _ = ct.2 j + S.transpose.mulVec ct.1 j + b := by rw [h11, zero_add]

lemma validCt_complementCt {δ : ℝ} {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2)
    (b : F2) {ct : Ct n_in n} (hv : ValidCt δ S b ct) :
    ValidCt δ S (1 + b) (complementCt ct) := by
  unfold ValidCt
  rw [ctError_complementCt]
  exact hv

/-- Decryption `Dec(S, ct) = Maj_n(v + Sᵀ u)` (`Algorithm 1`). -/
def decWithKey {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (ct : Ct n_in n) : F2 :=
  majBool (ctPhase S ct)

/-- Majority decryption recovers `b` whenever `2 · wt(e) < n` (`construction.tex`). -/
theorem decWithKey_eq_of_wt_lt {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2)
    (b : F2) (ct : Ct n_in n) (hwt : 2 * wt (ctError S b ct) < n) :
    decWithKey S ct = b := by
  unfold decWithKey majBool
  rcases f2_eq_zero_or_one b with rfl | rfl
  · -- `b = 0`: `ctPhase S ct = ctError S 0 ct`, so `2 * wt(y) < n`!
    have hEq : ctPhase S ct = ctError S 0 ct := by ext j; simp [ctError]
    rw [hEq, if_neg (by omega)]
  · -- `b = 1`: `ctPhase S ct j = 1 + e j`, so `wt(y) = n - wt(e)` and `2 * wt(y) > n`!
    let e := ctError S 1 ct
    have hcompl : wt (ctPhase S ct) + wt e = n := by
      unfold wt
      have hpart :
          (Finset.univ.filter (fun j : Fin n => ctPhase S ct j ≠ 0)) ∪
          (Finset.univ.filter (fun j : Fin n => e j ≠ 0)) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        dsimp [e, ctError]
        rcases f2_eq_zero_or_one (ctPhase S ct j) with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      have hdisj :
          Disjoint
            (Finset.univ.filter (fun j : Fin n => ctPhase S ct j ≠ 0))
            (Finset.univ.filter (fun j : Fin n => e j ≠ 0)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        dsimp [e, ctError] at h2
        rcases f2_eq_zero_or_one (ctPhase S ct j) with h0 | h1'
        · exact h1 h0
        · rw [h1'] at h2; exact h2 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    dsimp only [e] at hcompl
    exact if_pos (by omega)

lemma decWithKey_of_validCt {δ : ℝ} (hδ : δ < 1 / 2) {n_in n : ℕ} (hn : 1 ≤ n)
    (S : Matrix (Fin n_in) (Fin n) F2) (b : F2) {ct : Ct n_in n}
    (hv : ValidCt δ S b ct) :
    decWithKey S ct = b := by
  apply decWithKey_eq_of_wt_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt_real : (2 * wt (ctError S b ct) : ℝ) < (n : ℝ) := by
    have h1 : (wt (ctError S b ct) : ℝ) ≤ δ * (n : ℝ) := hv
    have h2 : 2 * (δ * (n : ℝ)) < (n : ℝ) := by nlinarith
    linarith
  exact_mod_cast hlt_real

/-! ### Low-Noise Primal Normal-Form LPN Public-Key Encryption (`Algorithm 1`) -/

/-- Sparse-LPN fresh encryption noise rate `p_0(n_0) = 1 / (4 √n_0)` (`construction.tex`). -/
def freshNoiseRate (n₀ : ℕ) : ℝ :=
  1 / (4 * Real.sqrt (n₀ : ℝ))

lemma freshNoiseRate_nonneg (n₀ : ℕ) : 0 ≤ freshNoiseRate n₀ := by
  unfold freshNoiseRate
  positivity

lemma freshNoiseRate_le_quarter {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    freshNoiseRate n₀ ≤ 1 / 4 := by
  unfold freshNoiseRate
  have h1 : (1 : ℝ) ≤ Real.sqrt (n₀ : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn₀)
  have h4 : (4 : ℝ) ≤ 4 * Real.sqrt (n₀ : ℝ) := by linarith
  exact one_div_le_one_div_of_le (by norm_num) h4

lemma freshNoiseRate_le_one {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    freshNoiseRate n₀ ≤ 1 :=
  (freshNoiseRate_le_quarter hn₀).trans (by norm_num)

/-- LPN public key `pk = (A_0, B_0) ∈ 𝔽₂^{n_0 × n_0} × 𝔽₂^{n_0 × n}`. -/
abbrev PubKey (n₀ n : ℕ) :=
  Matrix (Fin n₀) (Fin n₀) F2 × Matrix (Fin n₀) (Fin n) F2

/-- Public-key and initial secret-key sampling `(pk, S_init)` (`Algorithm 1`, lines 2–3). -/
def pkKeyGenDist (n₀ n : ℕ) (hn₀ : 1 ≤ n₀) :
    FinDist (PubKey n₀ n × Matrix (Fin n₀) (Fin n) F2) :=
  let p₀ := freshNoiseRate n₀
  let hp0 := freshNoiseRate_nonneg n₀
  let hp1 := freshNoiseRate_le_one hn₀
  (FinDist.berMat n₀ n p₀ hp0 hp1).bind fun S_init =>
    (FinDist.unifType (Matrix (Fin n₀) (Fin n₀) F2)).bind fun A₀ =>
      (FinDist.berMat n₀ n p₀ hp0 hp1).map fun E₀ =>
        ((A₀, A₀ * S_init + E₀), S_init)

/-- Randomized encryption `Enc(pk, b)` (`Algorithm 1`, lines 14–16). -/
def encDist {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (pk : PubKey n₀ n) (b : F2) :
    FinDist (Ct n₀ n) :=
  let p₀ := freshNoiseRate n₀
  let hp0 := freshNoiseRate_nonneg n₀
  let hp1 := freshNoiseRate_le_one hn₀
  (FinDist.berVec n₀ p₀ hp0 hp1).bind fun ξ =>
    (FinDist.berVec n₀ p₀ hp0 hp1).bind fun e_u =>
      (FinDist.berVec n p₀ hp0 hp1).map fun e_v =>
        (pk.1.transpose.mulVec ξ + e_u,
         fun j => (pk.2.transpose.mulVec ξ) j + e_v j + b)

/-- Algebraic fresh-error identity `y_{S_init}(ct_0) = b 𝟏_n + (E_0ᵀ ξ + S_initᵀ e_u + e_v)`
(`construction.tex`). -/
lemma ctError_fresh_eq {n₀ n : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) F2)
    (S_init E₀ : Matrix (Fin n₀) (Fin n) F2)
    (ξ e_u : Fin n₀ → F2) (e_v : Fin n → F2) (b : F2) :
    ctError S_init b
      (A₀.transpose.mulVec ξ + e_u,
       fun j => ((A₀ * S_init + E₀).transpose.mulVec ξ) j + e_v j + b) =
    E₀.transpose.mulVec ξ + S_init.transpose.mulVec e_u + e_v := by
  ext j
  unfold ctError ctPhase
  dsimp only
  have htr : (A₀ * S_init + E₀).transpose = S_init.transpose * A₀.transpose + E₀.transpose := by
    rw [Matrix.transpose_add, Matrix.transpose_mul]
  have hmv1 :
      ((A₀ * S_init + E₀).transpose.mulVec ξ) j =
        (S_init.transpose.mulVec (A₀.transpose.mulVec ξ)) j + (E₀.transpose.mulVec ξ) j := by
    rw [htr, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_mulVec]
  have hmv2 :
      (S_init.transpose.mulVec (A₀.transpose.mulVec ξ + e_u)) j =
        (S_init.transpose.mulVec (A₀.transpose.mulVec ξ)) j + (S_init.transpose.mulVec e_u) j := by
    rw [Matrix.mulVec_add, Pi.add_apply]
  rw [hmv1, hmv2]
  simp only [Pi.add_apply]
  set xA := (S_init.transpose.mulVec (A₀.transpose.mulVec ξ)) j
  set xE := (E₀.transpose.mulVec ξ) j
  set xS := (S_init.transpose.mulVec e_u) j
  set xv := e_v j
  have hb : ∀ u : F2, u + b + b = u := fun u => by rw [add_assoc, f2_add_self, add_zero]
  have hxA : ∀ u v : F2, (xA + u) + (xA + v) = u + v := fun u v => by
    calc
      (xA + u) + (xA + v) = (xA + xA) + (u + v) := by ring
      _ = u + v := by rw [f2_add_self, zero_add]
  calc
    (xA + xE + xv + b) + (xA + xS) + b
      = ((xA + (xE + xv)) + (xA + xS)) + (b + b) := by ring
    _ = ((xE + xv) + xS) + 0 := by rw [hxA, f2_add_self]
    _ = xE + xS + xv := by ring

/-! ### Key-Switching Keys (`eq:table-def`) -/

/-- Key-switching key `K_op = (Coeff(U_op), Coeff(P_op)) ∈ (𝔽₂^{M(D*, m_op) × n})²` (`eq:table-def`). -/
abbrev KeySwitchKey (DStar m n : ℕ) :=
  CoeffMat DStar m n × CoeffMat DStar m n

/-- Assemble `K_op` deterministically from `U_op`, `E_op`, output key `S_out`, and gate polynomial `F_gate`. -/
def makeKeySwitchKey {DStar m n : ℕ}
    (U_op : Fin n → RM DStar m)
    (E_op : Fin n → RM DStar m)
    (S_out : Matrix (Fin n) (Fin n) F2)
    (F_gate : Fin n → RM DStar m) : KeySwitchKey DStar m n :=
  (coeffMatrix U_op,
   coeffMatrix U_op * S_out + coeffMatrix F_gate + coeffMatrix E_op)

/-- Sample `K_op : S_in → S_out` according to Equation `(eq:table-def)`. -/
def sampleKeySwitchKey {dStar m h_mask L_sum n : ℕ}
    (S_out : Matrix (Fin n) (Fin n) F2)
    (F_gate : Fin n → RM (h_mask * dStar) m) :
    FinDist (KeySwitchKey (h_mask * dStar) m n) :=
  (FinDist.unifType (Fin n → RM (h_mask * dStar) m)).bind fun U_op =>
    (FinDist.piFintype fun _ : Fin n => ERM dStar m h_mask L_sum).map fun E_op =>
      makeKeySwitchKey U_op E_op S_out F_gate

/-- Evaluate a key-switching table `K_op = (Coeff(U_op), Coeff(P_op))` at point `x ∈ 𝔽₂^m`
to obtain `ct' = (U_op(x), P_op(x)) ∈ 𝔽₂^{2n}`. -/
def evalKeySwitchAt {DStar m n : ℕ} (K_op : KeySwitchKey DStar m n) (x : Fin m → F2) :
    Ct n n :=
  (fun j => ((rmCoeffEquiv DStar m).symm (fun I => K_op.1 I j)).1.eval x,
   fun j => ((rmCoeffEquiv DStar m).symm (fun I => K_op.2 I j)).1.eval x)

/-- Fundamental key-switching phase identity (`construction.tex`):
for `K_op = makeKeySwitchKey U_op E_op S_out F_gate`, evaluating at `x` yields
`y_{S_out}(ct')_j = F_{gate, j}(x) + E_{op, j}(x)`. -/
theorem ctPhase_evalKeySwitchAt {DStar m n : ℕ}
    (U_op E_op F_gate : Fin n → RM DStar m)
    (S_out : Matrix (Fin n) (Fin n) F2)
    (x : Fin m → F2) (j : Fin n) :
    ctPhase S_out (evalKeySwitchAt (makeKeySwitchKey U_op E_op S_out F_gate) x) j =
      (F_gate j).1.eval x + (E_op j).1.eval x := by
  have hcoe_sum :
      ((∑ i : Fin n, (S_out i j) • U_op i : RM DStar m).1) =
      ∑ i : Fin n, (S_out i j) • (U_op i).1 := by
    have hgen : ∀ s : Finset (Fin n),
        ((∑ i ∈ s, (S_out i j) • U_op i : RM DStar m).1) =
        ∑ i ∈ s, (S_out i j) • (U_op i).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (_ + ·) ih
    exact hgen Finset.univ
  have hU_col : ∀ i : Fin n,
      (rmCoeffEquiv DStar m).symm
        (fun I => (makeKeySwitchKey U_op E_op S_out F_gate).1 I i) = U_op i := by
    intro i
    apply (rmCoeffEquiv DStar m).injective
    refine ((rmCoeffEquiv DStar m).apply_symm_apply _).trans ?_
    ext I; rfl
  have hP_col :
      (rmCoeffEquiv DStar m).symm
        (fun I => (makeKeySwitchKey U_op E_op S_out F_gate).2 I j) =
      (∑ i : Fin n, (S_out i j) • U_op i) + F_gate j + E_op j := by
    apply (rmCoeffEquiv DStar m).injective
    refine ((rmCoeffEquiv DStar m).apply_symm_apply _).trans ?_
    ext I
    dsimp only [makeKeySwitchKey]
    simp only [Matrix.add_apply, Matrix.mul_apply, coeffMatrix, rmCoeffEquiv]
    change (∑ i : Fin n, (U_op i).1.coeff I.1 * S_out i j) +
        (F_gate j).1.coeff I.1 + (E_op j).1.coeff I.1 =
      (((∑ i : Fin n, (S_out i j) • U_op i : RM DStar m).1) +
        (F_gate j).1 + (E_op j).1).coeff I.1
    rw [hcoe_sum]
    simp [BoolPoly.sum_coeff, mul_comm]
  unfold ctPhase evalKeySwitchAt
  dsimp only
  simp_rw [hU_col, hP_col]
  have heval_P :
      (((∑ i : Fin n, (S_out i j) • U_op i) + F_gate j + E_op j : RM DStar m).1).eval x =
      (∑ i : Fin n, S_out i j * (U_op i).1.eval x) + (F_gate j).1.eval x + (E_op j).1.eval x := by
    change (((∑ i : Fin n, (S_out i j) • U_op i : RM DStar m).1) +
      (F_gate j).1 + (E_op j).1).eval x = _
    rw [hcoe_sum, BoolPoly.eval_add, BoolPoly.eval_add, BoolPoly.eval_finset_sum]
    simp
  rw [heval_P]
  have hmv :
      (S_out.transpose.mulVec (fun i => (U_op i).1.eval x)) j =
      ∑ i : Fin n, S_out i j * (U_op i).1.eval x := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmv]
  set A := ∑ i : Fin n, S_out i j * (U_op i).1.eval x
  calc
    (A + (F_gate j).1.eval x + (E_op j).1.eval x) + A
      = (A + A) + ((F_gate j).1.eval x + (E_op j).1.eval x) := by ring
    _ = (F_gate j).1.eval x + (E_op j).1.eval x := by rw [f2_add_self, zero_add]

/-! ## Variable Embeddings and Pullbacks on `BoolPoly` -/

/-- Pull back `P ∈ 𝔹_{m'}` along an injective variable embedding `emb : Fin m' ↪ Fin m`. -/
def pullbackPoly {m' m : ℕ} (emb : Fin m' ↪ Fin m) (P : BoolPoly m') : BoolPoly m :=
  BoolPoly.ofEval (fun x => P.eval (fun r => x (emb r)))

@[simp]
lemma eval_pullbackPoly {m' m : ℕ} (emb : Fin m' ↪ Fin m) (P : BoolPoly m')
    (x : Fin m → F2) :
    (pullbackPoly emb P).eval x = P.eval (fun r => x (emb r)) := by
  unfold pullbackPoly
  exact congrFun (BoolPoly.eval_ofEval _) x

lemma pullbackPoly_add {m' m : ℕ} (emb : Fin m' ↪ Fin m) (P Q : BoolPoly m') :
    pullbackPoly emb (P + Q) = pullbackPoly emb P + pullbackPoly emb Q := by
  apply BoolPoly.eval_injective; ext x; simp

lemma pullbackPoly_mul {m' m : ℕ} (emb : Fin m' ↪ Fin m) (P Q : BoolPoly m') :
    pullbackPoly emb (P * Q) = pullbackPoly emb P * pullbackPoly emb Q := by
  apply BoolPoly.eval_injective; ext x; simp

lemma pullbackPoly_smul {m' m : ℕ} (emb : Fin m' ↪ Fin m) (c : F2) (P : BoolPoly m') :
    pullbackPoly emb (c • P) = c • pullbackPoly emb P := by
  apply BoolPoly.eval_injective; ext x; simp

@[simp]
lemma pullbackPoly_one {m' m : ℕ} (emb : Fin m' ↪ Fin m) :
    pullbackPoly emb (1 : BoolPoly m') = 1 := by
  apply BoolPoly.eval_injective; ext x; simp

@[simp]
lemma pullbackPoly_zero {m' m : ℕ} (emb : Fin m' ↪ Fin m) :
    pullbackPoly emb (0 : BoolPoly m') = 0 := by
  apply BoolPoly.eval_injective; ext x; simp

lemma pullbackPoly_eq_sum_monom {m' m : ℕ} (emb : Fin m' ↪ Fin m) (P : BoolPoly m') :
    pullbackPoly emb P =
      ∑ I : Finset (Fin m'), (P.coeff I) • BoolPoly.monom (I.map emb) := by
  apply BoolPoly.eval_injective
  ext x
  rw [eval_pullbackPoly, BoolPoly.eval_finset_sum]
  conv_lhs => unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [BoolPoly.eval_smul, BoolPoly.eval_monom, Finset.prod_map]

lemma isDegLe_pullbackPoly {m' m D : ℕ} (emb : Fin m' ↪ Fin m) {P : BoolPoly m'}
    (hP : BoolPoly.IsDegLe D P) :
    BoolPoly.IsDegLe D (pullbackPoly emb P) := by
  rw [pullbackPoly_eq_sum_monom]
  refine BoolPoly.isDegLe_finset_sum _ _ fun I _ => ?_
  by_cases hI : I.card ≤ D
  · refine BoolPoly.isDegLe_smul _ fun J hJ => ?_
    unfold BoolPoly.monom
    dsimp only
    have hne : J ≠ I.map emb := by
      intro hEq
      rw [hEq, Finset.card_map] at hJ
      omega
    exact if_neg hne
  · rw [hP I (Nat.lt_of_not_le hI), zero_smul]
    exact fun _ _ => rfl

/-! ### Standard Variable Packings for Refresh, XOR, and NAND -/

/-- Pack `(ct, ρ) ∈ Ct n_in n × 𝔽₂^r` into `𝔽₂^{n_in + n + r}`. -/
def packRefVars {n_in n r : ℕ} (ct : Ct n_in n) (ρ : Fin r → F2) :
    Fin (n_in + n + r) → F2 :=
  Fin.append (Fin.append ct.1 ct.2) ρ

/-- Unpack `x ∈ 𝔽₂^{n_in + n + r}` into `(ct, ρ)`. -/
def unpackRefVars {n_in n r : ℕ} (x : Fin (n_in + n + r) → F2) :
    Ct n_in n × (Fin r → F2) :=
  ((fun i => x (Fin.castAdd r (Fin.castAdd n i)),
    fun j => x (Fin.castAdd r (Fin.natAdd n_in j))),
   fun t => x (Fin.natAdd (n_in + n) t))

lemma unpackRefVars_packRefVars {n_in n r : ℕ} (ct : Ct n_in n) (ρ : Fin r → F2) :
    unpackRefVars (packRefVars ct ρ) = (ct, ρ) := by
  unfold unpackRefVars packRefVars
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · ext i; simp [Fin.append_left]
  · ext j; simp [Fin.append_left, Fin.append_right]
  · ext t; simp [Fin.append_right]

lemma packRefVars_unpackRefVars {n_in n r : ℕ} (x : Fin (n_in + n + r) → F2) :
    packRefVars (unpackRefVars x).1 (unpackRefVars x).2 = x := by
  ext k
  unfold packRefVars unpackRefVars
  refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
  · simp only [Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k₁
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  · simp [Fin.append_right]

/-- Pack `(ct₀, ct₁, ρ) ∈ Ct n n × Ct n n × 𝔽₂^r` into `𝔽₂^{(n + n) + (n + n) + r}`. -/
def packTwoCtVars {n r : ℕ} (ct₀ ct₁ : Ct n n) (ρ : Fin r → F2) :
    Fin ((n + n) + (n + n) + r) → F2 :=
  Fin.append (Fin.append (Fin.append ct₀.1 ct₀.2) (Fin.append ct₁.1 ct₁.2)) ρ

/-- Unpack `x ∈ 𝔽₂^{(n + n) + (n + n) + r}` into `(ct₀, ct₁, ρ)`. -/
def unpackTwoCtVars {n r : ℕ} (x : Fin ((n + n) + (n + n) + r) → F2) :
    Ct n n × Ct n n × (Fin r → F2) :=
  let embL := Fin.castAdd r
  let emb0 := fun k => embL (Fin.castAdd (n + n) k)
  let emb1 := fun k => embL (Fin.natAdd (n + n) k)
  ((fun i => x (emb0 (Fin.castAdd n i)), fun j => x (emb0 (Fin.natAdd n j))),
   (fun i => x (emb1 (Fin.castAdd n i)), fun j => x (emb1 (Fin.natAdd n j))),
   fun t => x (Fin.natAdd ((n + n) + (n + n)) t))

lemma unpackTwoCtVars_packTwoCtVars {n r : ℕ} (ct₀ ct₁ : Ct n n) (ρ : Fin r → F2) :
    unpackTwoCtVars (packTwoCtVars ct₀ ct₁ ρ) = (ct₀, ct₁, ρ) := by
  unfold unpackTwoCtVars packTwoCtVars
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
  · ext i; dsimp only; rw [Fin.append_left, Fin.append_left, Fin.append_left]
  · ext j; dsimp only; rw [Fin.append_left, Fin.append_left, Fin.append_right]
  · ext i; dsimp only; rw [Fin.append_left, Fin.append_right, Fin.append_left]
  · ext j; dsimp only; rw [Fin.append_left, Fin.append_right, Fin.append_right]
  · ext t; dsimp only; rw [Fin.append_right]

/-! ## Section 6.2: Gate Polynomials for Refresh and Addition (`Proposition 6.1`) -/

/-- Extract the `t`-th Vandermonde seed `α^{(t)} ∈ 𝔽₂^{k * a}` from `ρ ∈ 𝔽₂^{ℓ * (k * a)}`. -/
def seedBlock {ℓ k a : ℕ} (ρ : Fin (ℓ * (k * a)) → F2) (t : Fin ℓ) : Fin (k * a) → F2 :=
  fun r => ρ (finProdFinEquiv (t, r))

/-- Embedding of the `t`-th seed block `Fin (k * a)` into `Fin (n_in + n + ℓ * (k * a))`. -/
def refSeedEmb (n_in n : ℕ) {ℓ k a : ℕ} (t : Fin ℓ) :
    Fin (k * a) ↪ Fin (n_in + n + ℓ * (k * a)) :=
  ⟨fun r => Fin.natAdd (n_in + n) (finProdFinEquiv (t, r)),
   fun r₁ r₂ h => by
     have h1 : finProdFinEquiv (t, r₁) = finProdFinEquiv (t, r₂) :=
       fin_natAdd_inj h
     exact (Prod.mk.inj (finProdFinEquiv.injective h1)).2⟩

@[simp]
lemma refSeedEmb_apply (n_in n : ℕ) {ℓ k a : ℕ} (t : Fin ℓ) (r : Fin (k * a)) :
    refSeedEmb n_in n t r = Fin.natAdd (n_in + n) (finProdFinEquiv (t, r)) := rfl

/-- Embedding of `ρ ∈ Fin r` into `Fin (n_in + n + r)`. -/
def refRandEmb (n_in n r : ℕ) : Fin r ↪ Fin (n_in + n + r) :=
  ⟨Fin.natAdd (n_in + n), fun _ _ h => fin_natAdd_inj h⟩

@[simp]
lemma refRandEmb_apply (n_in n r : ℕ) (k : Fin r) :
    refRandEmb n_in n r k = Fin.natAdd (n_in + n) k := rfl
/-- Embedding of `(u, v) ∈ Fin (n_in + n)` into `Fin (n_in + n + r)`. -/
def refCtEmb (n_in n r : ℕ) : Fin (n_in + n) ↪ Fin (n_in + n + r) :=
  ⟨Fin.castAdd r, fun _ _ h => Fin.castAdd_inj.mp h⟩

@[simp]
lemma refCtEmb_apply (n_in n r : ℕ) (k : Fin (n_in + n)) :
    refCtEmb n_in n r k = Fin.castAdd r k := rfl

/-- Linear phase polynomial `y_{S, i}(u, v) = v_i + ⟨u, s_i⟩ ∈ 𝔹_{n_in + n}`. -/
def phaseCoordPoly {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (i : Fin n) :
    BoolPoly (n_in + n) :=
  BoolPoly.var (Fin.natAdd n_in i) +
    ∑ u_idx : Fin n_in, (S u_idx i) • BoolPoly.var (Fin.castAdd n u_idx)

lemma eval_phaseCoordPoly {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (i : Fin n)
    (ct : Ct n_in n) :
    (phaseCoordPoly S i).eval (Fin.append ct.1 ct.2) = ctPhase S ct i := by
  unfold phaseCoordPoly ctPhase
  rw [BoolPoly.eval_add, BoolPoly.eval_var, Fin.append_right, BoolPoly.eval_finset_sum]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, BoolPoly.eval_smul,
    BoolPoly.eval_var]
  refine Finset.sum_congr rfl fun u_idx _ => ?_
  rw [Fin.append_left]

lemma isDegLe_one_phaseCoordPoly {n_in n : ℕ} (S : Matrix (Fin n_in) (Fin n) F2) (i : Fin n) :
    BoolPoly.IsDegLe 1 (phaseCoordPoly S i) :=
  BoolPoly.isDegLe_add (BoolPoly.isDegLe_var _)
    (BoolPoly.isDegLe_finset_sum _ _ fun _ _ =>
      BoolPoly.isDegLe_smul _ (BoolPoly.isDegLe_var _))

/-- Sampled coordinate polynomial `Z_{t, j}(S; u, v, ρ) ∈ 𝔹_{n_in + 2^a + ℓ * (k * a)}`
(`construction.tex`), using bijection `idxEquiv : Fin (2^a) ≃ (Fin a → F2)`. -/
def sampledZPoly {n_in a ℓ k : ℕ} {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2)
    (t : Fin ℓ) (j : Fin (2 ^ a)) :
    BoolPoly (n_in + 2 ^ a + ℓ * (k * a)) :=
  ∑ i : Fin (2 ^ a),
    pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (k * a))) (phaseCoordPoly S i) *
    pullbackPoly (refSeedEmb n_in (2 ^ a) t) (vandermondeIndPoly k phi theta j (idxEquiv i))

lemma eval_sampledZPoly {n_in a ℓ k : ℕ} {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2)
    (t : Fin ℓ) (j : Fin (2 ^ a))
    (ct : Ct n_in (2 ^ a)) (ρ : Fin (ℓ * (k * a)) → F2) :
    (sampledZPoly phi theta idxEquiv S t j).eval (packRefVars ct ρ) =
      ctPhase S ct (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j)) := by
  unfold sampledZPoly
  rw [BoolPoly.eval_finset_sum]
  have hct_pull :
      (fun r : Fin (n_in + 2 ^ a) =>
        packRefVars ct ρ (refCtEmb n_in (2 ^ a) (ℓ * (k * a)) r)) =
      Fin.append ct.1 ct.2 := by
    ext r
    simp only [packRefVars, refCtEmb_apply, Fin.append_left]
  have hseed_pull :
      (fun r : Fin (k * a) =>
        packRefVars ct ρ (refSeedEmb n_in (2 ^ a) t r)) =
      seedBlock ρ t := by
    ext r
    simp only [packRefVars, refSeedEmb_apply, seedBlock, Fin.append_right]
  have hind := (lem_vandermonde k phi theta).2.1 j
  let i₀ := idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j)
  rw [Finset.sum_eq_single i₀]
  · rw [BoolPoly.eval_mul, eval_pullbackPoly, eval_pullbackPoly, hct_pull, hseed_pull,
      eval_phaseCoordPoly, (hind (idxEquiv i₀)).2 (seedBlock ρ t)]
    have heq : vandermondeIdx phi theta (seedBlock ρ t) j = idxEquiv i₀ := by
      dsimp [i₀]; rw [Equiv.apply_symm_apply]
    rw [if_pos heq, mul_one]
  · intro i _ hne
    rw [BoolPoly.eval_mul, eval_pullbackPoly, eval_pullbackPoly, hct_pull, hseed_pull,
      (hind (idxEquiv i)).2 (seedBlock ρ t)]
    have hne_idx : vandermondeIdx phi theta (seedBlock ρ t) j ≠ idxEquiv i := by
      intro hEq
      apply hne
      apply idxEquiv.injective
      rw [← hEq]
      dsimp [i₀]; rw [Equiv.apply_symm_apply]
    rw [if_neg hne_idx, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim

/-- Refresh polynomial `F^{ref}_{S, j} = σ_{h_maj}(Z_{1, j}, ..., Z_{ℓ, j})`
(`construction.tex`). -/
def refreshGatePoly {n_in a ℓ k : ℕ} (h_maj : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2)
    (j : Fin (2 ^ a)) :
    BoolPoly (n_in + 2 ^ a + ℓ * (k * a)) :=
  ∑ A ∈ (Finset.univ : Finset (Fin ℓ)).powersetCard h_maj,
    ∏ t ∈ A, sampledZPoly phi theta idxEquiv S t j

/-- Underlying map of `xorFirstRefEmb`. -/
def xorFirstRefFn (n r : ℕ) : Fin (n + n + r) → Fin ((n + n) + (n + n) + r) :=
  Fin.addCases (fun k => Fin.castAdd r (Fin.castAdd (n + n) k))
               (fun t => Fin.natAdd ((n + n) + (n + n)) t)

/-- Embeddings of `(ct₀, ρ)` and `(ct₁, ρ)` into two-ciphertext space `((n + n) + (n + n) + r)`. -/
def xorFirstRefEmb (n r : ℕ) : Fin (n + n + r) ↪ Fin ((n + n) + (n + n) + r) :=
  ⟨xorFirstRefFn n r, by
    intro x y
    unfold xorFirstRefFn
    refine Fin.addCases (fun kx => ?_) (fun tx => ?_) x <;>
      refine Fin.addCases (fun ky => ?_) (fun ty => ?_) y
    · intro hEq
      simp only [Fin.addCases_left] at hEq
      exact congrArg (Fin.castAdd r) (Fin.castAdd_inj.mp (Fin.castAdd_inj.mp hEq))
    · intro hEq
      simp only [Fin.addCases_left, Fin.addCases_right] at hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := kx.2; omega
    · intro hEq
      simp only [Fin.addCases_left, Fin.addCases_right] at hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := ky.2; omega
    · intro hEq
      simp only [Fin.addCases_right] at hEq
      exact congrArg (Fin.natAdd (n + n)) (fin_natAdd_inj hEq)⟩

@[simp]
lemma xorFirstRefEmb_left (n r : ℕ) (k : Fin (n + n)) :
    xorFirstRefEmb n r (Fin.castAdd r k) = Fin.castAdd r (Fin.castAdd (n + n) k) := by
  show xorFirstRefFn n r (Fin.castAdd r k) = _
  unfold xorFirstRefFn
  exact Fin.addCases_left k

@[simp]
lemma xorFirstRefEmb_right (n r : ℕ) (t : Fin r) :
    xorFirstRefEmb n r (Fin.natAdd (n + n) t) = Fin.natAdd ((n + n) + (n + n)) t := by
  show xorFirstRefFn n r (Fin.natAdd (n + n) t) = _
  unfold xorFirstRefFn
  exact Fin.addCases_right t

/-- Underlying map of `xorSecondRefEmb`. -/
def xorSecondRefFn (n r : ℕ) : Fin (n + n + r) → Fin ((n + n) + (n + n) + r) :=
  Fin.addCases (fun k => Fin.castAdd r (Fin.natAdd (n + n) k))
               (fun t => Fin.natAdd ((n + n) + (n + n)) t)

def xorSecondRefEmb (n r : ℕ) : Fin (n + n + r) ↪ Fin ((n + n) + (n + n) + r) :=
  ⟨xorSecondRefFn n r, by
    intro x y
    unfold xorSecondRefFn
    refine Fin.addCases (fun kx => ?_) (fun tx => ?_) x <;>
      refine Fin.addCases (fun ky => ?_) (fun ty => ?_) y
    · intro hEq
      simp only [Fin.addCases_left] at hEq
      exact congrArg (Fin.castAdd r) (fin_natAdd_inj (Fin.castAdd_inj.mp hEq))
    · intro hEq
      simp only [Fin.addCases_left, Fin.addCases_right] at hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := kx.2; omega
    · intro hEq
      simp only [Fin.addCases_left, Fin.addCases_right] at hEq
      have := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := ky.2; omega
    · intro hEq
      simp only [Fin.addCases_right] at hEq
      exact congrArg (Fin.natAdd (n + n)) (fin_natAdd_inj hEq)⟩

@[simp]
lemma xorSecondRefEmb_left (n r : ℕ) (k : Fin (n + n)) :
    xorSecondRefEmb n r (Fin.castAdd r k) = Fin.castAdd r (Fin.natAdd (n + n) k) := by
  show xorSecondRefFn n r (Fin.castAdd r k) = _
  unfold xorSecondRefFn
  exact Fin.addCases_left k

@[simp]
lemma xorSecondRefEmb_right (n r : ℕ) (t : Fin r) :
    xorSecondRefEmb n r (Fin.natAdd (n + n) t) = Fin.natAdd ((n + n) + (n + n)) t := by
  show xorSecondRefFn n r (Fin.natAdd (n + n) t) = _
  unfold xorSecondRefFn
  exact Fin.addCases_right t

lemma packTwoCtVars_comp_xorFirstRefEmb {n r : ℕ} (ct₀ ct₁ : Ct n n) (ρ : Fin r → F2) :
    (fun k => packTwoCtVars ct₀ ct₁ ρ (xorFirstRefEmb n r k)) = packRefVars ct₀ ρ := by
  ext k
  refine Fin.addCases (fun k₁ => ?_) (fun t => ?_) k
  · simp only [xorFirstRefEmb_left, packTwoCtVars, packRefVars, Fin.append_left]
  · simp only [xorFirstRefEmb_right, packTwoCtVars, packRefVars, Fin.append_right]

lemma packTwoCtVars_comp_xorSecondRefEmb {n r : ℕ} (ct₀ ct₁ : Ct n n) (ρ : Fin r → F2) :
    (fun k => packTwoCtVars ct₀ ct₁ ρ (xorSecondRefEmb n r k)) = packRefVars ct₁ ρ := by
  ext k
  refine Fin.addCases (fun k₁ => ?_) (fun t => ?_) k
  · simp only [xorSecondRefEmb_left, packTwoCtVars, packRefVars, Fin.append_left, Fin.append_right]
  · simp only [xorSecondRefEmb_right, packTwoCtVars, packRefVars, Fin.append_right]

/-- Addition (XOR) gate polynomial `F^{xor}_{S, j}` (`eq:fxor`, `construction.tex`). -/
def xorGatePoly {a ℓ k : ℕ} (h_maj : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (j : Fin (2 ^ a)) :
    BoolPoly ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + ℓ * (k * a)) :=
  pullbackPoly (xorFirstRefEmb (2 ^ a) (ℓ * (k * a)))
    (refreshGatePoly h_maj phi theta idxEquiv S j) +
  pullbackPoly (xorSecondRefEmb (2 ^ a) (ℓ * (k * a)))
    (refreshGatePoly h_maj phi theta idxEquiv S j)

/-- Helper: in `vandermondeIndPoly k phi theta j iVec + ∏_β vandermondeBitPoly k phi theta j β`,
the polynomial has degree `≤ a - 1` when `1 ≤ a` and equals `0` when `a = 0`. -/
private lemma vandermondeInd_add_topProd_deg {a k : ℕ} {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (j : Fin (2 ^ a)) (iVec : Fin a → F2) :
    (a = 0 →
      vandermondeIndPoly k phi theta j iVec +
        (∏ β : Fin a, vandermondeBitPoly k phi theta j β) = 0) ∧
    (1 ≤ a →
      BoolPoly.IsDegLe (a - 1)
        (vandermondeIndPoly k phi theta j iVec +
          ∏ β : Fin a, vandermondeBitPoly k phi theta j β)) := by
  refine ⟨?_, ?_⟩
  · intro ha0
    subst ha0
    unfold vandermondeIndPoly
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact BoolPoly.add_self 1
  · intro ha1
    unfold vandermondeIndPoly
    -- Expand `∏ β : Fin a, (W_β + c_β)` via `finset_prod_add_expand_c`:
    let W := fun β : Fin a => vandermondeBitPoly k phi theta j β
    let C := fun β : Fin a => (1 + iVec β) • (1 : BoolPoly (k * a))
    have hexp := finset_prod_add_expand_c (Finset.univ : Finset (Fin a)) W C
    change BoolPoly.IsDegLe (a - 1) ((∏ x : Fin a, (W x + C x)) + ∏ β : Fin a, W β)
    rw [hexp, ← Finset.add_sum_erase (Finset.univ : Finset (Fin a)).powerset
      (fun t => (∏ x ∈ t, W x) * (∏ x ∈ Finset.univ \ t, C x))
      (Finset.mem_powerset.mpr (Finset.Subset.refl Finset.univ))]
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]
    have hcancel :
        ((∏ x : Fin a, W x) +
          ∑ t ∈ (Finset.univ : Finset (Fin a)).powerset.erase Finset.univ,
            (∏ x ∈ t, W x) * (∏ x ∈ Finset.univ \ t, C x)) +
        (∏ β : Fin a, W β) =
        ∑ t ∈ (Finset.univ : Finset (Fin a)).powerset.erase Finset.univ,
          (∏ x ∈ t, W x) * (∏ x ∈ Finset.univ \ t, C x) := by
      set P := ∏ x : Fin a, W x
      set S_rem := ∑ t ∈ (Finset.univ : Finset (Fin a)).powerset.erase Finset.univ,
        (∏ x ∈ t, W x) * (∏ x ∈ Finset.univ \ t, C x)
      calc
        (P + S_rem) + P = (P + P) + S_rem := by ring
        _ = S_rem := by rw [BoolPoly.add_self, zero_add]
    rw [hcancel]
    refine BoolPoly.isDegLe_finset_sum _ _ fun t ht => ?_
    have hne_u : t ≠ Finset.univ := (Finset.mem_erase.mp ht).1
    have ht_lt : t.card < a := by
      have hle : t.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_univ t
      have hne_c : t.card ≠ (Finset.univ : Finset (Fin a)).card := fun hEq =>
        hne_u (Finset.eq_of_subset_of_card_le (Finset.subset_univ t) hEq.ge)
      simp only [Finset.card_univ, Fintype.card_fin] at hle hne_c
      omega
    have hW_deg : BoolPoly.IsDegLe t.card (∏ x ∈ t, W x) := by
      have hp := BoolPoly.isDegLe_finset_prod t (fun _ => 1) W
        (fun x _ => (lem_vandermonde k phi theta).1 j x |>.1)
      simpa using hp
    have hC_deg : BoolPoly.IsDegLe 0 (∏ x ∈ Finset.univ \ t, C x) := by
      have hp := BoolPoly.isDegLe_finset_prod (Finset.univ \ t) (fun _ => 0) C
        (fun x _ => BoolPoly.isDegLe_smul _ (BoolPoly.isDegLe_one 0))
      simpa using hp
    exact BoolPoly.isDegLe_mono (by omega : t.card + 0 ≤ a - 1)
      (BoolPoly.isDegLe_mul hW_deg hC_deg)

/-- Shared-linear-factor collapse lemma: if `L` is a polynomial of degree `≤ 1` and for each `t`,
`W_t` and `R_t` have degree `≤ a`, then for every nonempty subset `A` of size `m_prod ≥ 1`,
`∏_{t ∈ A} (L * W_t + R_t)` has degree `≤ m_prod * a + 1` because `L² = L` in `𝔹_m`. -/
private lemma isDegLe_prod_shared_linear {m a : ℕ} {ι : Type*} [DecidableEq ι]
    (L : BoolPoly m) (_hL : BoolPoly.IsDegLe 1 L)
    (W R : ι → BoolPoly m)
    (hW : ∀ t, BoolPoly.IsDegLe a (W t))
    (hR : ∀ t, BoolPoly.IsDegLe a (R t))
    (s : Finset ι) :
    ∃ A B : BoolPoly m,
      BoolPoly.IsDegLe (s.card * a) A ∧
      BoolPoly.IsDegLe (s.card * a) B ∧
      (∏ t ∈ s, (L * W t + R t)) = L * A + B := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, 1, fun _ _ => rfl, ?_, by simp⟩
      simpa using BoolPoly.isDegLe_one 0
  | @insert t₀ s hnot ih =>
      obtain ⟨A, B, hA, hB, heq⟩ := ih
      rw [Finset.prod_insert hnot, heq, Finset.card_insert_of_notMem hnot]
      let A' := A * W t₀ + A * R t₀ + B * W t₀
      let B' := B * R t₀
      have hcard_eq : s.card * a + a = (s.card + 1) * a := by ring
      have hA' : BoolPoly.IsDegLe ((s.card + 1) * a) A' := by
        rw [← hcard_eq]
        exact BoolPoly.isDegLe_add
          (BoolPoly.isDegLe_add (BoolPoly.isDegLe_mul hA (hW t₀))
                                (BoolPoly.isDegLe_mul hA (hR t₀)))
          (BoolPoly.isDegLe_mul hB (hW t₀))
      have hB' : BoolPoly.IsDegLe ((s.card + 1) * a) B' := by
        rw [← hcard_eq]
        exact BoolPoly.isDegLe_mul hB (hR t₀)
      refine ⟨A', B', hA', hB', ?_⟩
      dsimp [A', B']
      have hL2 : L * L = L := BoolPoly.mul_self L
      calc
        (L * W t₀ + R t₀) * (L * A + B)
          = (L * L) * (A * W t₀) + L * (A * R t₀ + B * W t₀) + B * R t₀ := by ring
        _ = L * (A * W t₀ + A * R t₀ + B * W t₀) + B * R t₀ := by rw [hL2]; ring

/-- **Proposition 6.1** (`prop:xor-deg`, Exact Degree of Refresh and Addition):
For `r ≥ 1`, `ℓ = 2^r - 1`, `h_maj = 2^{r - 1}`, and `k ≥ 1`, every secret matrix `S` and output
coordinate `j ∈ [2^a]` satisfy:
1. `algDeg(F^{ref}_{S, j}) = h_maj * a + 1` and `(F^{ref}_{S, j}).eval (packRefVars ct ρ) = Maj_ℓ(y_S(ct)[w_{·, j}(ρ)])`;
2. `algDeg(F^{xor}_{S, j}) = h_maj * a + 1` and `(F^{xor}_{S, j}).eval (packTwoCtVars ct₀ ct₁ ρ) = Maj_ℓ(y_S(ct₀)[w_{·, j}(ρ)]) + Maj_ℓ(y_S(ct₁)[w_{·, j}(ρ)])`. -/
theorem prop_xor_deg {a r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2)) :
    let ℓ := 2 ^ r - 1
    let h_maj := 2 ^ (r - 1)
    (∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.algDeg (refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) =
        h_maj * a + 1 ∧
      ∀ (ct : Ct n_in (2 ^ a)) (ρ : Fin (ℓ * (k * a)) → F2),
        (refreshGatePoly h_maj phi theta idxEquiv S j).eval (packRefVars ct ρ) =
          majBool (fun t : Fin ℓ =>
            ctPhase S ct (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j)))) ∧
    (∀ (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.algDeg (xorGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) =
        h_maj * a + 1 ∧
      ∀ (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)) (ρ : Fin (ℓ * (k * a)) → F2),
        (xorGatePoly h_maj phi theta idxEquiv S j).eval (packTwoCtVars ct₀ ct₁ ρ) =
          majBool (fun t : Fin ℓ =>
            ctPhase S ct₀ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) +
          majBool (fun t : Fin ℓ =>
            ctPhase S ct₁ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j)))) := by
  dsimp only
  set ℓ := 2 ^ r - 1
  set h_maj := 2 ^ (r - 1)
  have hmaj_le_ℓ : h_maj ≤ ℓ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
    dsimp [ℓ, h_maj]; omega
  -- Helper 1: Evaluation semantics of `refreshGatePoly` via Lemma 3.1 (`lem_lucas_maj`)
  have href_eval :
      ∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ct : Ct n_in (2 ^ a)) (ρ : Fin (ℓ * (k * a)) → F2),
        (refreshGatePoly h_maj phi theta idxEquiv S j).eval (packRefVars ct ρ) =
          majBool (fun t : Fin ℓ =>
            ctPhase S ct (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) := by
    intro n_in S j ct ρ
    unfold refreshGatePoly
    rw [BoolPoly.eval_finset_sum]
    simp_rw [BoolPoly.eval_finset_prod, eval_sampledZPoly]
    exact ((lem_lucas_maj hr).1 _).symm
  -- Helper 2: Upper bound `IsDegLe (h_maj * a + 1) (refreshGatePoly ...)`
  have href_deg_le :
      ∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
        BoolPoly.IsDegLe (h_maj * a + 1)
          (refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) := by
    intro n_in S j
    let m_tot := n_in + 2 ^ a + ℓ * (k * a)
    let L_top : BoolPoly m_tot :=
      pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (k * a)))
        (∑ i : Fin (2 ^ a), phaseCoordPoly S i)
    have hL_deg : BoolPoly.IsDegLe 1 L_top :=
      isDegLe_pullbackPoly _ (BoolPoly.isDegLe_finset_sum _ _ fun i _ =>
        isDegLe_one_phaseCoordPoly S i)
    let W_t (t : Fin ℓ) : BoolPoly m_tot :=
      pullbackPoly (refSeedEmb n_in (2 ^ a) t)
        (∏ β : Fin a, vandermondeBitPoly k phi theta j β)
    have hW_deg : ∀ t : Fin ℓ, BoolPoly.IsDegLe a (W_t t) := by
      intro t
      refine isDegLe_pullbackPoly _ ?_
      have hp := BoolPoly.isDegLe_finset_prod (Finset.univ : Finset (Fin a)) (fun _ => 1)
        (fun β => vandermondeBitPoly k phi theta j β)
        (fun β _ => (lem_vandermonde k phi theta).1 j β |>.1)
      simpa using hp
    let R_t (t : Fin ℓ) : BoolPoly m_tot :=
      ∑ i : Fin (2 ^ a),
        pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (k * a))) (phaseCoordPoly S i) *
        pullbackPoly (refSeedEmb n_in (2 ^ a) t)
          (vandermondeIndPoly k phi theta j (idxEquiv i) +
            ∏ β : Fin a, vandermondeBitPoly k phi theta j β)
    have hR_deg : ∀ t : Fin ℓ, BoolPoly.IsDegLe a (R_t t) := by
      intro t
      refine BoolPoly.isDegLe_finset_sum _ _ fun i _ => ?_
      obtain ⟨h0, h1⟩ := vandermondeInd_add_topProd_deg phi theta j (idxEquiv i)
      by_cases ha0 : a = 0
      · rw [h0 ha0, pullbackPoly_zero, mul_zero]
        exact fun _ _ => rfl
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        have hd1 := isDegLe_pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (k * a)))
          (isDegLe_one_phaseCoordPoly S i)
        have hd2 := isDegLe_pullbackPoly (refSeedEmb n_in (2 ^ a) t) (h1 ha1)
        exact BoolPoly.isDegLe_mono (by omega : 1 + (a - 1) ≤ a)
          (BoolPoly.isDegLe_mul hd1 hd2)
    have hZ_decomp : ∀ t : Fin ℓ,
        sampledZPoly phi theta idxEquiv S t j = L_top * W_t t + R_t t := by
      intro t
      unfold sampledZPoly
      dsimp only [L_top, W_t, R_t]
      have hpull_sum :
          pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (k * a)))
            (∑ i : Fin (2 ^ a), phaseCoordPoly S i) =
          ∑ i : Fin (2 ^ a),
            pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (k * a))) (phaseCoordPoly S i) := by
        apply BoolPoly.eval_injective; ext x; simp
      rw [hpull_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_add, ← pullbackPoly_add]
      congr 2
      set P1 := vandermondeIndPoly k phi theta j (idxEquiv i)
      set P2 := ∏ β : Fin a, vandermondeBitPoly k phi theta j β
      exact (by rw [add_comm P1 P2, ← add_assoc, BoolPoly.add_self, zero_add] : P1 = P2 + (P1 + P2))
    unfold refreshGatePoly
    refine BoolPoly.isDegLe_finset_sum _ _ fun A hA => ?_
    have hA_card : A.card = h_maj := (Finset.mem_powersetCard.mp hA).2
    simp_rw [hZ_decomp]
    obtain ⟨PA, PB, hPA, hPB, hprod_eq⟩ :=
      isDegLe_prod_shared_linear L_top hL_deg W_t R_t hW_deg hR_deg A
    rw [hprod_eq]
    rw [hA_card] at hPA hPB
    exact BoolPoly.isDegLe_add
      (BoolPoly.isDegLe_mono (by omega : 1 + h_maj * a ≤ h_maj * a + 1)
        (BoolPoly.isDegLe_mul hL_deg hPA))
      (BoolPoly.isDegLe_mono (by omega : h_maj * a ≤ h_maj * a + 1) hPB)
  -- Helper 3: Exact monomial witness `M_*` of size `h_maj * a + 1` with `coeff M_* = 1`!
  have href_deg_ge :
      ∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
        h_maj * a + 1 ≤
          BoolPoly.algDeg (refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) := by
    intro n_in S j
    let F := refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j
    let i_ones : Fin (2 ^ a) := idxEquiv.symm (onesVec a)
    let vVar : Fin (n_in + 2 ^ a + ℓ * (k * a)) :=
      Fin.castAdd (ℓ * (k * a)) (Fin.natAdd n_in i_ones)
    let seedVar (t : Fin h_maj) (β : Fin a) : Fin (n_in + 2 ^ a + ℓ * (k * a)) :=
      Fin.natAdd (n_in + 2 ^ a)
        (finProdFinEquiv (⟨t.1, t.2.trans_le hmaj_le_ℓ⟩, finProdFinEquiv (⟨0, hk⟩, β)))
    have hseedVar_inj : Function.Injective (fun p : Fin h_maj × Fin a => seedVar p.1 p.2) := by
      intro p₁ p₂ h
      have h1 := fin_natAdd_inj h
      have h2 := finProdFinEquiv.injective h1
      have ht : p₁.1 = p₂.1 := Fin.ext (Fin.mk.inj (Prod.mk.inj h2).1)
      have hβ : p₁.2 = p₂.2 := (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj h2).2)).2
      exact Prod.ext ht hβ
    let SeedSet : Finset (Fin (n_in + 2 ^ a + ℓ * (k * a))) :=
      (Finset.univ : Finset (Fin h_maj × Fin a)).image (fun p => seedVar p.1 p.2)
    have hv_not_seed : vVar ∉ SeedSet := by
      intro hmem
      obtain ⟨p, _, hEq⟩ := Finset.mem_image.mp hmem
      have hval := congrArg Fin.val hEq
      have hlt : vVar.1 < n_in + 2 ^ a :=
        (Fin.natAdd n_in i_ones).2
      dsimp [seedVar] at hval
      omega
    let M_star : Finset (Fin (n_in + 2 ^ a + ℓ * (k * a))) := insert vVar SeedSet
    have hM_card : M_star.card = h_maj * a + 1 := by
      dsimp [M_star, SeedSet]
      rw [Finset.card_insert_of_notMem hv_not_seed,
        Finset.card_image_of_injective _ hseedVar_inj,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_comm]
    -- Show `F.eval (indVec J) = if J = M_star then 1 else 0` for every `J ⊆ M_star`!
    have heval_sub : ∀ J ∈ M_star.powerset,
        F.eval (indVec J) = if J = M_star then 1 else 0 := by
      intro J hJ
      have hJ_sub : J ⊆ M_star := Finset.mem_powerset.mp hJ
      let ctJ := (unpackRefVars (indVec J)).1
      let rhoJ := (unpackRefVars (indVec J)).2
      have hpackJ' : indVec J = packRefVars ctJ rhoJ :=
        (packRefVars_unpackRefVars (indVec J)).symm
      rw [hpackJ', href_eval S j ctJ rhoJ]
      -- Note `ctJ.1 = 0` because every element of `M_star` has index `≥ n_in`!
      have huJ_zero : ctJ.1 = 0 := by
        ext u_idx
        dsimp [ctJ, unpackRefVars, indVec]
        refine if_neg fun hmem => ?_
        have hmem_M := hJ_sub hmem
        rcases Finset.mem_insert.mp hmem_M with hEq_v | hmem_S
        · have hval := congrArg Fin.val hEq_v
          dsimp [vVar, Fin.castAdd, Fin.castLE, Fin.natAdd] at hval
          have := u_idx.2
          omega
        · obtain ⟨p, _, hEq_s⟩ := Finset.mem_image.mp hmem_S
          have hval := congrArg Fin.val hEq_s
          dsimp [seedVar, Fin.castAdd, Fin.castLE, Fin.natAdd] at hval
          have := u_idx.2
          have : 0 < 2 ^ a := Nat.pow_pos (by decide)
          omega
      -- And `ctJ.2 i` is `1` iff `i = i_ones ∧ vVar ∈ J`!
      have hphaseJ : ∀ i : Fin (2 ^ a),
          ctPhase S ctJ i = if (i = i_ones ∧ vVar ∈ J) then 1 else 0 := by
        intro i
        unfold ctPhase
        rw [huJ_zero, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
        dsimp [ctJ, unpackRefVars, indVec]
        by_cases hi : i = i_ones
        · subst hi
          exact ite_congr_iff_c ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
        · have hnot : Fin.castAdd (ℓ * (k * a)) (Fin.natAdd n_in i) ∉ J := by
            intro hmem
            rcases Finset.mem_insert.mp (hJ_sub hmem) with hEq_v | hmem_S
            · exact hi (fin_natAdd_inj (Fin.castAdd_inj.mp hEq_v))
            · obtain ⟨p, _, hEq_s⟩ := Finset.mem_image.mp hmem_S
              have hval := congrArg Fin.val hEq_s
              dsimp only [seedVar] at hval
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
              have := (Fin.natAdd n_in i).2
              omega
          rw [if_neg hnot, if_neg (fun h => hi h.1)]
      -- And for every `t : Fin ℓ`, `vandermondeIdx phi theta (seedBlock rhoJ t) j` equals
      -- `(fun β => indVec J (Fin.natAdd (n_in + 2^a) (finProdFinEquiv (t, finProdFinEquiv (⟨0, hk⟩, β)))))`!
      have hvandJ : ∀ t : Fin ℓ,
          vandermondeIdx phi theta (seedBlock rhoJ t) j =
            fun β : Fin a =>
              if (∃ ht : t.1 < h_maj, seedVar ⟨t.1, ht⟩ β ∈ J) then 1 else 0 := by
        intro t
        unfold vandermondeIdx
        have hzero_higher : ∀ ι : Fin k, ι.1 ≠ 0 → seedUnpack (seedBlock rhoJ t) ι = 0 := by
          intro ι hι_ne
          ext β
          dsimp [seedUnpack, seedBlock, rhoJ, unpackRefVars, indVec]
          refine if_neg fun hmem => ?_
          rcases Finset.mem_insert.mp (hJ_sub hmem) with hEq_v | hmem_S
          · have hval := congrArg Fin.val hEq_v
            dsimp only [vVar] at hval
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            have := (Fin.natAdd n_in i_ones).2
            omega
          · obtain ⟨p, _, hEq_s⟩ := Finset.mem_image.mp hmem_S
            have h1 := fin_natAdd_inj hEq_s
            have h2 := finProdFinEquiv.injective h1
            have h3 := finProdFinEquiv.injective (Prod.mk.inj h2).2
            have hι0 : (⟨0, hk⟩ : Fin k) = ι := (Prod.mk.inj h3).1
            exact hι_ne (congrArg Fin.val hι0).symm
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp only [pow_zero, mul_one, AddEquiv.apply_symm_apply]
          ext β
          dsimp [seedUnpack, seedBlock, rhoJ, unpackRefVars, indVec]
          by_cases ht : t.1 < h_maj
          · exact ite_congr_iff_c
              ⟨fun h => ⟨ht, by simpa [seedVar] using h⟩,
               fun ⟨_, hs⟩ => by simpa [seedVar] using hs⟩
          · have hnot : Fin.natAdd (n_in + 2 ^ a)
                (finProdFinEquiv (t, finProdFinEquiv (⟨0, hk⟩, β))) ∉ J := by
              intro hmem
              rcases Finset.mem_insert.mp (hJ_sub hmem) with hEq_v | hmem_S
              · have hval := congrArg Fin.val hEq_v
                dsimp only [vVar] at hval
                simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
                have := (Fin.natAdd n_in i_ones).2
                omega
              · obtain ⟨p, _, hEq_s⟩ := Finset.mem_image.mp hmem_S
                have h1 := fin_natAdd_inj hEq_s
                have h2 := finProdFinEquiv.injective h1
                have hp_eq : p.1.1 = t.1 := congrArg Fin.val (Prod.mk.inj h2).1
                exact ht (hp_eq ▸ p.1.2)
            rw [if_neg hnot, if_neg (fun ⟨ht', _⟩ => ht ht')]
        · intro ι _ hne
          rw [hzero_higher ι (fun h => hne (Fin.ext h)), map_zero, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      -- Now evaluate `majBool` by splitting on `a = 0` vs `1 ≤ a`:
      by_cases ha0 : a = 0
      · -- When `a = 0`, `SeedSet = ∅` and `M_star = {vVar}`!
        have hSeed_empty : SeedSet = ∅ := by
          ext x; simp only [SeedSet, Finset.mem_image, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, β⟩, _, _⟩
          subst ha0; exact Fin.elim0 β
        have hM_single : M_star = {vVar} := by dsimp [M_star]; rw [hSeed_empty]; rfl
        have hvand_ones : ∀ t : Fin ℓ,
            idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j) = i_ones := by
          intro t
          dsimp [i_ones]; congr 1
          ext β; subst ha0; exact Fin.elim0 β
        simp_rw [hvand_ones, hphaseJ, true_and]
        by_cases hvJ : vVar ∈ J
        · have hJM : J = M_star := by
            apply Finset.Subset.antisymm hJ_sub
            rw [hM_single, Finset.singleton_subset_iff]; exact hvJ
          rw [if_pos hvJ, if_pos hJM]
          unfold majBool wt
          have hcard_ℓ : (Finset.univ.filter (fun _ : Fin ℓ => (1 : F2) ≠ 0)).card = ℓ := by
            simp
          rw [hcard_ℓ]
          have hℓ_pos : 0 < ℓ := by
            have : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
            omega
          exact if_pos (by omega)
        · have hJM : J ≠ M_star := fun h => hvJ (h ▸ Finset.mem_insert_self vVar SeedSet)
          rw [if_neg hvJ, if_neg hJM]
          unfold majBool wt
          simp
      · -- When `1 ≤ a`, `0 ≠ onesVec a`, so `t ≥ h_maj` NEVER matches `i_ones`!
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        let β₀ : Fin a := ⟨0, ha1⟩
        by_cases hJM : J = M_star
        · rw [if_pos hJM]
          have hvJ : vVar ∈ J := hJM ▸ Finset.mem_insert_self vVar SeedSet
          have hseedJ : ∀ (t : Fin h_maj) (β : Fin a), seedVar t β ∈ J := fun t β =>
            hJM ▸ Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨(t, β), Finset.mem_univ _, rfl⟩)
          -- At `J = M_star`, every `t` with `t.1 < h_maj` outputs `1`!
          unfold majBool
          have hwt_ge : h_maj ≤ wt (fun t : Fin ℓ =>
              ctPhase S ctJ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j))) := by
            unfold wt
            let embT : Fin h_maj ↪ Fin ℓ :=
              ⟨fun t => ⟨t.1, t.2.trans_le hmaj_le_ℓ⟩,
               fun t₁ t₂ h => Fin.ext (Fin.mk.inj h)⟩
            have hsub : Finset.univ.map embT ⊆ Finset.univ.filter (fun t : Fin ℓ =>
                ctPhase S ctJ
                  (idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j)) ≠ 0) := by
              intro t ht
              obtain ⟨t₀, _, rfl⟩ := Finset.mem_map.mp ht
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hphaseJ]
              have hidx_eq :
                  idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ (embT t₀)) j) =
                  i_ones := by
                dsimp [i_ones]; congr 1
                rw [hvandJ]
                ext β
                have hex : ∃ ht : (embT t₀).1 < h_maj, seedVar ⟨(embT t₀).1, ht⟩ β ∈ J :=
                  ⟨t₀.2, hseedJ t₀ β⟩
                rw [if_pos hex]; rfl
              rw [if_pos ⟨hidx_eq, hvJ⟩]
              exact f2_one_ne_zero
            calc
              h_maj = (Finset.univ.map embT).card := by simp
              _ ≤ _ := Finset.card_le_card hsub
          have hgt : ℓ < 2 * h_maj := by
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
            have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
            have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
            dsimp [ℓ, h_maj]; omega
          exact if_pos (by omega)
        · -- `J ≠ M_star`: either `vVar ∉ J` (so weight is `0 < h_maj`), or `seedVar t₀ β₁ ∉ J`
          -- for some `(t₀, β₁)` (so strictly fewer than `h_maj` positions output `1`!)
          rw [if_neg hJM]
          unfold majBool
          refine if_neg ?_
          have hwt_lt : wt (fun t : Fin ℓ =>
              ctPhase S ctJ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j))) <
              h_maj := by
            by_cases hvJ : vVar ∈ J
            · -- Since `J ⊆ M_star`, `vVar ∈ J`, and `J ≠ M_star`, some `seedVar t_* β_* ∉ J`!
              have hnot_all : ¬ (SeedSet ⊆ J) := fun hsubS =>
                hJM (Finset.Subset.antisymm hJ_sub (Finset.insert_subset hvJ hsubS))
              rw [Finset.not_subset] at hnot_all
              obtain ⟨x_miss, hx_S, hx_notJ⟩ := hnot_all
              obtain ⟨⟨t_miss, β_miss⟩, _, rfl⟩ := Finset.mem_image.mp hx_S
              unfold wt
              let GoodT : Finset (Fin ℓ) :=
                (Finset.univ.erase t_miss).map
                  ⟨fun t : Fin h_maj => ⟨t.1, t.2.trans_le hmaj_le_ℓ⟩,
                   fun t₁ t₂ h => Fin.ext (Fin.mk.inj h)⟩
              have hfilt_sub :
                  Finset.univ.filter (fun t : Fin ℓ =>
                    ctPhase S ctJ
                      (idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j)) ≠ 0) ⊆
                  GoodT := by
                intro t ht
                have hne0 := (Finset.mem_filter.mp ht).2
                rw [hphaseJ] at hne0
                have hcond :
                    idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j) = i_ones ∧
                    vVar ∈ J := by
                  by_contra hnc; exact hne0 (if_neg hnc)
                have hv_ones : vandermondeIdx phi theta (seedBlock rhoJ t) j = onesVec a := by
                  have := congrArg idxEquiv hcond.1
                  simpa [i_ones] using this
                -- Evaluate at `β₀` to deduce `t.1 < h_maj`:
                have hβ₀ := congrFun (hvandJ t |>.symm.trans hv_ones) β₀
                dsimp [onesVec] at hβ₀
                have hex_t : ∃ ht_lt : t.1 < h_maj, seedVar ⟨t.1, ht_lt⟩ β₀ ∈ J := by
                  by_contra hno
                  rw [if_neg hno] at hβ₀
                  exact f2_one_ne_zero hβ₀.symm
                obtain ⟨ht_lt, _⟩ := hex_t
                let t' : Fin h_maj := ⟨t.1, ht_lt⟩
                have ht'_ne : t' ≠ t_miss := by
                  intro hEq
                  have hβm := congrFun (hvandJ t |>.symm.trans hv_ones) β_miss
                  dsimp [onesVec] at hβm
                  have hno_m : ¬ ∃ ht_lt' : t.1 < h_maj, seedVar ⟨t.1, ht_lt'⟩ β_miss ∈ J := by
                    rintro ⟨ht_lt', hmem_m⟩
                    have ht_eq' : (⟨t.1, ht_lt'⟩ : Fin h_maj) = t_miss := by
                      rw [← hEq]
                    rw [ht_eq'] at hmem_m
                    exact hx_notJ hmem_m
                  rw [if_neg hno_m] at hβm
                  exact f2_one_ne_zero hβm.symm
                rw [Finset.mem_map]
                exact ⟨t', Finset.mem_erase.mpr ⟨ht'_ne, Finset.mem_univ t'⟩, Fin.ext rfl⟩
              have hcard_good : GoodT.card = h_maj - 1 := by
                dsimp [GoodT]
                rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ t_miss),
                  Finset.card_univ, Fintype.card_fin]
              have hmaj_pos : 1 ≤ h_maj := Nat.one_le_pow _ _ (by decide)
              calc
                (Finset.univ.filter (fun t : Fin ℓ =>
                    ctPhase S ctJ
                      (idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j)) ≠ 0)).card
                  ≤ GoodT.card := Finset.card_le_card hfilt_sub
                _ = h_maj - 1 := hcard_good
                _ < h_maj := by omega
            · unfold wt
              have hemp : Finset.univ.filter (fun t : Fin ℓ =>
                  ctPhase S ctJ
                    (idxEquiv.symm (vandermondeIdx phi theta (seedBlock rhoJ t) j)) ≠ 0) = ∅ := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, not_not]
                rw [hphaseJ, if_neg (fun h => hvJ h.2)]
              rw [hemp, Finset.card_empty]
              exact Nat.one_le_pow _ _ (by decide)
          have h2h : 2 * (h_maj - 1) ≤ ℓ := by
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
            have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
            dsimp [ℓ, h_maj]; omega
          omega
    -- By Möbius inversion (`ofEval_eval`), `F.coeff M_star = ∑_{J ∈ M_star.powerset} F.eval (indVec J) = 1`!
    have hcoeff_one : F.coeff M_star = 1 := by
      have hm := congrArg (fun P => P.coeff M_star) (BoolPoly.ofEval_eval F)
      dsimp [BoolPoly.ofEval] at hm
      rw [← hm, Finset.sum_congr rfl heval_sub, Finset.sum_eq_single M_star]
      · exact if_pos rfl
      · intro J _ hne; exact if_neg hne
      · intro hnot; exact (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
    calc
      h_maj * a + 1 = M_star.card := hM_card.symm
      _ ≤ F.algDeg := BoolPoly.le_algDeg_of_coeff_ne_zero (by rw [hcoeff_one]; exact f2_one_ne_zero)
  refine ⟨?_, ?_⟩
  · intro n_in S j
    refine ⟨le_antisymm
      (BoolPoly.algDeg_le_iff.mpr (href_deg_le S j)) (href_deg_ge S j),
      fun ct ρ => href_eval S j ct ρ⟩
  · intro S j
    have hxor_eval :
        ∀ (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)) (ρ : Fin (ℓ * (k * a)) → F2),
          (xorGatePoly h_maj phi theta idxEquiv S j).eval (packTwoCtVars ct₀ ct₁ ρ) =
            majBool (fun t : Fin ℓ =>
              ctPhase S ct₀ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) +
            majBool (fun t : Fin ℓ =>
              ctPhase S ct₁ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) := by
      intro ct₀ ct₁ ρ
      unfold xorGatePoly
      rw [BoolPoly.eval_add, eval_pullbackPoly, eval_pullbackPoly,
        packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb,
        href_eval, href_eval]
    have hxor_le : BoolPoly.IsDegLe (h_maj * a + 1)
        (xorGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) :=
      BoolPoly.isDegLe_add
        (isDegLe_pullbackPoly _ (href_deg_le S j))
        (isDegLe_pullbackPoly _ (href_deg_le S j))
    -- Lower bound on `algDeg (xorGatePoly)`: map `M_star` along `xorFirstRefEmb`, noting
    -- `xorSecondRefEmb` sees `ct₁ = 0` on every `indVec J` for `J ⊆ M_star.map xorFirstRefEmb`!
    have hxor_ge : h_maj * a + 1 ≤
        BoolPoly.algDeg (xorGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) := by
      let F_ref := refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j
      let emb1 := xorFirstRefEmb (2 ^ a) (ℓ * (k * a))
      let emb2 := xorSecondRefEmb (2 ^ a) (ℓ * (k * a))
      -- Since `F_ref` has `algDeg = h_maj * a + 1`, pick `M₀` with `M₀.card = h_maj * a + 1`
      -- and `F_ref.coeff M₀ ≠ 0`; wait: we must ensure `M₀` touches at least one `ct₀` variable so
      -- `pullbackPoly emb2 F_ref` has `coeff (M₀.map emb1) = 0`!
      have hex_M₀ : ∃ M₀ : Finset (Fin (2 ^ a + 2 ^ a + ℓ * (k * a))),
          M₀.card = h_maj * a + 1 ∧ F_ref.coeff M₀ = 1 ∧
          ∃ k₀ : Fin (2 ^ a + 2 ^ a), Fin.castAdd (ℓ * (k * a)) k₀ ∈ M₀ := by
        let i_ones : Fin (2 ^ a) := idxEquiv.symm (onesVec a)
        let k₀ : Fin (2 ^ a + 2 ^ a) := Fin.natAdd (2 ^ a) i_ones
        -- By `pullbackPoly_eq_sum_monom` on `emb1` and `emb2`, ANY `M` containing `emb1 (castAdd _ k₀)`
        -- is NOT in the image of `emb2`, so `(pullbackPoly emb2 F_ref).coeff (M₀.map emb1) = 0`!
        -- Let's check `F_ref.algDeg ≥ h_maj * a + 1` + `IsDegLe`: EVERY monomial of `F_ref` of degree
        -- `h_maj * a + 1` MUST touch `ct` because setting `ct = 0` makes `F_ref(0, ρ) = 0`!!
        have hdeg_eq : F_ref.algDeg = h_maj * a + 1 :=
          le_antisymm (BoolPoly.algDeg_le_iff.mpr (href_deg_le S j)) (href_deg_ge S j)
        -- Pick any monomial `M₀` achieving `F_ref.algDeg`:
        have hpos_deg : 0 < F_ref.algDeg := by rw [hdeg_eq]; omega
        have hne_zero : F_ref ≠ 0 := by
          intro h0; rw [h0] at hpos_deg; simp [BoolPoly.algDeg] at hpos_deg
        -- From `¬ IsDegLe (h_maj * a) F_ref`:
        have hnot_le : ¬ BoolPoly.IsDegLe (h_maj * a) F_ref := by
          intro hle
          have := BoolPoly.algDeg_le_iff.mpr hle
          omega
        unfold BoolPoly.IsDegLe at hnot_le
        push Not at hnot_le
        obtain ⟨M₀, hgt, hne0⟩ := hnot_le
        have hle_M₀ : M₀.card ≤ h_maj * a + 1 := by
          by_contra hgt2
          exact hne0 (href_deg_le S j M₀ (Nat.lt_of_not_le hgt2))
        have hcard_M₀ : M₀.card = h_maj * a + 1 := by omega
        have hc1 : F_ref.coeff M₀ = 1 := by
          rcases f2_eq_zero_or_one (F_ref.coeff M₀) with h0 | h1
          · exact (hne0 h0).elim
          · exact h1
        refine ⟨M₀, hcard_M₀, hc1, ?_⟩
        -- If `M₀` had NO `ct` variable, then for every `J ⊆ M₀`, `(unpackRefVars (indVec J)).1 = (0, 0)`,
        -- so `F_ref.eval (indVec J) = 0`, contradicting `F_ref.coeff M₀ = 1`!
        by_contra hno_ct
        push Not at hno_ct
        have hm := congrArg (fun P => P.coeff M₀) (BoolPoly.ofEval_eval F_ref)
        dsimp [BoolPoly.ofEval] at hm
        have hsum0 : (∑ J ∈ M₀.powerset, F_ref.eval (indVec J)) = 0 := by
          refine Finset.sum_eq_zero fun J hJ => ?_
          have hJ_sub := Finset.mem_powerset.mp hJ
          let ctJ := (unpackRefVars (indVec J)).1
          let rhoJ := (unpackRefVars (indVec J)).2
          have hpackJ : indVec J = packRefVars ctJ rhoJ :=
            (packRefVars_unpackRefVars (indVec J)).symm
          have hctJ0 : ctJ = zeroCt (2 ^ a) (2 ^ a) := by
            refine Prod.ext ?_ ?_
            · ext i; dsimp [ctJ, unpackRefVars, indVec, zeroCt]
              exact if_neg (fun h => hno_ct (Fin.castAdd (2 ^ a) i) (hJ_sub h))
            · ext i; dsimp [ctJ, unpackRefVars, indVec, zeroCt]
              exact if_neg (fun h => hno_ct (Fin.natAdd (2 ^ a) i) (hJ_sub h))
          rw [hpackJ, hctJ0, href_eval]
          simp [ctPhase_zeroCt, majBool, wt]
        rw [hsum0] at hm
        rw [← hm] at hc1
        exact f2_one_ne_zero hc1.symm
      obtain ⟨M₀, hM₀_card, hM₀_c1, k₀, hk₀_mem⟩ := hex_M₀
      let M₁ := M₀.map emb1
      have h1_c : (pullbackPoly emb1 F_ref).coeff M₁ = 1 := by
        rw [pullbackPoly_eq_sum_monom, BoolPoly.sum_coeff]
        rw [Finset.sum_eq_single M₀]
        · rw [hM₀_c1, one_smul]; unfold BoolPoly.monom; exact if_pos rfl
        · intro I _ hne
          have hne_map : M₁ ≠ I.map emb1 := fun h => hne (Finset.map_injective emb1 h).symm
          unfold BoolPoly.monom
          change (F_ref.coeff I) * (if M₁ = I.map emb1 then 1 else 0) = 0
          rw [if_neg hne_map, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ M₀)).elim
      have h2_c : (pullbackPoly emb2 F_ref).coeff M₁ = 0 := by
        rw [pullbackPoly_eq_sum_monom, BoolPoly.sum_coeff]
        refine Finset.sum_eq_zero fun I _ => ?_
        have hne_map : M₁ ≠ I.map emb2 := by
          intro hEq
          have hmem : emb1 (Fin.castAdd (ℓ * (k * a)) k₀) ∈ I.map emb2 := by
            rw [← hEq]; exact Finset.mem_map.mpr ⟨_, hk₀_mem, rfl⟩
          obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
          dsimp only [emb1, emb2] at hy
          rw [xorFirstRefEmb_left] at hy
          refine Fin.addCases (fun ky => ?_) (fun ty => ?_) y hy
          · intro hy'
            rw [xorSecondRefEmb_left] at hy'
            have hval := congrArg Fin.val (Fin.castAdd_inj.mp hy')
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            have := k₀.2; omega
          · intro hy'
            rw [xorSecondRefEmb_right] at hy'
            have hval := congrArg Fin.val hy'
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            have := k₀.2; omega
        unfold BoolPoly.monom
        change (F_ref.coeff I) * (if M₁ = I.map emb2 then 1 else 0) = 0
        rw [if_neg hne_map, mul_zero]
      have hxor_c1 :
          (xorGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j).coeff M₁ = 1 := by
        unfold xorGatePoly
        change (pullbackPoly emb1 F_ref).coeff M₁ + (pullbackPoly emb2 F_ref).coeff M₁ = 1
        rw [h1_c, h2_c, add_zero]
      calc
        h_maj * a + 1 = M₁.card := by dsimp [M₁]; rw [Finset.card_map, hM₀_card]
        _ ≤ _ := BoolPoly.le_algDeg_of_coeff_ne_zero (by rw [hxor_c1]; exact f2_one_ne_zero)
    exact ⟨le_antisymm (BoolPoly.algDeg_le_iff.mpr hxor_le) hxor_ge, hxor_eval⟩

/-! ## Section 6.3: NAND Gate, Uniform-Randomness Lower Bound, and Two-Block Encoding -/

/-- Shared-randomness NAND gate polynomial `F^{nand}_{S_mid, j}` (`eq:fnand`, `construction.tex`). -/
def nandGatePoly {a ℓ' k' : ℕ} (h' : ℕ) {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (j : Fin (2 ^ a)) :
    BoolPoly ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + ℓ' * (k' * a)) :=
  1 +
    pullbackPoly (xorFirstRefEmb (2 ^ a) (ℓ' * (k' * a)))
      (refreshGatePoly h' phi theta idxEquiv S_mid j) *
    pullbackPoly (xorSecondRefEmb (2 ^ a) (ℓ' * (k' * a)))
      (refreshGatePoly h' phi theta idxEquiv S_mid j)

/-- **Lemma 6.2** (`lem:pigeonhole-deg`, Multilinear Degree Bound for Shared-Randomness NAND):
For `h' ≥ 1` and `ℓ' = 2 h' - 1`, `deg(F^{nand}_{S_mid, j}) ≤ ℓ' a + 2 h' = (2 h' - 1) a + 2 h'`.
In particular, whenever `2 h' ≤ h_maj` (`h' ≤ h_maj / 2`) and `h_maj - 1 ≤ a`,
`deg(F^{nand}_{S_mid, j}) ≤ h_maj * a + 1`. -/
theorem lem_pigeonhole_deg {a h' k' : ℕ} (hh' : 1 ≤ h')
    {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2))
    (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (j : Fin (2 ^ a)) :
    let ℓ' := 2 * h' - 1
    let F_nand := nandGatePoly (ℓ' := ℓ') (k' := k') h' phi theta idxEquiv S_mid j
    BoolPoly.IsDegLe ((2 * h' - 1) * a + 2 * h') F_nand ∧
    (∀ h_maj : ℕ, 2 * h' ≤ h_maj → h_maj - 1 ≤ a →
      BoolPoly.IsDegLe (h_maj * a + 1) F_nand) ∧
    (∀ {r' : ℕ}, 1 ≤ r' → h' = 2 ^ (r' - 1) → ℓ' = 2 ^ r' - 1 →
      ∀ (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)) (ρ : Fin (ℓ' * (k' * a)) → F2),
        F_nand.eval (packTwoCtVars ct₀ ct₁ ρ) =
          1 +
            majBool (fun t : Fin ℓ' =>
              ctPhase S_mid ct₀ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j))) *
            majBool (fun t : Fin ℓ' =>
              ctPhase S_mid ct₁ (idxEquiv.symm (vandermondeIdx phi theta (seedBlock ρ t) j)))) := by
  dsimp only
  set ℓ' := 2 * h' - 1
  let n := 2 ^ a
  let r_n := ℓ' * (k' * a)
  let emb1 := xorFirstRefEmb n r_n
  let emb2 := xorSecondRefEmb n r_n
  let Z0 (t : Fin ℓ') := pullbackPoly emb1 (sampledZPoly phi theta idxEquiv S_mid t j)
  let Z1 (t : Fin ℓ') := pullbackPoly emb2 (sampledZPoly phi theta idxEquiv S_mid t j)
  -- Single `Z` has degree `≤ a + 1`:
  have hZ_deg1 : ∀ t : Fin ℓ', BoolPoly.IsDegLe (a + 1) (Z0 t) ∧ BoolPoly.IsDegLe (a + 1) (Z1 t) := by
    intro t
    have hZ_base : BoolPoly.IsDegLe (a + 1) (sampledZPoly (k := k') phi theta idxEquiv S_mid t j) := by
      unfold sampledZPoly
      refine BoolPoly.isDegLe_finset_sum _ _ fun i _ => ?_
      have hd1 := isDegLe_pullbackPoly (refCtEmb n n r_n) (isDegLe_one_phaseCoordPoly S_mid i)
      have hd2 := isDegLe_pullbackPoly (refSeedEmb n n t)
        ((lem_vandermonde k' phi theta).2.1 j (idxEquiv i) |>.1)
      exact BoolPoly.isDegLe_mono (by omega : 1 + a ≤ a + 1) (BoolPoly.isDegLe_mul hd1 hd2)
    exact ⟨isDegLe_pullbackPoly emb1 hZ_base, isDegLe_pullbackPoly emb2 hZ_base⟩
  -- Shared-index product `Z0 t * Z1 t` collapses indicator cross-terms (`Ind_i * Ind_{i'} = δ_{i, i'} Ind_i`)
  -- and therefore has degree `≤ a + 2`!
  have hZ_shared : ∀ t : Fin ℓ', BoolPoly.IsDegLe (a + 2) (Z0 t * Z1 t) := by
    intro t
    let embSeedTwo : Fin (k' * a) ↪ Fin ((n + n) + (n + n) + r_n) :=
      (refSeedEmb n n t).trans emb1
    have hembSeed_eq : (refSeedEmb n n t).trans emb2 = embSeedTwo := by
      apply DFunLike.ext
      intro r
      simp only [embSeedTwo, emb1, emb2, Function.Embedding.trans_apply,
        refSeedEmb_apply, xorFirstRefEmb_right, xorSecondRefEmb_right]
    let collapsed : BoolPoly ((n + n) + (n + n) + r_n) :=
      ∑ i : Fin n,
        pullbackPoly ((refCtEmb n n r_n).trans emb1) (phaseCoordPoly S_mid i) *
        pullbackPoly ((refCtEmb n n r_n).trans emb2) (phaseCoordPoly S_mid i) *
        pullbackPoly embSeedTwo (vandermondeIndPoly k' phi theta j (idxEquiv i))
    have hEq_col : Z0 t * Z1 t = collapsed := by
      apply BoolPoly.eval_injective
      ext x
      dsimp [Z0, Z1, collapsed, sampledZPoly]
      simp only [eval_pullbackPoly, BoolPoly.eval_mul, BoolPoly.eval_finset_sum]
      have hseed_same :
          (fun r : Fin (k' * a) => x (emb2 (refSeedEmb n n t r))) =
          (fun r : Fin (k' * a) => x (embSeedTwo r)) := by
        funext r
        have := congrArg (fun e : Fin (k' * a) ↪ _ => x (e r)) hembSeed_eq
        exact this
      let α := fun r : Fin (k' * a) => x (embSeedTwo r)
      have hind := (lem_vandermonde k' phi theta).2.1 j
      let i₀ := idxEquiv.symm (vandermondeIdx phi theta α j)
      have hsum_single :
          ∀ (emb : Fin (n + n + r_n) ↪ Fin ((n + n) + (n + n) + r_n)),
            (∀ r, x (emb (refSeedEmb n n t r)) = α r) →
            (∑ i : Fin n,
              (phaseCoordPoly S_mid i).eval (fun r => x (emb (refCtEmb n n r_n r))) *
              (vandermondeIndPoly k' phi theta j (idxEquiv i)).eval
                (fun r => x (emb (refSeedEmb n n t r)))) =
            (phaseCoordPoly S_mid i₀).eval (fun r => x (emb (refCtEmb n n r_n r))) := by
        intro emb hα
        rw [Finset.sum_eq_single i₀]
        · have heq_f : (fun r => x (emb (refSeedEmb n n t r))) = α := funext hα
          rw [heq_f, (hind (idxEquiv i₀)).2 α]
          have h1 : vandermondeIdx phi theta α j = idxEquiv i₀ := by
            dsimp [i₀]; rw [Equiv.apply_symm_apply]
          rw [if_pos h1, mul_one]
        · intro i _ hne
          have heq_f : (fun r => x (emb (refSeedEmb n n t r))) = α := funext hα
          rw [heq_f, (hind (idxEquiv i)).2 α]
          have hne' : vandermondeIdx phi theta α j ≠ idxEquiv i := by
            intro h; apply hne; apply idxEquiv.injective
            rw [← h]; dsimp [i₀]; rw [Equiv.apply_symm_apply]
          rw [if_neg hne', mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
      rw [hsum_single emb1 (fun _ => rfl), hsum_single emb2 (fun r => congrFun hseed_same r)]
      symm
      rw [Finset.sum_eq_single i₀]
      · change _ * _ * (vandermondeIndPoly k' phi theta j (idxEquiv i₀)).eval α = _
        rw [(hind (idxEquiv i₀)).2 α]
        have h1 : vandermondeIdx phi theta α j = idxEquiv i₀ := by
          dsimp [i₀]; rw [Equiv.apply_symm_apply]
        rw [if_pos h1, mul_one]
        rfl
      · intro i _ hne
        change _ * _ * (vandermondeIndPoly k' phi theta j (idxEquiv i)).eval α = 0
        rw [(hind (idxEquiv i)).2 α]
        have hne' : vandermondeIdx phi theta α j ≠ idxEquiv i := by
          intro h; apply hne; apply idxEquiv.injective
          rw [← h]; dsimp [i₀]; rw [Equiv.apply_symm_apply]
        rw [if_neg hne', mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    rw [hEq_col]
    refine BoolPoly.isDegLe_finset_sum _ _ fun i _ => ?_
    have hd1 := isDegLe_pullbackPoly ((refCtEmb n n r_n).trans emb1)
      (isDegLe_one_phaseCoordPoly S_mid i)
    have hd2 := isDegLe_pullbackPoly ((refCtEmb n n r_n).trans emb2)
      (isDegLe_one_phaseCoordPoly S_mid i)
    have hd3 := isDegLe_pullbackPoly embSeedTwo
      ((lem_vandermonde k' phi theta).2.1 j (idxEquiv i) |>.1)
    exact BoolPoly.isDegLe_mono (by omega : (1 + 1) + a ≤ a + 2)
      (BoolPoly.isDegLe_mul (BoolPoly.isDegLe_mul hd1 hd2) hd3)
  -- Expand `(∑_{|A|=h'} ∏_{t ∈ A} Z0 t) * (∑_{|B|=h'} ∏_{t ∈ B} Z1 t)` and apply pigeonhole `|A ∩ B| ≥ 1`!
  have hnand_deg :
      BoolPoly.IsDegLe ((2 * h' - 1) * a + 2 * h')
        (nandGatePoly (ℓ' := ℓ') (k' := k') h' phi theta idxEquiv S_mid j) := by
    unfold nandGatePoly refreshGatePoly
    have hpull_sum : ∀ emb : Fin (n + n + r_n) ↪ Fin ((n + n) + (n + n) + r_n),
        pullbackPoly emb
          (∑ A ∈ (Finset.univ : Finset (Fin ℓ')).powersetCard h',
            ∏ t ∈ A, sampledZPoly phi theta idxEquiv S_mid t j) =
        ∑ A ∈ (Finset.univ : Finset (Fin ℓ')).powersetCard h',
          ∏ t ∈ A, pullbackPoly emb (sampledZPoly phi theta idxEquiv S_mid t j) := by
      intro emb
      apply BoolPoly.eval_injective; ext x; simp
    rw [hpull_sum emb1, hpull_sum emb2, Finset.sum_mul]
    refine BoolPoly.isDegLe_add (BoolPoly.isDegLe_one _) ?_
    refine BoolPoly.isDegLe_finset_sum _ _ fun A hA => ?_
    rw [Finset.mul_sum]
    refine BoolPoly.isDegLe_finset_sum _ _ fun B hB => ?_
    have hA_card : A.card = h' := (Finset.mem_powersetCard.mp hA).2
    have hB_card : B.card = h' := (Finset.mem_powersetCard.mp hB).2
    -- Factor `(∏_{t ∈ A} Z0 t) * (∏_{t ∈ B} Z1 t)` into `A \ B`, `B \ A`, and `A ∩ B`:
    have hpartA : (∏ t ∈ A, Z0 t) = (∏ t ∈ A \ B, Z0 t) * (∏ t ∈ A ∩ B, Z0 t) := by
      calc
        (∏ t ∈ A, Z0 t) = ∏ t ∈ (A \ B) ∪ (A ∩ B), Z0 t := by rw [Finset.sdiff_union_inter]
        _ = (∏ t ∈ A \ B, Z0 t) * (∏ t ∈ A ∩ B, Z0 t) :=
            Finset.prod_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)
    have hpartB : (∏ t ∈ B, Z1 t) = (∏ t ∈ B \ A, Z1 t) * (∏ t ∈ A ∩ B, Z1 t) := by
      calc
        (∏ t ∈ B, Z1 t) = ∏ t ∈ (B \ A) ∪ (B ∩ A), Z1 t := by rw [Finset.sdiff_union_inter]
        _ = (∏ t ∈ B \ A, Z1 t) * (∏ t ∈ B ∩ A, Z1 t) :=
            Finset.prod_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)
        _ = (∏ t ∈ B \ A, Z1 t) * (∏ t ∈ A ∩ B, Z1 t) := by rw [Finset.inter_comm]
    change BoolPoly.IsDegLe _ ((∏ t ∈ A, Z0 t) * (∏ t ∈ B, Z1 t))
    rw [hpartA, hpartB]
    have hregroup :
        ((∏ t ∈ A \ B, Z0 t) * (∏ t ∈ A ∩ B, Z0 t)) *
        ((∏ t ∈ B \ A, Z1 t) * (∏ t ∈ A ∩ B, Z1 t)) =
        (∏ t ∈ A \ B, Z0 t) * (∏ t ∈ B \ A, Z1 t) *
        (∏ t ∈ A ∩ B, (Z0 t * Z1 t)) := by
      rw [Finset.prod_mul_distrib]
      ring
    rw [hregroup]
    have hd_AB : BoolPoly.IsDegLe ((A \ B).card * (a + 1)) (∏ t ∈ A \ B, Z0 t) := by
      have hp := BoolPoly.isDegLe_finset_prod (A \ B) (fun _ => a + 1) Z0
        (fun t _ => (hZ_deg1 t).1)
      simpa using hp
    have hd_BA : BoolPoly.IsDegLe ((B \ A).card * (a + 1)) (∏ t ∈ B \ A, Z1 t) := by
      have hp := BoolPoly.isDegLe_finset_prod (B \ A) (fun _ => a + 1) Z1
        (fun t _ => (hZ_deg1 t).2)
      simpa using hp
    have hd_inter : BoolPoly.IsDegLe ((A ∩ B).card * (a + 2)) (∏ t ∈ A ∩ B, (Z0 t * Z1 t)) := by
      have hp := BoolPoly.isDegLe_finset_prod (A ∩ B) (fun _ => a + 2) (fun t => Z0 t * Z1 t)
        (fun t _ => hZ_shared t)
      simpa using hp
    -- Pigeonhole principle: `(A ∪ B).card ≤ ℓ' = 2 h' - 1` while `A.card + B.card = 2 h'`,
    -- so `1 ≤ (A ∩ B).card`!
    have hunion_le : (A ∪ B).card ≤ ℓ' := by
      calc
        (A ∪ B).card ≤ (Finset.univ : Finset (Fin ℓ')).card := Finset.card_le_univ _
        _ = ℓ' := by simp
    have hsum_ui := Finset.card_union_add_card_inter A B
    have hinter_ge1 : 1 ≤ (A ∩ B).card := by omega
    have hsdiffA : (A \ B).card + (A ∩ B).card = h' := by
      calc
        (A \ B).card + (A ∩ B).card = ((A \ B) ∪ (A ∩ B)).card :=
          (Finset.card_union_of_disjoint
            (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)).symm
        _ = h' := by rw [Finset.sdiff_union_inter, hA_card]
    have hsdiffB : (B \ A).card + (A ∩ B).card = h' := by
      calc
        (B \ A).card + (A ∩ B).card = (B \ A).card + (B ∩ A).card := by rw [Finset.inter_comm]
        _ = ((B \ A) ∪ (B ∩ A)).card :=
          (Finset.card_union_of_disjoint
            (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right)).symm
        _ = h' := by rw [Finset.sdiff_union_inter, hB_card]
    have htot_le :
        (A \ B).card * (a + 1) + (B \ A).card * (a + 1) + (A ∩ B).card * (a + 2) ≤
        (2 * h' - 1) * a + 2 * h' := by
      have hinter_le : (A ∩ B).card ≤ h' := by omega
      have hrew_ab : (A \ B).card = h' - (A ∩ B).card := by omega
      have hrew_ba : (B \ A).card = h' - (A ∩ B).card := by omega
      rw [hrew_ab, hrew_ba]
      zify [hinter_le, hh']
      nlinarith
    exact BoolPoly.isDegLe_mono htot_le
      (BoolPoly.isDegLe_mul (BoolPoly.isDegLe_mul hd_AB hd_BA) hd_inter)
  refine ⟨hnand_deg, ?_, ?_⟩
  · intro h_maj h2h ha_ge
    refine BoolPoly.isDegLe_mono ?_ hnand_deg
    have h1 : (2 * h' - 1) * a ≤ (h_maj - 1) * a := Nat.mul_le_mul_right a (by omega)
    have h2 : 2 * h' ≤ a + 1 := by omega
    have h3 : (h_maj - 1) * a + (a + 1) = h_maj * a + 1 := by
      have hmaj_pos : 1 ≤ h_maj := by omega
      calc
        (h_maj - 1) * a + (a + 1) = ((h_maj - 1) + 1) * a + 1 := by ring
        _ = h_maj * a + 1 := by rw [Nat.sub_add_cancel hmaj_pos]
    omega
  · intro r' hr' hh'_eq hℓ'_eq ct₀ ct₁ ρ
    unfold nandGatePoly
    rw [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_mul,
      eval_pullbackPoly, eval_pullbackPoly,
      packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb]
    unfold refreshGatePoly
    simp_rw [BoolPoly.eval_finset_sum, BoolPoly.eval_finset_prod, eval_sampledZPoly]
    have hluc : ∀ y : Fin ℓ' → F2, elemSym h' y = majBool y := by
      intro y
      have hl := (lem_lucas_maj hr').1
      have hcast_eq : 2 ^ r' - 1 = ℓ' := hℓ'_eq.symm
      subst hh'_eq
      -- Direct evaluation via `elemSym_eq_choose_wt` and `choose_pow_two_mod_two` via `lem_lucas_maj`:
      obtain ⟨y', rfl⟩ : ∃ y' : Fin (2 ^ r' - 1) → F2,
          y = fun t => y' (Fin.cast hcast_eq.symm t) :=
        ⟨fun t => y (Fin.cast hcast_eq t), by ext t; simp⟩
      have helem :
          elemSym (2 ^ (r' - 1)) (fun t : Fin ℓ' => y' (Fin.cast hcast_eq.symm t)) =
          elemSym (2 ^ (r' - 1)) y' := by
        rw [elemSym_eq_choose_wt, elemSym_eq_choose_wt]
        congr 2
        unfold wt
        refine Finset.card_bij (fun t _ => Fin.cast hcast_eq.symm t)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun t' ht' => ⟨Fin.cast hcast_eq t',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ht').2⟩,
            by ext; simp⟩)
      have hmaj :
          majBool (fun t : Fin ℓ' => y' (Fin.cast hcast_eq.symm t)) = majBool y' := by
        unfold majBool
        have hwt_eq : wt (fun t : Fin ℓ' => y' (Fin.cast hcast_eq.symm t)) = wt y' := by
          unfold wt
          refine Finset.card_bij (fun t _ => Fin.cast hcast_eq.symm t)
            (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun t' ht' => ⟨Fin.cast hcast_eq t',
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ht').2⟩,
              by ext; simp⟩)
        rw [hwt_eq, hℓ'_eq]
      rw [helem, hmaj, hl y']
    congr 1
    exact congrArg₂ (· * ·) (hluc _) (hluc _)

/-- Even factor degree calibration `d* = max(8, 2 ⌈(h_maj a + 1) / (2 h_mask)⌉)` (`eq:dstar`). -/
def dStarCalib (h_maj a h_mask : ℕ) : ℕ :=
  max 8 (2 * ((h_maj * a + 1 + (2 * h_mask - 1)) / (2 * h_mask)))

lemma dStarCalib_even (h_maj a h_mask : ℕ) : Even (dStarCalib h_maj a h_mask) := by
  unfold dStarCalib
  by_cases h : 8 ≤ 2 * ((h_maj * a + 1 + (2 * h_mask - 1)) / (2 * h_mask))
  · rw [max_eq_right h]; exact even_two_mul _
  · rw [max_eq_left (le_of_not_ge h)]; exact ⟨4, rfl⟩

lemma dStarCalib_ge_eight (h_maj a h_mask : ℕ) : 8 ≤ dStarCalib h_maj a h_mask :=
  le_max_left 8 _

lemma dStarCalib_mul_ge {h_maj a h_mask : ℕ} (hh : 1 ≤ h_mask) :
    h_maj * a + 1 ≤ h_mask * dStarCalib h_maj a h_mask := by
  unfold dStarCalib
  set q := (h_maj * a + 1 + (2 * h_mask - 1)) / (2 * h_mask)
  have hle_max : 2 * q ≤ max 8 (2 * q) := le_max_right 8 (2 * q)
  have h1 : h_maj * a + 1 ≤ (2 * h_mask) * q := by
    have hdiv := Nat.div_add_mod (h_maj * a + 1 + (2 * h_mask - 1)) (2 * h_mask)
    have hmod := Nat.mod_lt (h_maj * a + 1 + (2 * h_mask - 1)) (by omega : 0 < 2 * h_mask)
    change (2 * h_mask) * q + (h_maj * a + 1 + (2 * h_mask - 1)) % (2 * h_mask) =
      h_maj * a + 1 + (2 * h_mask - 1) at hdiv
    omega
  calc
    h_maj * a + 1 ≤ (2 * h_mask) * q := h1
    _ = h_mask * (2 * q) := by ring
    _ ≤ h_mask * max 8 (2 * q) := Nat.mul_le_mul_left h_mask hle_max

/-! ### Proposition 6.3: Degree Lower Bound Under Uniform Full-Cube Randomness -/

private lemma nat_le_two_pow_sub_one : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (2 : ℝ) ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by norm_num
  | 2, _ => by norm_num
  | k + 3, _ => by
      have ih := nat_le_two_pow_sub_one (k + 2) (by omega)
      have hle : ((k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
      calc
        ((k + 3 : ℕ) : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := hle
        _ ≤ 2 * (2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 : ℝ) ^ (k + 2) := (pow_succ' (2 : ℝ) (k + 1)).symm

/-- **Proposition 6.3** (`prop:maj-deg-lb`, Degree Lower Bound Under Uniform Evaluation Randomness):
Let `n = 2^a`, let `ℓ = 2 h - 1 ≥ 3` (`h ≥ 2`) be odd, and let `w : Fin ℓ → (Fin r_rand → F2) → Fin (2^a)`
be arbitrary (possibly non-linear) index maps. If
`F(u, v, ρ) = Maj_ℓ(y_S(u, v)[w_1(ρ)], ..., y_S(u, v)[w_ℓ(ρ)])`
recovers the encrypted bit `1` with probability strictly greater than `1/2` over `ρ ← Unif(𝔽₂^{r_rand})`
on every ciphertext `ct ∈ 𝒱_δ(S, 1)` for `δ ∈ (0, 1/4)`, then
`a - log₂(1 / δ) - 1 ≤ deg(F)` in `𝔹_{2n + r_rand}`. -/
theorem prop_maj_deg_lb {a h r_rand : ℕ} (hh : 2 ≤ h)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 4)
    (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (w : Fin (2 * h - 1) → (Fin r_rand → F2) → Fin (2 ^ a))
    (hcorr : ∀ ct : Ct (2 ^ a) (2 ^ a), ValidCt δ S 1 ct →
      (1 / 2 : ℝ) <
        (FinDist.unifType (Fin r_rand → F2)).prob
          (fun ρ => majBool (fun t : Fin (2 * h - 1) => ctPhase S ct (w t ρ)) = 1)) :
    let F : BoolPoly (2 ^ a + 2 ^ a + r_rand) :=
      BoolPoly.ofEval (fun x =>
        let p := unpackRefVars x
        majBool (fun t : Fin (2 * h - 1) => ctPhase S p.1 (w t p.2)))
    (a : ℝ) - Real.logb 2 (1 / δ) - 1 ≤ (F.algDeg : ℝ) := by
  classical
  let n := 2 ^ a
  let ℓ := 2 * h - 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have : 0 < ℓ := by omega
    exact_mod_cast this
  let F : BoolPoly (n + n + r_rand) :=
    BoolPoly.ofEval (fun x =>
      let p := unpackRefVars x
      majBool (fun t : Fin ℓ => ctPhase S p.1 (w t p.2)))
  dsimp only
  -- Step 1: Marginal sampling probabilities `μ i = (1 / ℓ) ∑_t Pr_ρ[w_t(ρ) = i]` sum to `1`:
  let μ (i : Fin n) : ℝ :=
    (1 / (ℓ : ℝ)) * ∑ t : Fin ℓ, (FinDist.unifType (Fin r_rand → F2)).prob (fun ρ => w t ρ = i)
  have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i => by
    dsimp [μ]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
    unfold FinDist.prob
    exact FinDist.expect_nonneg _ fun _ => by split_ifs <;> norm_num
  have hμ_sum : (∑ i : Fin n, μ i) = 1 := by
    dsimp [μ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have ht_one : ∀ t : Fin ℓ,
        (∑ i : Fin n, (FinDist.unifType (Fin r_rand → F2)).prob (fun ρ => w t ρ = i)) = 1 := by
      intro t
      have hpmf : ∀ i : Fin n,
          (FinDist.unifType (Fin r_rand → F2)).prob (fun ρ => w t ρ = i) =
          ((FinDist.unifType (Fin r_rand → F2)).map (w t)).pmf i := fun i => by
        rw [← FinDist.prob_eq_pmf, FinDist.prob_map]
      simp_rw [hpmf]
      exact ((FinDist.unifType (Fin r_rand → F2)).map (w t)).sum_fintype
    simp_rw [ht_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      one_div_mul_cancel (ne_of_gt hℓ_pos)]
  -- Step 2: Markov bound on `B_high = {i : μ_i > 2 / (δ n)}`: `|B_high| ≤ (δ / 2) n ≤ δ n`!
  let B_high : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 2 / (δ * (n : ℝ)) < μ i)
  have hB_card : (B_high.card : ℝ) ≤ δ * (n : ℝ) := by
    have hmul : (B_high.card : ℝ) * (2 / (δ * (n : ℝ))) ≤ 1 := by
      calc
        (B_high.card : ℝ) * (2 / (δ * (n : ℝ)))
          = ∑ _i ∈ B_high, (2 / (δ * (n : ℝ))) := by simp
        _ ≤ ∑ i ∈ B_high, μ i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
        _ ≤ ∑ i : Fin n, μ i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hμ_nonneg i)
        _ = 1 := hμ_sum
    have hdn_pos : 0 < δ * (n : ℝ) := mul_pos hδ0 hn_pos
    have hhalf : (B_high.card : ℝ) ≤ (δ * (n : ℝ)) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hmul hdn_pos.le
      have h2 : (2 / (δ * (n : ℝ))) * (δ * (n : ℝ)) = 2 := div_mul_cancel₀ 2 (ne_of_gt hdn_pos)
      have h3 : (B_high.card : ℝ) * 2 ≤ δ * (n : ℝ) := by
        calc
          (B_high.card : ℝ) * 2 = (B_high.card : ℝ) * ((2 / (δ * (n : ℝ))) * (δ * (n : ℝ))) := by
            rw [h2]
          _ = ((B_high.card : ℝ) * (2 / (δ * (n : ℝ)))) * (δ * (n : ℝ)) := by ring
          _ ≤ 1 * (δ * (n : ℝ)) := h1
          _ = δ * (n : ℝ) := one_mul _
      linarith
    linarith
  -- Step 3: Valid ciphertext `ctStar = (0, indVec (univ \ B_high)) ∈ 𝒱_δ(S, 1)`
  let GoodCoords : Finset (Fin n) := Finset.univ \ B_high
  let ctStar : Ct n n := (0, indVec GoodCoords)
  have hvalid_star : ValidCt δ S 1 ctStar := by
    unfold ValidCt
    have herr_eq : ctError S 1 ctStar = indVec B_high := by
      ext i
      unfold ctError ctPhase
      dsimp [ctStar, GoodCoords, indVec]
      rw [Matrix.mulVec_zero, Pi.zero_apply, add_zero]
      by_cases hi : i ∈ B_high
      · have hnot : i ∉ Finset.univ \ B_high := fun h => (Finset.mem_sdiff.mp h).2 hi
        rw [if_neg hnot, if_pos hi]; decide
      · have hmem : i ∈ Finset.univ \ B_high := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        rw [if_pos hmem, if_neg hi]; decide
    rw [herr_eq]
    have hwt_ind : wt (indVec B_high) = B_high.card := by
      unfold wt indVec
      have hfilt : Finset.univ.filter (fun i : Fin n => (if i ∈ B_high then (1 : F2) else 0) ≠ 0) =
          B_high := by
        ext i; by_cases hi : i ∈ B_high <;> simp [hi]
      rw [hfilt]
    rw [hwt_ind]
    exact hB_card
  -- Step 4: Minimal non-empty subset `S_star ⊆ GoodCoords` with `g_poly S_star ≠ 0`
  let g_poly (T : Finset (Fin n)) : BoolPoly r_rand :=
    BoolPoly.ofEval (fun ρ => F.eval (packRefVars (0, indVec T) ρ))
  have hg_eval : ∀ (T : Finset (Fin n)) (ρ : Fin r_rand → F2),
      (g_poly T).eval ρ = majBool (fun t : Fin ℓ => indVec T (w t ρ)) := by
    intro T ρ
    dsimp [g_poly, F]
    rw [congrFun (BoolPoly.eval_ofEval _) ρ, congrFun (BoolPoly.eval_ofEval _) _,
      unpackRefVars_packRefVars]
    congr 1; ext t
    unfold ctPhase
    simp
  have hg_empty : g_poly ∅ = 0 := by
    apply BoolPoly.eval_injective; ext ρ
    rw [hg_eval, BoolPoly.eval_zero]
    have h0 : (fun t : Fin ℓ => indVec (∅ : Finset (Fin n)) (w t ρ)) = 0 := by
      ext t; simp [indVec]
    rw [h0]
    simp [majBool, wt]
  have hg_good_ne : g_poly GoodCoords ≠ 0 := by
    intro h0
    have hgt := hcorr ctStar hvalid_star
    have hp0 : (FinDist.unifType (Fin r_rand → F2)).prob
        (fun ρ => majBool (fun t : Fin ℓ => ctPhase S ctStar (w t ρ)) = 1) = 0 := by
      refine (FinDist.expect_congr _ fun ρ _ => ?_).trans (FinDist.expect_const _ 0)
      have hphase_eq : (fun t : Fin ℓ => ctPhase S ctStar (w t ρ)) =
          (fun t : Fin ℓ => indVec GoodCoords (w t ρ)) := by
        ext t; unfold ctPhase; simp [ctStar]
      have hmaj0 : majBool (fun t : Fin ℓ => ctPhase S ctStar (w t ρ)) = 0 := by
        rw [hphase_eq, ← hg_eval, h0, BoolPoly.eval_zero]
      split_ifs with h1
      · dsimp only at h1
        rw [hmaj0] at h1
        exact (f2_one_ne_zero h1.symm).elim
      · rfl
    change (1 / 2 : ℝ) <
      (FinDist.unifType (Fin r_rand → F2)).prob
        (fun ρ => majBool (fun t : Fin ℓ => ctPhase S ctStar (w t ρ)) = 1) at hgt
    linarith
  let NonZeroSubs := GoodCoords.powerset.filter (fun T => g_poly T ≠ 0)
  have hNZ_nonempty : NonZeroSubs.Nonempty :=
    ⟨GoodCoords, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hg_good_ne⟩⟩
  obtain ⟨S_star, hS_mem, hS_min⟩ := Finset.exists_min_image NonZeroSubs Finset.card hNZ_nonempty
  have hS_sub_good : S_star ⊆ GoodCoords :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hgS_ne : g_poly S_star ≠ 0 := (Finset.mem_filter.mp hS_mem).2
  have hS_ne_empty : S_star ≠ ∅ := fun h => hgS_ne (h ▸ hg_empty)
  have hS_pos : 1 ≤ S_star.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hS_ne_empty)
  have hproper_zero : ∀ T ∈ S_star.powerset, T ≠ S_star → g_poly T = 0 := by
    intro T hT hne
    have hT_sub : T ⊆ S_star := Finset.mem_powerset.mp hT
    have hT_lt : T.card < S_star.card := Finset.card_lt_card (lt_of_le_of_ne hT_sub hne)
    by_contra hne0
    have hT_mem : T ∈ NonZeroSubs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hT_sub.trans hS_sub_good), hne0⟩
    exact Nat.not_le_of_gt hT_lt (hS_min T hT_mem)
  -- Step 5: `S_star.card + (g_poly S_star).algDeg ≤ F.algDeg` via Möbius inversion!
  have hdeg_ge : S_star.card + (g_poly S_star).algDeg ≤ F.algDeg := by
    -- Pick a monomial `R_star` of degree `(g_poly S_star).algDeg` with `(g_poly S_star).coeff R_star ≠ 0`:
    have hex_R : ∃ R_star : Finset (Fin r_rand),
        R_star.card = (g_poly S_star).algDeg ∧ (g_poly S_star).coeff R_star ≠ 0 := by
      by_cases hd0 : (g_poly S_star).algDeg = 0
      · refine ⟨∅, hd0.symm, ?_⟩
        intro hc0
        apply hgS_ne
        ext I
        by_cases hI0 : I = ∅
        · subst hI0; exact hc0
        · have hposI : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hI0)
          have hdeg0 : BoolPoly.IsDegLe 0 (g_poly S_star) :=
            BoolPoly.algDeg_le_iff.mp hd0.le
          exact hdeg0 I hposI
      · have hpos_d : 0 < (g_poly S_star).algDeg := Nat.pos_of_ne_zero hd0
        have hnot_le : ¬ BoolPoly.IsDegLe ((g_poly S_star).algDeg - 1) (g_poly S_star) := by
          intro hle
          have := BoolPoly.algDeg_le_iff.mpr hle
          omega
        unfold BoolPoly.IsDegLe at hnot_le
        push Not at hnot_le
        obtain ⟨R_star, hgt, hne0⟩ := hnot_le
        have hle_R : R_star.card ≤ (g_poly S_star).algDeg :=
          BoolPoly.le_algDeg_of_coeff_ne_zero hne0
        exact ⟨R_star, by omega, hne0⟩
    obtain ⟨R_star, hR_card, hR_ne0⟩ := hex_R
    let embV : Fin n ↪ Fin (n + n + r_rand) :=
      ⟨fun i => Fin.castAdd r_rand (Fin.natAdd n i),
       fun _ _ h => fin_natAdd_inj (Fin.castAdd_inj.mp h)⟩
    let embR : Fin r_rand ↪ Fin (n + n + r_rand) :=
      ⟨Fin.natAdd (n + n), fun _ _ h => fin_natAdd_inj h⟩
    have hembV_val : ∀ i : Fin n, (embV i).1 = n + i.1 := fun _ => rfl
    have hembR_val : ∀ r : Fin r_rand, (embR r).1 = n + n + r.1 := fun _ => rfl
    have hn_nat_pos : 0 < n := Nat.pow_pos (by decide)
    have hdisj_VR : Disjoint (S_star.map embV) (R_star.map embR) := by
      rw [Finset.disjoint_left]
      intro x hxV hxR
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxV
      obtain ⟨r, _, hEq⟩ := Finset.mem_map.mp hxR
      have hval := congrArg Fin.val hEq
      rw [hembR_val, hembV_val] at hval
      have := i.2
      omega
    let M_full := (S_star.map embV) ∪ (R_star.map embR)
    have hM_card : M_full.card = S_star.card + (g_poly S_star).algDeg := by
      dsimp [M_full]
      rw [Finset.card_union_of_disjoint hdisj_VR, Finset.card_map, Finset.card_map, hR_card]
    -- Show `F.coeff M_full = (g_poly S_star).coeff R_star ≠ 0`!
    have hF_coeff : F.coeff M_full = (g_poly S_star).coeff R_star := by
      have hm := congrArg (fun P => P.coeff M_full) (BoolPoly.ofEval_eval F)
      dsimp [BoolPoly.ofEval] at hm
      rw [← hm]
      -- Bijection `(T, R) ∈ S_star.powerset ×ˢ R_star.powerset ≃ J ∈ M_full.powerset`:
      have hbij :
          (∑ J ∈ M_full.powerset, F.eval (indVec J)) =
          ∑ p ∈ S_star.powerset ×ˢ R_star.powerset,
            F.eval (packRefVars (0, indVec p.1) (indVec p.2)) := by
        symm
        refine Finset.sum_bij
          (fun p _ => (p.1.map embV) ∪ (p.2.map embR))
          (fun p hp => by
            obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact Finset.mem_powerset.mpr
              (Finset.union_subset_union
                (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h1))
                (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h2))))
          (fun p₁ hp₁ p₂ hp₂ hEq => by
            obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁
            obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
            have hd1 : Disjoint (p₁.1.map embV) (p₁.2.map embR) :=
              Disjoint.mono
                (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h1a))
                (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h1b)) hdisj_VR
            have hd2 : Disjoint (p₂.1.map embV) (p₂.2.map embR) :=
              Disjoint.mono
                (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h2a))
                (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h2b)) hdisj_VR
            have hV_eq : p₁.1.map embV = p₂.1.map embV := by
              have hi := congrArg (fun X => X ∩ S_star.map embV) hEq
              have hl : ((p₁.1.map embV) ∪ (p₁.2.map embR)) ∩ (S_star.map embV) = p₁.1.map embV := by
                rw [Finset.union_inter_distrib_right,
                  Finset.inter_eq_left.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h1a)),
                  Finset.disjoint_iff_inter_eq_empty.mp
                    (Disjoint.mono_left (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h1b))
                      hdisj_VR.symm),
                  Finset.union_empty]
              have hr : ((p₂.1.map embV) ∪ (p₂.2.map embR)) ∩ (S_star.map embV) = p₂.1.map embV := by
                rw [Finset.union_inter_distrib_right,
                  Finset.inter_eq_left.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h2a)),
                  Finset.disjoint_iff_inter_eq_empty.mp
                    (Disjoint.mono_left (Finset.map_subset_map.mpr (Finset.mem_powerset.mp h2b))
                      hdisj_VR.symm),
                  Finset.union_empty]
              rwa [hl, hr] at hi
            have hR_eq : p₁.2.map embR = p₂.2.map embR := by
              have hs1 := Finset.union_sdiff_cancel_left hd1
              have hs2 := Finset.union_sdiff_cancel_left hd2
              rw [← hs1, ← hs2, hEq, hV_eq]
            exact Prod.ext (Finset.map_injective embV hV_eq) (Finset.map_injective embR hR_eq))
          (fun J hJ => by
            have hJ_sub : J ⊆ M_full := Finset.mem_powerset.mp hJ
            let TJ := Finset.univ.filter (fun i : Fin n => embV i ∈ J)
            let RJ := Finset.univ.filter (fun r : Fin r_rand => embR r ∈ J)
            have hTJ_sub : TJ ⊆ S_star := by
              intro i hi
              have hmem := hJ_sub (Finset.mem_filter.mp hi).2
              rcases Finset.mem_union.mp hmem with hV | hR
              · obtain ⟨i', hi', hEq⟩ := Finset.mem_map.mp hV
                exact (embV.injective hEq) ▸ hi'
              · exfalso
                obtain ⟨r, _, hEq⟩ := Finset.mem_map.mp hR
                have hval := congrArg Fin.val hEq
                rw [hembR_val, hembV_val] at hval
                have := i.2
                omega
            have hRJ_sub : RJ ⊆ R_star := by
              intro r hr
              have hmem := hJ_sub (Finset.mem_filter.mp hr).2
              rcases Finset.mem_union.mp hmem with hV | hR
              · exfalso
                obtain ⟨i, _, hEq⟩ := Finset.mem_map.mp hV
                have hval := congrArg Fin.val hEq
                rw [hembV_val, hembR_val] at hval
                have := i.2
                omega
              · obtain ⟨r', hr', hEq⟩ := Finset.mem_map.mp hR
                exact (embR.injective hEq) ▸ hr'
            refine ⟨(TJ, RJ),
              Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hTJ_sub, Finset.mem_powerset.mpr hRJ_sub⟩,
              ?_⟩
            ext x
            simp only [Finset.mem_union, Finset.mem_map, TJ, RJ, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩) <;> assumption
            · intro hx
              rcases Finset.mem_union.mp (hJ_sub hx) with hV | hR
              · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hV
                exact Or.inl ⟨i, hx, rfl⟩
              · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hR
                exact Or.inr ⟨r, hx, rfl⟩)
          (fun p _ => by
            congr 1
            ext k
            refine Fin.addCases (fun k₁ => ?_) (fun r => ?_) k
            · simp only [packRefVars, Fin.append_left]
              refine Fin.addCases (fun u_i => ?_) (fun v_i => ?_) k₁
              · simp only [Fin.append_left, Pi.zero_apply, indVec]
                symm
                refine if_neg ?_
                simp only [Finset.mem_union, Finset.mem_map, not_or]
                refine ⟨?_, ?_⟩
                · rintro ⟨i, _, hEq⟩
                  have hval : n + i.1 = u_i.1 := by
                    have := congrArg Fin.val hEq
                    rwa [hembV_val] at this
                  have := u_i.2; omega
                · rintro ⟨r, _, hEq⟩
                  have hval : n + n + r.1 = u_i.1 := by
                    have := congrArg Fin.val hEq
                    rwa [hembR_val] at this
                  have := u_i.2; omega
              · simp only [Fin.append_right, indVec]
                symm
                refine ite_congr_iff_c ?_
                simp only [Finset.mem_union, Finset.mem_map]
                constructor
                · rintro (⟨i, hi, hEq⟩ | ⟨r, _, hEq⟩)
                  · exact (embV.injective hEq) ▸ hi
                  · exfalso
                    have hval : n + n + r.1 = n + v_i.1 := by
                      have := congrArg Fin.val hEq
                      rwa [hembR_val] at this
                    have := v_i.2; omega
                · intro hv; exact Or.inl ⟨v_i, hv, rfl⟩
            · simp only [packRefVars, Fin.append_right, indVec]
              symm
              refine ite_congr_iff_c ?_
              simp only [Finset.mem_union, Finset.mem_map]
              constructor
              · rintro (⟨i, _, hEq⟩ | ⟨r', hr', hEq⟩)
                · exfalso
                  have hval : n + i.1 = n + n + r.1 := by
                    have := congrArg Fin.val hEq
                    rwa [hembV_val] at this
                  have := i.2; omega
                · exact (embR.injective hEq) ▸ hr'
              · intro hr; exact Or.inr ⟨r, hr, rfl⟩)
      rw [hbij, Finset.sum_product]
      have hT_coeff : ∀ T ∈ S_star.powerset,
          (∑ R ∈ R_star.powerset, F.eval (packRefVars (0, indVec T) (indVec R))) =
          (g_poly T).coeff R_star := by
        intro T _
        dsimp [g_poly, BoolPoly.ofEval]
      rw [Finset.sum_congr rfl hT_coeff, Finset.sum_eq_single S_star]
      · intro T hT hne
        rw [hproper_zero T hT hne]; rfl
      · intro hnot
        exact (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl _))).elim
    rw [← hM_card]
    exact BoolPoly.le_algDeg_of_coeff_ne_zero (by rw [hF_coeff]; exact hR_ne0)
  -- Step 6: Combine Plotkin lower bound `2^{-deg_ρ(g_{S*})} ≤ Pr[g_{S*} = 1]` with Markov upper bound
  -- `Pr[g_{S*} = 1] ≤ 4 |S*| / (δ 2^a)`!
  have hplotkin :
      (((2 : ℝ) ^ (g_poly S_star).algDeg)⁻¹) ≤
        (FinDist.unifType (Fin r_rand → F2)).prob (fun ρ => (g_poly S_star).eval ρ = 1) := by
    have hrm := rm_prob_eval_eq_one_ge (BoolPoly.algDeg_le_iff.mp le_rfl) hgS_ne
    simpa [one_div, inv_pow] using hrm
  have hmarkov_maj :
      (FinDist.unifType (Fin r_rand → F2)).prob (fun ρ => (g_poly S_star).eval ρ = 1) ≤
      (4 * (S_star.card : ℝ)) / (δ * (n : ℝ)) := by
    have hpt_maj : ∀ ρ : Fin r_rand → F2,
        (h : ℝ) * (@ite ℝ ((g_poly S_star).eval ρ = 1) (Classical.propDecidable _) 1 0) ≤
        ∑ t : Fin ℓ, ∑ i ∈ S_star,
          @ite ℝ (w t ρ = i) (Classical.propDecidable _) 1 0 := by
      intro ρ
      by_cases hev : (g_poly S_star).eval ρ = 1
      · rw [@if_pos _ _ hev, mul_one]
        rw [hg_eval] at hev
        unfold majBool at hev
        have hgt : ℓ < 2 * wt (fun t : Fin ℓ => indVec S_star (w t ρ)) := by
          by_contra hng; rw [if_neg hng] at hev; exact f2_one_ne_zero hev.symm
        have hwt_ge_h : h ≤ wt (fun t : Fin ℓ => indVec S_star (w t ρ)) := by omega
        have hsum_wt :
            (wt (fun t : Fin ℓ => indVec S_star (w t ρ)) : ℝ) =
            ∑ t : Fin ℓ, ∑ i ∈ S_star,
              @ite ℝ (w t ρ = i) (Classical.propDecidable _) 1 0 := by
          unfold wt
          rw [← Finset.sum_boole]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hmem : w t ρ ∈ S_star
          · have hne : indVec S_star (w t ρ) ≠ 0 := by
              simp [indVec, hmem]
            rw [if_pos hne, Finset.sum_eq_single (w t ρ)]
            · split_ifs with hEq
              · rfl
              · exact (hEq rfl).elim
            · intro i _ hne_i
              split_ifs with hEq
              · exact (hne_i hEq.symm).elim
              · rfl
            · intro hnot; exact (hnot hmem).elim
          · have heq0 : indVec S_star (w t ρ) = 0 := by simp [indVec, hmem]
            rw [if_neg (not_not.mpr heq0)]
            symm
            refine Finset.sum_eq_zero fun i hi => ?_
            split_ifs with hEq
            · exact (hmem (hEq ▸ hi)).elim
            · rfl
        rw [← hsum_wt]
        exact_mod_cast hwt_ge_h
      · rw [@if_neg _ _ hev, mul_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> norm_num
    let dRho := FinDist.unifType (Fin r_rand → F2)
    have hexp_le := FinDist.expect_mono dRho hpt_maj
    rw [FinDist.expect_smul] at hexp_le
    have hexp_rhs :
        dRho.expect (fun ρ => ∑ t : Fin ℓ, ∑ i ∈ S_star,
          @ite ℝ (w t ρ = i) (Classical.propDecidable _) 1 0) =
        (ℓ : ℝ) * ∑ i ∈ S_star, μ i := by
      have h1 : ∀ (T_set : Finset (Fin ℓ)),
          dRho.expect (fun ρ => ∑ t ∈ T_set, ∑ i ∈ S_star,
            @ite ℝ (w t ρ = i) (Classical.propDecidable _) 1 0) =
          ∑ t ∈ T_set, dRho.expect (fun ρ => ∑ i ∈ S_star,
            @ite ℝ (w t ρ = i) (Classical.propDecidable _) 1 0) := by
        intro T_set
        induction T_set using Finset.induction_on with
        | empty => simp [FinDist.expect_const]
        | @insert t₀ T_set hnot ih =>
            simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]
      have h2 : ∀ (t : Fin ℓ) (I_set : Finset (Fin n)),
          dRho.expect (fun ρ => ∑ i ∈ I_set,
            @ite ℝ (w t ρ = i) (Classical.propDecidable _) 1 0) =
          ∑ i ∈ I_set, dRho.prob (fun ρ => w t ρ = i) := by
        intro t I_set
        induction I_set using Finset.induction_on with
        | empty => simp [FinDist.expect_const]
        | @insert i₀ I_set hnot ih =>
            simp_rw [Finset.sum_insert hnot]; rw [FinDist.expect_add, ih]; rfl
      rw [h1 Finset.univ]
      simp_rw [h2]
      rw [Finset.sum_comm]
      dsimp [μ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hℓ_pos), one_mul]
    rw [hexp_rhs] at hexp_le
    -- Every `i ∈ S_star ⊆ GoodCoords = univ \ B_high` has `μ i ≤ 2 / (δ n)`!
    have hμ_le : ∀ i ∈ S_star, μ i ≤ 2 / (δ * (n : ℝ)) := by
      intro i hi
      have hnot_B : i ∉ B_high := (Finset.mem_sdiff.mp (hS_sub_good hi)).2
      by_contra hgt
      push Not at hgt
      exact hnot_B (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
    have hsum_μ_le : (∑ i ∈ S_star, μ i) ≤ (S_star.card : ℝ) * (2 / (δ * (n : ℝ))) := by
      calc
        (∑ i ∈ S_star, μ i) ≤ ∑ _i ∈ S_star, (2 / (δ * (n : ℝ))) := Finset.sum_le_sum hμ_le
        _ = (S_star.card : ℝ) * (2 / (δ * (n : ℝ))) := by simp
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hℓ_lt_2h : (ℓ : ℝ) ≤ 2 * (h : ℝ) := by
      have : ℓ ≤ 2 * h := by omega
      exact_mod_cast this
    have hprob_eq : dRho.prob (fun ρ => (g_poly S_star).eval ρ = 1) =
        dRho.expect (fun ρ => @ite ℝ ((g_poly S_star).eval ρ = 1) (Classical.propDecidable _) 1 0) :=
      rfl
    rw [hprob_eq]
    have hcomb :
        (h : ℝ) * dRho.expect (fun ρ =>
          @ite ℝ ((g_poly S_star).eval ρ = 1) (Classical.propDecidable _) 1 0) ≤
        (2 * (h : ℝ)) * ((S_star.card : ℝ) * (2 / (δ * (n : ℝ)))) := by
      calc
        (h : ℝ) * dRho.expect _ ≤ (ℓ : ℝ) * ∑ i ∈ S_star, μ i := hexp_le
        _ ≤ (ℓ : ℝ) * ((S_star.card : ℝ) * (2 / (δ * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum_μ_le hℓ_pos.le
        _ ≤ (2 * (h : ℝ)) * ((S_star.card : ℝ) * (2 / (δ * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_right hℓ_lt_2h (by positivity)
    have hdiv :
        dRho.expect (fun ρ =>
          @ite ℝ ((g_poly S_star).eval ρ = 1) (Classical.propDecidable _) 1 0) ≤
        (4 * (S_star.card : ℝ)) / (δ * (n : ℝ)) := by
      have hrew :
          (2 * (h : ℝ)) * ((S_star.card : ℝ) * (2 / (δ * (n : ℝ)))) =
          (h : ℝ) * ((4 * (S_star.card : ℝ)) / (δ * (n : ℝ))) := by ring
      rw [hrew] at hcomb
      exact le_of_mul_le_mul_left hcomb hh_pos
    exact hdiv
  -- Finish: `2^{-F.algDeg} ≤ 2^{-(|S*| + deg_ρ)} ≤ 2^{-|S*|} * (4 |S*| / (δ 2^a)) ≤ 2 / (δ 2^a)`!
  have hk_pow := nat_le_two_pow_sub_one S_star.card hS_pos
  have hpow_F :
      (δ * ((2 : ℝ) ^ a)) / 2 ≤ (2 : ℝ) ^ F.algDeg := by
    have h1 : (((2 : ℝ) ^ (g_poly S_star).algDeg)⁻¹) ≤
        (4 * (S_star.card : ℝ)) / (δ * ((2 : ℝ) ^ a)) := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ a := by dsimp [n]; push_cast; rfl
      rw [← hn_eq]
      exact hplotkin.trans hmarkov_maj
    have hdn_pos : 0 < δ * ((2 : ℝ) ^ a) := by positivity
    have h2 : δ * ((2 : ℝ) ^ a) ≤
        4 * (S_star.card : ℝ) * ((2 : ℝ) ^ (g_poly S_star).algDeg) := by
      have hm1 := mul_le_mul_of_nonneg_right h1 (hdn_pos.le)
      rw [div_mul_cancel₀ _ (ne_of_gt hdn_pos)] at hm1
      have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (g_poly S_star).algDeg)
      have hinv_cancel :
          (((2 : ℝ) ^ (g_poly S_star).algDeg)⁻¹) * (δ * ((2 : ℝ) ^ a)) *
            ((2 : ℝ) ^ (g_poly S_star).algDeg) =
          δ * ((2 : ℝ) ^ a) := by
        rw [mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
      rwa [hinv_cancel] at hm2
    have h4S : 4 * (S_star.card : ℝ) ≤ 2 * ((2 : ℝ) ^ S_star.card) := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hS_pos
      rw [hk'] at hk_pow ⊢
      simp only [Nat.add_sub_cancel] at hk_pow
      calc
        4 * ((k' + 1 : ℕ) : ℝ) ≤ 4 * ((2 : ℝ) ^ k') :=
          mul_le_mul_of_nonneg_left hk_pow (by norm_num)
        _ = 2 * ((2 : ℝ) ^ (k' + 1)) := by rw [pow_succ']; ring
    have h3 : δ * ((2 : ℝ) ^ a) ≤
        2 * ((2 : ℝ) ^ (S_star.card + (g_poly S_star).algDeg)) := by
      calc
        δ * ((2 : ℝ) ^ a)
          ≤ (4 * (S_star.card : ℝ)) * ((2 : ℝ) ^ (g_poly S_star).algDeg) := h2
        _ ≤ (2 * ((2 : ℝ) ^ S_star.card)) * ((2 : ℝ) ^ (g_poly S_star).algDeg) :=
            mul_le_mul_of_nonneg_right h4S (by positivity)
        _ = 2 * ((2 : ℝ) ^ (S_star.card + (g_poly S_star).algDeg)) := by
            rw [pow_add]; ring
    have hmono_pow :
        (2 : ℝ) ^ (S_star.card + (g_poly S_star).algDeg) ≤ (2 : ℝ) ^ F.algDeg :=
      pow_le_pow_right₀ (by norm_num) hdeg_ge
    linarith
  -- Take `Real.logb 2` of `(δ * 2^a) / 2 ≤ 2^{F.algDeg}`:
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_F
  have hlog_rhs : Real.logb 2 ((2 : ℝ) ^ F.algDeg) = (F.algDeg : ℝ) := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_lhs :
      Real.logb 2 ((δ * ((2 : ℝ) ^ a)) / 2) = (a : ℝ) - Real.logb 2 (1 / δ) - 1 := by
    rw [Real.logb_div (by positivity) (by norm_num),
      Real.logb_mul (ne_of_gt hδ0) (by positivity),
      ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num),
      one_div, Real.logb_inv]
    ring
  change (a : ℝ) - Real.logb 2 (1 / δ) - 1 ≤ (F.algDeg : ℝ)
  linarith

/-! ### Proposition 6.4: Two-Block One-Hot Index Encoding -/

/-- Two-block dimension factors `n₁ = 2^{⌈a/2⌉}` and `n₂ = 2^{⌊a/2⌋}` (`Proposition 6.4`). -/
def twoBlockN1 (a : ℕ) : ℕ := 2 ^ ((a + 1) / 2)
def twoBlockN2 (a : ℕ) : ℕ := 2 ^ (a / 2)

lemma twoBlock_mul_eq (a : ℕ) : twoBlockN1 a * twoBlockN2 a = 2 ^ a := by
  unfold twoBlockN1 twoBlockN2
  rw [← pow_add]
  congr 1
  omega

/-- Equivalence `Fin (2^a) ≃ Fin (twoBlockN1 a) × Fin (twoBlockN2 a)`. -/
def twoBlockIdxEquiv (a : ℕ) : Fin (2 ^ a) ≃ Fin (twoBlockN1 a) × Fin (twoBlockN2 a) :=
  (finCongr (twoBlock_mul_eq a).symm).trans finProdFinEquiv.symm

/-- Number of randomness variables `r_{op, 2blk} = ℓ_op * 2^a * (n₁ + n₂)` (`Proposition 6.4`). -/
abbrev twoBlockRandLen (ℓ_op a : ℕ) : ℕ :=
  (ℓ_op * 2 ^ a) * (twoBlockN1 a + twoBlockN2 a)

/-- Encode a coordinate choice `sel : Fin ℓ_op × Fin (2^a) → Fin (2^a)` as pairs of one-hot vectors
`(indVec {i₁}, indVec {i₂}) ∈ 𝔽₂^{n₁ + n₂}` across all `(t, j)` (`Proposition 6.4`). -/
def encodeTwoBlockOneHot {ℓ_op a : ℕ}
    (sel : Fin ℓ_op × Fin (2 ^ a) → Fin (2 ^ a)) :
    Fin (twoBlockRandLen ℓ_op a) → F2 :=
  fun k =>
    let pq := (finProdFinEquiv.symm k)
    let tj := (finProdFinEquiv.symm pq.1)
    let i12 := twoBlockIdxEquiv a (sel tj)
    Fin.append (indVec ({i12.1} : Finset (Fin (twoBlockN1 a))))
               (indVec ({i12.2} : Finset (Fin (twoBlockN2 a)))) pq.2

lemma encodeTwoBlockOneHot_injective (ℓ_op a : ℕ) :
    Function.Injective (@encodeTwoBlockOneHot ℓ_op a) := by
  intro sel₁ sel₂ hEq
  funext tj
  apply (twoBlockIdxEquiv a).injective
  refine Prod.ext ?_ ?_
  · by_contra hne1
    let i₁ := (twoBlockIdxEquiv a (sel₁ tj)).1
    let k := finProdFinEquiv (finProdFinEquiv tj, Fin.castAdd (twoBlockN2 a) i₁)
    have hk := congrFun hEq k
    dsimp [encodeTwoBlockOneHot, k, i₁] at hk
    simp only [Equiv.symm_apply_apply, Fin.append_left, indVec, Finset.mem_singleton] at hk
    rw [if_neg hne1] at hk
    exact f2_one_ne_zero hk
  · by_contra hne2
    let i₂ := (twoBlockIdxEquiv a (sel₁ tj)).2
    let k := finProdFinEquiv (finProdFinEquiv tj, Fin.natAdd (twoBlockN1 a) i₂)
    have hk := congrFun hEq k
    dsimp [encodeTwoBlockOneHot, k, i₂] at hk
    simp only [Equiv.symm_apply_apply, Fin.append_right, indVec, Finset.mem_singleton] at hk
    rw [if_neg hne2] at hk
    exact f2_one_ne_zero hk

/-- Uniform distribution over the two-block one-hot domain `ℛ_{op, 2blk} ⊆ 𝔽₂^{r_{op, 2blk}}`. -/
def twoBlockRandDist (ℓ_op a : ℕ) : FinDist (Fin (twoBlockRandLen ℓ_op a) → F2) :=
  (FinDist.unifType (Fin ℓ_op × Fin (2 ^ a) → Fin (2 ^ a))).map encodeTwoBlockOneHot

/-- Degree-2 two-block indicator `r^{(1)}_{t, j, i₁} · r^{(2)}_{t, j, i₂}` in `𝔹_{r_{op, 2blk}}`. -/
def twoBlockIndPoly (ℓ_op a : ℕ) (t : Fin ℓ_op) (j i : Fin (2 ^ a)) :
    BoolPoly (twoBlockRandLen ℓ_op a) :=
  let i12 := twoBlockIdxEquiv a i
  let row := finProdFinEquiv (t, j)
  let c1 : Fin (twoBlockRandLen ℓ_op a) := finProdFinEquiv (row, Fin.castAdd (twoBlockN2 a) i12.1)
  let c2 : Fin (twoBlockRandLen ℓ_op a) := finProdFinEquiv (row, Fin.natAdd (twoBlockN1 a) i12.2)
  BoolPoly.var c1 * BoolPoly.var c2

lemma isDegLe_two_twoBlockIndPoly (ℓ_op a : ℕ) (t : Fin ℓ_op) (j i : Fin (2 ^ a)) :
    BoolPoly.IsDegLe 2 (twoBlockIndPoly ℓ_op a t j i) :=
  BoolPoly.isDegLe_mul (BoolPoly.isDegLe_var _) (BoolPoly.isDegLe_var _)

lemma algDeg_twoBlockIndPoly (ℓ_op a : ℕ) (t : Fin ℓ_op) (j i : Fin (2 ^ a)) :
    BoolPoly.algDeg (twoBlockIndPoly ℓ_op a t j i) = 2 := by
  let i12 := twoBlockIdxEquiv a i
  let row := finProdFinEquiv (t, j)
  let c1 : Fin (twoBlockRandLen ℓ_op a) := finProdFinEquiv (row, Fin.castAdd (twoBlockN2 a) i12.1)
  let c2 : Fin (twoBlockRandLen ℓ_op a) := finProdFinEquiv (row, Fin.natAdd (twoBlockN1 a) i12.2)
  have hc_ne : c1 ≠ c2 := by
    intro hEq
    have hp := (Prod.mk.inj (finProdFinEquiv.injective hEq)).2
    have hval : (Fin.castAdd (twoBlockN2 a) i12.1).1 = (Fin.natAdd (twoBlockN1 a) i12.2).1 :=
      congrArg Fin.val hp
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have hlt := i12.1.2
    omega
  have hmon : twoBlockIndPoly ℓ_op a t j i = BoolPoly.monom {c1, c2} := by
    apply BoolPoly.eval_injective
    ext x
    change (BoolPoly.var c1 * BoolPoly.var c2).eval x = (BoolPoly.monom {c1, c2}).eval x
    rw [BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_var, BoolPoly.eval_monom,
      Finset.prod_pair hc_ne]
  apply le_antisymm
  · exact BoolPoly.algDeg_le_iff.mpr (isDegLe_two_twoBlockIndPoly ℓ_op a t j i)
  · have hcoeff : (twoBlockIndPoly ℓ_op a t j i).coeff {c1, c2} ≠ 0 := by
      rw [hmon]; simp [BoolPoly.monom]
    have hle := BoolPoly.le_algDeg_of_coeff_ne_zero hcoeff
    rwa [Finset.card_pair hc_ne] at hle

lemma eval_twoBlockIndPoly {ℓ_op a : ℕ}
    (sel : Fin ℓ_op × Fin (2 ^ a) → Fin (2 ^ a))
    (t : Fin ℓ_op) (j i : Fin (2 ^ a)) :
    (twoBlockIndPoly ℓ_op a t j i).eval (encodeTwoBlockOneHot sel) =
      if sel (t, j) = i then 1 else 0 := by
  unfold twoBlockIndPoly
  dsimp only
  rw [BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_var]
  unfold encodeTwoBlockOneHot
  simp only [Equiv.symm_apply_apply, Fin.append_left, Fin.append_right, indVec,
    Finset.mem_singleton]
  by_cases h : sel (t, j) = i
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : (twoBlockIdxEquiv a (sel (t, j))).1 = (twoBlockIdxEquiv a i).1
    · have h2 : (twoBlockIdxEquiv a (sel (t, j))).2 ≠ (twoBlockIdxEquiv a i).2 := by
        intro h2
        exact h ((twoBlockIdxEquiv a).injective (Prod.ext h1 h2))
      rw [if_pos h1.symm, if_neg (Ne.symm h2), mul_zero]
    · rw [if_neg (Ne.symm h1), zero_mul]

/-- Two-block sampled coordinate polynomial `Z^{2blk}_{t, j}` of degree `≤ 3` (`Proposition 6.4`). -/
def twoBlockZPoly {n_in a ℓ_op : ℕ}
    (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2)
    (t : Fin ℓ_op) (j : Fin (2 ^ a)) :
    BoolPoly (n_in + 2 ^ a + twoBlockRandLen ℓ_op a) :=
  let r_len := twoBlockRandLen ℓ_op a
  ∑ i : Fin (2 ^ a),
    pullbackPoly (refCtEmb n_in (2 ^ a) r_len) (phaseCoordPoly S i) *
    pullbackPoly (refRandEmb n_in (2 ^ a) r_len) (twoBlockIndPoly ℓ_op a t j i)

/-- Two-block refresh, XOR, and NAND gate polynomials (`Proposition 6.4`). -/
def twoBlockRefreshPoly {n_in a ℓ_op : ℕ} (h_maj : ℕ)
    (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)) :
    BoolPoly (n_in + 2 ^ a + twoBlockRandLen ℓ_op a) :=
  ∑ A ∈ (Finset.univ : Finset (Fin ℓ_op)).powersetCard h_maj,
    ∏ t ∈ A, twoBlockZPoly S t j

def twoBlockXorPoly {a ℓ_op : ℕ} (h_maj : ℕ)
    (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)) :
    BoolPoly ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + twoBlockRandLen ℓ_op a) :=
  pullbackPoly (xorFirstRefEmb (2 ^ a) (twoBlockRandLen ℓ_op a))
    (twoBlockRefreshPoly h_maj S j) +
  pullbackPoly (xorSecondRefEmb (2 ^ a) (twoBlockRandLen ℓ_op a))
    (twoBlockRefreshPoly h_maj S j)

def twoBlockNandPoly {a ℓ' : ℕ} (h' : ℕ)
    (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)) :
    BoolPoly ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + twoBlockRandLen ℓ' a) :=
  1 +
    pullbackPoly (xorFirstRefEmb (2 ^ a) (twoBlockRandLen ℓ' a))
      (twoBlockRefreshPoly h' S_mid j) *
    pullbackPoly (xorSecondRefEmb (2 ^ a) (twoBlockRandLen ℓ' a))
      (twoBlockRefreshPoly h' S_mid j)

/-- Even two-block factor degree `d*_{2blk} = 2 max(d₀ / 2, ⌈max(3 h_maj, 6 h') / (2 h_mask)⌉)`
(`Proposition 6.4`, `construction.tex`). -/
def dStarTwoBCalib (d₀ h_maj h' h_mask : ℕ) : ℕ :=
  2 * max (d₀ / 2) ((max (3 * h_maj) (6 * h') + (2 * h_mask - 1)) / (2 * h_mask))

/-- **Proposition 6.4** (`prop:two-block`, Two-Block One-Hot Index Encoding):
1. `n₁ * n₂ = 2^a`, `encodeTwoBlockOneHot` is injective, and each indicator `twoBlockIndPoly`
   has exact algebraic degree `algDeg = 2` (`IsDegLe 2`);
2. `deg(F^{ref, 2blk}), deg(F^{xor, 2blk}) ≤ 3 h_maj` and `deg(F^{nand, 2blk}) ≤ 6 h'`,
   with exact majority evaluation semantics for `twoBlockRefreshPoly` on `encodeTwoBlockOneHot sel`
   (and supporting XOR/NAND semantics and coordinate independence in `Correctness.lean`);
3. Dual-RM `(2^{d*_{2blk} + 1} - 1)`-wise evaluation independence is invoked via `ReedMuller.lean`
   on distinct points `(x_ct, encodeTwoBlockOneHot (sel_v))`;
4. `dStarTwoBCalib d₀ h_maj h' h_mask` (`d₀ ∈ {4, 8}`, `h_mask ≥ 1`) is even, `≥ 4`, and satisfies
   `3 h_maj ≤ h_mask * dStarTwoBCalib` and `6 h' ≤ h_mask * dStarTwoBCalib`. -/
theorem prop_two_block (a : ℕ) :
    twoBlockN1 a * twoBlockN2 a = 2 ^ a ∧
    (∀ ℓ_op : ℕ, Function.Injective (@encodeTwoBlockOneHot ℓ_op a) ∧
      ∀ (t : Fin ℓ_op) (j i : Fin (2 ^ a)),
        BoolPoly.IsDegLe 2 (twoBlockIndPoly ℓ_op a t j i) ∧
        BoolPoly.algDeg (twoBlockIndPoly ℓ_op a t j i) = 2) ∧
    (∀ {n_in ℓ_op : ℕ} (h_maj : ℕ) (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe (3 * h_maj) (twoBlockRefreshPoly (ℓ_op := ℓ_op) h_maj S j)) ∧
    (∀ {ℓ_op : ℕ} (h_maj : ℕ) (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe (3 * h_maj) (twoBlockXorPoly (ℓ_op := ℓ_op) h_maj S j)) ∧
    (∀ {ℓ' : ℕ} (h' : ℕ) (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe (6 * h') (twoBlockNandPoly (ℓ' := ℓ') h' S_mid j)) ∧
    (∀ {r : ℕ}, 1 ≤ r →
      let ℓ := 2 ^ r - 1
      let h_maj := 2 ^ (r - 1)
      ∀ {n_in : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
        (ct : Ct n_in (2 ^ a)) (sel : Fin ℓ × Fin (2 ^ a) → Fin (2 ^ a)),
        (twoBlockRefreshPoly h_maj S j).eval (packRefVars ct (encodeTwoBlockOneHot sel)) =
          majBool (fun t : Fin ℓ => ctPhase S ct (sel (t, j)))) ∧
    (∀ (d₀ h_maj h' h_mask : ℕ), (d₀ = 4 ∨ d₀ = 8) → 1 ≤ h_mask →
      let d2 := dStarTwoBCalib d₀ h_maj h' h_mask
      Even d2 ∧ 4 ≤ d2 ∧
      3 * h_maj ≤ h_mask * d2 ∧ 6 * h' ≤ h_mask * d2) := by
  have hZ3 : ∀ {n_in ℓ_op : ℕ} (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2)
      (t : Fin ℓ_op) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe 3 (twoBlockZPoly S t j) := by
    intro n_in ℓ_op S t j
    unfold twoBlockZPoly
    refine BoolPoly.isDegLe_finset_sum _ _ fun i _ => ?_
    have hd1 := isDegLe_pullbackPoly (refCtEmb n_in (2 ^ a) (twoBlockRandLen ℓ_op a))
      (isDegLe_one_phaseCoordPoly S i)
    have hd2 := isDegLe_pullbackPoly (refRandEmb n_in (2 ^ a) (twoBlockRandLen ℓ_op a))
      (isDegLe_two_twoBlockIndPoly ℓ_op a t j i)
    exact BoolPoly.isDegLe_mul hd1 hd2
  have href3 : ∀ {n_in ℓ_op : ℕ} (h_maj : ℕ)
      (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe (3 * h_maj) (twoBlockRefreshPoly (ℓ_op := ℓ_op) h_maj S j) := by
    intro n_in ℓ_op h_maj S j
    unfold twoBlockRefreshPoly
    refine BoolPoly.isDegLe_finset_sum _ _ fun A hA => ?_
    have hcard : A.card = h_maj := (Finset.mem_powersetCard.mp hA).2
    have hp := BoolPoly.isDegLe_finset_prod A (fun _ => 3) (fun t => twoBlockZPoly S t j)
      (fun t _ => hZ3 S t j)
    simpa [hcard, Nat.mul_comm] using hp
  refine ⟨twoBlock_mul_eq a,
    fun ℓ_op => ⟨encodeTwoBlockOneHot_injective ℓ_op a,
                 fun t j i => ⟨isDegLe_two_twoBlockIndPoly ℓ_op a t j i,
                               algDeg_twoBlockIndPoly ℓ_op a t j i⟩⟩,
    fun h_maj S j => href3 h_maj S j,
    fun {ℓ_op} h_maj S j => BoolPoly.isDegLe_add
      (isDegLe_pullbackPoly (xorFirstRefEmb (2 ^ a) (twoBlockRandLen ℓ_op a))
        (href3 (ℓ_op := ℓ_op) h_maj S j))
      (isDegLe_pullbackPoly (xorSecondRefEmb (2 ^ a) (twoBlockRandLen ℓ_op a))
        (href3 (ℓ_op := ℓ_op) h_maj S j)),
    fun {ℓ'} h' S_mid j => ?_,
    ?_, ?_⟩
  · unfold twoBlockNandPoly
    refine BoolPoly.isDegLe_add (BoolPoly.isDegLe_one _) ?_
    have hd1 := isDegLe_pullbackPoly (xorFirstRefEmb (2 ^ a) (twoBlockRandLen ℓ' a))
      (href3 (ℓ_op := ℓ') h' S_mid j)
    have hd2 := isDegLe_pullbackPoly (xorSecondRefEmb (2 ^ a) (twoBlockRandLen ℓ' a))
      (href3 (ℓ_op := ℓ') h' S_mid j)
    exact BoolPoly.isDegLe_mono (by omega : 3 * h' + 3 * h' ≤ 6 * h')
      (BoolPoly.isDegLe_mul hd1 hd2)
  · intro r hr ℓ h_maj n_in S j ct sel
    unfold twoBlockRefreshPoly
    rw [BoolPoly.eval_finset_sum]
    have hZ_ev : ∀ t : Fin ℓ,
        (twoBlockZPoly S t j).eval (packRefVars ct (encodeTwoBlockOneHot sel)) =
        ctPhase S ct (sel (t, j)) := by
      intro t
      unfold twoBlockZPoly
      rw [BoolPoly.eval_finset_sum, Finset.sum_eq_single (sel (t, j))]
      · rw [BoolPoly.eval_mul, eval_pullbackPoly, eval_pullbackPoly]
        have hct : (fun idx => packRefVars ct (encodeTwoBlockOneHot sel)
            (refCtEmb n_in (2 ^ a) (twoBlockRandLen ℓ a) idx)) =
            Fin.append ct.1 ct.2 := by
          ext idx; simp only [packRefVars, refCtEmb_apply, Fin.append_left]
        have hrho : (fun idx => packRefVars ct (encodeTwoBlockOneHot sel)
            (refRandEmb n_in (2 ^ a) (twoBlockRandLen ℓ a) idx)) = encodeTwoBlockOneHot sel := by
          ext idx; simp only [packRefVars, refRandEmb_apply, Fin.append_right]
        rw [hct, hrho, eval_phaseCoordPoly, eval_twoBlockIndPoly, if_pos rfl, mul_one]
      · intro i _ hne
        rw [BoolPoly.eval_mul, eval_pullbackPoly, eval_pullbackPoly]
        have hrho : (fun idx => packRefVars ct (encodeTwoBlockOneHot sel)
            (refRandEmb n_in (2 ^ a) (twoBlockRandLen ℓ a) idx)) = encodeTwoBlockOneHot sel := by
          ext idx; simp only [packRefVars, refRandEmb_apply, Fin.append_right]
        rw [hrho, eval_twoBlockIndPoly, if_neg (Ne.symm hne), mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simp_rw [BoolPoly.eval_finset_prod, hZ_ev]
    exact ((lem_lucas_maj hr).1 _).symm
  · intro d₀ h_maj h' h_mask hd₀ hh
    dsimp only
    unfold dStarTwoBCalib
    set q := (max (3 * h_maj) (6 * h') + (2 * h_mask - 1)) / (2 * h_mask)
    have h4 : 4 ≤ 2 * max (d₀ / 2) q := by
      have : 2 ≤ max (d₀ / 2) q := by
        refine le_trans ?_ (le_max_left (d₀ / 2) q)
        rcases hd₀ with rfl | rfl <;> decide
      omega
    have hmul_q : max (3 * h_maj) (6 * h') ≤ h_mask * (2 * max (d₀ / 2) q) := by
      have hdiv := Nat.div_add_mod (max (3 * h_maj) (6 * h') + (2 * h_mask - 1)) (2 * h_mask)
      have hmod := Nat.mod_lt (max (3 * h_maj) (6 * h') + (2 * h_mask - 1))
        (by omega : 0 < 2 * h_mask)
      change (2 * h_mask) * q + (max (3 * h_maj) (6 * h') + (2 * h_mask - 1)) % (2 * h_mask) =
        max (3 * h_maj) (6 * h') + (2 * h_mask - 1) at hdiv
      have h1 : max (3 * h_maj) (6 * h') ≤ (2 * h_mask) * q := by omega
      have h2 : q ≤ max (d₀ / 2) q := le_max_right _ _
      calc
        max (3 * h_maj) (6 * h') ≤ (2 * h_mask) * q := h1
        _ = h_mask * (2 * q) := by ring
        _ ≤ h_mask * (2 * max (d₀ / 2) q) := Nat.mul_le_mul_left h_mask (by omega)
    exact ⟨even_two_mul _, h4,
      (le_max_left _ _).trans hmul_q, (le_max_right _ _).trans hmul_q⟩

/-! ## Section 6.4: Algorithms 1 & 2 (`SchemeLevel`, `SchemeLevelTwoB`, `SchemeLHE`, `SchemeFHE`)
    and Assumption 6.6(1) (`CircPRMAssumption1`) -/

/-- Parameter bundle for an encoding mode (binary index encoding vs. two-block one-hot encoding)
at internal dimension `n = 2^a` and initial LPN dimension `n₀`. -/
structure EncodingConfig (a n₀ : ℕ) where
  dStar : ℕ
  h_mask : ℕ
  L_sum : ℕ
  r_maj : ℕ
  r_nand : ℕ
  randMajDist : FinDist (Fin r_maj → F2)
  randNandDist : FinDist (Fin r_nand → F2)
  F_in : Matrix (Fin n₀) (Fin (2 ^ a)) F2 → Fin (2 ^ a) → RM (h_mask * dStar) (n₀ + 2 ^ a + r_maj)
  F_ref : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2 → Fin (2 ^ a) →
            RM (h_mask * dStar) (2 ^ a + 2 ^ a + r_maj)
  F_xor : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2 → Fin (2 ^ a) →
            RM (h_mask * dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + r_maj)
  F_nand : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2 → Fin (2 ^ a) →
             RM (h_mask * dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + r_nand)

/-- Construct the concrete `EncodingConfig` for `SchemeLevel` (binary Vandermonde index encoding). -/
def binaryEncodingConfig {a r r' k_maj k_nand : ℕ} (n₀ : ℕ)
    (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (_h2 : 2 * (2 ^ (r' - 1)) ≤ 2 ^ (r - 1)) (_ha : 2 ^ (r - 1) - 1 ≤ a)
    {K : Type*} [Field K] [Fintype K]
    (phi : K ≃+ (Fin a → F2)) (theta : Fin (2 ^ a) ≃ K)
    (idxEquiv : Fin (2 ^ a) ≃ (Fin a → F2)) :
    EncodingConfig a n₀ :=
  let ℓ := 2 ^ r - 1
  let h_maj := 2 ^ (r - 1)
  let ℓ' := 2 ^ r' - 1
  let h' := 2 ^ (r' - 1)
  let L_sum := prmLSum a
  let h_mask := prmHMask a
  let dStar := dStarCalib h_maj a h_mask
  have hh_pos : 1 ≤ h_mask := by unfold h_mask prmHMask; omega
  have hD_ge : h_maj * a + 1 ≤ h_mask * dStar := dStarCalib_mul_ge hh_pos
  have href_deg : ∀ {n_in : ℕ} (k : ℕ) (S : Matrix (Fin n_in) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe (h_mask * dStar)
        (refreshGatePoly (ℓ := ℓ) (k := k) h_maj phi theta idxEquiv S j) := by
    intro n_in k S j
    by_cases hk0 : k = 0
    · -- Even for `k = 0`, `Z_{t, j}` has degree `≤ a + 1`, wait: use `1 ≤ k` or direct product bound?
      -- Actually `isDegLe_prod_shared_linear` in `prop_xor_deg` did NOT use `1 ≤ k` at all!
      subst hk0
      unfold refreshGatePoly
      refine BoolPoly.isDegLe_finset_sum _ _ fun A hA => ?_
      have hAc : A.card = h_maj := (Finset.mem_powersetCard.mp hA).2
      -- When `k = 0`, `0 * a = 0`, so every `vandermondeIndPoly 0` has degree `≤ 0`,
      -- every `sampledZPoly` has degree `≤ 1`, and `L_top` / `isDegLe_prod_shared_linear` gives `≤ h_maj * 0 + 1`!
      -- Even simpler: `sampledZPoly` for `k = 0` has `ρ`-degree `0` (`Fin (ℓ * 0)` is empty!), so `IsDegLe 1`
      -- doesn't multiply past `h_maj`, wait: `h_maj ≤ h_maj * a + 1` holds whenever `1 ≤ a` (`_ha` if `r ≥ 2`,
      -- or when `r = 1`, `h_maj = 1 ≤ 1`)!
      have hZ1 : ∀ t : Fin ℓ,
          BoolPoly.IsDegLe 1 (sampledZPoly (k := 0) phi theta idxEquiv S t j) := by
        intro t
        unfold sampledZPoly
        refine BoolPoly.isDegLe_finset_sum _ _ fun i _ => ?_
        have hd1 := isDegLe_pullbackPoly (refCtEmb n_in (2 ^ a) (ℓ * (0 * a)))
          (isDegLe_one_phaseCoordPoly S i)
        have hd2 : BoolPoly.IsDegLe 0
            (pullbackPoly (refSeedEmb n_in (2 ^ a) t)
              (vandermondeIndPoly 0 phi theta j (idxEquiv i))) := by
          refine isDegLe_pullbackPoly (refSeedEmb n_in (2 ^ a) t) fun I hI => ?_
          have := (Finset.card_le_univ I).trans (by simp : (Finset.univ : Finset (Fin (0 * a))).card ≤ 0)
          omega
        exact BoolPoly.isDegLe_mul hd1 hd2
      have hp := BoolPoly.isDegLe_finset_prod A (fun _ => 1)
        (fun t => sampledZPoly (k := 0) phi theta idxEquiv S t j) (fun t _ => hZ1 t)
      have hmaj_le_D : h_maj ≤ h_mask * dStar := by
        have h3 : 3 ≤ h_mask := by unfold h_mask prmHMask; omega
        have h8 : 8 ≤ dStar := dStarCalib_ge_eight h_maj a h_mask
        by_cases ha0 : a = 0
        · subst ha0
          have : h_maj - 1 ≤ 0 := _ha
          omega
        · have : h_maj ≤ h_maj * a + 1 := by
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
            calc h_maj = h_maj * 1 := (Nat.mul_one h_maj).symm
              _ ≤ h_maj * a := Nat.mul_le_mul_left h_maj ha1
              _ ≤ h_maj * a + 1 := Nat.le_succ _
          omega
      refine BoolPoly.isDegLe_mono ?_ hp
      simpa [hAc] using hmaj_le_D
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hd_eq := ((prop_xor_deg hr hk1 phi theta idxEquiv).1 S j).1
      exact BoolPoly.isDegLe_mono hD_ge (BoolPoly.algDeg_le_iff.mp hd_eq.le)
  have hnand_deg : ∀ (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a)),
      BoolPoly.IsDegLe (h_mask * dStar)
        (nandGatePoly (ℓ' := ℓ') (k' := k_nand) h' phi theta idxEquiv S_mid j) := by
    intro S_mid j
    have hh'1 : 1 ≤ h' := Nat.one_le_pow _ _ (by decide)
    have hℓ'_eq : ℓ' = 2 * h' - 1 := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr'
      have hp : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
      dsimp [ℓ', h']; omega
    rw [hℓ'_eq]
    exact BoolPoly.isDegLe_mono hD_ge
      ((lem_pigeonhole_deg (k' := k_nand) hh'1 phi theta idxEquiv S_mid j).2.1 h_maj _h2 _ha)
  { dStar := dStar
    h_mask := h_mask
    L_sum := L_sum
    r_maj := ℓ * (k_maj * a)
    r_nand := ℓ' * (k_nand * a)
    randMajDist := FinDist.unifType _
    randNandDist := FinDist.unifType _
    F_in := fun S_init j => ⟨refreshGatePoly h_maj phi theta idxEquiv S_init j, href_deg k_maj S_init j⟩
    F_ref := fun S j => ⟨refreshGatePoly h_maj phi theta idxEquiv S j, href_deg k_maj S j⟩
    F_xor := fun S j =>
      ⟨xorGatePoly h_maj phi theta idxEquiv S j,
       BoolPoly.isDegLe_add (isDegLe_pullbackPoly _ (href_deg k_maj S j))
                            (isDegLe_pullbackPoly _ (href_deg k_maj S j))⟩
    F_nand := fun S_mid j =>
      ⟨nandGatePoly h' phi theta idxEquiv S_mid j, hnand_deg S_mid j⟩ }

/-- Construct the concrete `EncodingConfig` for `SchemeLevelTwoB` (two-block one-hot encoding). -/
def twoBlockEncodingConfig {a r r' : ℕ} (n₀ d₀ : ℕ)
    (hd₀ : d₀ = 4 ∨ d₀ = 8) :
    EncodingConfig a n₀ :=
  let ℓ := 2 ^ r - 1
  let h_maj := 2 ^ (r - 1)
  let ℓ' := 2 ^ r' - 1
  let h' := 2 ^ (r' - 1)
  let L_sum := prmLSum a
  let h_mask := prmHMask a
  let dStar := dStarTwoBCalib d₀ h_maj h' h_mask
  have hh_pos : 1 ≤ h_mask := by unfold h_mask prmHMask; omega
  have h2b := prop_two_block a
  have hcal := h2b.2.2.2.2.2.2 d₀ h_maj h' h_mask hd₀ hh_pos
  { dStar := dStar
    h_mask := h_mask
    L_sum := L_sum
    r_maj := twoBlockRandLen ℓ a
    r_nand := twoBlockRandLen ℓ' a
    randMajDist := twoBlockRandDist ℓ a
    randNandDist := twoBlockRandDist ℓ' a
    F_in := fun S_init j =>
      ⟨twoBlockRefreshPoly h_maj S_init j, BoolPoly.isDegLe_mono hcal.2.2.1 (h2b.2.2.1 h_maj S_init j)⟩
    F_ref := fun S j =>
      ⟨twoBlockRefreshPoly h_maj S j, BoolPoly.isDegLe_mono hcal.2.2.1 (h2b.2.2.1 h_maj S j)⟩
    F_xor := fun S j =>
      ⟨twoBlockXorPoly h_maj S j, BoolPoly.isDegLe_mono hcal.2.2.1 (h2b.2.2.2.1 h_maj S j)⟩
    F_nand := fun S_mid j =>
      ⟨twoBlockNandPoly h' S_mid j, BoolPoly.isDegLe_mono hcal.2.2.2 (h2b.2.2.2.2.1 h' S_mid j)⟩ }

/-! ### Randomized Gate Evaluation (`Algorithm 2`) -/

/-- `EvalRef(K_ref, ct)` (`Algorithm 2`, lines 1–3): samples `ρ ← ℛ_maj` and evaluates `K_ref` at `(ct, ρ)`. -/
def evalRef {n_in a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (n_in + 2 ^ a + cfg.r_maj) (2 ^ a))
    (ct : Ct n_in (2 ^ a)) : FinDist (Ct (2 ^ a) (2 ^ a)) :=
  cfg.randMajDist.map fun ρ => evalKeySwitchAt K_ref (packRefVars ct ρ)

/-- `EvalXOR(K_xor, ct₀, ct₁)` (`Algorithm 2`, lines 5–8): samples `ρ ← ℛ_maj` and evaluates `K_xor`
at `(ct₀, ct₁, ρ)`. -/
def evalXOR {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (K_xor : KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a))
    (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)) : FinDist (Ct (2 ^ a) (2 ^ a)) :=
  cfg.randMajDist.map fun ρ => evalKeySwitchAt K_xor (packTwoCtVars ct₀ ct₁ ρ)

/-- `EvalNAND(K_ref, K_nand, ct₀, ct₁)` (`Algorithm 2`, lines 10–16): refreshes both inputs in parallel
via `K_ref` and evaluates `K_nand` on `(ct'₀, ct'₁, ρ_nand)`. -/
def evalNAND {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a))
    (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a))
    (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)) : FinDist (Ct (2 ^ a) (2 ^ a)) :=
  (evalRef cfg K_ref ct₀).bind fun ct'₀ =>
    (evalRef cfg K_ref ct₁).bind fun ct'₁ =>
      cfg.randNandDist.map fun ρ => evalKeySwitchAt K_nand (packTwoCtVars ct'₀ ct'₁ ρ)

/-- Homomorphic `𝔽₂`-multiplication (`EvalMul`, `AND`), obtained by calling `EvalNAND` and
applying zero-cost output complement (`construction.tex`). -/
def evalMul {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a))
    (K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a))
    (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a)) : FinDist (Ct (2 ^ a) (2 ^ a)) :=
  (evalNAND cfg K_ref K_nand ct₀ ct₁).map complementCt

/-! ### Leveled Evaluation Key, Key Generation, and Circuit Evaluation (`Algorithms 1 & 2`) -/

/-- Per-level evaluation key `evk_τ = (K_{xor, τ}, K_{ref, τ}, K_{nand, τ})` (`Algorithm 1`, line 10). -/
structure LevelEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) where
  K_xor : KeySwitchKey (cfg.h_mask * cfg.dStar)
            ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a)
  K_ref : KeySwitchKey (cfg.h_mask * cfg.dStar)
            (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a)
  K_nand : KeySwitchKey (cfg.h_mask * cfg.dStar)
             ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)

lemma IsSingleWireMap.of_equiv_trans {S P : Type} (e : S ≃ P) (beP : BitEncoding P) :
    let beS : BitEncoding S := { bitLen := beP.bitLen, equiv := e.trans beP.equiv }
    IsSingleWireMap beS beP e ∧ IsSingleWireMap beP beS e.symm := by
  dsimp only
  refine ⟨fun j => Or.inr ⟨0, j, fun v => ?_⟩, fun j => Or.inr ⟨0, j, fun v => ?_⟩⟩
  · simp only [zero_add]
    change beP.equiv (e (e.symm (beP.equiv.symm v))) j = v j
    simp
  · simp only [zero_add]
    change beP.equiv (e (e.symm (beP.equiv.symm v))) j = v j
    simp

def levelEvkEquiv (a n₀ : ℕ) (cfg : EncodingConfig a n₀) :
    LevelEvk a n₀ cfg ≃
      (KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a) ×
       KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a) ×
       KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)) where
  toFun e := (e.K_xor, e.K_ref, e.K_nand)
  invFun p := { K_xor := p.1, K_ref := p.2.1, K_nand := p.2.2 }
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instBitEncodingLevelEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) :
    BitEncoding (LevelEvk a n₀ cfg) :=
  let beP : BitEncoding
    (KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a) ×
     KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a) ×
     KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)) :=
    inferInstance
  { bitLen := beP.bitLen
    equiv := (levelEvkEquiv a n₀ cfg).trans beP.equiv }

lemma IsSingleWireMap.mkLevelEvk {α : Type} {beα : BitEncoding α}
    {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    {f₁ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a)}
    {f₂ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) (2 ^ a + 2 ^ a + cfg.r_maj) (2 ^ a)}
    {f₃ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand) (2 ^ a)}
    (h₁ : IsSingleWireMap beα inferInstance f₁)
    (h₂ : IsSingleWireMap beα inferInstance f₂)
    (h₃ : IsSingleWireMap beα inferInstance f₃) :
    IsSingleWireMap beα (instBitEncodingLevelEvk a n₀ cfg)
      (fun x => ({ K_xor := f₁ x, K_ref := f₂ x, K_nand := f₃ x } : LevelEvk a n₀ cfg)) :=
  fun j => (h₁.prod (h₂.prod h₃)) j

instance instBitEncodingFinLevelEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) :
    BitEncoding (Fin L → LevelEvk a n₀ cfg) :=
  let beL := instBitEncodingLevelEvk a n₀ cfg
  { bitLen := ∑ _ : Fin L, beL.bitLen
    equiv := (Equiv.piCongrRight fun _ : Fin L => beL.equiv).trans
      (piFinVecEquiv fun _ : Fin L => beL.bitLen) }

lemma IsSingleWireMap.finLevelEvk {α : Type} {beα : BitEncoding α}
    {a n₀ L : ℕ} {cfg : EncodingConfig a n₀}
    {f : Fin L → α → LevelEvk a n₀ cfg}
    (hf : ∀ τ : Fin L, IsSingleWireMap beα (instBitEncodingLevelEvk a n₀ cfg) (f τ)) :
    IsSingleWireMap beα (instBitEncodingFinLevelEvk a n₀ cfg L) (fun x τ => f τ x) := by
  intro k
  let beL := instBitEncodingLevelEvk a n₀ cfg
  obtain ⟨τ₀, r₀, hr₀⟩ := piFinVecEquiv_apply_exists (fun _ : Fin L => beL.bitLen) k
  rcases hf τ₀ r₀ with ⟨c₀, hc₀⟩ | ⟨c₀, i₀, hi₀⟩
  · exact Or.inl ⟨c₀, fun v => (hr₀ _).trans (hc₀ v)⟩
  · exact Or.inr ⟨c₀, i₀, fun v => (hr₀ _).trans (hi₀ v)⟩

lemma IsSingleWireMap.finLevelEvkProj (a n₀ L : ℕ) (cfg : EncodingConfig a n₀) (τ₀ : Fin L) :
    IsSingleWireMap (instBitEncodingFinLevelEvk a n₀ cfg L) (instBitEncodingLevelEvk a n₀ cfg)
      (fun g => g τ₀) := by
  intro r₀
  let beL := instBitEncodingLevelEvk a n₀ cfg
  obtain ⟨k₀, hk₀⟩ := piFinVecEquiv_apply_at (fun _ : Fin L => beL.bitLen) τ₀ r₀
  refine Or.inr ⟨0, k₀, fun v => ?_⟩
  simp only [zero_add]
  let bePi := instBitEncodingFinLevelEvk a n₀ cfg L
  let g := bePi.equiv.symm v
  have hv : v = bePi.equiv g := (bePi.equiv.apply_symm_apply v).symm
  change beL.equiv (g τ₀) r₀ = v k₀
  rw [hv]
  exact (hk₀ (fun τ => beL.equiv (g τ))).symm

/-- Complete leveled evaluation key `evk = (K_in, evk_1, ..., evk_L)` (`Algorithm 1`, line 12). -/
structure FullLeveledEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) where
  K_in : KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)
  levels : Fin L → LevelEvk a n₀ cfg

def fullLeveledEvkEquiv (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) :
    FullLeveledEvk a n₀ cfg L ≃
      (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
       (Fin L → LevelEvk a n₀ cfg)) where
  toFun e := (e.K_in, e.levels)
  invFun p := { K_in := p.1, levels := p.2 }
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

instance instBitEncodingFullLeveledEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) :
    BitEncoding (FullLeveledEvk a n₀ cfg L) :=
  let beP : BitEncoding
    (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
     (Fin L → LevelEvk a n₀ cfg)) := inferInstance
  { bitLen := beP.bitLen
    equiv := (fullLeveledEvkEquiv a n₀ cfg L).trans beP.equiv }

lemma IsSingleWireMap.mkFullLeveledEvk {α : Type} {beα : BitEncoding α}
    {a n₀ L : ℕ} (cfg : EncodingConfig a n₀)
    {f₁ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)}
    {f₂ : α → Fin L → LevelEvk a n₀ cfg}
    (h₁ : IsSingleWireMap beα inferInstance f₁)
    (h₂ : IsSingleWireMap beα (instBitEncodingFinLevelEvk a n₀ cfg L) f₂) :
    IsSingleWireMap beα (instBitEncodingFullLeveledEvk a n₀ cfg L)
      (fun x => ({ K_in := f₁ x, levels := f₂ x } : FullLeveledEvk a n₀ cfg L)) :=
  fun j => (h₁.prod h₂) j

/-- Secret key `sk = (S_init, S_out)` (`Algorithm 1`, line 12). -/
abbrev FullSecKey (n₀ n : ℕ) :=
  Matrix (Fin n₀) (Fin n) F2 × Matrix (Fin n) (Fin n) F2

/-- Leveled key generation `KeyGen(1^λ, 1^L)` (`Algorithm 1`, lines 1–12). -/
def leveledKeyGen {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ) :
    FinDist (PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a)) :=
  (pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
    (FinDist.unifType (Fin (L + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_lvl =>
      (FinDist.unifType (Fin L → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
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
              (pk, { K_in := K_in, levels := lvls }, (S_init, S_lvl (Fin.last L)))

/-- Evaluate one `GateOp` homomorphically at level `τ` using `evk_τ`, advancing `.pass i` via
`EvalXOR(K_{xor, τ}, ct_i, (0, 0))` (`construction.tex`, Section `subsec:full-scheme`). -/
def evalGateHom {a n₀ w_prev : ℕ} (cfg : EncodingConfig a n₀)
    (evk_τ : LevelEvk a n₀ cfg)
    (prevCts : Fin w_prev → Ct (2 ^ a) (2 ^ a)) :
    GateOp w_prev → FinDist (Ct (2 ^ a) (2 ^ a))
  | .pass i => evalXOR cfg evk_τ.K_xor (prevCts i) (zeroCt (2 ^ a) (2 ^ a))
  | .xorGate i₀ i₁ => evalXOR cfg evk_τ.K_xor (prevCts i₀) (prevCts i₁)
  | .nandGate i₀ i₁ => evalNAND cfg evk_τ.K_ref evk_τ.K_nand (prevCts i₀) (prevCts i₁)

/-- Evaluate layers `0, ..., t` of a `LayeredCircuit μ L` starting from level-`0` ciphertexts
`cts₀ : Fin μ → Ct (2^a) (2^a)`. -/
def evalLayersHom {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    (lvls : Fin L → LevelEvk a n₀ cfg)
    (C : LayeredCircuit μ L)
    (cts₀ : Fin μ → Ct (2 ^ a) (2 ^ a)) :
    ∀ t : Fin (L + 1), FinDist (Fin (C.width t) → Ct (2 ^ a) (2 ^ a))
  | ⟨0, _⟩ => FinDist.pure (fun i => cts₀ (Fin.cast C.width_zero i))
  | ⟨t + 1, ht⟩ =>
      (evalLayersHom cfg lvls C cts₀ ⟨t, Nat.lt_of_succ_lt ht⟩).bind fun prev =>
        FinDist.piFin fun j =>
          evalGateHom cfg (lvls ⟨t, Nat.lt_succ_iff.mp ht⟩) prev
            (C.gates ⟨t, Nat.lt_succ_iff.mp ht⟩ j)

/-- Full leveled circuit evaluation `Eval(evk, C, ct_1, ..., ct_μ)` (`Section subsec:full-scheme`):
converts each fresh input once via `EvalRef(K_in, ct_i)` and evaluates `C` layer by layer. -/
def leveledEval {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    (evk : FullLeveledEvk a n₀ cfg L)
    (C : LayeredCircuit μ L)
    (freshCts : Fin μ → Ct n₀ (2 ^ a)) :
    FinDist (Ct (2 ^ a) (2 ^ a)) :=
  (FinDist.piFin fun i => evalRef cfg evk.K_in (freshCts i)).bind fun cts₀ =>
    (evalLayersHom cfg evk.levels C cts₀ (Fin.last L)).map fun finalLayer =>
      finalLayer C.outWire

/-- Linearly homomorphic evaluation key (`SchemeLHE`, `construction.tex`), retaining
only `K_in` and `{K_{xor, τ}}_{τ=1}^L`. -/
structure LinearLeveledEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) where
  K_in : KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)
  xorLevels : Fin L → KeySwitchKey (cfg.h_mask * cfg.dStar)
                ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a)

def linearLeveledEvkEquiv (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) :
    LinearLeveledEvk a n₀ cfg L ≃
      (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
       (Fin L → KeySwitchKey (cfg.h_mask * cfg.dStar)
         ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a))) where
  toFun e := (e.K_in, e.xorLevels)
  invFun p := { K_in := p.1, xorLevels := p.2 }
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

instance instBitEncodingLinearLeveledEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) (L : ℕ) :
    BitEncoding (LinearLeveledEvk a n₀ cfg L) :=
  let beP : BitEncoding
    (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
     (Fin L → KeySwitchKey (cfg.h_mask * cfg.dStar)
       ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a))) := inferInstance
  { bitLen := beP.bitLen
    equiv := (linearLeveledEvkEquiv a n₀ cfg L).trans beP.equiv }

lemma IsSingleWireMap.mkLinearLeveledEvk {α : Type} {beα : BitEncoding α}
    {a n₀ L : ℕ} (cfg : EncodingConfig a n₀)
    {f₁ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)}
    {f₂ : α → Fin L → KeySwitchKey (cfg.h_mask * cfg.dStar)
      ((2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj) (2 ^ a)}
    (h₁ : IsSingleWireMap beα inferInstance f₁)
    (h₂ : IsSingleWireMap beα inferInstance f₂) :
    IsSingleWireMap beα (instBitEncodingLinearLeveledEvk a n₀ cfg L)
      (fun x => ({ K_in := f₁ x, xorLevels := f₂ x } : LinearLeveledEvk a n₀ cfg L)) :=
  fun j => (h₁.prod h₂) j

def linearLeveledKeyGen {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ) :
    FinDist (PubKey n₀ (2 ^ a) × LinearLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a)) :=
  (pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
    (FinDist.unifType (Fin (L + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_lvl =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
        (FinDist.piFin fun τ : Fin L =>
          sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).map fun xorLvls =>
          (pk, { K_in := K_in, xorLevels := xorLvls }, (S_init, S_lvl (Fin.last L)))

/-- Package any family of encoding configurations `lam ↦ (a(lam), n₀(lam), cfg(lam))` into a
`LeveledHEScheme` (`SchemeLevel` / `SchemeLevelTwoB`). -/
def mkLeveledHEScheme
    (aFn n₀Fn : ℕ → ℕ) (hn₀ : ∀ lam, 1 ≤ n₀Fn lam)
    (cfgFn : ∀ lam, EncodingConfig (aFn lam) (n₀Fn lam)) :
    LeveledHEScheme :=
  let DFn (lam : ℕ) := (cfgFn lam).h_mask * (cfgFn lam).dStar
  let mMaxFn (lam : ℕ) :=
    max (n₀Fn lam + 2 ^ (aFn lam) + (cfgFn lam).r_maj)
      (max ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_maj)
           ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_nand))
  let MFn (lam : ℕ) := rmDim (DFn lam) (mMaxFn lam)
  { PK := fun lam _L => PubKey (n₀Fn lam) (2 ^ (aFn lam))
    EVK := fun lam L => FullLeveledEvk (aFn lam) (n₀Fn lam) (cfgFn lam) L
    SK := fun lam _L => FullSecKey (n₀Fn lam) (2 ^ (aFn lam))
    CT0 := fun lam _L => Ct (n₀Fn lam) (2 ^ (aFn lam))
    CTEval := fun lam _L => Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))
    keygen := fun lam L => leveledKeyGen (hn₀ lam) (cfgFn lam) L
    enc := fun {lam _L} pk b => encDist (hn₀ lam) pk b
    eval := fun {_lam _L _μ} evk C cts => leveledEval (cfgFn _) evk C cts
    decFresh := fun sk ct => decWithKey sk.1 ct
    decEval := fun sk ct => decWithKey sk.2 ct
    ctEvalBitLen := fun lam _L => 2 * (2 ^ (aFn lam))
    pkBitLen := fun lam _L => n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam))
    evkBitLen := fun lam L => (3 * L + 1) * 2 * (2 ^ (aFn lam)) * MFn lam
    keygenTime := fun lam L =>
      n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
        (3 * L + 1) * (2 ^ (aFn lam)) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2
    encTime := fun lam _L => (n₀Fn lam) * (n₀Fn lam + 2 ^ (aFn lam))
    decFreshTime := fun lam _L => n₀Fn lam * 2 ^ (aFn lam)
    decTime := fun lam _L => (2 ^ (aFn lam)) ^ 2
    gateEvalTime := fun lam _L => 6 * (2 ^ (aFn lam)) * MFn lam }

/-! ### Unleveled 2-Circular FHE (`SchemeFHE`) and Assumption 6.6(1) (`CircPRMAssumption1`) -/

/-- Unleveled 2-circular evaluation key `evk = (K_in, evk_{cyc, 1}, evk_{cyc, 2})`
(`SchemeFHE`, `construction.tex`):
- `evk_1` switches `S_1 → S_2` (via `S_{mid, 1}` for NAND),
- `evk_2` switches `S_2 → S_1` (via `S_{mid, 2}` for NAND),
- `K_in` switches `S_init → S_1`. -/
structure CyclicFHEEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) where
  K_in : KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)
  evk₁ : LevelEvk a n₀ cfg
  evk₂ : LevelEvk a n₀ cfg

def cyclicFHEEvkEquiv (a n₀ : ℕ) (cfg : EncodingConfig a n₀) :
    CyclicFHEEvk a n₀ cfg ≃
      (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
       LevelEvk a n₀ cfg × LevelEvk a n₀ cfg) where
  toFun e := (e.K_in, e.evk₁, e.evk₂)
  invFun p := { K_in := p.1, evk₁ := p.2.1, evk₂ := p.2.2 }
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instBitEncodingCyclicFHEEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) :
    BitEncoding (CyclicFHEEvk a n₀ cfg) :=
  let beP : BitEncoding
    (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
     LevelEvk a n₀ cfg × LevelEvk a n₀ cfg) := inferInstance
  { bitLen := beP.bitLen
    equiv := (cyclicFHEEvkEquiv a n₀ cfg).trans beP.equiv }

lemma IsSingleWireMap.mkCyclicFHEEvk {α : Type} {beα : BitEncoding α}
    {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    {f₁ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)}
    {f₂ : α → LevelEvk a n₀ cfg}
    {f₃ : α → LevelEvk a n₀ cfg}
    (h₁ : IsSingleWireMap beα inferInstance f₁)
    (h₂ : IsSingleWireMap beα (instBitEncodingLevelEvk a n₀ cfg) f₂)
    (h₃ : IsSingleWireMap beα (instBitEncodingLevelEvk a n₀ cfg) f₃) :
    IsSingleWireMap beα (instBitEncodingCyclicFHEEvk a n₀ cfg)
      (fun x => ({ K_in := f₁ x, evk₁ := f₂ x, evk₂ := f₃ x } : CyclicFHEEvk a n₀ cfg)) :=
  fun j => (h₁.prod (h₂.prod h₃)) j

/-- Key generation for `SchemeFHE` (`construction.tex`), retaining `sk = (S_init, S_1)`. -/
def cyclicFHEKeyGen {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    FinDist (PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a)) :=
  (pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
    (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S₁ =>
      (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S₂ =>
        (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid₁ =>
          (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid₂ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₁ (cfg.F_in S_init)).bind fun K_in =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₂ (cfg.F_xor S₁)).bind fun K_xor₁ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S_mid₁ (cfg.F_ref S₁)).bind fun K_ref₁ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₂ (cfg.F_nand S_mid₁)).bind fun K_nand₁ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₁ (cfg.F_xor S₂)).bind fun K_xor₂ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S_mid₂ (cfg.F_ref S₂)).bind fun K_ref₂ =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                S₁ (cfg.F_nand S_mid₂)).map fun K_nand₂ =>
                (pk,
                 { K_in := K_in
                   evk₁ := { K_xor := K_xor₁, K_ref := K_ref₁, K_nand := K_nand₁ }
                   evk₂ := { K_xor := K_xor₂, K_ref := K_ref₂, K_nand := K_nand₂ } },
                 (S_init, S₁))

/-- Multi-hop evaluation `evalHop` for `SchemeFHE`: evaluates a depth-`L` circuit starting from `S_1`
by alternating `evk₁` (even `τ`) and `evk₂` (odd `τ`), and if `L` is odd, returns the final `S_2`
output wire back to `S_1` via one alignment lookup `EvalXOR(evk₂.K_xor, ct, (0, 0))`
(`construction.tex`). -/
def cyclicEvalHop {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    (evk : CyclicFHEEvk a n₀ cfg)
    (C : LayeredCircuit μ L)
    (inCts : Fin μ → Ct (2 ^ a) (2 ^ a)) :
    FinDist (Ct (2 ^ a) (2 ^ a)) :=
  let altLvls : Fin L → LevelEvk a n₀ cfg :=
    fun τ => if τ.1 % 2 = 0 then evk.evk₁ else evk.evk₂
  (evalLayersHom cfg altLvls C inCts (Fin.last L)).bind fun finalLayer =>
    let ctOut := finalLayer C.outWire
    if L % 2 = 0 then
      FinDist.pure ctOut
    else
      evalXOR cfg evk.evk₂.K_xor ctOut (zeroCt (2 ^ a) (2 ^ a))

/-- Package `SchemeFHE` into a `MultiHopFHEScheme`. -/
def mkCyclicFHEScheme
    (aFn n₀Fn : ℕ → ℕ) (hn₀ : ∀ lam, 1 ≤ n₀Fn lam)
    (cfgFn : ∀ lam, EncodingConfig (aFn lam) (n₀Fn lam)) :
    MultiHopFHEScheme :=
  let DFn (lam : ℕ) := (cfgFn lam).h_mask * (cfgFn lam).dStar
  let mMaxFn (lam : ℕ) :=
    max (n₀Fn lam + 2 ^ (aFn lam) + (cfgFn lam).r_maj)
      (max ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_maj)
           ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_nand))
  let MFn (lam : ℕ) := rmDim (DFn lam) (mMaxFn lam)
  { PK := fun lam => PubKey (n₀Fn lam) (2 ^ (aFn lam))
    EVK := fun lam => CyclicFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam)
    SK := fun lam => FullSecKey (n₀Fn lam) (2 ^ (aFn lam))
    CT0 := fun lam => Ct (n₀Fn lam) (2 ^ (aFn lam))
    CTEval := fun lam => Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))
    keygen := fun lam => cyclicFHEKeyGen (hn₀ lam) (cfgFn lam)
    enc := fun {lam} pk b => encDist (hn₀ lam) pk b
    inConvert := fun {_lam} evk ct₀ => evalRef (cfgFn _) evk.K_in ct₀
    evalHop := fun {_lam _μ _L} evk C cts => cyclicEvalHop (cfgFn _) evk C cts
    decFresh := fun sk ct => decWithKey sk.1 ct
    decEval := fun sk ct => decWithKey sk.2 ct
    ctEvalBitLen := fun lam => 2 * (2 ^ (aFn lam))
    keygenTime := fun lam =>
      n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
        7 * (2 ^ (aFn lam)) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2
    encTime := fun lam => n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam))
    decFreshTime := fun lam => n₀Fn lam * 2 ^ (aFn lam)
    decTime := fun lam => (2 ^ (aFn lam)) ^ 2
    gateEvalTime := fun lam => 8 * (2 ^ (aFn lam)) * MFn lam }

/-- Real distribution of Assumption 6.6(1) (`def:circ-prm`(1)): the 6 circular tables
`(evk₁, evk₂)` together with the PRM-LPN entry sample `(Coeff(U_in), Coeff(U_in) S₁ + Coeff(E_in))`
excluding `pk` and `S_init` (`construction.tex`). -/
def CircPRMReal1 {a n₀ : ℕ} (cfg : EncodingConfig a n₀) :
    FinDist (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
             LevelEvk a n₀ cfg × LevelEvk a n₀ cfg) :=
  (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S₁ =>
    (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S₂ =>
      (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid₁ =>
        (FinDist.unifType (Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid₂ =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            S₁ (fun _ => 0)).bind fun sample_in =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₂ (cfg.F_xor S₁)).bind fun K_xor₁ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S_mid₁ (cfg.F_ref S₁)).bind fun K_ref₁ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₂ (cfg.F_nand S_mid₁)).bind fun K_nand₁ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₁ (cfg.F_xor S₂)).bind fun K_xor₂ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S_mid₂ (cfg.F_ref S₂)).bind fun K_ref₂ =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              S₁ (cfg.F_nand S_mid₂)).map fun K_nand₂ =>
              (sample_in,
               { K_xor := K_xor₁, K_ref := K_ref₁, K_nand := K_nand₁ },
               { K_xor := K_xor₂, K_ref := K_ref₂, K_nand := K_nand₂ })

/-- Uniform challenge distribution of Assumption 6.6(1) (`def:circ-prm`(1)). -/
def CircPRMUnif1 {a n₀ : ℕ} (cfg : EncodingConfig a n₀) :
    FinDist (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
             LevelEvk a n₀ cfg × LevelEvk a n₀ cfg) :=
  (FinDist.unifType _).bind fun sample_in =>
    (FinDist.unifType _).bind fun K_xor₁ =>
    (FinDist.unifType _).bind fun K_ref₁ =>
    (FinDist.unifType _).bind fun K_nand₁ =>
    (FinDist.unifType _).bind fun K_xor₂ =>
    (FinDist.unifType _).bind fun K_ref₂ =>
    (FinDist.unifType _).map fun K_nand₂ =>
      (sample_in,
       { K_xor := K_xor₁, K_ref := K_ref₁, K_nand := K_nand₁ },
       { K_xor := K_xor₂, K_ref := K_ref₂, K_nand := K_nand₂ })

/-- **Assumption 6.6(1)** (`def:circ-prm`(1), 2-Circular / KDM Security of PRM-LPN for `SchemeFHE`). -/
def CircPRMAssumption1
    (cfgFamily : ∀ (a n₀ : ℕ), EncodingConfig a n₀) (𝓜 : CompModel) : Prop :=
  ∀ C_m : ℕ, 1 ≤ C_m →
    ∃ (η : ℝ) (n_min : ℕ), 0 < η ∧ 1 ≤ n_min ∧
      ∀ (a n₀ : ℕ),
        let cfg := cfgFamily a n₀
        n_min ≤ 2 ^ a →
        Even cfg.dStar → 4 ≤ cfg.dStar → cfg.dStar ≤ a →
        n₀ + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ C_m →
        (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj ≤ (2 ^ a) ^ C_m →
        (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand ≤ (2 ^ a) ^ C_m →
        ∀ D : FinDist.Distinguisher
            (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
             LevelEvk a n₀ cfg × LevelEvk a n₀ cfg),
          𝓜.Admissible D →
          FinDist.adv (CircPRMReal1 cfg) (CircPRMUnif1 cfg) D.acc ≤
            ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar)


/-! ### 1. Exact XOR and NAND Majority Evaluation Semantics for Two-Block One-Hot Encoding (`Construction.lean`) -/

/-- Exact two-block one-hot majority-XOR evaluation identity complementing `prop_two_block`
(`Proposition 6.4`, `construction.tex:113-121`). -/
theorem eval_twoBlockXorPoly {a r : ℕ} (hr : 1 ≤ r)
    (S : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
    (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a))
    (sel : Fin (2 ^ r - 1) × Fin (2 ^ a) → Fin (2 ^ a)) :
    (twoBlockXorPoly (2 ^ (r - 1)) S j).eval
        (packTwoCtVars ct₀ ct₁ (encodeTwoBlockOneHot sel)) =
      majBool (fun t : Fin (2 ^ r - 1) => ctPhase S ct₀ (sel (t, j))) +
      majBool (fun t : Fin (2 ^ r - 1) => ctPhase S ct₁ (sel (t, j))) := by
  unfold twoBlockXorPoly
  rw [BoolPoly.eval_add, eval_pullbackPoly, eval_pullbackPoly,
    packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb,
    (prop_two_block a).2.2.2.2.2.1 hr S j ct₀ sel,
    (prop_two_block a).2.2.2.2.2.1 hr S j ct₁ sel]

/-- Exact two-block one-hot majority-NAND evaluation identity complementing `prop_two_block`
(`Proposition 6.4`, `construction.tex:113-121`). -/
theorem eval_twoBlockNandPoly {a r' : ℕ} (hr' : 1 ≤ r')
    (S_mid : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) (j : Fin (2 ^ a))
    (ct₀ ct₁ : Ct (2 ^ a) (2 ^ a))
    (sel : Fin (2 ^ r' - 1) × Fin (2 ^ a) → Fin (2 ^ a)) :
    (twoBlockNandPoly (2 ^ (r' - 1)) S_mid j).eval
        (packTwoCtVars ct₀ ct₁ (encodeTwoBlockOneHot sel)) =
      1 + majBool (fun t : Fin (2 ^ r' - 1) => ctPhase S_mid ct₀ (sel (t, j))) *
          majBool (fun t : Fin (2 ^ r' - 1) => ctPhase S_mid ct₁ (sel (t, j))) := by
  unfold twoBlockNandPoly
  rw [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_mul,
    eval_pullbackPoly, eval_pullbackPoly,
    packTwoCtVars_comp_xorFirstRefEmb, packTwoCtVars_comp_xorSecondRefEmb,
    (prop_two_block a).2.2.2.2.2.1 hr' S_mid j ct₀ sel,
    (prop_two_block a).2.2.2.2.2.1 hr' S_mid j ct₁ sel]

/-- For all `8 ≤ a` and `dStar ≤ a`, `prmHMask a * dStar ≤ 2 ^ a`. -/
lemma prmHMask_mul_le_two_pow {a dStar : ℕ} (ha : 8 ≤ a) (hd : dStar ≤ a) :
    prmHMask a * dStar ≤ 2 ^ a := by
  have hL : prmLSum a ≤ a ^ 3 := by
    unfold prmLSum
    have : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a (by omega)
    omega
  have hclog : Nat.clog 2 (prmLSum a) ≤ 3 * a := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    calc
      prmLSum a ≤ a ^ 3 := hL
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have hh_le : prmHMask a ≤ 3 * a + 3 := by
    unfold prmHMask
    omega
  have hind : ∀ k : ℕ, (3 * (8 + k) + 3) * (8 + k) ≤ 2 ^ (8 + k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hstep : (3 * (8 + (k + 1)) + 3) * (8 + (k + 1)) ≤
            2 * ((3 * (8 + k) + 3) * (8 + k)) := by nlinarith
        calc
          (3 * (8 + (k + 1)) + 3) * (8 + (k + 1))
            ≤ 2 * ((3 * (8 + k) + 3) * (8 + k)) := hstep
          _ ≤ 2 * 2 ^ (8 + k) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (8 + (k + 1)) := by
            rw [(pow_succ' 2 (8 + k)).symm, Nat.add_assoc]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  have hsq_le : (3 * a + 3) * a ≤ 2 ^ a := by rw [hk]; exact hind k
  exact (Nat.mul_le_mul hh_le hd).trans hsq_le

/-! ### 3. Paper-Domain Circular / KDM Security Assumptions (`Construction.lean` & `WallaceBoot.lean`) -/

/-- **Assumption 6.6(1) Restricted Strictly to the Paper's Assumption 4.2 / Algorithm 1 Domain**
(`construction.tex:212-220`, `hardness.tex:40`):
Restricts `CircPRMAssumption1` strictly to `(a, n₀)` in the paper's calibrated PRM-LPN domain:
`8 ≤ a`, `2^a < n₀`, `cfg.h_mask = prmHMask a`, `cfg.L_sum = prmLSum a`, `Even cfg.dStar`,
`4 ≤ cfg.dStar ≤ a`, and `2^a + cfg.h_mask * cfg.dStar ≤ m_op ≤ (2^a)^{C_m}` across all four
tables `m_in, m_ref, m_xor, m_nand`. -/
def CircPRMAssumption1Paper
    (cfgFamily : ∀ (a n₀ : ℕ), EncodingConfig a n₀) (𝓜 : CompModel) : Prop :=
  ∀ C_m : ℕ, 1 ≤ C_m →
    ∃ (η : ℝ) (n_min : ℕ), 0 < η ∧ 1 ≤ n_min ∧
      ∀ (a n₀ : ℕ),
        let cfg := cfgFamily a n₀
        n_min ≤ 2 ^ a →
        8 ≤ a → 2 ^ a < n₀ →
        cfg.h_mask = prmHMask a → cfg.L_sum = prmLSum a →
        Even cfg.dStar → 4 ≤ cfg.dStar → cfg.dStar ≤ a →
        2 ^ a + cfg.h_mask * cfg.dStar ≤ n₀ + 2 ^ a + cfg.r_maj →
        n₀ + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ C_m →
        2 ^ a + cfg.h_mask * cfg.dStar ≤ 2 ^ a + 2 ^ a + cfg.r_maj →
        2 ^ a + 2 ^ a + cfg.r_maj ≤ (2 ^ a) ^ C_m →
        2 ^ a + cfg.h_mask * cfg.dStar ≤ (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj →
        (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_maj ≤ (2 ^ a) ^ C_m →
        2 ^ a + cfg.h_mask * cfg.dStar ≤ (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand →
        (2 ^ a + 2 ^ a) + (2 ^ a + 2 ^ a) + cfg.r_nand ≤ (2 ^ a) ^ C_m →
        ∀ D : FinDist.Distinguisher
            (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
             LevelEvk a n₀ cfg × LevelEvk a n₀ cfg),
          𝓜.Admissible D →
          FinDist.adv (CircPRMReal1 cfg) (CircPRMUnif1 cfg) D.acc ≤
            ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar)

/-- `CircPRMAssumption1` implies `CircPRMAssumption1Paper`, and on any standard calibrated family
(`h_mask = prmHMask a`, `L_sum = prmLSum a`) all four lower bounds `2^a + D* ≤ m_op` hold
automatically once `8 ≤ a`, `2^a < n₀`, and `dStar ≤ a`. -/
theorem circPRMAssumption1_imp_paper
    {cfgFamily : ∀ (a n₀ : ℕ), EncodingConfig a n₀} {𝓜 : CompModel}
    (h : CircPRMAssumption1 cfgFamily 𝓜) :
    CircPRMAssumption1Paper cfgFamily 𝓜 := by
  intro C_m hCm
  obtain ⟨η, n_min, hη, hn_min, hbound⟩ := h C_m hCm
  refine ⟨η, n_min, hη, hn_min, ?_⟩
  intro a n₀ _cfg hn _ _ _ _ hev hd4 hda _ hm_in _ _ _ hm_xor _ hm_nand D hD
  exact hbound a n₀ hn hev hd4 hda hm_in hm_xor hm_nand D hD


end RMCompactHE
