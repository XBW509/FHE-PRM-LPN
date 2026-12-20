/-
  RMCompactHE/WallaceBoot.lean
  Section 6.4 (Bootstrapped FHE via Logarithmic-Depth Carry-Save Decryption Circuit):
  - Proposition 6.5 (`prop_wallace_boot`, `prop:wallace-boot`):
    Compiles `S_gate ↦ Dec(S_gate, ct)` on `n² = 2^{2a}` key bits (`a ≥ 1`) into an explicit
    fan-in-2 `{XOR, NAND}` `LayeredCircuit (2^a * 2^a) (bootDepth a)` of depth
    `bootDepth a ≤ 3 * ⌈a / log₂(3/2)⌉ + 4 * a + (3 * clog₂(a + 1) + 10) = O(log n)`
    and size `O(n²)`, via depth-`a` parity trees, 3-level carry-save full-adder stages with
    offset `Δ_bias = (3/2) n - 1`, and a logarithmic-depth parallel-prefix Kogge–Stone carry tree.
  - `SchemeBoot` (`mkBootFHEScheme`): Gentry-bootstrapped multi-hop FHE over `𝔽₂`.
  - Assumption 6.6(2) (`CircPRMAssumption2`, `def:circ-prm`(2)): Circular / KDM security of
    PRM-LPN for the bootstrapping evaluation key `(sample_in, evk_{1..L_boot+1}, bk)`.
-/
import RMCompactHE.Construction

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

private lemma ite_congr_iff_wb {P Q : Prop} [Decidable P] [Decidable Q]
    {α : Type*} {a b : α} (hiff : P ↔ Q) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases h : P
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hq => h (hiff.mpr hq))]

/-! ## Compositional Multi-Output Layered Boolean Circuits (`MultiCircuit`) -/

/-- Inductive multi-output layered Boolean circuit from `w₀` input wires to `w₁` output wires
in depth `L`, built by prepending layers from the front so that layer indexing aligns
definitionally with `LayeredCircuit.layerVals`. -/
inductive MultiCircuit : ℕ → ℕ → ℕ → Type where
  | nil (w : ℕ) : MultiCircuit w w 0
  | cons {w₀ w₁ w₂ L : ℕ} (first : Fin w₁ → GateOp w₀)
      (rest : MultiCircuit w₁ w₂ L) : MultiCircuit w₀ w₂ (L + 1)

namespace MultiCircuit

/-- Multi-output plaintext evaluation of a `MultiCircuit`. -/
def eval : ∀ {w₀ w₁ L : ℕ}, MultiCircuit w₀ w₁ L → (Fin w₀ → F2) → (Fin w₁ → F2)
  | _, _, 0, .nil _, inp => inp
  | _, _, _ + 1, .cons first rest, inp =>
      rest.eval (fun j => LayeredCircuit.evalGate inp (first j))

/-- Total number of gates across all `L` layers. -/
def size : ∀ {w₀ w₁ L : ℕ}, MultiCircuit w₀ w₁ L → ℕ
  | _, _, 0, .nil _ => 0
  | _, _, _ + 1, .cons (w₁ := w₁) _ rest => w₁ + rest.size

/-- Single depth-1 layer of parallel gates. -/
def oneStep {w₀ w₁ : ℕ} (layer : Fin w₁ → GateOp w₀) : MultiCircuit w₀ w₁ 1 :=
  .cons layer (.nil w₁)

@[simp]
lemma eval_oneStep {w₀ w₁ : ℕ} (layer : Fin w₁ → GateOp w₀) (inp : Fin w₀ → F2) :
    (oneStep layer).eval inp = fun j => LayeredCircuit.evalGate inp (layer j) := rfl

@[simp]
lemma size_oneStep {w₀ w₁ : ℕ} (layer : Fin w₁ → GateOp w₀) :
    (oneStep layer).size = w₁ := Nat.add_zero w₁

/-- Cast depth index along a propositional equality `L = L'`. -/
def castDepth {w₀ w₁ L L' : ℕ} (h : L = L') (C : MultiCircuit w₀ w₁ L) :
    MultiCircuit w₀ w₁ L' :=
  h ▸ C

@[simp]
lemma eval_castDepth {w₀ w₁ L L' : ℕ} (h : L = L') (C : MultiCircuit w₀ w₁ L)
    (inp : Fin w₀ → F2) :
    (C.castDepth h).eval inp = C.eval inp := by
  subst h; rfl

@[simp]
lemma size_castDepth {w₀ w₁ L L' : ℕ} (h : L = L') (C : MultiCircuit w₀ w₁ L) :
    (C.castDepth h).size = C.size := by
  subst h; rfl

/-- Sequential composition of `C₁ : MultiCircuit w₀ w₁ L₁` and `C₂ : MultiCircuit w₁ w₂ L₂`. -/
def seq : ∀ {w₀ w₁ w₂ L₁ L₂ : ℕ},
    MultiCircuit w₀ w₁ L₁ → MultiCircuit w₁ w₂ L₂ → MultiCircuit w₀ w₂ (L₁ + L₂)
  | _, _, _, 0, L₂, .nil _, C₂ => C₂.castDepth (Nat.zero_add L₂).symm
  | _, _, _, L₁ + 1, L₂, .cons first rest, C₂ =>
      (MultiCircuit.cons first (rest.seq C₂)).castDepth (Nat.succ_add L₁ L₂).symm

@[simp]
lemma eval_seq {w₀ w₁ w₂ L₁ L₂ : ℕ}
    (C₁ : MultiCircuit w₀ w₁ L₁) (C₂ : MultiCircuit w₁ w₂ L₂) (inp : Fin w₀ → F2) :
    (C₁.seq C₂).eval inp = C₂.eval (C₁.eval inp) := by
  induction C₁ with
  | nil _ => simp [seq, eval]
  | cons first rest ih =>
      simp only [seq, eval_castDepth, eval]
      exact ih C₂ _

@[simp]
lemma size_seq {w₀ w₁ w₂ L₁ L₂ : ℕ}
    (C₁ : MultiCircuit w₀ w₁ L₁) (C₂ : MultiCircuit w₁ w₂ L₂) :
    (C₁.seq C₂).size = C₁.size + C₂.size := by
  induction C₁ with
  | nil _ => simp [seq, size]
  | cons first rest ih =>
      simp only [seq, size_castDepth, size, ih]
      omega

/-- Width profile `Fin (L + 1) → ℕ` for compiling `MultiCircuit` to `LayeredCircuit`. -/
def mcWidth : ∀ {w₀ w₁ L : ℕ}, MultiCircuit w₀ w₁ L → Fin (L + 1) → ℕ
  | w, _, 0, .nil _ => fun _ => w
  | w₀, _, _ + 1, .cons _ rest =>
      fun t => match t with
        | ⟨0, _⟩ => w₀
        | ⟨k + 1, hk⟩ => rest.mcWidth ⟨k, Nat.lt_of_succ_lt_succ hk⟩

lemma mcWidth_zero_mk : ∀ {w₀ w₁ L : ℕ} (C : MultiCircuit w₀ w₁ L) (h0 : 0 < L + 1),
    C.mcWidth ⟨0, h0⟩ = w₀
  | _, _, 0, .nil _, _ => rfl
  | _, _, _ + 1, .cons _ _, _ => rfl

lemma mcWidth_zero {w₀ w₁ L : ℕ} (C : MultiCircuit w₀ w₁ L) : C.mcWidth 0 = w₀ :=
  C.mcWidth_zero_mk (Nat.zero_lt_succ L)

lemma mcWidth_last : ∀ {w₀ w₁ L : ℕ} (C : MultiCircuit w₀ w₁ L),
    C.mcWidth (Fin.last L) = w₁
  | _, _, 0, .nil _ => rfl
  | _, _, _ + 1, .cons _ rest => rest.mcWidth_last

/-- Gate-layer assignment for compiling `MultiCircuit` to `LayeredCircuit`. -/
def mcGates : ∀ {w₀ w₁ L : ℕ} (C : MultiCircuit w₀ w₁ L) (τ : Fin L),
    Fin (C.mcWidth τ.succ) → GateOp (C.mcWidth τ.castSucc)
  | _, _, 0, .nil _, τ => Fin.elim0 τ
  | _, _, L + 1, .cons first rest, ⟨0, _⟩ =>
      fun j => first (Fin.cast (rest.mcWidth_zero_mk (Nat.zero_lt_succ L)) j)
  | _, _, _ + 1, .cons _ rest, ⟨k + 1, hk⟩ =>
      rest.mcGates ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Compile `C : MultiCircuit μ w_out L` with selected output wire `outIdx : Fin w_out`
into a single-output `LayeredCircuit μ L`. -/
def toLayered {μ w_out L : ℕ} (C : MultiCircuit μ w_out L)
    (hw : 0 < w_out) (outIdx : Fin w_out) : LayeredCircuit μ L where
  width := C.mcWidth
  width_zero := C.mcWidth_zero
  width_last_pos := by rw [C.mcWidth_last]; exact hw
  gates := C.mcGates
  outWire := Fin.cast C.mcWidth_last.symm outIdx

private lemma mcSize_eq {μ w_out L : ℕ} (C : MultiCircuit μ w_out L) :
    (∑ τ : Fin L, C.mcWidth τ.succ) = C.size := by
  induction C with
  | nil _ => simp [size]
  | @cons w₀ w₁ w₂ L first rest ih =>
      rw [Fin.sum_univ_succ]
      have h0 : (MultiCircuit.cons first rest).mcWidth (0 : Fin (L + 1)).succ = w₁ :=
        rest.mcWidth_zero_mk (Nat.zero_lt_succ L)
      have htail :
          (∑ i : Fin L, (MultiCircuit.cons first rest).mcWidth i.succ.succ) =
          ∑ i : Fin L, rest.mcWidth i.succ := rfl
      rw [h0, htail, ih]
      rfl

lemma size_toLayered {μ w_out L : ℕ} (C : MultiCircuit μ w_out L)
    (hw : 0 < w_out) (outIdx : Fin w_out) :
    (C.toLayered hw outIdx).size = C.size :=
  C.mcSize_eq

private lemma layerVals_cons {w₀ w₁ w₂ L : ℕ}
    (first : Fin w₁ → GateOp w₀) (rest : MultiCircuit w₁ w₂ L)
    (hw : 0 < w₂) (outIdx : Fin w₂) (inp : Fin w₀ → F2) :
    ∀ (k : ℕ) (hk : k < L + 1),
      ((MultiCircuit.cons first rest).toLayered hw outIdx).layerVals inp
        ⟨k + 1, Nat.succ_lt_succ hk⟩ =
      (rest.toLayered hw outIdx).layerVals
        (fun j => LayeredCircuit.evalGate inp (first j)) ⟨k, hk⟩
  | 0, hk => by
      ext j
      simp only [LayeredCircuit.layerVals, toLayered, mcGates]
      rfl
  | k + 1, hk => by
      have ih := layerVals_cons first rest hw outIdx inp k (Nat.lt_of_succ_lt hk)
      ext j
      conv_lhs => rw [LayeredCircuit.layerVals]
      conv_rhs => rw [LayeredCircuit.layerVals]
      exact congrArg
        (fun v => LayeredCircuit.evalGate v (rest.mcGates ⟨k, Nat.lt_succ_iff.mp hk⟩ j)) ih

lemma eval_toLayered {μ w_out L : ℕ} (C : MultiCircuit μ w_out L)
    (hw : 0 < w_out) (outIdx : Fin w_out) (inp : Fin μ → F2) :
    (C.toLayered hw outIdx).eval inp = C.eval inp outIdx := by
  induction C with
  | nil w =>
      rw [LayeredCircuit.eval]
      unfold Fin.last
      rw [LayeredCircuit.layerVals]
      simp [toLayered, eval]
      rfl
  | @cons w₀ w₁ w₂ L first rest ih =>
      have hstep := congrFun
        (layerVals_cons first rest hw outIdx inp L (Nat.lt_succ_self L))
        (Fin.cast rest.mcWidth_last.symm outIdx)
      exact hstep.trans (ih hw outIdx (fun j => LayeredCircuit.evalGate inp (first j)))

end MultiCircuit

/-! ## Binary Arithmetic Helpers for Carry-Save and Kogge–Stone Addition -/

/-- Natural-number `{0, 1}` value of a bit `b : F2`. -/
def bitNat (b : F2) : ℕ :=
  if b = 1 then 1 else 0

@[simp] lemma bitNat_zero : bitNat 0 = 0 := by decide
@[simp] lemma bitNat_one : bitNat 1 = 1 := by decide

lemma bitNat_le_one (b : F2) : bitNat b ≤ 1 := by
  unfold bitNat; split_ifs <;> omega

lemma wt_eq_sum_bitNat {n : ℕ} (y : Fin n → F2) :
    wt y = ∑ j : Fin n, bitNat (y j) := by
  unfold wt bitNat
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases f2_eq_zero_or_one (y j) with h | h <;> simp [h]

/-- Exact 3-to-2 full-adder identity over `{XOR, NAND}`:
`sum = x + y + z` and `carry = NAND(NAND(x, y), NAND(x + y, z))` satisfy
`bitNat x + bitNat y + bitNat z = bitNat sum + 2 * bitNat carry` (`construction.tex`). -/
lemma fullAdder_spec (x y z : F2) :
    bitNat x + bitNat y + bitNat z =
      bitNat ((x + y) + z) + 2 * bitNat (1 + (1 + x * y) * (1 + (x + y) * z)) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Binary expansion of any natural number `m < 2^K` across bits `0, ..., K - 1`. -/
lemma sum_testBit_two_pow : ∀ (K m : ℕ), m < 2 ^ K →
    (∑ c : Fin K, (if m.testBit c.1 then 1 else 0) * 2 ^ c.1) = m
  | 0, m, hm => by
      have hm0 : m = 0 := by simpa using hm
      subst hm0; simp
  | K + 1, m, hm => by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have hdiv_lt : m / 2 < 2 ^ K := by
        rw [pow_succ'] at hm; omega
      have ih := sum_testBit_two_pow K (m / 2) hdiv_lt
      have hsucc : ∀ c : Fin K, m.testBit (c.1 + 1) = (m / 2).testBit c.1 := fun c => by
        rw [Nat.testBit_succ]
      have htail :
          (∑ i : Fin K, (if m.testBit (i.1 + 1) then 1 else 0) * 2 ^ (i.1 + 1)) =
          2 * (m / 2) := by
        calc
          (∑ i : Fin K, (if m.testBit (i.1 + 1) then 1 else 0) * 2 ^ (i.1 + 1))
            = ∑ i : Fin K, 2 * ((if (m / 2).testBit i.1 then 1 else 0) * 2 ^ i.1) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hsucc i, pow_succ']; ring
          _ = 2 * ∑ i : Fin K, (if (m / 2).testBit i.1 then 1 else 0) * 2 ^ i.1 := by
                rw [← Finset.mul_sum]
          _ = 2 * (m / 2) := by rw [ih]
      rw [htail]
      change (if m.testBit 0 then 1 else 0) + 2 * (m / 2) = m
      rw [Nat.testBit_zero]
      have hmod2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases hmod2 with h | h <;> simp [h] <;> omega

/-! ## Stage 0 & Stage 1: Constant Synthesis and Depth-`a` Binary Parity `XOR` Trees -/

/-- Flatten a key matrix `S_gate ∈ 𝔽₂^{n × n}` into `Fin (n * n) → F2`. -/
def flattenKey {n : ℕ} (S_gate : Matrix (Fin n) (Fin n) F2) : Fin (n * n) → F2 :=
  fun k =>
    let ij := finProdFinEquiv.symm k
    S_gate ij.1 ij.2

/-- Stage 0 (depth `2`): appends constant wires `0` (at `Fin.natAdd w 0`) and `1` (at `Fin.natAdd w 1`)
to `w ≥ 1` input wires using `x_0 ⊕ x_0 = 0` and `NAND(0, 0) = 1`. -/
def constSynth (w : ℕ) (hw : 1 ≤ w) : MultiCircuit w (w + 2) 2 :=
  let step0 : Fin (w + 1) → GateOp w :=
    Fin.addCases (fun i => .pass i) (fun _ => .xorGate ⟨0, hw⟩ ⟨0, hw⟩)
  let zIdx : Fin (w + 1) := Fin.natAdd w (0 : Fin 1)
  let step1 : Fin ((w + 1) + 1) → GateOp (w + 1) :=
    Fin.addCases (fun i => .pass i) (fun _ => .nandGate zIdx zIdx)
  ((MultiCircuit.oneStep step0).seq (MultiCircuit.oneStep step1)).castDepth rfl

lemma eval_constSynth {w : ℕ} (hw : 1 ≤ w) (inp : Fin w → F2) :
    (∀ i : Fin w, (constSynth w hw).eval inp (Fin.castAdd 2 i) = inp i) ∧
    (constSynth w hw).eval inp (Fin.natAdd w (0 : Fin 2)) = 0 ∧
    (constSynth w hw).eval inp (Fin.natAdd w (1 : Fin 2)) = 1 := by
  unfold constSynth
  simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h1 : (Fin.castAdd 2 i : Fin (w + 2)) = Fin.castAdd 1 (Fin.castAdd 1 i) :=
      Fin.ext rfl
    rw [h1, Fin.addCases_left]
    dsimp only [LayeredCircuit.evalGate]
    rw [Fin.addCases_left]
  · have h1 : (Fin.natAdd w (0 : Fin 2) : Fin (w + 2)) =
        Fin.castAdd 1 (Fin.natAdd w (0 : Fin 1)) := by
      ext; simp
    rw [h1, Fin.addCases_left]
    dsimp only [LayeredCircuit.evalGate]
    rw [Fin.addCases_right]
    dsimp only [LayeredCircuit.evalGate]
    exact f2_add_self _
  · have h1 : (Fin.natAdd w (1 : Fin 2) : Fin (w + 2)) =
        Fin.natAdd (w + 1) (0 : Fin 1) := by
      ext; simp
    rw [h1, Fin.addCases_right]
    dsimp only [LayeredCircuit.evalGate]
    rw [Fin.addCases_right]
    dsimp only [LayeredCircuit.evalGate]
    rw [f2_add_self]
    decide

lemma size_constSynth (w : ℕ) (hw : 1 ≤ w) :
    (constSynth w hw).size = 2 * w + 3 := by
  unfold constSynth
  simp only [MultiCircuit.size_castDepth, MultiCircuit.size_seq, MultiCircuit.size_oneStep]
  omega

/-- Leaf selection layer (depth `1`) for `ct = (u, v) ∈ Ct (2^a) (2^a)`:
prepares `(2^a) * (2^a)` leaf wires `(j, i)` (ordered with `j` major, `i` minor via `finProdFinEquiv`)
plus the 2 constant wires `(0, 1)`, such that for every `j : Fin (2^a)`,
`∑ i : Fin (2^a), leaf(j, i) = ctPhase S_gate ct j` (`construction.tex`). -/
def leafSelect (a : ℕ) (ct : Ct (2 ^ a) (2 ^ a)) :
    MultiCircuit (2 ^ a * 2 ^ a + 2) (2 ^ a * 2 ^ a + 2) 1 :=
  let N := 2 ^ a * 2 ^ a
  let zeroW : Fin (N + 2) := Fin.natAdd N (0 : Fin 2)
  let oneW : Fin (N + 2) := Fin.natAdd N (1 : Fin 2)
  let keyW (i j : Fin (2 ^ a)) : Fin (N + 2) := Fin.castAdd 2 (finProdFinEquiv (i, j))
  MultiCircuit.oneStep <| Fin.addCases
    (fun k : Fin N =>
      let ji := finProdFinEquiv.symm k
      let j := ji.1
      let i := ji.2
      if i.1 = 0 then
        if ct.1 i = 1 then
          if ct.2 j = 1 then .xorGate oneW (keyW i j) else .pass (keyW i j)
        else
          if ct.2 j = 1 then .pass oneW else .pass zeroW
      else
        if ct.1 i = 1 then .pass (keyW i j) else .pass zeroW)
    (fun c : Fin 2 => .pass (Fin.natAdd N c))

lemma eval_leafSelect {a : ℕ} (ct : Ct (2 ^ a) (2 ^ a))
    (S_gate : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)
    (st : Fin (2 ^ a * 2 ^ a + 2) → F2)
    (hst_key : ∀ k : Fin (2 ^ a * 2 ^ a), st (Fin.castAdd 2 k) = flattenKey S_gate k)
    (hst_z : st (Fin.natAdd (2 ^ a * 2 ^ a) (0 : Fin 2)) = 0)
    (hst_o : st (Fin.natAdd (2 ^ a * 2 ^ a) (1 : Fin 2)) = 1) :
    let out := (leafSelect a ct).eval st
    (∀ j : Fin (2 ^ a),
      (∑ i : Fin (2 ^ a), out (Fin.castAdd 2 (finProdFinEquiv (j, i)))) =
        ctPhase S_gate ct j) ∧
    out (Fin.natAdd (2 ^ a * 2 ^ a) (0 : Fin 2)) = 0 ∧
    out (Fin.natAdd (2 ^ a * 2 ^ a) (1 : Fin 2)) = 1 := by
  dsimp only
  have hleaf_val : ∀ (j i : Fin (2 ^ a)),
      (leafSelect a ct).eval st (Fin.castAdd 2 (finProdFinEquiv (j, i))) =
        (if i.1 = 0 then ct.2 j else 0) + ct.1 i * S_gate i j := by
    intro j i
    unfold leafSelect
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply]
    have hkey : st (Fin.castAdd 2 (finProdFinEquiv (i, j))) = S_gate i j := by
      rw [hst_key]; simp [flattenKey]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, if_pos hi0]
      rcases f2_eq_zero_or_one (ct.1 i) with hu | hu <;>
        rcases f2_eq_zero_or_one (ct.2 j) with hv | hv <;>
        simp [hu, hv, LayeredCircuit.evalGate, hkey, hst_z, hst_o]
    · rw [if_neg hi0, if_neg hi0, zero_add]
      rcases f2_eq_zero_or_one (ct.1 i) with hu | hu <;>
        simp [hu, LayeredCircuit.evalGate, hkey, hst_z]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp_rw [hleaf_val j]
    rw [Finset.sum_add_distrib]
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    have hsum_v : (∑ i : Fin (2 ^ a), if i.1 = 0 then ct.2 j else 0) = ct.2 j := by
      rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (2 ^ a))]
      · simp
      · intro i _ hne
        have : i.1 ≠ 0 := fun h => hne (Fin.ext h)
        rw [if_neg this]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum_v]
    unfold ctPhase
    congr 1
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · unfold leafSelect
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate, hst_z]
  · unfold leafSelect
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate, hst_o]

/-- One binary `XOR` tree halving layer: reduces `2^a * 2^{m+1}` data wires to `2^a * 2^m` data wires
(preserving the 2 constant wires `0, 1`) while preserving per-`j` parities. -/
def xorHalveStep (a m : ℕ) :
    MultiCircuit (2 ^ a * 2 ^ (m + 1) + 2) (2 ^ a * 2 ^ m + 2) 1 :=
  let N_in := 2 ^ a * 2 ^ (m + 1)
  let N_out := 2 ^ a * 2 ^ m
  have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']; ring
  MultiCircuit.oneStep <| Fin.addCases
    (fun k : Fin N_out =>
      let jr := finProdFinEquiv.symm k
      let j := jr.1
      let r := jr.2
      let iL : Fin (2 ^ (m + 1)) := Fin.cast hpow (Fin.castAdd (2 ^ m) r)
      let iR : Fin (2 ^ (m + 1)) := Fin.cast hpow (Fin.natAdd (2 ^ m) r)
      .xorGate (Fin.castAdd 2 (finProdFinEquiv (j, iL)))
               (Fin.castAdd 2 (finProdFinEquiv (j, iR))))
    (fun c : Fin 2 => .pass (Fin.natAdd N_in c))

lemma eval_xorHalveStep {a m : ℕ} (st : Fin (2 ^ a * 2 ^ (m + 1) + 2) → F2) :
    let out := (xorHalveStep a m).eval st
    (∀ j : Fin (2 ^ a),
      (∑ r : Fin (2 ^ m), out (Fin.castAdd 2 (finProdFinEquiv (j, r)))) =
        ∑ i : Fin (2 ^ (m + 1)), st (Fin.castAdd 2 (finProdFinEquiv (j, i)))) ∧
    out (Fin.natAdd (2 ^ a * 2 ^ m) (0 : Fin 2)) =
      st (Fin.natAdd (2 ^ a * 2 ^ (m + 1)) (0 : Fin 2)) ∧
    out (Fin.natAdd (2 ^ a * 2 ^ m) (1 : Fin 2)) =
      st (Fin.natAdd (2 ^ a * 2 ^ (m + 1)) (1 : Fin 2)) := by
  dsimp only
  have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']; ring
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hout : ∀ r : Fin (2 ^ m),
        (xorHalveStep a m).eval st (Fin.castAdd 2 (finProdFinEquiv (j, r))) =
          st (Fin.castAdd 2 (finProdFinEquiv (j, Fin.cast hpow (Fin.castAdd (2 ^ m) r)))) +
          st (Fin.castAdd 2 (finProdFinEquiv (j, Fin.cast hpow (Fin.natAdd (2 ^ m) r)))) := by
      intro r
      unfold xorHalveStep
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        LayeredCircuit.evalGate]
    simp_rw [hout]
    rw [Finset.sum_add_distrib]
    let f : Fin (2 ^ (m + 1)) → F2 := fun i => st (Fin.castAdd 2 (finProdFinEquiv (j, i)))
    have hsplit :
        (∑ i : Fin (2 ^ (m + 1)), f i) =
        (∑ i' : Fin (2 ^ m + 2 ^ m), f (Fin.cast hpow i')) :=
      Fintype.sum_equiv (finCongr hpow.symm) _ _ (fun i => by simp)
    rw [show (∑ i : Fin (2 ^ (m + 1)), st (Fin.castAdd 2 (finProdFinEquiv (j, i)))) =
        ∑ i : Fin (2 ^ (m + 1)), f i from rfl, hsplit, Fin.sum_univ_add]
  · unfold xorHalveStep
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate]
  · unfold xorHalveStep
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate]

/-- `k`-level binary `XOR` tree reducing `2^a * 2^k` leaves down to `2^a * 1` parities. -/
def xorTreeStages (a : ℕ) : ∀ k : ℕ,
    MultiCircuit (2 ^ a * 2 ^ k + 2) (2 ^ a * 2 ^ 0 + 2) k
  | 0 => .nil _
  | k + 1 =>
      ((xorHalveStep a k).seq (xorTreeStages a k)).castDepth (Nat.add_comm 1 k)

lemma eval_xorTreeStages (a : ℕ) :
    ∀ (k : ℕ) (st : Fin (2 ^ a * 2 ^ k + 2) → F2),
      let out := (xorTreeStages a k).eval st
      (∀ j : Fin (2 ^ a),
        out (Fin.castAdd 2 (finProdFinEquiv (j, (0 : Fin 1)))) =
          ∑ i : Fin (2 ^ k), st (Fin.castAdd 2 (finProdFinEquiv (j, i)))) ∧
      out (Fin.natAdd (2 ^ a * 2 ^ 0) (0 : Fin 2)) =
        st (Fin.natAdd (2 ^ a * 2 ^ k) (0 : Fin 2)) ∧
      out (Fin.natAdd (2 ^ a * 2 ^ 0) (1 : Fin 2)) =
        st (Fin.natAdd (2 ^ a * 2 ^ k) (1 : Fin 2))
  | 0, st => by
      dsimp only [xorTreeStages, MultiCircuit.eval]
      refine ⟨fun j => ?_, rfl, rfl⟩
      have huniv : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := rfl
      rw [huniv, Finset.sum_singleton]
  | k + 1, st => by
      dsimp only [xorTreeStages]
      rw [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq]
      have h1 := eval_xorHalveStep st
      have ih := eval_xorTreeStages a k ((xorHalveStep a k).eval st)
      refine ⟨fun j => (ih.1 j).trans (h1.1 j), ih.2.1.trans h1.2.1, ih.2.2.trans h1.2.2⟩

lemma size_xorTreeStages (a : ℕ) :
    ∀ k : ℕ, (xorTreeStages a k).size ≤ 2 ^ a * (2 ^ k - 1) + 2 * k
  | 0 => by simp [xorTreeStages, MultiCircuit.size]
  | k + 1 => by
      dsimp only [xorTreeStages]
      rw [MultiCircuit.size_castDepth, MultiCircuit.size_seq]
      have h1 : (xorHalveStep a k).size = 2 ^ a * 2 ^ k + 2 :=
        MultiCircuit.size_oneStep _
      have ih := size_xorTreeStages a k
      rw [h1]
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have hpow_eq : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
        rw [pow_succ']; omega
      calc
        (2 ^ a * 2 ^ k + 2) + (xorTreeStages a k).size
          ≤ (2 ^ a * 2 ^ k + 2) + (2 ^ a * (2 ^ k - 1) + 2 * k) := Nat.add_le_add_left ih _
        _ = 2 ^ a * (2 ^ k + (2 ^ k - 1)) + 2 * (k + 1) := by ring
        _ = 2 ^ a * (2 ^ (k + 1) - 1) + 2 * (k + 1) := by rw [hpow_eq]

/-! ## Stage 2: Wallace-Tree Carry-Save Adder (`3` Boolean Levels per Stage) -/

/-- Public carry-save threshold offset `Δ_bias = 3 * 2^{a - 1} - 1` (`construction.tex`). -/
def deltaBias (a : ℕ) : ℕ :=
  3 * 2 ^ (a - 1) - 1

lemma deltaBias_add_wt_lt {a : ℕ} (ha : 1 ≤ a) (y : Fin (2 ^ a) → F2) :
    wt y + deltaBias a < 2 ^ (a + 2) := by
  have hwt : wt y ≤ 2 ^ a := by
    unfold wt
    calc
      (Finset.univ.filter (fun j : Fin (2 ^ a) => y j ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin (2 ^ a))).card := Finset.card_le_univ _
      _ = 2 ^ a := by simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  unfold deltaBias
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hp3 : 2 ^ (m + 1 + 2) = 8 * 2 ^ m := by
    rw [pow_succ', pow_succ', hp1]; ring
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  simp only [Nat.add_sub_cancel]
  omega

lemma deltaBias_threshold_iff {a : ℕ} (ha : 1 ≤ a) (y : Fin (2 ^ a) → F2) :
    2 ^ (a + 1) ≤ wt y + deltaBias a ↔ 2 ^ a < 2 * wt y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  unfold deltaBias
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hp2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ', hp1]; ring
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  simp only [Nat.add_sub_cancel]
  omega

/-- Weighted integer value `∑_{c < W} (∑_{k < H} bitNat (wire(c, k))) * 2^c` of a `W × H` wire grid
(with 2 trailing constant wires `(0, 1)`). -/
def gridSum (W H : ℕ) (st : Fin (W * H + 2) → F2) : ℕ :=
  ∑ c : Fin W,
    (∑ k : Fin H, bitNat (st (Fin.castAdd 2 (finProdFinEquiv (c, k))))) * 2 ^ c.1

/-- Initialize the `(a + 2) × (2^a + 1)` carry-save grid from the `2^a` parity wires `y_j` and
constant wires `(0, 1)` (`construction.tex`). -/
def csInitStep (a : ℕ) :
    MultiCircuit (2 ^ a * 2 ^ 0 + 2) ((a + 2) * (2 ^ a + 1) + 2) 1 :=
  let N_in := 2 ^ a * 2 ^ 0
  let W := a + 2
  let H₀ := 2 ^ a + 1
  let zeroW : Fin (N_in + 2) := Fin.natAdd N_in (0 : Fin 2)
  let oneW : Fin (N_in + 2) := Fin.natAdd N_in (1 : Fin 2)
  let yW (j : Fin (2 ^ a)) : Fin (N_in + 2) :=
    Fin.castAdd 2 (finProdFinEquiv (j, (0 : Fin 1)))
  MultiCircuit.oneStep <| Fin.addCases
    (fun idx : Fin (W * H₀) =>
      let ck := finProdFinEquiv.symm idx
      let c := ck.1
      let k := ck.2
      if c.1 = 0 then
        if hk : k.1 < 2 ^ a then
          .pass (yW ⟨k.1, hk⟩)
        else
          if (deltaBias a).testBit 0 then .pass oneW else .pass zeroW
      else
        if k.1 = 0 then
          if (deltaBias a).testBit c.1 then .pass oneW else .pass zeroW
        else
          .pass zeroW)
    (fun c : Fin 2 => .pass (Fin.natAdd N_in c))

lemma eval_csInitStep {a : ℕ} (ha : 1 ≤ a)
    (y : Fin (2 ^ a) → F2)
    (st : Fin (2 ^ a * 2 ^ 0 + 2) → F2)
    (hy : ∀ j : Fin (2 ^ a), st (Fin.castAdd 2 (finProdFinEquiv (j, (0 : Fin 1)))) = y j)
    (hz : st (Fin.natAdd (2 ^ a * 2 ^ 0) (0 : Fin 2)) = 0)
    (ho : st (Fin.natAdd (2 ^ a * 2 ^ 0) (1 : Fin 2)) = 1) :
    let out := (csInitStep a).eval st
    gridSum (a + 2) (2 ^ a + 1) out = wt y + deltaBias a ∧
    out (Fin.natAdd ((a + 2) * (2 ^ a + 1)) (0 : Fin 2)) = 0 ∧
    out (Fin.natAdd ((a + 2) * (2 ^ a + 1)) (1 : Fin 2)) = 1 := by
  dsimp only
  have hcol0 :
      (∑ k : Fin (2 ^ a + 1),
        bitNat ((csInitStep a).eval st
          (Fin.castAdd 2 (finProdFinEquiv (⟨0, by omega⟩, k))))) =
      wt y + (if (deltaBias a).testBit 0 then 1 else 0) := by
    rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ j : Fin (2 ^ a),
          bitNat ((csInitStep a).eval st
            (Fin.castAdd 2 (finProdFinEquiv (⟨0, by omega⟩, j.castSucc))))) = wt y := by
      rw [wt_eq_sum_bitNat]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold csInitStep
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        Fin.val_castSucc, j.2, ↓reduceIte, ↓reduceDIte, LayeredCircuit.evalGate, hy]
    have hlast :
        bitNat ((csInitStep a).eval st
          (Fin.castAdd 2 (finProdFinEquiv (⟨0, by omega⟩, Fin.last (2 ^ a))))) =
        if (deltaBias a).testBit 0 then 1 else 0 := by
      unfold csInitStep
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        ↓reduceIte, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      by_cases hb : (deltaBias a).testBit 0
      · simp only [hb, ↓reduceIte, LayeredCircuit.evalGate, ho, bitNat_one]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, LayeredCircuit.evalGate, hz, bitNat_zero]
    rw [hinit, hlast]
  have hcol_pos : ∀ (c : Fin (a + 2)), c.1 ≠ 0 →
      (∑ k : Fin (2 ^ a + 1),
        bitNat ((csInitStep a).eval st (Fin.castAdd 2 (finProdFinEquiv (c, k))))) =
      if (deltaBias a).testBit c.1 then 1 else 0 := by
    intro c hc0
    rw [Fin.sum_univ_succ]
    have h0 :
        bitNat ((csInitStep a).eval st (Fin.castAdd 2 (finProdFinEquiv (c, 0)))) =
        if (deltaBias a).testBit c.1 then 1 else 0 := by
      unfold csInitStep
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        hc0, ↓reduceIte, Fin.val_zero]
      by_cases hb : (deltaBias a).testBit c.1
      · simp only [hb, ↓reduceIte, LayeredCircuit.evalGate, ho, bitNat_one]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, LayeredCircuit.evalGate, hz, bitNat_zero]
    have hrest :
        (∑ i : Fin (2 ^ a),
          bitNat ((csInitStep a).eval st (Fin.castAdd 2 (finProdFinEquiv (c, i.succ))))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      unfold csInitStep
      have his : i.succ.1 ≠ 0 := Nat.succ_ne_zero i.1
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        hc0, his, ↓reduceIte, LayeredCircuit.evalGate, hz, bitNat_zero]
    rw [h0, hrest, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold gridSum
    rw [Fin.sum_univ_succ]
    have h0_eq : (0 : Fin (a + 2)) = ⟨0, by omega⟩ := rfl
    rw [h0_eq, hcol0]
    simp only [pow_zero, mul_one]
    have htail :
        (∑ i : Fin (a + 1),
          (∑ k : Fin (2 ^ a + 1),
            bitNat ((csInitStep a).eval st
              (Fin.castAdd 2 (finProdFinEquiv (i.succ, k))))) * 2 ^ i.succ.1) =
        ∑ i : Fin (a + 1),
          (if (deltaBias a).testBit i.succ.1 then 1 else 0) * 2 ^ i.succ.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcol_pos i.succ (Nat.succ_ne_zero i.1)]
    rw [htail, add_assoc]
    congr 1
    have hbias_lt : deltaBias a < 2 ^ (a + 2) :=
      lt_of_le_of_lt (Nat.le_add_left _ (wt (0 : Fin (2 ^ a) → F2)))
        (deltaBias_add_wt_lt ha 0)
    have hbin := sum_testBit_two_pow (a + 2) (deltaBias a) hbias_lt
    rw [Fin.sum_univ_succ] at hbin
    simpa [Fin.val_zero, pow_zero, mul_one] using hbin
  · unfold csInitStep
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate, hz]
  · unfold csInitStep
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate, ho]

/-- Next column height after one carry-save stage: `H ↦ 2 * (H / 3) + H % 3`. -/
def csNextH (H : ℕ) : ℕ :=
  2 * (H / 3) + H % 3

lemma csNextH_le (H : ℕ) : csNextH H ≤ H := by
  unfold csNextH; omega

lemma csNextH_sub_three (H : ℕ) : csNextH H - 3 ≤ (2 * (H - 3)) / 3 := by
  unfold csNextH; omega

lemma csNextH_le_two_of_le_three {H : ℕ} (hH : H ≤ 3) : csNextH H ≤ 2 := by
  unfold csNextH; omega

/-- Layer 1 of `csOneStage`: per-triple half-adder `(x + y, NAND(x, y), z)`. -/
private def csLayer1 (W H : ℕ) : Fin (W * H + 2) → GateOp (W * H + 2) :=
  let q := H / 3
  let wire (c : Fin W) (k : Fin H) : Fin (W * H + 2) :=
    Fin.castAdd 2 (finProdFinEquiv (c, k))
  Fin.addCases
    (fun idx : Fin (W * H) =>
      let ck := finProdFinEquiv.symm idx
      let c := ck.1
      let k := ck.2
      let m := k.1 / 3
      let rem := k.1 % 3
      if hm : m < q then
        let w0 := wire c ⟨3 * m, by omega⟩
        let w1 := wire c ⟨3 * m + 1, by omega⟩
        let w2 := wire c ⟨3 * m + 2, by omega⟩
        if rem = 0 then .xorGate w0 w1
        else if rem = 1 then .nandGate w0 w1
        else .pass w2
      else
        .pass (wire c k))
    (fun c : Fin 2 => .pass (Fin.natAdd (W * H) c))

/-- Layer 2 of `csOneStage`: per-triple `(x + y + z, NAND(x, y), NAND(x + y, z))`. -/
private def csLayer2 (W H : ℕ) : Fin (W * H + 2) → GateOp (W * H + 2) :=
  let q := H / 3
  let wire (c : Fin W) (k : Fin H) : Fin (W * H + 2) :=
    Fin.castAdd 2 (finProdFinEquiv (c, k))
  Fin.addCases
    (fun idx : Fin (W * H) =>
      let ck := finProdFinEquiv.symm idx
      let c := ck.1
      let k := ck.2
      let m := k.1 / 3
      let rem := k.1 % 3
      if hm : m < q then
        let s1 := wire c ⟨3 * m, by omega⟩
        let n1 := wire c ⟨3 * m + 1, by omega⟩
        let z := wire c ⟨3 * m + 2, by omega⟩
        if rem = 0 then .xorGate s1 z
        else if rem = 1 then .pass n1
        else .nandGate s1 z
      else
        .pass (wire c k))
    (fun c : Fin 2 => .pass (Fin.natAdd (W * H) c))

/-- Layer 3 of `csOneStage`: compacts sums, leftovers, and shifted full-adder carries. -/
private def csLayer3 (W H : ℕ) : Fin (W * csNextH H + 2) → GateOp (W * H + 2) :=
  let q := H / 3
  let r := H % 3
  let H' := csNextH H
  let wire (c : Fin W) (k : Fin H) : Fin (W * H + 2) :=
    Fin.castAdd 2 (finProdFinEquiv (c, k))
  let zeroW : Fin (W * H + 2) := Fin.natAdd (W * H) (0 : Fin 2)
  Fin.addCases
    (fun idx : Fin (W * H') =>
      let ck := finProdFinEquiv.symm idx
      let c := ck.1
      let k' := ck.2
      if hk1 : k'.1 < q then
        .pass (wire c ⟨3 * k'.1, by dsimp [q] at hk1; omega⟩)
      else if hk2 : k'.1 < q + r then
        .pass (wire c ⟨3 * q + (k'.1 - q), by dsimp [q, r] at hk1 hk2 ⊢; omega⟩)
      else
        let m := k'.1 - (q + r)
        have hm : m < q := by
          have := k'.2
          dsimp [m, H', csNextH, q, r] at hk2 this ⊢
          omega
        if hc : 0 < c.1 then
          let cPrev : Fin W := ⟨c.1 - 1, by omega⟩
          .nandGate (wire cPrev ⟨3 * m + 1, by dsimp [q] at hm; omega⟩)
                    (wire cPrev ⟨3 * m + 2, by dsimp [q] at hm; omega⟩)
        else
          .pass zeroW)
    (fun c : Fin 2 => .pass (Fin.natAdd (W * H) c))

/-- One 3-level carry-save stage on a `W × H` grid (`construction.tex`):
applies `q = H / 3` parallel `{XOR, NAND}` full adders per column and forwards `r = H % 3`
leftover wires, producing a `W × csNextH H` grid. -/
def csOneStage (W H : ℕ) : MultiCircuit (W * H + 2) (W * csNextH H + 2) 3 :=
  (((MultiCircuit.oneStep (csLayer1 W H)).seq (MultiCircuit.oneStep (csLayer2 W H))).seq
    (MultiCircuit.oneStep (csLayer3 W H))).castDepth rfl

lemma size_csOneStage (W H : ℕ) :
    (csOneStage W H).size ≤ 3 * (W * H + 2) := by
  unfold csOneStage
  simp only [MultiCircuit.size_castDepth, MultiCircuit.size_seq, MultiCircuit.size_oneStep]
  have hle : csNextH H ≤ H := csNextH_le H
  have hmul : W * csNextH H ≤ W * H := Nat.mul_le_mul_left W hle
  omega

/-- Partition `∑_{k < H} g k` into `q = H / 3` triples plus `r = H % 3` leftover indices. -/
private lemma sum_fin_mod3 (H : ℕ) (g : Fin H → ℕ) :
    (∑ k : Fin H, g k) =
      (∑ m : Fin (H / 3),
        (g ⟨3 * m.1, by omega⟩ + g ⟨3 * m.1 + 1, by omega⟩ + g ⟨3 * m.1 + 2, by omega⟩)) +
      (∑ u : Fin (H % 3), g ⟨3 * (H / 3) + u.1, by omega⟩) := by
  have hsplit_eq : 3 * (H / 3) + H % 3 = H := Nat.div_add_mod H 3
  let g' : Fin (3 * (H / 3) + H % 3) → ℕ := fun k => g (Fin.cast hsplit_eq k)
  have h1 : (∑ k : Fin H, g k) = ∑ k : Fin (3 * (H / 3) + H % 3), g' k :=
    Fintype.sum_equiv (finCongr hsplit_eq.symm) _ _ (fun _ => by simp [g'])
  rw [h1, Fin.sum_univ_add]
  congr 1
  -- Bijection `Fin (H / 3) × Fin 3 ≃ Fin (3 * (H / 3))` via `(m, j) ↦ 3 * m + j`:
  have hmul_comm : (H / 3) * 3 = 3 * (H / 3) := Nat.mul_comm _ 3
  let e3 : Fin (H / 3) × Fin 3 ≃ Fin (3 * (H / 3)) :=
    finProdFinEquiv.trans (finCongr hmul_comm)
  have h2 :
      (∑ x : Fin (3 * (H / 3)), g' (Fin.castAdd (H % 3) x)) =
      ∑ p : Fin (H / 3) × Fin 3, g' (Fin.castAdd (H % 3) (e3 p)) :=
    (Fintype.sum_equiv e3 _ _ (fun _ => rfl)).symm
  rw [h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.sum_univ_three]
  have he0 : Fin.cast hsplit_eq (Fin.castAdd (H % 3) (e3 (m, 0))) = ⟨3 * m.1, by omega⟩ := by
    ext; simp [e3, finProdFinEquiv]
  have he1 : Fin.cast hsplit_eq (Fin.castAdd (H % 3) (e3 (m, 1))) = ⟨3 * m.1 + 1, by omega⟩ := by
    ext; simp [e3, finProdFinEquiv]; omega
  have he2 : Fin.cast hsplit_eq (Fin.castAdd (H % 3) (e3 (m, 2))) = ⟨3 * m.1 + 2, by omega⟩ := by
    ext; simp [e3, finProdFinEquiv]; omega
  dsimp only [g']
  rw [he0, he1, he2]

/-- Partition `∑_{k' < 2 * q + r} h k'` into `q` sum wires, `r` leftover wires, and `q` carry wires. -/
private lemma sum_fin_csNextH (q r : ℕ) (h : Fin (2 * q + r) → ℕ) :
    (∑ k' : Fin (2 * q + r), h k') =
      (∑ m : Fin q, h ⟨m.1, by omega⟩) +
      (∑ u : Fin r, h ⟨q + u.1, by omega⟩) +
      (∑ m : Fin q, h ⟨q + r + m.1, by omega⟩) := by
  have heq : (q + r) + q = 2 * q + r := by omega
  let h' : Fin ((q + r) + q) → ℕ := fun k => h (Fin.cast heq k)
  have h1 : (∑ k' : Fin (2 * q + r), h k') = ∑ k : Fin ((q + r) + q), h' k :=
    Fintype.sum_equiv (finCongr heq.symm) _ _ (fun _ => by simp [h'])
  rw [h1, Fin.sum_univ_add, Fin.sum_univ_add]
  rfl

private def csMid1 (W H : ℕ) (st : Fin (W * H + 2) → F2) : Fin (W * H + 2) → F2 :=
  (MultiCircuit.oneStep (csLayer1 W H)).eval st

private def csMid2 (W H : ℕ) (st : Fin (W * H + 2) → F2) : Fin (W * H + 2) → F2 :=
  (MultiCircuit.oneStep (csLayer2 W H)).eval (csMid1 W H st)

private def csWireIn {W H : ℕ} (st : Fin (W * H + 2) → F2) (c : Fin W) (k : Fin H) : F2 :=
  st (Fin.castAdd 2 (finProdFinEquiv (c, k)))

private def csSumBit {W H : ℕ} (st : Fin (W * H + 2) → F2) (c : Fin W) (m : Fin (H / 3)) : F2 :=
  (csWireIn st c ⟨3 * m.1, by omega⟩ + csWireIn st c ⟨3 * m.1 + 1, by omega⟩) +
    csWireIn st c ⟨3 * m.1 + 2, by omega⟩

private def csCarryBit {W H : ℕ} (st : Fin (W * H + 2) → F2) (c : Fin W) (m : Fin (H / 3)) : F2 :=
  1 + (1 + csWireIn st c ⟨3 * m.1, by omega⟩ * csWireIn st c ⟨3 * m.1 + 1, by omega⟩) *
      (1 + (csWireIn st c ⟨3 * m.1, by omega⟩ + csWireIn st c ⟨3 * m.1 + 1, by omega⟩) *
        csWireIn st c ⟨3 * m.1 + 2, by omega⟩)

private lemma csMid1_spec {W H : ℕ} (st : Fin (W * H + 2) → F2) :
    (∀ (c : Fin W) (m : Fin (H / 3)),
      csMid1 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * m.1, by omega⟩ : Fin H)))) =
        csWireIn st c ⟨3 * m.1, by omega⟩ + csWireIn st c ⟨3 * m.1 + 1, by omega⟩) ∧
    (∀ (c : Fin W) (m : Fin (H / 3)),
      csMid1 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * m.1 + 1, by omega⟩ : Fin H)))) =
        1 + csWireIn st c ⟨3 * m.1, by omega⟩ * csWireIn st c ⟨3 * m.1 + 1, by omega⟩) ∧
    (∀ (c : Fin W) (m : Fin (H / 3)),
      csMid1 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * m.1 + 2, by omega⟩ : Fin H)))) =
        csWireIn st c ⟨3 * m.1 + 2, by omega⟩) ∧
    (∀ (c : Fin W) (u : Fin (H % 3)),
      csMid1 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * (H / 3) + u.1, by omega⟩ : Fin H)))) =
        csWireIn st c ⟨3 * (H / 3) + u.1, by omega⟩) ∧
    (∀ b : Fin 2, csMid1 W H st (Fin.natAdd (W * H) b) = st (Fin.natAdd (W * H) b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c m
    have hd : (3 * m.1) / 3 = m.1 := by omega
    have hm0 : (3 * m.1) % 3 = 0 := by omega
    unfold csMid1 csLayer1 csWireIn
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, m.2, ↓reduceDIte, hm0, ↓reduceIte, LayeredCircuit.evalGate]
  · intro c m
    have hd : (3 * m.1 + 1) / 3 = m.1 := by omega
    have hm1 : (3 * m.1 + 1) % 3 = 1 := by omega
    unfold csMid1 csLayer1 csWireIn
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, m.2, ↓reduceDIte, hm1, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, LayeredCircuit.evalGate]
  · intro c m
    have hd : (3 * m.1 + 2) / 3 = m.1 := by omega
    have hm2 : (3 * m.1 + 2) % 3 = 2 := by omega
    unfold csMid1 csLayer1 csWireIn
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, m.2, ↓reduceDIte, hm2, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
      ↓reduceIte, LayeredCircuit.evalGate]
  · intro c u
    have hu3 : u.1 < 3 := lt_of_lt_of_le u.2 (Nat.le_of_lt (Nat.mod_lt H (by decide)))
    have hd : (3 * (H / 3) + u.1) / 3 = H / 3 := by omega
    have hnot : ¬ (H / 3 < H / 3) := lt_irrefl _
    unfold csMid1 csLayer1 csWireIn
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, hnot, ↓reduceDIte, LayeredCircuit.evalGate]
  · intro b
    unfold csMid1 csLayer1
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate]

private lemma csMid2_spec {W H : ℕ} (st : Fin (W * H + 2) → F2) :
    (∀ (c : Fin W) (m : Fin (H / 3)),
      csMid2 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * m.1, by omega⟩ : Fin H)))) =
        csSumBit st c m) ∧
    (∀ (c : Fin W) (m : Fin (H / 3)),
      csMid2 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * m.1 + 1, by omega⟩ : Fin H)))) =
        1 + csWireIn st c ⟨3 * m.1, by omega⟩ * csWireIn st c ⟨3 * m.1 + 1, by omega⟩) ∧
    (∀ (c : Fin W) (m : Fin (H / 3)),
      csMid2 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * m.1 + 2, by omega⟩ : Fin H)))) =
        1 + (csWireIn st c ⟨3 * m.1, by omega⟩ + csWireIn st c ⟨3 * m.1 + 1, by omega⟩) *
            csWireIn st c ⟨3 * m.1 + 2, by omega⟩) ∧
    (∀ (c : Fin W) (u : Fin (H % 3)),
      csMid2 W H st (Fin.castAdd 2 (finProdFinEquiv (c, (⟨3 * (H / 3) + u.1, by omega⟩ : Fin H)))) =
        csWireIn st c ⟨3 * (H / 3) + u.1, by omega⟩) ∧
    (∀ b : Fin 2, csMid2 W H st (Fin.natAdd (W * H) b) = st (Fin.natAdd (W * H) b)) := by
  obtain ⟨h0, h1, h2, hr, hc⟩ := csMid1_spec st
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c m
    have hd : (3 * m.1) / 3 = m.1 := by omega
    have hm0 : (3 * m.1) % 3 = 0 := by omega
    unfold csMid2 csLayer2 csSumBit
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, m.2, ↓reduceDIte, hm0, ↓reduceIte, LayeredCircuit.evalGate]
    rw [h0, h2]
  · intro c m
    have hd : (3 * m.1 + 1) / 3 = m.1 := by omega
    have hm1 : (3 * m.1 + 1) % 3 = 1 := by omega
    unfold csMid2 csLayer2
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, m.2, ↓reduceDIte, hm1, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, LayeredCircuit.evalGate]
    exact h1 c m
  · intro c m
    have hd : (3 * m.1 + 2) / 3 = m.1 := by omega
    have hm2 : (3 * m.1 + 2) % 3 = 2 := by omega
    unfold csMid2 csLayer2
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, m.2, ↓reduceDIte, hm2, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
      ↓reduceIte, LayeredCircuit.evalGate]
    rw [h0, h2]
  · intro c u
    have hu3 : u.1 < 3 := lt_of_lt_of_le u.2 (Nat.le_of_lt (Nat.mod_lt H (by decide)))
    have hd : (3 * (H / 3) + u.1) / 3 = H / 3 := by omega
    have hnot : ¬ (H / 3 < H / 3) := lt_irrefl _
    unfold csMid2 csLayer2
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hd, hnot, ↓reduceDIte, LayeredCircuit.evalGate]
    exact hr c u
  · intro b
    unfold csMid2 csLayer2
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate]
    exact hc b

private lemma csOneStage_wire_spec {W H : ℕ} (st : Fin (W * H + 2) → F2)
    (hz : st (Fin.natAdd (W * H) (0 : Fin 2)) = 0) :
    (∀ (c : Fin W) (m : Fin (H / 3)),
      (csOneStage W H).eval st
        (Fin.castAdd 2 (finProdFinEquiv (c, (⟨m.1, by unfold csNextH; omega⟩ : Fin (csNextH H))))) =
      csSumBit st c m) ∧
    (∀ (c : Fin W) (u : Fin (H % 3)),
      (csOneStage W H).eval st
        (Fin.castAdd 2
          (finProdFinEquiv (c, (⟨(H / 3) + u.1, by unfold csNextH; omega⟩ : Fin (csNextH H))))) =
      csWireIn st c ⟨3 * (H / 3) + u.1, by omega⟩) ∧
    (∀ (c : Fin W) (m : Fin (H / 3)),
      (csOneStage W H).eval st
        (Fin.castAdd 2
          (finProdFinEquiv (c,
            (⟨(H / 3) + (H % 3) + m.1, by unfold csNextH; omega⟩ : Fin (csNextH H))))) =
      if hc : 0 < c.1 then csCarryBit st ⟨c.1 - 1, by omega⟩ m else 0) ∧
    (∀ b : Fin 2,
      (csOneStage W H).eval st (Fin.natAdd (W * csNextH H) b) = st (Fin.natAdd (W * H) b)) := by
  have heval_eq : (csOneStage W H).eval st = (MultiCircuit.oneStep (csLayer3 W H)).eval (csMid2 W H st) := by
    unfold csOneStage csMid2 csMid1
    simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq]
  obtain ⟨h0, h1, h2, hr, hc_const⟩ := csMid2_spec st
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c m
    rw [heval_eq]; unfold csLayer3
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      m.2, ↓reduceDIte, LayeredCircuit.evalGate]
    exact h0 c m
  · intro c u
    have hlt1 : ¬ ((H / 3) + u.1 < H / 3) := by omega
    have hlt2 : (H / 3) + u.1 < (H / 3) + (H % 3) := by omega
    rw [heval_eq]; unfold csLayer3
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hlt1, hlt2, ↓reduceDIte, LayeredCircuit.evalGate]
    have hidx :
        (⟨3 * (H / 3) + ((H / 3) + u.1 - (H / 3)), by omega⟩ : Fin H) =
        ⟨3 * (H / 3) + u.1, by omega⟩ := by
      ext; simp only [Nat.add_sub_cancel_left]
    rw [hidx]
    exact hr c u
  · intro c m
    have hlt1 : ¬ ((H / 3) + (H % 3) + m.1 < H / 3) := by omega
    have hlt2 : ¬ ((H / 3) + (H % 3) + m.1 < (H / 3) + (H % 3)) := by omega
    rw [heval_eq]; unfold csLayer3
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
      hlt1, hlt2, ↓reduceDIte]
    by_cases hc : 0 < c.1
    · simp only [hc, ↓reduceDIte, LayeredCircuit.evalGate]
      have hidx1 :
          (⟨3 * ((H / 3) + (H % 3) + m.1 - ((H / 3) + (H % 3))) + 1, by omega⟩ : Fin H) =
          ⟨3 * m.1 + 1, by omega⟩ := by
        ext; simp only [Nat.add_sub_cancel_left]
      have hidx2 :
          (⟨3 * ((H / 3) + (H % 3) + m.1 - ((H / 3) + (H % 3))) + 2, by omega⟩ : Fin H) =
          ⟨3 * m.1 + 2, by omega⟩ := by
        ext; simp only [Nat.add_sub_cancel_left]
      rw [hidx1, hidx2, h1, h2]
      rfl
    · simp only [hc, ↓reduceDIte, LayeredCircuit.evalGate]
      rw [hc_const, hz]
  · intro b
    rw [heval_eq]; unfold csLayer3
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate]
    exact hc_const b

/-- Exact integer-sum preservation of `csOneStage` whenever `gridSum W H st < 2^W` (`W ≥ 1`). -/
lemma eval_csOneStage {W H : ℕ} (hW : 1 ≤ W)
    (st : Fin (W * H + 2) → F2)
    (hlt : gridSum W H st < 2 ^ W)
    (hz : st (Fin.natAdd (W * H) (0 : Fin 2)) = 0)
    (ho : st (Fin.natAdd (W * H) (1 : Fin 2)) = 1) :
    let out := (csOneStage W H).eval st
    gridSum W (csNextH H) out = gridSum W H st ∧
    out (Fin.natAdd (W * csNextH H) (0 : Fin 2)) = 0 ∧
    out (Fin.natAdd (W * csNextH H) (1 : Fin 2)) = 1 := by
  dsimp only
  obtain ⟨hout_sum, hout_rem, hout_carry, hout_const⟩ := csOneStage_wire_spec st hz
  -- Top-column (`c = W - 1`) carries must all be `0` because `gridSum W H st < 2^W`!
  let cTop : Fin W := ⟨W - 1, by omega⟩
  have htop_carry_zero : ∀ m : Fin (H / 3), bitNat (csCarryBit st cTop m) = 0 := by
    intro m
    by_contra hne
    have hge1 : 1 ≤ bitNat (csCarryBit st cTop m) := by omega
    have hfa :
        bitNat (csWireIn st cTop ⟨3 * m.1, by omega⟩) +
        bitNat (csWireIn st cTop ⟨3 * m.1 + 1, by omega⟩) +
        bitNat (csWireIn st cTop ⟨3 * m.1 + 2, by omega⟩) =
      bitNat (csSumBit st cTop m) + 2 * bitNat (csCarryBit st cTop m) :=
      fullAdder_spec
        (csWireIn st cTop ⟨3 * m.1, by omega⟩)
        (csWireIn st cTop ⟨3 * m.1 + 1, by omega⟩)
        (csWireIn st cTop ⟨3 * m.1 + 2, by omega⟩)
    have hcol_ge2 : 2 ≤ ∑ k : Fin H, bitNat (csWireIn st cTop k) := by
      have hmod3 := sum_fin_mod3 H (fun k => bitNat (csWireIn st cTop k))
      have hsingle :
          bitNat (csWireIn st cTop ⟨3 * m.1, by omega⟩) +
          bitNat (csWireIn st cTop ⟨3 * m.1 + 1, by omega⟩) +
          bitNat (csWireIn st cTop ⟨3 * m.1 + 2, by omega⟩) ≤
          ∑ m' : Fin (H / 3),
            (bitNat (csWireIn st cTop ⟨3 * m'.1, by omega⟩) +
             bitNat (csWireIn st cTop ⟨3 * m'.1 + 1, by omega⟩) +
             bitNat (csWireIn st cTop ⟨3 * m'.1 + 2, by omega⟩)) :=
        Finset.single_le_sum
          (f := fun m' : Fin (H / 3) =>
            bitNat (csWireIn st cTop ⟨3 * m'.1, by omega⟩) +
            bitNat (csWireIn st cTop ⟨3 * m'.1 + 1, by omega⟩) +
            bitNat (csWireIn st cTop ⟨3 * m'.1 + 2, by omega⟩))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      omega
    have hgrid_ge : 2 ^ W ≤ gridSum W H st := by
      have hsingle_c :
          (∑ k : Fin H, bitNat (csWireIn st cTop k)) * 2 ^ cTop.1 ≤ gridSum W H st :=
        Finset.single_le_sum
          (f := fun c : Fin W =>
            (∑ k : Fin H, bitNat (st (Fin.castAdd 2 (finProdFinEquiv (c, k))))) * 2 ^ c.1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ cTop)
      have h2W : 2 * 2 ^ cTop.1 = 2 ^ W := by
        dsimp [cTop]
        have : (W - 1) + 1 = W := by omega
        rw [← pow_succ', this]
      calc
        2 ^ W = 2 * 2 ^ cTop.1 := h2W.symm
        _ ≤ (∑ k : Fin H, bitNat (csWireIn st cTop k)) * 2 ^ cTop.1 :=
            Nat.mul_le_mul_right _ hcol_ge2
        _ ≤ gridSum W H st := hsingle_c
    omega
  refine ⟨?_, (hout_const 0).trans hz, (hout_const 1).trans ho⟩
  unfold gridSum
  have hlhs :
      (∑ c : Fin W,
        (∑ k' : Fin (csNextH H),
          bitNat ((csOneStage W H).eval st (Fin.castAdd 2 (finProdFinEquiv (c, k'))))) *
          2 ^ c.1) =
      (∑ c : Fin W, (∑ m : Fin (H / 3), bitNat (csSumBit st c m)) * 2 ^ c.1) +
      (∑ c : Fin W, (∑ u : Fin (H % 3), bitNat (csWireIn st c ⟨3 * (H / 3) + u.1, by omega⟩)) * 2 ^ c.1) +
      (∑ c : Fin W,
        (if hc : 0 < c.1 then ∑ m : Fin (H / 3), bitNat (csCarryBit st ⟨c.1 - 1, by omega⟩ m) else 0) *
          2 ^ c.1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpart := sum_fin_csNextH (H / 3) (H % 3)
      (fun k' => bitNat ((csOneStage W H).eval st
        (Fin.castAdd 2 (finProdFinEquiv (c, (⟨k'.1, k'.2⟩ : Fin (csNextH H)))))))
    have hEq_k :
        (∑ k' : Fin (csNextH H),
          bitNat ((csOneStage W H).eval st (Fin.castAdd 2 (finProdFinEquiv (c, k'))))) =
        (∑ k' : Fin (2 * (H / 3) + H % 3),
          bitNat ((csOneStage W H).eval st
            (Fin.castAdd 2 (finProdFinEquiv (c, ⟨k'.1, k'.2⟩))))) := rfl
    rw [hEq_k, hpart]
    simp_rw [hout_sum, hout_rem, hout_carry]
    have hcarry_split :
        (∑ m : Fin (H / 3),
          bitNat (if hc : 0 < c.1 then csCarryBit st ⟨c.1 - 1, by omega⟩ m else 0)) =
        if hc : 0 < c.1 then ∑ m : Fin (H / 3), bitNat (csCarryBit st ⟨c.1 - 1, by omega⟩ m) else 0 := by
      by_cases hc : 0 < c.1 <;> simp [hc]
    rw [hcarry_split, add_mul, add_mul]
  rw [hlhs]
  have hcarry_reindex :
      (∑ c : Fin W,
        (if hc : 0 < c.1 then ∑ m : Fin (H / 3), bitNat (csCarryBit st ⟨c.1 - 1, by omega⟩ m) else 0) *
          2 ^ c.1) =
      ∑ c : Fin W, (∑ m : Fin (H / 3), 2 * bitNat (csCarryBit st c m)) * 2 ^ c.1 := by
    obtain ⟨W', rfl⟩ := Nat.exists_eq_add_of_le' hW
    conv_lhs => rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hzero_top :
        (∑ m : Fin (H / 3), 2 * bitNat (csCarryBit st (Fin.last W') m)) * 2 ^ (Fin.last W').1 = 0 := by
      have hEq_top : (Fin.last W' : Fin (W' + 1)) = cTop := rfl
      rw [hEq_top]
      simp [htop_carry_zero]
    rw [hzero_top, add_zero]
    have hzero_bot :
        (if hc : 0 < (0 : Fin (W' + 1)).1 then
          ∑ m : Fin (H / 3), bitNat (csCarryBit st ⟨(0 : Fin (W' + 1)).1 - 1, by omega⟩ m) else 0) *
        2 ^ (0 : Fin (W' + 1)).1 = 0 := by simp
    rw [hzero_bot, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpos_i : 0 < i.succ.1 := Nat.succ_pos i.1
    rw [dif_pos hpos_i]
    have hprev : (⟨i.succ.1 - 1, by omega⟩ : Fin (W' + 1)) = i.castSucc := by ext; simp
    rw [hprev, ← Finset.mul_sum]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']
    ring
  rw [hcarry_reindex, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← add_mul, ← add_mul]
  congr 1
  change _ = ∑ k : Fin H, bitNat (csWireIn st c k)
  rw [sum_fin_mod3 H (fun k => bitNat (csWireIn st c k))]
  have hadd_q :
      (∑ m : Fin (H / 3), bitNat (csSumBit st c m)) +
      (∑ u : Fin (H % 3), bitNat (csWireIn st c ⟨3 * (H / 3) + u.1, by omega⟩)) +
      (∑ m : Fin (H / 3), 2 * bitNat (csCarryBit st c m)) =
      (∑ m : Fin (H / 3), (bitNat (csSumBit st c m) + 2 * bitNat (csCarryBit st c m))) +
      (∑ u : Fin (H % 3), bitNat (csWireIn st c ⟨3 * (H / 3) + u.1, by omega⟩)) := by
    rw [Finset.sum_add_distrib]; omega
  rw [hadd_q]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (fullAdder_spec
    (csWireIn st c ⟨3 * m.1, by omega⟩)
    (csWireIn st c ⟨3 * m.1 + 1, by omega⟩)
    (csWireIn st c ⟨3 * m.1 + 2, by omega⟩)).symm

/-- Iterate `s` carry-save stages from initial column height `H`. -/
def csIterH : ℕ → ℕ → ℕ
  | 0, H => H
  | s + 1, H => csIterH s (csNextH H)

lemma csIterH_le : ∀ (s H : ℕ), csIterH s H ≤ H
  | 0, _ => le_rfl
  | s + 1, H => (csIterH_le s (csNextH H)).trans (csNextH_le H)

lemma csIterH_sub_three_real : ∀ (s H : ℕ),
    ((csIterH s H - 3 : ℕ) : ℝ) ≤ ((2 / 3 : ℝ) ^ s) * ((H - 3 : ℕ) : ℝ)
  | 0, H => by simp [csIterH]
  | s + 1, H => by
      dsimp only [csIterH]
      have ih := csIterH_sub_three_real s (csNextH H)
      have hstep_nat : csNextH H - 3 ≤ (2 * (H - 3)) / 3 := csNextH_sub_three H
      have hstep_real : ((csNextH H - 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * ((H - 3 : ℕ) : ℝ) := by
        have h3 : 3 * (csNextH H - 3) ≤ 2 * (H - 3) := by omega
        have h3r : (3 : ℝ) * ((csNextH H - 3 : ℕ) : ℝ) ≤ (2 : ℝ) * ((H - 3 : ℕ) : ℝ) := by
          exact_mod_cast h3
        linarith
      calc
        ((csIterH s (csNextH H) - 3 : ℕ) : ℝ)
          ≤ ((2 / 3 : ℝ) ^ s) * ((csNextH H - 3 : ℕ) : ℝ) := ih
        _ ≤ ((2 / 3 : ℝ) ^ s) * ((2 / 3 : ℝ) * ((H - 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep_real (by positivity)
        _ = ((2 / 3 : ℝ) ^ (s + 1)) * ((H - 3 : ℕ) : ℝ) := by rw [pow_succ]; ring

/-- Number of carry-save stages `⌈a / log₂(3/2)⌉ + 1` needed to reduce height `2^a + 1` to `≤ 2`. -/
def csNumStages (a : ℕ) : ℕ :=
  Nat.ceil ((a : ℝ) / Real.logb 2 (3 / 2)) + 1

lemma logb_two_three_halves_pos : 0 < Real.logb 2 (3 / 2) :=
  Real.logb_pos (by norm_num) (by norm_num)

lemma logb_two_three_halves_gt_half : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
  have hlt : Real.logb 2 (2 : ℝ) < Real.logb 2 ((9 / 4 : ℝ)) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_self_eq_one (by norm_num)] at hlt
  have hsq : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hsq, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)] at hlt
  push_cast at hlt
  linarith

lemma csNumStages_le (a : ℕ) : csNumStages a ≤ 2 * a + 2 := by
  unfold csNumStages
  have hgt := logb_two_three_halves_gt_half
  have hdiv_le : (a : ℝ) / Real.logb 2 (3 / 2) ≤ (2 * a : ℕ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  have hceil_le : Nat.ceil ((a : ℝ) / Real.logb 2 (3 / 2)) ≤ 2 * a :=
    Nat.ceil_le.mpr hdiv_le
  omega

lemma csIterH_le_two (a : ℕ) (ha : 1 ≤ a) :
    csIterH (csNumStages a) (2 ^ a + 1) ≤ 2 := by
  let s₀ := Nat.ceil ((a : ℝ) / Real.logb 2 (3 / 2))
  have hcomm : ∀ (s H : ℕ), csIterH (s + 1) H = csNextH (csIterH s H) := by
    intro s
    induction s with
    | zero => intro H; rfl
    | succ s ih => intro H; dsimp [csIterH]; exact ih (csNextH H)
  change csIterH (s₀ + 1) (2 ^ a + 1) ≤ 2
  rw [hcomm]
  apply csNextH_le_two_of_le_three
  -- Show `csIterH s₀ (2^a + 1) - 3 = 0` via `csIterH_sub_three_real`:
  suffices hsub0 : csIterH s₀ (2 ^ a + 1) - 3 = 0 by omega
  have hr := csIterH_sub_three_real s₀ (2 ^ a + 1)
  -- Check `(3 / 2) ^ s₀ ≥ 2 ^ a`:
  have hlog_pos := logb_two_three_halves_pos
  have hs₀_ge : (a : ℝ) / Real.logb 2 (3 / 2) ≤ (s₀ : ℝ) := Nat.le_ceil _
  have hlog_ge : (a : ℝ) ≤ (s₀ : ℝ) * Real.logb 2 (3 / 2) :=
    (div_le_iff₀ hlog_pos).mp hs₀_ge
  have hpow_ge : (2 : ℝ) ^ a ≤ (3 / 2 : ℝ) ^ s₀ := by
    have h1 : (2 : ℝ) ^ (a : ℝ) ≤ (2 : ℝ) ^ ((s₀ : ℝ) * Real.logb 2 (3 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_ge
    rw [Real.rpow_natCast] at h1
    rw [mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast] at h1
    exact h1
  have hbase_lt : ((2 ^ a + 1 - 3 : ℕ) : ℝ) < (2 : ℝ) ^ a := by
    have h2 : 2 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      simpa using this
    have hsub_eq : 2 ^ a + 1 - 3 = 2 ^ a - 2 := by omega
    rw [hsub_eq, Nat.cast_sub h2]
    push_cast; norm_num
  have hlt1 : ((csIterH s₀ (2 ^ a + 1) - 3 : ℕ) : ℝ) < 1 := by
    calc
      ((csIterH s₀ (2 ^ a + 1) - 3 : ℕ) : ℝ)
        ≤ ((2 / 3 : ℝ) ^ s₀) * ((2 ^ a + 1 - 3 : ℕ) : ℝ) := hr
      _ < ((2 / 3 : ℝ) ^ s₀) * ((2 : ℝ) ^ a) :=
          mul_lt_mul_of_pos_left hbase_lt (by positivity)
      _ ≤ ((2 / 3 : ℝ) ^ s₀) * ((3 / 2 : ℝ) ^ s₀) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = ((2 / 3 : ℝ) * (3 / 2 : ℝ)) ^ s₀ := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  have hlt_nat : csIterH s₀ (2 ^ a + 1) - 3 < 1 := by exact_mod_cast hlt1
  omega

/-- Chain `s` carry-save stages `csOneStage W`. -/
def csStages (W : ℕ) : ∀ (s H : ℕ), MultiCircuit (W * H + 2) (W * csIterH s H + 2) (3 * s)
  | 0, H => .nil _
  | s + 1, H =>
      ((csOneStage W H).seq (csStages W s (csNextH H))).castDepth (by omega)

lemma eval_csStages {W : ℕ} (hW : 1 ≤ W) :
    ∀ (s H : ℕ) (st : Fin (W * H + 2) → F2),
      gridSum W H st < 2 ^ W →
      st (Fin.natAdd (W * H) (0 : Fin 2)) = 0 →
      st (Fin.natAdd (W * H) (1 : Fin 2)) = 1 →
      let out := (csStages W s H).eval st
      gridSum W (csIterH s H) out = gridSum W H st ∧
      out (Fin.natAdd (W * csIterH s H) (0 : Fin 2)) = 0 ∧
      out (Fin.natAdd (W * csIterH s H) (1 : Fin 2)) = 1
  | 0, _, _, _, hz, ho => ⟨rfl, hz, ho⟩
  | s + 1, H, st, hlt, hz, ho => by
      dsimp only [csStages, csIterH]
      rw [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq]
      have h1 := eval_csOneStage hW st hlt hz ho
      have hlt' : gridSum W (csNextH H) ((csOneStage W H).eval st) < 2 ^ W := by
        rw [h1.1]; exact hlt
      have ih := eval_csStages hW s (csNextH H) ((csOneStage W H).eval st) hlt' h1.2.1 h1.2.2
      exact ⟨ih.1.trans h1.1, ih.2.1, ih.2.2⟩

lemma size_csStages (W : ℕ) :
    ∀ (s H : ℕ), (csStages W s H).size ≤ s * (3 * (W * H + 2))
  | 0, _ => by simp [csStages, MultiCircuit.size]
  | s + 1, H => by
      dsimp only [csStages, csIterH]
      rw [MultiCircuit.size_castDepth, MultiCircuit.size_seq]
      have h1 := size_csOneStage W H
      have ih := size_csStages W s (csNextH H)
      have hle : W * csNextH H ≤ W * H := Nat.mul_le_mul_left W (csNextH_le H)
      have ih' : (csStages W s (csNextH H)).size ≤ s * (3 * (W * H + 2)) :=
        ih.trans (Nat.mul_le_mul_left s (by omega))
      calc
        (csOneStage W H).size + (csStages W s (csNextH H)).size
          ≤ 3 * (W * H + 2) + s * (3 * (W * H + 2)) := Nat.add_le_add h1 ih'
        _ = (s + 1) * (3 * (W * H + 2)) := by ring

/-- Normalize a `W × H` grid with `H ≤ 2` to exact height `2` by padding missing rows with `0`. -/
def csPadToTwo (W H : ℕ) : MultiCircuit (W * H + 2) (W * 2 + 2) 1 :=
  let zeroW : Fin (W * H + 2) := Fin.natAdd (W * H) (0 : Fin 2)
  MultiCircuit.oneStep <| Fin.addCases
    (fun idx : Fin (W * 2) =>
      let ck := finProdFinEquiv.symm idx
      let c := ck.1
      let k := ck.2
      if hk : k.1 < H then
        .pass (Fin.castAdd 2 (finProdFinEquiv (c, ⟨k.1, hk⟩)))
      else
        .pass zeroW)
    (fun c : Fin 2 => .pass (Fin.natAdd (W * H) c))

lemma eval_csPadToTwo {W H : ℕ} (hH : H ≤ 2)
    (st : Fin (W * H + 2) → F2)
    (hz : st (Fin.natAdd (W * H) (0 : Fin 2)) = 0)
    (ho : st (Fin.natAdd (W * H) (1 : Fin 2)) = 1) :
    let out := (csPadToTwo W H).eval st
    gridSum W 2 out = gridSum W H st ∧
    out (Fin.natAdd (W * 2) (0 : Fin 2)) = 0 ∧
    out (Fin.natAdd (W * 2) (1 : Fin 2)) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold gridSum
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have hcases : H = 0 ∨ H = 1 ∨ H = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [Fin.sum_univ_two]
      unfold csPadToTwo
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left,
        Fin.isValue, Nat.not_lt_zero, ↓reduceDIte,
        LayeredCircuit.evalGate, hz, bitNat_zero]
      simp
    · rw [Fin.sum_univ_two, Fin.sum_univ_one]
      unfold csPadToTwo
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_lt_one, lt_self_iff_false, ↓reduceDIte,
        LayeredCircuit.evalGate, hz, bitNat_zero, add_zero]
      rfl
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      unfold csPadToTwo
      simp only [MultiCircuit.eval_oneStep, Fin.addCases_left, Equiv.symm_apply_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, (by decide : 0 < 2), (by decide : 1 < 2),
        ↓reduceDIte, LayeredCircuit.evalGate]
      rfl
  · unfold csPadToTwo
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate, hz]
  · unfold csPadToTwo
    simp only [MultiCircuit.eval_oneStep, Fin.addCases_right, LayeredCircuit.evalGate, ho]

/-! ## Stage 3: Parallel-Prefix Kogge–Stone Carry Tree (`O(log(a + 1))` Levels) -/

/-- Sequential carry propagation across bit interval `[lo, hi)` with generate/propagate vectors
`g, p : Fin M → F2`. -/
def carryRange {M : ℕ} (g p : Fin M → F2) (lo : ℕ) : ℕ → F2 → F2
  | 0, cin => cin
  | k + 1, cin =>
      if h : lo ≤ k ∧ k < M then
        let prev := carryRange g p lo k cin
        g ⟨k, h.2⟩ + p ⟨k, h.2⟩ * prev
      else
        carryRange g p lo k cin

lemma carryRange_eq_of_le {M : ℕ} (g p : Fin M → F2) {lo hi : ℕ}
    (h : hi ≤ lo) (cin : F2) :
    carryRange g p lo hi cin = cin := by
  induction hi with
  | zero => rfl
  | succ k ih =>
      dsimp only [carryRange]
      rw [dif_neg (by omega), ih (by omega)]

lemma carryRange_split {M : ℕ} (g p : Fin M → F2) {lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ∀ cin : F2,
      carryRange g p lo hi cin = carryRange g p mid hi (carryRange g p lo mid cin) := by
  induction hi with
  | zero =>
      have hm0 : mid = 0 := by omega
      have hl0 : lo = 0 := by omega
      subst hm0; subst hl0
      intro cin; rfl
  | succ k ih =>
      intro cin
      by_cases hmk : mid ≤ k
      · have hlk : lo ≤ k := le_trans h1 hmk
        dsimp only [carryRange]
        by_cases hkM : k < M
        · rw [dif_pos ⟨hlk, hkM⟩, dif_pos ⟨hmk, hkM⟩, ih hmk cin]
        · rw [dif_neg (fun h => hkM h.2), dif_neg (fun h => hkM h.2), ih hmk cin]
      · have hmid_eq : mid = k + 1 := by omega
        subst hmid_eq
        exact (carryRange_eq_of_le g p le_rfl _).symm

/-- Exact integer-carry correspondence for `carryRange g p 0 k 0` where `g_c = x_c * y_c`
and `p_c = x_c + y_c`. -/
lemma carryRange_zero_spec {M : ℕ} (x y : Fin M → F2) :
    let g := fun c : Fin M => x c * y c
    let p := fun c : Fin M => x c + y c
    ∀ (k : ℕ), k ≤ M →
      let S_k := ∑ c ∈ Finset.univ.filter (fun c : Fin M => c.1 < k),
        (bitNat (x c) + bitNat (y c)) * 2 ^ c.1
      S_k < 2 * 2 ^ k ∧
      carryRange g p 0 k 0 = (if 2 ^ k ≤ S_k then 1 else 0) := by
  dsimp only
  intro k
  induction k with
  | zero =>
      intro _
      simp [carryRange]
  | succ k ih =>
      intro hkM
      have hk_lt : k < M := Nat.lt_of_succ_le hkM
      obtain ⟨hS_lt, hcarry_eq⟩ := ih (le_of_lt hk_lt)
      let S_k := ∑ c ∈ Finset.univ.filter (fun c : Fin M => c.1 < k),
        (bitNat (x c) + bitNat (y c)) * 2 ^ c.1
      have hSk_lt : S_k < 2 * 2 ^ k := hS_lt
      let c_k : Fin M := ⟨k, hk_lt⟩
      have hfilt :
          Finset.univ.filter (fun c : Fin M => c.1 < k + 1) =
          insert c_k (Finset.univ.filter (fun c : Fin M => c.1 < k)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases hEq : c.1 = k
          · exact Or.inl (Fin.ext hEq)
          · exact Or.inr (by omega)
        · rintro (rfl | hlt)
          · exact Nat.lt_succ_self k
          · exact Nat.lt_succ_of_lt hlt
      have hnot_mem : c_k ∉ Finset.univ.filter (fun c : Fin M => c.1 < k) := by
        simp [c_k]
      have hS_succ :
          (∑ c ∈ Finset.univ.filter (fun c : Fin M => c.1 < k + 1),
            (bitNat (x c) + bitNat (y c)) * 2 ^ c.1) =
          S_k + (bitNat (x c_k) + bitNat (y c_k)) * 2 ^ k := by
        rw [hfilt, Finset.sum_insert hnot_mem, add_comm]
      rw [hS_succ]
      have hbx := bitNat_le_one (x c_k)
      have hby := bitNat_le_one (y c_k)
      have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hlt_succ : S_k + (bitNat (x c_k) + bitNat (y c_k)) * 2 ^ k < 2 * 2 ^ (k + 1) := by
        rw [hpow_succ]; nlinarith
      refine ⟨hlt_succ, ?_⟩
      dsimp only [carryRange]
      rw [dif_pos ⟨Nat.zero_le k, hk_lt⟩, hcarry_eq]
      set cin : F2 := if 2 ^ k ≤ S_k then 1 else 0
      have hSk_div : S_k = bitNat cin * 2 ^ k + S_k % 2 ^ k := by
        by_cases hge : 2 ^ k ≤ S_k
        · have hcin1 : cin = 1 := if_pos hge
          rw [hcin1, bitNat_one, one_mul]
          have hdiv1 : S_k / 2 ^ k = 1 := by
            have h1 := Nat.div_add_mod S_k (2 ^ k)
            have h2 := Nat.mod_lt S_k (Nat.pow_pos (n := k) (by decide : 0 < 2))
            by_cases hq0 : S_k / 2 ^ k = 0
            · rw [hq0, mul_zero, zero_add] at h1; omega
            · by_cases hq1 : S_k / 2 ^ k = 1
              · exact hq1
              · exfalso
                have hge2 : 2 ≤ S_k / 2 ^ k := by
                  generalize S_k / 2 ^ k = q at hq0 hq1 ⊢
                  omega
                have hmul_ge : 2 ^ k * 2 ≤ 2 ^ k * (S_k / 2 ^ k) :=
                  Nat.mul_le_mul_left (2 ^ k) hge2
                omega
          have hdm := Nat.div_add_mod S_k (2 ^ k)
          rw [hdiv1, mul_one] at hdm
          exact hdm.symm
        · have hcin0 : cin = 0 := if_neg hge
          rw [hcin0, bitNat_zero, zero_mul, zero_add,
            Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)]
      have hrem_lt : S_k % 2 ^ k < 2 ^ k :=
        Nat.mod_lt S_k (Nat.pow_pos (by decide))
      have hge_iff :
          (2 ^ (k + 1) ≤ S_k + (bitNat (x c_k) + bitNat (y c_k)) * 2 ^ k) ↔
          2 ≤ bitNat (x c_k) + bitNat (y c_k) + bitNat cin := by
        rw [hpow_succ]
        constructor
        · intro hge
          by_contra hlt2
          have hle1 : bitNat (x c_k) + bitNat (y c_k) + bitNat cin ≤ 1 := by omega
          have : S_k + (bitNat (x c_k) + bitNat (y c_k)) * 2 ^ k < 2 * 2 ^ k := by
            calc
              S_k + (bitNat (x c_k) + bitNat (y c_k)) * 2 ^ k
                = (bitNat (x c_k) + bitNat (y c_k) + bitNat cin) * 2 ^ k + S_k % 2 ^ k := by
                    conv_lhs => rw [hSk_div]
                    ring
              _ ≤ 1 * 2 ^ k + S_k % 2 ^ k :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ hle1) _
              _ < 2 * 2 ^ k := by omega
          omega
        · intro hge2
          calc
            2 * 2 ^ k ≤ (bitNat (x c_k) + bitNat (y c_k) + bitNat cin) * 2 ^ k :=
              Nat.mul_le_mul_right _ hge2
            _ ≤ (bitNat (x c_k) + bitNat (y c_k) + bitNat cin) * 2 ^ k + S_k % 2 ^ k :=
              Nat.le_add_right _ _
            _ = S_k + (bitNat (x c_k) + bitNat (y c_k)) * 2 ^ k := by
              conv_rhs => rw [hSk_div]
              ring
      have hf2_step : ∀ (a b c : F2),
          a * b + (a + b) * c = (if 2 ≤ bitNat a + bitNat b + bitNat c then 1 else 0) := by
        intro a b c
        fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      change x c_k * y c_k + (x c_k + y c_k) * cin = _
      rw [hf2_step]
      exact ite_congr_iff_wb hge_iff.symm

/-- Stage 3 initialization (depth `2`, width `2 * (a + 1) + 3`):
from the `(a + 2) × 2` carry-save output grid, computes `(g_c, p_c) = (x_c * y_c, x_c + y_c)`
for `c ∈ Fin (a + 1)`, plus `topXor = x_{a+1} + y_{a+1}` and constants `(0, 1)`.
Wire layout of `Fin (2 * (a + 1) + 3)`:
- `0 .. a`: `G_c` (`c : Fin (a + 1)`)
- `a+1 .. 2a+1`: `P_c` (`c : Fin (a + 1)`)
- `2*(a+1)`: `topXor`
- `2*(a+1) + 1`: `0`
- `2*(a+1) + 2`: `1`. -/
def ksInit (a : ℕ) : MultiCircuit ((a + 2) * 2 + 2) (2 * (a + 1) + 3) 2 :=
  let M := a + 1
  let W := a + 2
  let xW (c : Fin W) : Fin (W * 2 + 2) := Fin.castAdd 2 (finProdFinEquiv (c, (0 : Fin 2)))
  let yW (c : Fin W) : Fin (W * 2 + 2) := Fin.castAdd 2 (finProdFinEquiv (c, (1 : Fin 2)))
  let layer1 : Fin (2 * M + 3) → GateOp (W * 2 + 2) :=
    fun idx =>
      if h1 : idx.1 < M then
        let c : Fin W := ⟨idx.1, by omega⟩
        .nandGate (xW c) (yW c)
      else if h2 : idx.1 < 2 * M then
        let c : Fin W := ⟨idx.1 - M, by omega⟩
        .xorGate (xW c) (yW c)
      else if idx.1 = 2 * M then
        let cTop : Fin W := ⟨a + 1, by omega⟩
        .xorGate (xW cTop) (yW cTop)
      else if idx.1 = 2 * M + 1 then
        .pass (Fin.natAdd (W * 2) (0 : Fin 2))
      else
        .pass (Fin.natAdd (W * 2) (1 : Fin 2))
  let layer2 : Fin (2 * M + 3) → GateOp (2 * M + 3) :=
    fun idx =>
      if h1 : idx.1 < M then
        let w : Fin (2 * M + 3) := ⟨idx.1, by omega⟩
        .nandGate w w
      else
        .pass idx
  ((MultiCircuit.oneStep layer1).seq (MultiCircuit.oneStep layer2)).castDepth rfl

lemma eval_ksInit (a : ℕ) (st : Fin ((a + 2) * 2 + 2) → F2) :
    let out := (ksInit a).eval st
    let x := fun c : Fin (a + 2) => st (Fin.castAdd 2 (finProdFinEquiv (c, (0 : Fin 2))))
    let y := fun c : Fin (a + 2) => st (Fin.castAdd 2 (finProdFinEquiv (c, (1 : Fin 2))))
    (∀ c : Fin (a + 1),
      out ⟨c.1, by omega⟩ = x ⟨c.1, by omega⟩ * y ⟨c.1, by omega⟩ ∧
      out ⟨(a + 1) + c.1, by omega⟩ = x ⟨c.1, by omega⟩ + y ⟨c.1, by omega⟩) ∧
    out ⟨2 * (a + 1), by omega⟩ = x ⟨a + 1, by omega⟩ + y ⟨a + 1, by omega⟩ := by
  dsimp only
  have hn_inv : ∀ u v : F2, 1 + (1 + u * v) * (1 + u * v) = u * v := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  refine ⟨?_, ?_⟩
  · intro c
    refine ⟨?_, ?_⟩
    · unfold ksInit
      simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
        c.2, ↓reduceDIte, LayeredCircuit.evalGate]
      exact hn_inv _ _
    · unfold ksInit
      have h1 : ¬ ((a + 1) + c.1 < a + 1) := by omega
      have h2 : (a + 1) + c.1 < 2 * (a + 1) := by omega
      have hsub : (a + 1) + c.1 - (a + 1) = c.1 := by omega
      simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
        h1, h2, ↓reduceDIte, LayeredCircuit.evalGate, hsub]
  · unfold ksInit
    have h1 : ¬ (2 * (a + 1) < a + 1) := by omega
    have h2 : ¬ (2 * (a + 1) < 2 * (a + 1)) := by omega
    simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
      h1, h2, ↓reduceDIte, ↓reduceIte, LayeredCircuit.evalGate]

/-- One 3-level Kogge–Stone prefix round at stride `stride = 2^r` (`M = a + 1`):
updates `(G_c, P_c) ↦ (G_c + P_c * G_{c - stride}, P_c * P_{c - stride})` for `stride ≤ c`. -/
def ksRound (a stride : ℕ) : MultiCircuit (2 * (a + 1) + 3) (2 * (a + 1) + 3) 3 :=
  let M := a + 1
  -- Intermediate width `3 * M + 3`: `0..M-1` (`G_c`), `M..2M-1` (`nPG` / `PG`), `2M..3M-1` (`nPP` / `P_new`), `3M..3M+2` (tail)
  let layer1 : Fin (3 * M + 3) → GateOp (2 * M + 3) :=
    fun idx =>
      if h1 : idx.1 < M then
        .pass ⟨idx.1, by omega⟩
      else if h2 : idx.1 < 2 * M then
        let c := idx.1 - M
        if stride ≤ c then
          .nandGate ⟨M + c, by omega⟩ ⟨c - stride, by omega⟩
        else
          .pass ⟨c, by omega⟩
      else if h3 : idx.1 < 3 * M then
        let c := idx.1 - 2 * M
        if stride ≤ c then
          .nandGate ⟨M + c, by omega⟩ ⟨M + (c - stride), by omega⟩
        else
          .pass ⟨M + c, by omega⟩
      else
        .pass ⟨2 * M + (idx.1 - 3 * M), by omega⟩
  let layer2 : Fin (3 * M + 3) → GateOp (3 * M + 3) :=
    fun idx =>
      if h1 : idx.1 < M then
        .pass idx
      else if h2 : idx.1 < 2 * M then
        let c := idx.1 - M
        if stride ≤ c then .nandGate idx idx else .pass idx
      else if h3 : idx.1 < 3 * M then
        let c := idx.1 - 2 * M
        if stride ≤ c then .nandGate idx idx else .pass idx
      else
        .pass idx
  let layer3 : Fin (2 * M + 3) → GateOp (3 * M + 3) :=
    fun idx =>
      if h1 : idx.1 < M then
        let c := idx.1
        if stride ≤ c then
          .xorGate ⟨c, by omega⟩ ⟨M + c, by omega⟩
        else
          .pass ⟨c, by omega⟩
      else if h2 : idx.1 < 2 * M then
        let c := idx.1 - M
        .pass ⟨2 * M + c, by omega⟩
      else
        .pass ⟨3 * M + (idx.1 - 2 * M), by omega⟩
  (((MultiCircuit.oneStep layer1).seq (MultiCircuit.oneStep layer2)).seq
    (MultiCircuit.oneStep layer3)).castDepth rfl

lemma size_ksRound (a stride : ℕ) :
    (ksRound a stride).size = 8 * (a + 1) + 9 := by
  unfold ksRound
  simp only [MultiCircuit.size_castDepth, MultiCircuit.size_seq, MultiCircuit.size_oneStep]
  omega

lemma eval_ksRound (a stride : ℕ) (st : Fin (2 * (a + 1) + 3) → F2) :
    let out := (ksRound a stride).eval st
    (∀ c : Fin (a + 1),
      if h : stride ≤ c.1 then
        out ⟨c.1, by omega⟩ =
          st ⟨c.1, by omega⟩ + st ⟨(a + 1) + c.1, by omega⟩ * st ⟨c.1 - stride, by omega⟩ ∧
        out ⟨(a + 1) + c.1, by omega⟩ =
          st ⟨(a + 1) + c.1, by omega⟩ * st ⟨(a + 1) + (c.1 - stride), by omega⟩
      else
        out ⟨c.1, by omega⟩ = st ⟨c.1, by omega⟩ ∧
        out ⟨(a + 1) + c.1, by omega⟩ = st ⟨(a + 1) + c.1, by omega⟩) ∧
    out ⟨2 * (a + 1), by omega⟩ = st ⟨2 * (a + 1), by omega⟩ := by
  dsimp only
  have hn_inv : ∀ u v : F2, 1 + (1 + u * v) * (1 + u * v) = u * v := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  refine ⟨?_, ?_⟩
  · intro c
    by_cases h : stride ≤ c.1
    · rw [dif_pos h]
      refine ⟨?_, ?_⟩
      · unfold ksRound
        have hM1 : ¬ ((a + 1) + c.1 < a + 1) := by omega
        have hM2 : (a + 1) + c.1 < 2 * (a + 1) := by omega
        have hsub1 : (a + 1) + c.1 - (a + 1) = c.1 := by omega
        simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
          c.2, h, hM1, hM2, hsub1, ↓reduceDIte, ↓reduceIte, LayeredCircuit.evalGate]
        rw [hn_inv]
      · unfold ksRound
        have h1 : ¬ ((a + 1) + c.1 < a + 1) := by omega
        have h2 : (a + 1) + c.1 < 2 * (a + 1) := by omega
        have hsub1 : (a + 1) + c.1 - (a + 1) = c.1 := by omega
        have h3 : ¬ (2 * (a + 1) + c.1 < a + 1) := by omega
        have h4 : ¬ (2 * (a + 1) + c.1 < 2 * (a + 1)) := by omega
        have h5 : 2 * (a + 1) + c.1 < 3 * (a + 1) := by omega
        have hsub2 : 2 * (a + 1) + c.1 - 2 * (a + 1) = c.1 := by omega
        simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
          h1, h2, h3, h4, h5, hsub1, hsub2, h, ↓reduceDIte, ↓reduceIte, LayeredCircuit.evalGate]
        rw [hn_inv]
    · rw [dif_neg h]
      refine ⟨?_, ?_⟩
      · unfold ksRound
        simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
          c.2, h, ↓reduceDIte, ↓reduceIte, LayeredCircuit.evalGate]
      · unfold ksRound
        have h1 : ¬ ((a + 1) + c.1 < a + 1) := by omega
        have h2 : (a + 1) + c.1 < 2 * (a + 1) := by omega
        have hsub1 : (a + 1) + c.1 - (a + 1) = c.1 := by omega
        have h3 : ¬ (2 * (a + 1) + c.1 < a + 1) := by omega
        have h4 : ¬ (2 * (a + 1) + c.1 < 2 * (a + 1)) := by omega
        have h5 : 2 * (a + 1) + c.1 < 3 * (a + 1) := by omega
        have hsub2 : 2 * (a + 1) + c.1 - 2 * (a + 1) = c.1 := by omega
        simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
          h1, h2, h3, h4, h5, hsub1, hsub2, h, ↓reduceDIte, ↓reduceIte, LayeredCircuit.evalGate]
  · unfold ksRound
    have h1 : ¬ (2 * (a + 1) < a + 1) := by omega
    have h2 : ¬ (2 * (a + 1) < 2 * (a + 1)) := by omega
    have h3 : ¬ (3 * (a + 1) < a + 1) := by omega
    have h4 : ¬ (3 * (a + 1) < 2 * (a + 1)) := by omega
    have h5 : ¬ (3 * (a + 1) < 3 * (a + 1)) := by omega
    simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq, MultiCircuit.eval_oneStep,
      h1, h2, h3, h4, h5, Nat.sub_self, Nat.add_zero, ↓reduceDIte, LayeredCircuit.evalGate]

/-- Chain rounds `0, ..., R - 1` of Kogge–Stone prefix propagation. -/
def ksRounds (a : ℕ) : ∀ R : ℕ, MultiCircuit (2 * (a + 1) + 3) (2 * (a + 1) + 3) (3 * R)
  | 0 => .nil _
  | R + 1 =>
      ((ksRounds a R).seq (ksRound a (2 ^ R))).castDepth (by omega)

lemma size_ksRounds (a : ℕ) :
    ∀ R : ℕ, (ksRounds a R).size = R * (8 * (a + 1) + 9)
  | 0 => by simp [ksRounds, MultiCircuit.size]
  | R + 1 => by
      dsimp only [ksRounds]
      rw [MultiCircuit.size_castDepth, MultiCircuit.size_seq, size_ksRounds a R, size_ksRound]
      ring

lemma eval_ksRounds (a : ℕ) (g p : Fin (a + 1) → F2)
    (st₀ : Fin (2 * (a + 1) + 3) → F2)
    (hgp₀ : ∀ c : Fin (a + 1), st₀ ⟨c.1, by omega⟩ = g c ∧ st₀ ⟨(a + 1) + c.1, by omega⟩ = p c) :
    ∀ R : ℕ,
      let out := (ksRounds a R).eval st₀
      (∀ (c : Fin (a + 1)) (cin : F2),
        out ⟨c.1, by omega⟩ + out ⟨(a + 1) + c.1, by omega⟩ * cin =
          carryRange g p (c.1 + 1 - min (c.1 + 1) (2 ^ R)) (c.1 + 1) cin) ∧
      out ⟨2 * (a + 1), by omega⟩ = st₀ ⟨2 * (a + 1), by omega⟩
  | 0 => by
      dsimp only [ksRounds, MultiCircuit.eval]
      refine ⟨fun c cin => ?_, rfl⟩
      have hmin : min (c.1 + 1) 1 = 1 := by omega
      have hsub : c.1 + 1 - 1 = c.1 := by omega
      rw [pow_zero, hmin, hsub]
      dsimp only [carryRange]
      rw [dif_pos ⟨le_rfl, c.2⟩]
      have hg := (hgp₀ c).1
      have hp := (hgp₀ c).2
      have hce : (⟨c.1, c.2⟩ : Fin (a + 1)) = c := Fin.ext rfl
      rw [hg, hp, hce]
      have hbase : carryRange g p c.1 c.1 cin = cin := by
        have hgen : ∀ k ≤ c.1, carryRange g p c.1 k cin = cin := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
              intro hk
              dsimp only [carryRange]
              rw [dif_neg (by omega), ih (by omega)]
        exact hgen c.1 le_rfl
      rw [hbase]
  | R + 1 => by
      dsimp only [ksRounds]
      rw [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq]
      let prev := (ksRounds a R).eval st₀
      have ih := eval_ksRounds a g p st₀ hgp₀ R
      have hr := eval_ksRound a (2 ^ R) prev
      refine ⟨fun c cin => ?_, hr.2.trans ih.2⟩
      have hc_lt : c.1 < a + 1 := c.2
      have hpow_pos : 0 < 2 ^ R := Nat.pow_pos (by decide)
      by_cases h : 2 ^ R ≤ c.1
      · have hstep := hr.1 c
        rw [dif_pos h] at hstep
        rw [hstep.1, hstep.2]
        have hring :
            (prev ⟨c.1, by omega⟩ + prev ⟨(a + 1) + c.1, by omega⟩ * prev ⟨c.1 - 2 ^ R, by omega⟩) +
              (prev ⟨(a + 1) + c.1, by omega⟩ * prev ⟨(a + 1) + (c.1 - 2 ^ R), by omega⟩) * cin =
            prev ⟨c.1, by omega⟩ +
              prev ⟨(a + 1) + c.1, by omega⟩ *
                (prev ⟨c.1 - 2 ^ R, by omega⟩ + prev ⟨(a + 1) + (c.1 - 2 ^ R), by omega⟩ * cin) := by
          ring
        rw [hring]
        let cLo : Fin (a + 1) := ⟨c.1 - 2 ^ R, by omega⟩
        have ihLo := ih.1 cLo cin
        have ihHi := ih.1 c (carryRange g p (cLo.1 + 1 - min (cLo.1 + 1) (2 ^ R)) (cLo.1 + 1) cin)
        dsimp only [cLo] at ihLo ihHi
        rw [ihLo, ihHi]
        have hmin_hi : min (c.1 + 1) (2 ^ R) = 2 ^ R := by omega
        have hmid_eq : c.1 + 1 - 2 ^ R = c.1 - 2 ^ R + 1 := by omega
        rw [hmin_hi, hmid_eq]
        have hlo_eq :
            (c.1 - 2 ^ R + 1) - min (c.1 - 2 ^ R + 1) (2 ^ R) =
            (c.1 + 1) - min (c.1 + 1) (2 ^ (R + 1)) := by
          rw [pow_succ']
          omega
        rw [hlo_eq]
        exact (carryRange_split g p (by omega) (by omega) cin).symm
      · have hstep := hr.1 c
        rw [dif_neg h] at hstep
        rw [hstep.1, hstep.2, ih.1 c cin]
        have hm1 : min (c.1 + 1) (2 ^ R) = c.1 + 1 := by omega
        have hm2 : min (c.1 + 1) (2 ^ (R + 1)) = c.1 + 1 := by
          rw [pow_succ']; omega
        rw [hm1, hm2]

/-- Final output gate (depth `1`): `topXor ⊕ G_a` (`construction.tex`). -/
def ksFinalXor (a : ℕ) : MultiCircuit (2 * (a + 1) + 3) 1 1 :=
  MultiCircuit.oneStep (fun _ => .xorGate ⟨2 * (a + 1), by omega⟩ ⟨a, by omega⟩)

/-! ## Proposition 6.5 (`prop:wallace-boot`): Full Logarithmic-Depth Decryption Circuit -/

/-- Exact Boolean depth `L_boot(2^a)` of the compiled decryption circuit `C_{Dec, ct}`:
`(a + 3)` (constants + leaf select + parity trees)
`+ (3 * csNumStages a + 2)` (init + carry-save stages + pad-to-2)
`+ (3 * clog₂(a + 1) + 3)` (Kogge–Stone init + prefix rounds + final XOR)
`= 3 * ⌈a / log₂(3/2)⌉ + a + 3 * clog₂(a + 1) + 11 ≤ 3 * ⌈a / log₂(3/2)⌉ + 4 * a + (3 * clog₂(a + 1) + 11)`. -/
abbrev bootDepth (a : ℕ) : ℕ :=
  (a + 3) + (1 + 3 * csNumStages a + 1) + (2 + 3 * Nat.clog 2 (a + 1) + 1)

private lemma sqPowPos (a : ℕ) : 1 ≤ 2 ^ a * 2 ^ a :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- Multi-output decryption circuit before single-wire `LayeredCircuit` packaging. -/
def decryptionMultiCircuit (a : ℕ) (ct : Ct (2 ^ a) (2 ^ a)) :
    MultiCircuit (2 ^ a * 2 ^ a) 1 (bootDepth a) :=
  let stg01 : MultiCircuit (2 ^ a * 2 ^ a) (2 ^ a * 2 ^ 0 + 2) (a + 3) :=
    (((constSynth (2 ^ a * 2 ^ a) (sqPowPos a)).seq (leafSelect a ct)).seq
      (xorTreeStages a a)).castDepth (by omega)
  let H_end := csIterH (csNumStages a) (2 ^ a + 1)
  let stg2 : MultiCircuit (2 ^ a * 2 ^ 0 + 2) ((a + 2) * 2 + 2) (1 + 3 * csNumStages a + 1) :=
    (((csInitStep a).seq (csStages (a + 2) (csNumStages a) (2 ^ a + 1))).seq
      (csPadToTwo (a + 2) H_end)).castDepth (by omega)
  let stg3 : MultiCircuit ((a + 2) * 2 + 2) 1 (2 + 3 * Nat.clog 2 (a + 1) + 1) :=
    (((ksInit a).seq (ksRounds a (Nat.clog 2 (a + 1)))).seq
      (ksFinalXor a)).castDepth (by omega)
  (stg01.seq stg2).seq stg3

/-- Compiled layered `{XOR, NAND}` decryption circuit `C_{Dec, ct}` (`Proposition 6.5`). -/
def decryptionCircuit (a : ℕ) (_ha : 1 ≤ a) (ct : Ct (2 ^ a) (2 ^ a)) :
    LayeredCircuit (2 ^ a * 2 ^ a) (bootDepth a) :=
  (decryptionMultiCircuit a ct).toLayered (by decide) (0 : Fin 1)

lemma bootDepth_bound (a : ℕ) :
    (bootDepth a : ℝ) ≤
      3 * ((a : ℝ) / Real.logb 2 (3 / 2)) + 4 * (a : ℝ) +
        (3 * (Nat.clog 2 (a + 1) : ℝ) + 14) ∧
    bootDepth a ≤ 11 * a + 17 := by
  refine ⟨?_, ?_⟩
  · unfold bootDepth csNumStages
    have hceil_lt :
        (Nat.ceil ((a : ℝ) / Real.logb 2 (3 / 2)) : ℝ) ≤
          (a : ℝ) / Real.logb 2 (3 / 2) + 1 := by
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hpos : 0 < (a : ℝ) / Real.logb 2 (3 / 2) :=
          div_pos (by positivity) logb_two_three_halves_pos
        exact (Nat.ceil_lt_add_one hpos.le).le
    have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    push_cast
    linarith
  · unfold bootDepth
    have hcs := csNumStages_le a
    have hclog : Nat.clog 2 (a + 1) ≤ a + 1 :=
      Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    omega

/-- **Proposition 6.5** (`prop:wallace-boot`, Logarithmic-Depth Decryption Circuit):
For every `a ≥ 1` (`n = 2^a`) and every public ciphertext `ct ∈ 𝔽₂^{2n}`, the compiled
`{XOR, NAND}` layered Boolean circuit `decryptionCircuit a ha ct` on `n²` secret-key bits:
1. Evaluates `decWithKey S_gate ct` identically for every `S_gate ∈ 𝔽₂^{n × n}`;
2. Has depth bounds `bootDepth a ≤ 3 log_{3/2}(2^a) + 4 a + (3 clog₂(a + 1) + 14)` and `bootDepth a ≤ 11 a + 17`;
3. Has total gate count `(decryptionCircuit a ha ct).size ≤ 90 * (2^a * 2^a) = O(n²)`. -/
theorem prop_wallace_boot (a : ℕ) (ha : 1 ≤ a) (ct : Ct (2 ^ a) (2 ^ a)) :
    (∀ S_gate : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2,
      (decryptionCircuit a ha ct).eval (flattenKey S_gate) = decWithKey S_gate ct) ∧
    (bootDepth a : ℝ) ≤
      3 * ((a : ℝ) / Real.logb 2 (3 / 2)) + 4 * (a : ℝ) +
        (3 * (Nat.clog 2 (a + 1) : ℝ) + 14) ∧
    bootDepth a ≤ 11 * a + 17 ∧
    (decryptionCircuit a ha ct).size ≤ 90 * (2 ^ a * 2 ^ a) := by
  have hb := bootDepth_bound a
  refine ⟨?_, hb.1, hb.2, ?_⟩
  · -- Functional correctness for every `S_gate`:
    intro S_gate
    unfold decryptionCircuit
    rw [MultiCircuit.eval_toLayered]
    unfold decryptionMultiCircuit
    simp only [MultiCircuit.eval_castDepth, MultiCircuit.eval_seq]
    set st0 := (constSynth (2 ^ a * 2 ^ a) (sqPowPos a)).eval (flattenKey S_gate)
    have h0 := eval_constSynth (sqPowPos a) (flattenKey S_gate)
    set st1 := (leafSelect a ct).eval st0
    have h1 := eval_leafSelect ct S_gate st0 h0.1 h0.2.1 h0.2.2
    set stPar := (xorTreeStages a a).eval st1
    have hPar := eval_xorTreeStages a a st1
    have hy_par : ∀ j : Fin (2 ^ a),
        stPar (Fin.castAdd 2 (finProdFinEquiv (j, (0 : Fin 1)))) = ctPhase S_gate ct j :=
      fun j => (hPar.1 j).trans (h1.1 j)
    have hz_par : stPar (Fin.natAdd (2 ^ a * 2 ^ 0) (0 : Fin 2)) = 0 :=
      hPar.2.1.trans h1.2.1
    have ho_par : stPar (Fin.natAdd (2 ^ a * 2 ^ 0) (1 : Fin 2)) = 1 :=
      hPar.2.2.trans h1.2.2
    -- Stage 2:
    set stInit := (csInitStep a).eval stPar
    have hInit := eval_csInitStep ha (ctPhase S_gate ct) stPar hy_par hz_par ho_par
    have hlt_2W : gridSum (a + 2) (2 ^ a + 1) stInit < 2 ^ (a + 2) := by
      rw [hInit.1]; exact deltaBias_add_wt_lt ha (ctPhase S_gate ct)
    set stCS := (csStages (a + 2) (csNumStages a) (2 ^ a + 1)).eval stInit
    have hCS := eval_csStages (by omega : 1 ≤ a + 2) (csNumStages a) (2 ^ a + 1)
      stInit hlt_2W hInit.2.1 hInit.2.2
    let H_end := csIterH (csNumStages a) (2 ^ a + 1)
    have hHend_le2 : H_end ≤ 2 := csIterH_le_two a ha
    set stTwo := (csPadToTwo (a + 2) H_end).eval stCS
    have hTwo := eval_csPadToTwo hHend_le2 stCS hCS.2.1 hCS.2.2
    have hgrid_two : gridSum (a + 2) 2 stTwo = wt (ctPhase S_gate ct) + deltaBias a :=
      hTwo.1.trans (hCS.1.trans hInit.1)
    -- Stage 3:
    let xVec : Fin (a + 2) → F2 :=
      fun c => stTwo (Fin.castAdd 2 (finProdFinEquiv (c, (0 : Fin 2))))
    let yVec : Fin (a + 2) → F2 :=
      fun c => stTwo (Fin.castAdd 2 (finProdFinEquiv (c, (1 : Fin 2))))
    let xLo : Fin (a + 1) → F2 := fun c => xVec ⟨c.1, by omega⟩
    let yLo : Fin (a + 1) → F2 := fun c => yVec ⟨c.1, by omega⟩
    let gLo : Fin (a + 1) → F2 := fun c => xLo c * yLo c
    let pLo : Fin (a + 1) → F2 := fun c => xLo c + yLo c
    set stKS0 := (ksInit a).eval stTwo
    have hKS0 := eval_ksInit a stTwo
    set stKSR := (ksRounds a (Nat.clog 2 (a + 1))).eval stKS0
    have hKSR := eval_ksRounds a gLo pLo stKS0 hKS0.1 (Nat.clog 2 (a + 1))
    -- At `c = ⟨a, _⟩`, `min (a + 1) (2 ^ R_ks) = a + 1`:
    have hpow_R : a + 1 ≤ 2 ^ (Nat.clog 2 (a + 1)) := Nat.le_pow_clog (by decide) (a + 1)
    have hGa : stKSR ⟨a, by omega⟩ = carryRange gLo pLo 0 (a + 1) 0 := by
      have hspec := hKSR.1 ⟨a, by omega⟩ 0
      rw [mul_zero, add_zero] at hspec
      have hmin : min (a + 1) (2 ^ (Nat.clog 2 (a + 1))) = a + 1 := Nat.min_eq_left hpow_R
      rw [hmin, Nat.sub_self] at hspec
      exact hspec
    have htopXor : stKSR ⟨2 * (a + 1), by omega⟩ = xVec ⟨a + 1, by omega⟩ + yVec ⟨a + 1, by omega⟩ :=
      hKSR.2.trans hKS0.2
    unfold ksFinalXor
    simp only [MultiCircuit.eval_oneStep, LayeredCircuit.evalGate]
    rw [htopXor, hGa]
    -- Use `carryRange_zero_spec` at `k = a + 1`:
    obtain ⟨hSlo_lt, hcarry_spec⟩ := carryRange_zero_spec xLo yLo (a + 1) le_rfl
    have hfilt_univ :
        Finset.univ.filter (fun c : Fin (a + 1) => c.1 < a + 1) = Finset.univ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c.2]
    rw [hfilt_univ] at hSlo_lt hcarry_spec
    let S_lo := ∑ c : Fin (a + 1), (bitNat (xLo c) + bitNat (yLo c)) * 2 ^ c.1
    have hSlo_lt' : S_lo < 2 * 2 ^ (a + 1) := hSlo_lt
    rw [hcarry_spec]
    -- Relate `gridSum (a + 2) 2 stTwo` to `S_lo + (bitNat x_{a+1} + bitNat y_{a+1}) * 2^{a+1}`:
    have hgrid_split :
        gridSum (a + 2) 2 stTwo =
        S_lo + (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1) := by
      unfold gridSum
      rw [Fin.sum_univ_castSucc]
      rfl
    have htot_lt : S_lo +
        (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1) <
        2 * 2 ^ (a + 1) := by
      rw [← hgrid_split, hgrid_two, ← pow_succ']
      exact deltaBias_add_wt_lt ha (ctPhase S_gate ct)
    set cBit : F2 := if 2 ^ (a + 1) ≤ S_lo then 1 else 0
    have hSlo_div : S_lo = bitNat cBit * 2 ^ (a + 1) + S_lo % 2 ^ (a + 1) := by
      by_cases hge : 2 ^ (a + 1) ≤ S_lo
      · have hc1 : cBit = 1 := if_pos hge
        rw [hc1, bitNat_one, one_mul]
        have hdiv1 : S_lo / 2 ^ (a + 1) = 1 := by
          have h1 := Nat.div_add_mod S_lo (2 ^ (a + 1))
          have h2 := Nat.mod_lt S_lo (Nat.pow_pos (n := a + 1) (by decide : 0 < 2))
          by_cases hq0 : S_lo / 2 ^ (a + 1) = 0
          · rw [hq0, mul_zero, zero_add] at h1; omega
          · by_cases hq1 : S_lo / 2 ^ (a + 1) = 1
            · exact hq1
            · exfalso
              have hge2 : 2 ≤ S_lo / 2 ^ (a + 1) := by
                generalize S_lo / 2 ^ (a + 1) = q at hq0 hq1 ⊢
                omega
              have hmul_ge : 2 ^ (a + 1) * 2 ≤ 2 ^ (a + 1) * (S_lo / 2 ^ (a + 1)) :=
                Nat.mul_le_mul_left (2 ^ (a + 1)) hge2
              omega
        have hdm := Nat.div_add_mod S_lo (2 ^ (a + 1))
        rw [hdiv1, mul_one] at hdm
        exact hdm.symm
      · have hc0 : cBit = 0 := if_neg hge
        rw [hc0, bitNat_zero, zero_mul, zero_add,
          Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)]
    have hrem_lt : S_lo % 2 ^ (a + 1) < 2 ^ (a + 1) :=
      Nat.mod_lt S_lo (Nat.pow_pos (by decide))
    have htop_sum_le1 :
        bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit ≤ 1 := by
      by_contra hgt1
      have hge2 : 2 ≤
          bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit := by
        omega
      have : 2 * 2 ^ (a + 1) ≤
          S_lo + (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1) := by
        calc
          2 * 2 ^ (a + 1)
            ≤ (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit) *
                2 ^ (a + 1) := Nat.mul_le_mul_right _ hge2
          _ ≤ (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit) *
                2 ^ (a + 1) + S_lo % 2 ^ (a + 1) := Nat.le_add_right _ _
          _ = S_lo +
                (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1) := by
              conv_rhs => rw [hSlo_div]
              ring
      omega
    have hge_top_iff :
        (2 ^ (a + 1) ≤ wt (ctPhase S_gate ct) + deltaBias a) ↔
        bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit = 1 := by
      rw [← hgrid_two, hgrid_split]
      constructor
      · intro hge
        by_contra hne1
        have h0 :
            bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit = 0 := by
          omega
        have : S_lo +
            (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1) <
            2 ^ (a + 1) := by
          calc
            S_lo + (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1)
              = (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit) *
                  2 ^ (a + 1) + S_lo % 2 ^ (a + 1) := by
                  conv_lhs => rw [hSlo_div]
                  ring
            _ = S_lo % 2 ^ (a + 1) := by rw [h0, zero_mul, zero_add]
            _ < 2 ^ (a + 1) := hrem_lt
        omega
      · intro h1
        calc
          2 ^ (a + 1)
            = (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit) *
                2 ^ (a + 1) := by rw [h1, one_mul]
          _ ≤ (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩) + bitNat cBit) *
                2 ^ (a + 1) + S_lo % 2 ^ (a + 1) := Nat.le_add_right _ _
          _ = S_lo +
                (bitNat (xVec ⟨a + 1, by omega⟩) + bitNat (yVec ⟨a + 1, by omega⟩)) * 2 ^ (a + 1) := by
              conv_rhs => rw [hSlo_div]
              ring
    have hf2_le1 : ∀ (u v w : F2), bitNat u + bitNat v + bitNat w ≤ 1 →
        (u + v) + w = (if bitNat u + bitNat v + bitNat w = 1 then 1 else 0) := by
      intro u v w; fin_cases u <;> fin_cases v <;> fin_cases w <;> decide
    rw [hf2_le1 _ _ _ htop_sum_le1]
    unfold decWithKey majBool
    exact ite_congr_iff_wb (hge_top_iff.symm.trans (deltaBias_threshold_iff ha (ctPhase S_gate ct)))
  · -- Gate count `size ≤ 90 * (2^a * 2^a)`:
    unfold decryptionCircuit
    rw [MultiCircuit.size_toLayered]
    unfold decryptionMultiCircuit
    simp only [MultiCircuit.size_castDepth, MultiCircuit.size_seq]
    rw [size_constSynth _ (sqPowPos a)]
    simp only [leafSelect, csInitStep, csPadToTwo, ksInit, ksFinalXor,
      MultiCircuit.size_castDepth, MultiCircuit.size_seq, MultiCircuit.size_oneStep]
    have hxor := size_xorTreeStages a a
    have hcs := size_csStages (a + 2) (csNumStages a) (2 ^ a + 1)
    have hks := size_ksRounds a (Nat.clog 2 (a + 1))
    rw [hks]
    have hn_ge2 : 2 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      simpa using this
    have ha_le_n : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have hclog_le : Nat.clog 2 (a + 1) ≤ 2 ^ a := by
      have : Nat.clog 2 (a + 1) ≤ a + 1 :=
        Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
      omega
    -- Bound every stage linearly in `n * n` (`n = 2^a ≥ 2`) with pure `Nat.mul_le_mul` + `omega`:
    let n := 2 ^ a
    have h2n_le_nn : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn_ge2
    have hnn_ge4 : 4 ≤ n * n := by
      have : 4 ≤ 2 * n := by dsimp [n] at hn_ge2 ⊢; omega
      omega
    have ha1_le_n : a + 1 ≤ n := ha_le_n
    have ha2_le_2n : a + 2 ≤ 2 * n := by omega
    have hn1_le_2n : n + 1 ≤ 2 * n := by omega
    have hxor_bound : (xorTreeStages a a).size ≤ n * n + 2 * n := by
      have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      dsimp [n] at h1 ⊢
      omega
    have hinit_bound : (a + 2) * (n + 1) + 2 ≤ 4 * (n * n) + 2 := by
      have h1 : (a + 2) * (n + 1) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul ha2_le_2n hn1_le_2n
      have h2 : (2 * n) * (2 * n) = 4 * (n * n) := by ring
      omega
    have hcs_bound :
        (csStages (a + 2) (csNumStages a) (n + 1)).size ≤ 42 * (n * n) := by
      have hquad_pow : ∀ m : ℕ, 1 ≤ m → (m + 1) * (m + 2) ≤ 3 * 2 ^ m := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
            intro _
            by_cases hm0 : m = 0
            · subst hm0; decide
            · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
              have ihm := ih hm1
              rw [pow_succ']
              have hlin : (m + 1 + 1) * (m + 1 + 2) ≤ 2 * ((m + 1) * (m + 2)) := by
                rcases m with _ | k
                · omega
                · exact Nat.le.intro (by
                    ring : (k + 1 + 1 + 1) * (k + 1 + 1 + 2) + k * (k + 3) =
                      2 * ((k + 1 + 1) * (k + 1 + 2)))
              calc
                (m + 1 + 1) * (m + 1 + 2)
                  ≤ 2 * ((m + 1) * (m + 2)) := hlin
                _ ≤ 2 * (3 * 2 ^ m) := Nat.mul_le_mul_left 2 ihm
                _ = 3 * (2 * 2 ^ m) := by ring
      have hq : (a + 1) * (a + 2) ≤ 3 * n := hquad_pow a ha
      have hstages := csNumStages_le a
      have h1 : csNumStages a * (3 * ((a + 2) * (n + 1) + 2)) ≤
          (2 * (a + 1)) * (3 * ((a + 2) * (n + 1) + 2)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * (a + 1)) * (3 * ((a + 2) * (n + 1) + 2)) =
          6 * ((a + 1) * (a + 2)) * (n + 1) + 12 * (a + 1) := by ring
      have h3 : 6 * ((a + 1) * (a + 2)) * (n + 1) ≤ (6 * (3 * n)) * (2 * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hq) hn1_le_2n
      have h4 : (6 * (3 * n)) * (2 * n) = 36 * (n * n) := by ring
      have h5 : 12 * (a + 1) ≤ 6 * (2 * n) := by omega
      have hcs' : (csStages (a + 2) (csNumStages a) (n + 1)).size ≤
          csNumStages a * (3 * ((a + 2) * (n + 1) + 2)) := hcs
      omega
    have hks_bound : Nat.clog 2 (a + 1) * (8 * (a + 1) + 9) ≤ 13 * (n * n) := by
      have h1 : Nat.clog 2 (a + 1) * (8 * (a + 1) + 9) ≤ n * (8 * n + 9) :=
        Nat.mul_le_mul hclog_le (by omega)
      have h2 : n * (8 * n + 9) = 8 * (n * n) + 9 * n := by ring
      have h3 : 9 * n ≤ 5 * (2 * n) := by omega
      omega
    dsimp [n] at h2n_le_nn hnn_ge4 ha1_le_n ha2_le_2n hxor_bound hinit_bound hcs_bound hks_bound
    omega

/-! ## `SchemeBoot` (`mkBootFHEScheme`) and Assumption 6.6(2) (`CircPRMAssumption2`) -/

/-- Sample the bootstrapping key `bk ∈ (𝔽₂^{2n})^{n²}` encrypting the `n²` bits of `S_gate`
under `S₀` with marginal Bernoulli rate `ermRate cfg.dStar cfg.h_mask cfg.L_sum`
(`Proposition 6.5` & `Assumption 6.6(2)`, `construction.tex`). -/
def sampleBootKey {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (S₀ S_gate : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2) :
    FinDist (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a)) :=
  let p_bk := if 2 ≤ cfg.h_mask then ermRate cfg.h_mask cfg.L_sum else 0
  have hp : 0 ≤ p_bk ∧ p_bk ≤ 1 := by
    dsimp [p_bk]
    by_cases hh : 2 ≤ cfg.h_mask
    · rw [if_pos hh]
      exact ⟨ermRate_nonneg (by omega) cfg.L_sum, ermRate_le_one hh cfg.L_sum⟩
    · rw [if_neg hh]; norm_num
  FinDist.piFin fun k =>
    let b_k := flattenKey S_gate k
    (FinDist.unifType (Fin (2 ^ a) → F2)).bind fun u_k =>
      (FinDist.berVec (2 ^ a) p_bk hp.1 hp.2).map fun e_k =>
        (u_k, fun r => (S₀.transpose.mulVec u_k) r + e_k r + b_k)

/-- Evaluation key of `SchemeBoot`: `K_in`, `L_boot(n) + 1` leveled key-switching triples
`evk_1, ..., evk_{L_boot + 1}`, and the `n²`-ciphertext bootstrapping key `bk`. -/
structure BootFHEEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) where
  K_in : KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)
  levels : Fin (bootDepth a + 1) → LevelEvk a n₀ cfg
  bk : Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a)

def bootFHEEvkEquiv (a n₀ : ℕ) (cfg : EncodingConfig a n₀) :
    BootFHEEvk a n₀ cfg ≃
      (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
       (Fin (bootDepth a + 1) → LevelEvk a n₀ cfg) ×
       (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))) where
  toFun e := (e.K_in, e.levels, e.bk)
  invFun p := { K_in := p.1, levels := p.2.1, bk := p.2.2 }
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance instBitEncodingBootFHEEvk (a n₀ : ℕ) (cfg : EncodingConfig a n₀) :
    BitEncoding (BootFHEEvk a n₀ cfg) :=
  let beP : BitEncoding
    (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
     (Fin (bootDepth a + 1) → LevelEvk a n₀ cfg) ×
     (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))) := inferInstance
  { bitLen := beP.bitLen
    equiv := (bootFHEEvkEquiv a n₀ cfg).trans beP.equiv }

lemma IsSingleWireMap.mkBootFHEEvk {α : Type} {beα : BitEncoding α}
    {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    {f₁ : α → KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a)}
    {f₂ : α → Fin (bootDepth a + 1) → LevelEvk a n₀ cfg}
    {f₃ : α → Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a)}
    (h₁ : IsSingleWireMap beα inferInstance f₁)
    (h₂ : IsSingleWireMap beα (instBitEncodingFinLevelEvk a n₀ cfg (bootDepth a + 1)) f₂)
    (h₃ : IsSingleWireMap beα inferInstance f₃) :
    IsSingleWireMap beα (instBitEncodingBootFHEEvk a n₀ cfg)
      (fun x => ({ K_in := f₁ x, levels := f₂ x, bk := f₃ x } : BootFHEEvk a n₀ cfg)) :=
  fun j => (h₁.prod (h₂.prod h₃)) j

/-- Key generation for `SchemeBoot` (`Proposition 6.5`, `construction.tex`),
retaining `sk = (S_init, S_{L_boot})`. -/
def bootFHEKeyGen {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    FinDist (PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a)) :=
  let L_tot := bootDepth a + 1
  (pkKeyGenDist n₀ (2 ^ a) hn₀).bind fun ⟨pk, S_init⟩ =>
    (FinDist.unifType (Fin (L_tot + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_lvl =>
      (FinDist.unifType (Fin L_tot → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid =>
        (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
          (S_lvl 0) (cfg.F_in S_init)).bind fun K_in =>
          (FinDist.piFin fun τ : Fin L_tot =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
                (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                  (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                  ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
            fun lvls =>
              (sampleBootKey cfg (S_lvl 0) (S_lvl (Fin.last L_tot))).map fun bk =>
                (pk,
                 { K_in := K_in, levels := lvls, bk := bk },
                 (S_init, S_lvl ⟨bootDepth a, by dsimp [L_tot]; omega⟩))

/-- Advance a ciphertext under `S_0` across levels `1, ..., k` to `S_k` via `EvalXOR(·, (0, 0))`. -/
def bootAdvanceFromZero {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (lvls : Fin (bootDepth a + 1) → LevelEvk a n₀ cfg) :
    ∀ (k : ℕ), k ≤ bootDepth a → Ct (2 ^ a) (2 ^ a) → FinDist (Ct (2 ^ a) (2 ^ a))
  | 0, _, ct => FinDist.pure ct
  | k + 1, hk, ct =>
      (bootAdvanceFromZero cfg lvls k (le_of_lt hk) ct).bind fun ct_prev =>
        evalXOR cfg (lvls ⟨k, Nat.lt_succ_of_lt hk⟩).K_xor ct_prev (zeroCt (2 ^ a) (2 ^ a))

/-- Input conversion for `SchemeBoot`: switches `ct₀` from `S_init` to `S_0` via `K_in` and
advances across `L_boot(n)` levels to `S_{L_boot}` (`construction.tex`, Section `subsec:full-scheme`). -/
def bootInConvert {a n₀ : ℕ} (cfg : EncodingConfig a n₀)
    (evk : BootFHEEvk a n₀ cfg) (ct₀ : Ct n₀ (2 ^ a)) :
    FinDist (Ct (2 ^ a) (2 ^ a)) :=
  (evalRef cfg evk.K_in ct₀).bind (bootAdvanceFromZero cfg evk.levels (bootDepth a) le_rfl)

/-- Gate-plus-bootstrap operation for `SchemeBoot`: evaluates a single `GateOp` on `S_{L_boot}`
ciphertexts into `S_gate = S_{L_boot + 1}` and immediately evaluates `decryptionCircuit` on `bk`
across levels `1, ..., L_boot` to refresh back to `S_{L_boot}` (`Section subsec:full-scheme`). -/
def bootEvalGateAndRefresh {a n₀ w_prev : ℕ} (ha : 1 ≤ a) (cfg : EncodingConfig a n₀)
    (evk : BootFHEEvk a n₀ cfg)
    (prevCts : Fin w_prev → Ct (2 ^ a) (2 ^ a))
    (op : GateOp w_prev) : FinDist (Ct (2 ^ a) (2 ^ a)) :=
  let gateLvl := evk.levels ⟨bootDepth a, Nat.lt_succ_self _⟩
  let bootLvls : Fin (bootDepth a) → LevelEvk a n₀ cfg :=
    fun τ => evk.levels τ.castSucc
  (evalGateHom cfg gateLvl prevCts op).bind fun ct_gate =>
    let C_dec := decryptionCircuit a ha ct_gate
    (evalLayersHom cfg bootLvls C_dec evk.bk (Fin.last (bootDepth a))).map fun finalLayer =>
      finalLayer C_dec.outWire

/-- Layer-by-layer evaluation with per-gate bootstrapping for `SchemeBoot`. -/
def bootEvalLayers {a n₀ μ L : ℕ} (ha : 1 ≤ a) (cfg : EncodingConfig a n₀)
    (evk : BootFHEEvk a n₀ cfg)
    (C : LayeredCircuit μ L)
    (inCts : Fin μ → Ct (2 ^ a) (2 ^ a)) :
    ∀ t : Fin (L + 1), FinDist (Fin (C.width t) → Ct (2 ^ a) (2 ^ a))
  | ⟨0, _⟩ => FinDist.pure (fun i => inCts (Fin.cast C.width_zero i))
  | ⟨t + 1, ht⟩ =>
      (bootEvalLayers ha cfg evk C inCts ⟨t, Nat.lt_of_succ_lt ht⟩).bind fun prev =>
        FinDist.piFin fun j =>
          bootEvalGateAndRefresh ha cfg evk prev (C.gates ⟨t, Nat.lt_succ_iff.mp ht⟩ j)

/-- Multi-hop evaluation `evalHop` for `SchemeBoot`. -/
def bootEvalHop {a n₀ μ L : ℕ} (ha : 1 ≤ a) (cfg : EncodingConfig a n₀)
    (evk : BootFHEEvk a n₀ cfg)
    (C : LayeredCircuit μ L)
    (inCts : Fin μ → Ct (2 ^ a) (2 ^ a)) :
    FinDist (Ct (2 ^ a) (2 ^ a)) :=
  (bootEvalLayers ha cfg evk C inCts (Fin.last L)).map fun finalLayer =>
    finalLayer C.outWire

/-- Package `SchemeBoot` into a `MultiHopFHEScheme`. -/
def mkBootFHEScheme
    (aFn n₀Fn : ℕ → ℕ) (ha : ∀ lam, 1 ≤ aFn lam) (hn₀ : ∀ lam, 1 ≤ n₀Fn lam)
    (cfgFn : ∀ lam, EncodingConfig (aFn lam) (n₀Fn lam)) :
    MultiHopFHEScheme :=
  let DFn (lam : ℕ) := (cfgFn lam).h_mask * (cfgFn lam).dStar
  let mMaxFn (lam : ℕ) :=
    max (n₀Fn lam + 2 ^ (aFn lam) + (cfgFn lam).r_maj)
      (max ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_maj)
           ((2 ^ (aFn lam) + 2 ^ (aFn lam)) + (2 ^ (aFn lam) + 2 ^ (aFn lam)) + (cfgFn lam).r_nand))
  let MFn (lam : ℕ) := rmDim (DFn lam) (mMaxFn lam)
  { PK := fun lam => PubKey (n₀Fn lam) (2 ^ (aFn lam))
    EVK := fun lam => BootFHEEvk (aFn lam) (n₀Fn lam) (cfgFn lam)
    SK := fun lam => FullSecKey (n₀Fn lam) (2 ^ (aFn lam))
    CT0 := fun lam => Ct (n₀Fn lam) (2 ^ (aFn lam))
    CTEval := fun lam => Ct (2 ^ (aFn lam)) (2 ^ (aFn lam))
    keygen := fun lam => bootFHEKeyGen (hn₀ lam) (cfgFn lam)
    enc := fun {lam} pk b => encDist (hn₀ lam) pk b
    inConvert := fun {_lam} evk ct₀ => bootInConvert (cfgFn _) evk ct₀
    evalHop := fun {lam _μ _L} evk C cts => bootEvalHop (ha lam) (cfgFn lam) evk C cts
    decFresh := fun sk ct => decWithKey sk.1 ct
    decEval := fun sk ct => decWithKey sk.2 ct
    ctEvalBitLen := fun lam => 2 * (2 ^ (aFn lam))
    keygenTime := fun lam =>
      let Lb := bootDepth (aFn lam)
      n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam)) +
        (3 * (Lb + 1) + 1) * (2 ^ (aFn lam)) * ((cfgFn lam).L_sum + 1) * (MFn lam) ^ 2 +
        (2 ^ (aFn lam)) ^ 4
    encTime := fun lam => n₀Fn lam * (n₀Fn lam + 2 ^ (aFn lam))
    decFreshTime := fun lam => n₀Fn lam * 2 ^ (aFn lam)
    decTime := fun lam => (2 ^ (aFn lam)) ^ 2
    gateEvalTime := fun lam =>
      (90 * (2 ^ (aFn lam)) ^ 2 + 1) * 6 * (2 ^ (aFn lam)) * MFn lam }

/-- Real distribution of Assumption 6.6(2) (`def:circ-prm`(2)): the PRM-LPN entry sample
`(Coeff(U_in), Coeff(U_in) S_0 + Coeff(E_in))`, the `L_boot(n) + 1` leveled key-switching triples,
and the bootstrapping key `bk` encrypting `S_{L_boot + 1}` under `S_0` (`construction.tex`). -/
def CircPRMReal2 {a n₀ : ℕ} (cfg : EncodingConfig a n₀) :
    FinDist (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
             (Fin (bootDepth a + 1) → LevelEvk a n₀ cfg) ×
             (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))) :=
  let L_tot := bootDepth a + 1
  (FinDist.unifType (Fin (L_tot + 1) → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_lvl =>
    (FinDist.unifType (Fin L_tot → Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) F2)).bind fun S_mid =>
      (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
        (S_lvl 0) (fun _ => 0)).bind fun sample_in =>
        (FinDist.piFin fun τ : Fin L_tot =>
          (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
            (S_lvl τ.succ) (cfg.F_xor (S_lvl τ.castSucc))).bind fun K_xor =>
            (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
              (S_mid τ) (cfg.F_ref (S_lvl τ.castSucc))).bind fun K_ref =>
              (sampleKeySwitchKey (dStar := cfg.dStar) (h_mask := cfg.h_mask) (L_sum := cfg.L_sum)
                (S_lvl τ.succ) (cfg.F_nand (S_mid τ))).map fun K_nand =>
                ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
          fun lvls =>
            (sampleBootKey cfg (S_lvl 0) (S_lvl (Fin.last L_tot))).map fun bk =>
              (sample_in, lvls, bk)

/-- Uniform challenge distribution of Assumption 6.6(2) (`def:circ-prm`(2)). -/
def CircPRMUnif2 {a n₀ : ℕ} (cfg : EncodingConfig a n₀) :
    FinDist (KeySwitchKey (cfg.h_mask * cfg.dStar) (n₀ + 2 ^ a + cfg.r_maj) (2 ^ a) ×
             (Fin (bootDepth a + 1) → LevelEvk a n₀ cfg) ×
             (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))) :=
  let L_tot := bootDepth a + 1
  (FinDist.unifType _).bind fun sample_in =>
    (FinDist.piFin fun _ : Fin L_tot =>
      (FinDist.unifType _).bind fun K_xor =>
      (FinDist.unifType _).bind fun K_ref =>
      (FinDist.unifType _).map fun K_nand =>
        ({ K_xor := K_xor, K_ref := K_ref, K_nand := K_nand } : LevelEvk a n₀ cfg)).bind
      fun lvls =>
        (FinDist.piFin fun _ : Fin (2 ^ a * 2 ^ a) => FinDist.unifType _).map fun bk =>
          (sample_in, lvls, bk)

/-- **Assumption 6.6(2)** (`def:circ-prm`(2), Bootstrapping Circular / KDM Security of PRM-LPN
for `SchemeBoot`). -/
def CircPRMAssumption2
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
             (Fin (bootDepth a + 1) → LevelEvk a n₀ cfg) ×
             (Fin (2 ^ a * 2 ^ a) → Ct (2 ^ a) (2 ^ a))),
          𝓜.Admissible D →
          FinDist.adv (CircPRMReal2 cfg) (CircPRMUnif2 cfg) D.acc ≤
            ((D.time : ℝ) + 1) * (2 : ℝ) ^ (-η * prmLambdaReal a cfg.dStar)

end RMCompactHE
