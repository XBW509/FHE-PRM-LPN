/-
  RMCompactHE/ReedMuller.lean
  Multilinear Boolean polynomials `𝔹_m`, Möbius inversion, binary Reed–Muller codes `RM(D, m)`,
  dimension `M(D, m)`, Plotkin minimum distance `2^{m - D}`, dual-RM `(2^{D+1} - 1)`-wise
  evaluation independence, homogeneous slices, and exterior algebra `Λ^*(𝔽₂^m)`.
-/
import RMCompactHE.Prob
import Mathlib.Data.Matrix.Basic

noncomputable section

open scoped BigOperators
open Finset

namespace RMCompactHE

/-! ## Binary Vectors and Inner Products -/

/-- Indicator vector `𝟏_J ∈ 𝔽₂^m` of a subset `J ⊆ [m]`. -/
def indVec {m : ℕ} (J : Finset (Fin m)) : Fin m → F2 :=
  fun i => if i ∈ J then 1 else 0

/-- All-ones vector `𝟏_n ∈ 𝔽₂^n`. -/
def onesVec (n : ℕ) : Fin n → F2 :=
  fun _ => 1

/-- Standard `𝔽₂` inner product `⟨u, v⟩ = ∑_i u_i v_i mod 2`. -/
def dot {n : ℕ} (u v : Fin n → F2) : F2 :=
  ∑ i : Fin n, u i * v i

lemma dot_comm {n : ℕ} (u v : Fin n → F2) : dot u v = dot v u := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_add_left {n : ℕ} (u₁ u₂ v : Fin n → F2) :
    dot (u₁ + u₂) v = dot u₁ v + dot u₂ v := by
  unfold dot
  simp_rw [Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

lemma dot_add_right {n : ℕ} (u v₁ v₂ : Fin n → F2) :
    dot u (v₁ + v₂) = dot u v₁ + dot u v₂ := by
  unfold dot
  simp_rw [Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

lemma dot_smul_left {n : ℕ} (c : F2) (u v : Fin n → F2) :
    dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

lemma dot_smul_right {n : ℕ} (c : F2) (u v : Fin n → F2) :
    dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

@[simp]
lemma dot_zero_left {n : ℕ} (v : Fin n → F2) : dot 0 v = 0 := by
  simp [dot]

@[simp]
lemma dot_zero_right {n : ℕ} (u : Fin n → F2) : dot u 0 = 0 := by
  simp [dot]

lemma wt_indVec {m : ℕ} (J : Finset (Fin m)) : wt (indVec J) = J.card := by
  unfold wt indVec
  have hfilt : (Finset.univ.filter fun i : Fin m => (if i ∈ J then (1 : F2) else 0) ≠ 0) = J := by
    ext i
    by_cases hi : i ∈ J <;> simp [hi]
  rw [hfilt]

/-! ## Multilinear Boolean Polynomial Ring `𝔹_m` -/

/-- Multilinear Boolean polynomial in `𝔹_m = 𝔽₂[x₁,…,x_m]/(x₁²-x₁,…,x_m²-x_m)`,
represented canonically by its ANF coefficient table `coeff : Finset (Fin m) → F2`. -/
@[ext]
structure BoolPoly (m : ℕ) where
  coeff : Finset (Fin m) → F2
  deriving DecidableEq

namespace BoolPoly

def equivCoeff (m : ℕ) : BoolPoly m ≃ (Finset (Fin m) → F2) where
  toFun := BoolPoly.coeff
  invFun := BoolPoly.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance {m : ℕ} : Fintype (BoolPoly m) :=
  Fintype.ofEquiv (Finset (Fin m) → F2) (equivCoeff m).symm

instance {m : ℕ} : Zero (BoolPoly m) := ⟨⟨0⟩⟩
instance {m : ℕ} : Inhabited (BoolPoly m) := ⟨0⟩
instance {m : ℕ} : Nonempty (BoolPoly m) := ⟨0⟩

instance {m : ℕ} : One (BoolPoly m) :=
  ⟨⟨fun I => if I = ∅ then 1 else 0⟩⟩

instance {m : ℕ} : Add (BoolPoly m) :=
  ⟨fun f g => ⟨f.coeff + g.coeff⟩⟩

instance {m : ℕ} : Neg (BoolPoly m) :=
  ⟨fun f => ⟨-f.coeff⟩⟩

instance {m : ℕ} : Sub (BoolPoly m) :=
  ⟨fun f g => ⟨f.coeff - g.coeff⟩⟩

instance {m : ℕ} : SMul F2 (BoolPoly m) :=
  ⟨fun c f => ⟨c • f.coeff⟩⟩

/-- Multiplication in `𝔹_m`: `x^A · x^B = x^{A ∪ B}`. -/
instance {m : ℕ} : Mul (BoolPoly m) :=
  ⟨fun f g =>
    ⟨fun I =>
      ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun p => p.1 ∪ p.2 = I), f.coeff p.1 * g.coeff p.2⟩⟩

@[simp] lemma zero_coeff {m : ℕ} (I : Finset (Fin m)) : (0 : BoolPoly m).coeff I = 0 := rfl
@[simp] lemma one_coeff {m : ℕ} (I : Finset (Fin m)) :
    (1 : BoolPoly m).coeff I = if I = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff {m : ℕ} (f g : BoolPoly m) (I : Finset (Fin m)) :
    (f + g).coeff I = f.coeff I + g.coeff I := rfl
@[simp] lemma neg_coeff {m : ℕ} (f : BoolPoly m) (I : Finset (Fin m)) :
    (-f).coeff I = -f.coeff I := rfl
@[simp] lemma sub_coeff {m : ℕ} (f g : BoolPoly m) (I : Finset (Fin m)) :
    (f - g).coeff I = f.coeff I - g.coeff I := rfl
@[simp] lemma smul_coeff {m : ℕ} (c : F2) (f : BoolPoly m) (I : Finset (Fin m)) :
    (c • f).coeff I = c * f.coeff I := rfl

lemma mul_coeff {m : ℕ} (f g : BoolPoly m) (I : Finset (Fin m)) :
    (f * g).coeff I =
      ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
        (fun p => p.1 ∪ p.2 = I), f.coeff p.1 * g.coeff p.2 := rfl

instance {m : ℕ} : AddCommGroup (BoolPoly m) where
  add_assoc a b c := by ext I; exact add_assoc _ _ _
  zero_add a := by ext I; exact zero_add _
  add_zero a := by ext I; exact add_zero _
  nsmul n a := ⟨n • a.coeff⟩
  nsmul_zero a := by ext I; exact zero_nsmul (a.coeff I)
  nsmul_succ n a := by ext I; exact succ_nsmul (a.coeff I) n
  zsmul z a := ⟨z • a.coeff⟩
  zsmul_zero' a := by ext I; exact zero_zsmul (a.coeff I)
  zsmul_succ' n a := by ext I; exact SubNegMonoid.zsmul_succ' n (a.coeff I)
  zsmul_neg' n a := by ext I; exact SubNegMonoid.zsmul_neg' n (a.coeff I)
  neg_add_cancel a := by ext I; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext I; exact sub_eq_add_neg _ _
  add_comm a b := by ext I; exact add_comm _ _

instance {m : ℕ} : Module F2 (BoolPoly m) where
  one_smul a := by ext I; exact one_mul _
  mul_smul c₁ c₂ a := by ext I; exact mul_assoc _ _ _
  smul_zero c := by ext I; exact mul_zero _
  smul_add c a b := by ext I; exact mul_add _ _ _
  add_smul c₁ c₂ a := by ext I; exact add_mul _ _ _
  zero_smul a := by ext I; exact zero_mul _

lemma add_self {m : ℕ} (f : BoolPoly m) : f + f = 0 := by
  ext I; exact f2_add_self _

lemma neg_eq_self {m : ℕ} (f : BoolPoly m) : -f = f := by
  ext I; exact f2_neg_eq_self _

@[simp]
lemma sum_coeff {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m) (I : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff I = ∑ i ∈ s, (f i).coeff I := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Monomial `x^S` in `𝔹_m`. -/
def monom {m : ℕ} (S : Finset (Fin m)) : BoolPoly m :=
  ⟨fun I => if I = S then 1 else 0⟩

/-- Coordinate variable `x_i` in `𝔹_m`. -/
def var {m : ℕ} (i : Fin m) : BoolPoly m :=
  monom {i}

/-- Point evaluation `f(x) = ∑_{I ⊆ [m]} c_I ∏_{i ∈ I} x_i`. -/
def eval {m : ℕ} (f : BoolPoly m) (x : Fin m → F2) : F2 :=
  ∑ I : Finset (Fin m), f.coeff I * ∏ i ∈ I, x i

/-- Boolean Möbius transform recovering ANF coefficients from truth tables. -/
def ofEval {m : ℕ} (g : (Fin m → F2) → F2) : BoolPoly m :=
  ⟨fun I => ∑ J ∈ I.powerset, g (indVec J)⟩

lemma prod_indVec_eq {m : ℕ} (I J : Finset (Fin m)) :
    (∏ i ∈ I, indVec J i) = if I ⊆ J then 1 else 0 := by
  by_cases hsub : I ⊆ J
  · rw [if_pos hsub]
    exact Finset.prod_eq_one fun i hi => by simp [indVec, hsub hi]
  · rw [if_neg hsub]
    rw [Finset.not_subset] at hsub
    obtain ⟨i, hiI, hiJ⟩ := hsub
    exact Finset.prod_eq_zero hiI (by simp [indVec, hiJ])

/-- Möbius orthogonality over `𝔽₂`: `∑_{A ⊆ I ⊆ B} 1 = δ_{A, B} mod 2`. -/
private lemma moebius_interval_sum {m : ℕ} {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    (∑ _I ∈ B.powerset.filter (fun I => A ⊆ I), (1 : F2)) = if A = B then 1 else 0 := by
  have hbij : (B.powerset.filter (fun I => A ⊆ I)).card = (B \ A).powerset.card := by
    refine Finset.card_bij (fun I _ => I \ A) ?_ ?_ ?_
    · intro _I hI
      simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      exact Finset.sdiff_subset_sdiff hI.1 (Finset.Subset.refl _)
    · intro I₁ hI₁ I₂ hI₂ heq
      simp only [Finset.mem_filter] at hI₁ hI₂
      rw [← Finset.sdiff_union_of_subset hI₁.2, ← Finset.sdiff_union_of_subset hI₂.2, heq]
    · intro D hD
      rw [Finset.mem_powerset] at hD
      refine ⟨D ∪ A, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hD.trans sdiff_subset) hAB, Finset.subset_union_right⟩
      · have hdisj : Disjoint D A := Disjoint.mono_left hD sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hbij, Finset.card_powerset]
  by_cases hEq : A = B
  · subst hEq; simp
  · rw [if_neg hEq]
    have hne : (B \ A).Nonempty := Finset.nonempty_of_ne_empty (by
      intro hemp
      exact hEq (Finset.Subset.antisymm hAB (Finset.sdiff_eq_empty_iff_subset.mp hemp)))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
    rw [hk, pow_succ]
    have h2 : (2 : F2) = 0 := by decide
    push_cast
    rw [h2, mul_zero]

lemma ofEval_eval {m : ℕ} (f : BoolPoly m) : ofEval (eval f) = f := by
  ext B
  simp only [ofEval, eval, prod_indVec_eq]
  rw [Finset.sum_comm]
  calc
    (∑ A : Finset (Fin m), ∑ J ∈ B.powerset, f.coeff A * if A ⊆ J then 1 else 0)
      = ∑ A : Finset (Fin m), f.coeff A *
          (∑ J ∈ B.powerset.filter (fun J => A ⊆ J), (1 : F2)) := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_filter]
    _ = ∑ A ∈ B.powerset, f.coeff A *
          (∑ J ∈ B.powerset.filter (fun J => A ⊆ J), (1 : F2)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun A _ hnot => ?_
          rw [Finset.mem_powerset] at hnot
          have hemp : B.powerset.filter (fun J => A ⊆ J) = ∅ := by
            ext J
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false,
              not_and]
            intro hJB hAJ
            exact hnot (hAJ.trans hJB)
          simp [hemp]
    _ = ∑ A ∈ B.powerset, f.coeff A * (if A = B then 1 else 0) := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [moebius_interval_sum (Finset.mem_powerset.mp hA)]
    _ = f.coeff B := by
          rw [Finset.sum_eq_single B]
          · simp
          · intro A _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_powerset.mpr (Finset.Subset.refl B))).elim

lemma eval_injective {m : ℕ} : Function.Injective (@eval m) :=
  Function.LeftInverse.injective ofEval_eval

lemma eval_bijective {m : ℕ} : Function.Bijective (@eval m) := by
  refine (Fintype.bijective_iff_injective_and_card (@eval m)).mpr ⟨eval_injective, ?_⟩
  rw [Fintype.card_congr (equivCoeff m)]
  simp [Fintype.card_pi]

lemma eval_ofEval {m : ℕ} (g : (Fin m → F2) → F2) : eval (ofEval g) = g := by
  obtain ⟨f, rfl⟩ := eval_bijective.surjective g
  rw [ofEval_eval]

@[simp] lemma eval_zero {m : ℕ} (x : Fin m → F2) : (0 : BoolPoly m).eval x = 0 := by
  simp [eval]

@[simp] lemma eval_one {m : ℕ} (x : Fin m → F2) : (1 : BoolPoly m).eval x = 1 := by
  simp [eval]

@[simp] lemma eval_add {m : ℕ} (f g : BoolPoly m) (x : Fin m → F2) :
    (f + g).eval x = f.eval x + g.eval x := by
  unfold eval
  simp_rw [add_coeff, add_mul]
  exact Finset.sum_add_distrib

@[simp] lemma eval_smul {m : ℕ} (c : F2) (f : BoolPoly m) (x : Fin m → F2) :
    (c • f).eval x = c * f.eval x := by
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => by simp [mul_assoc]

@[simp] lemma eval_monom {m : ℕ} (S : Finset (Fin m)) (x : Fin m → F2) :
    (monom S).eval x = ∏ i ∈ S, x i := by
  simp [eval, monom]

@[simp] lemma eval_var {m : ℕ} (i : Fin m) (x : Fin m → F2) :
    (var i).eval x = x i := by
  simp [var]

lemma prod_union_f2 {m : ℕ} (A B : Finset (Fin m)) (x : Fin m → F2) :
    (∏ i ∈ A, x i) * (∏ i ∈ B, x i) = ∏ i ∈ A ∪ B, x i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
      by_cases haB : a ∈ A ∪ B
      · rw [Finset.insert_eq_of_mem haB]
        obtain ⟨P, hP⟩ : ∃ P, (∏ i ∈ A ∪ B, x i) = x a * P :=
          ⟨∏ i ∈ (A ∪ B).erase a, x i, (Finset.mul_prod_erase (A ∪ B) x haB).symm⟩
        rw [hP, ← mul_assoc, f2_mul_self]
      · rw [Finset.prod_insert haB]

@[simp] lemma eval_mul {m : ℕ} (f g : BoolPoly m) (x : Fin m → F2) :
    (f * g).eval x = f.eval x * g.eval x := by
  unfold eval
  simp_rw [mul_coeff, Finset.sum_mul]
  have hrew : ∀ I : Finset (Fin m),
      (∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
          (fun p => p.1 ∪ p.2 = I),
          f.coeff p.1 * g.coeff p.2 * ∏ i ∈ I, x i) =
      (∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
          (fun p => p.1 ∪ p.2 = I),
          f.coeff p.1 * g.coeff p.2 * ∏ i ∈ p.1 ∪ p.2, x i) := by
    intro I
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  simp_rw [hrew]
  have hpart :
      (∑ I : Finset (Fin m),
        ∑ p ∈ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
          (fun p => p.1 ∪ p.2 = I),
          f.coeff p.1 * g.coeff p.2 * ∏ i ∈ p.1 ∪ p.2, x i) =
      ∑ p : Finset (Fin m) × Finset (Fin m),
        f.coeff p.1 * g.coeff p.2 * ∏ i ∈ p.1 ∪ p.2, x i := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun p _ => rfl
      ext p; simp
    · intro I₁ _ I₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact hne (hp₁.symm.trans hp₂)
  rw [hpart, Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  dsimp
  rw [← prod_union_f2 A B x]
  ring

instance {m : ℕ} : CommRing (BoolPoly m) where
  left_distrib a b c := eval_injective (by ext x; simp; ring)
  right_distrib a b c := eval_injective (by ext x; simp; ring)
  zero_mul a := eval_injective (by ext x; simp)
  mul_zero a := eval_injective (by ext x; simp)
  mul_assoc a b c := eval_injective (by ext x; simp; ring)
  one_mul a := eval_injective (by ext x; simp)
  mul_one a := eval_injective (by ext x; simp)
  mul_comm a b := eval_injective (by ext x; simp; ring)

/-- Every polynomial in `𝔹_m` is idempotent: `f² = f`. -/
lemma mul_self {m : ℕ} (f : BoolPoly m) : f * f = f :=
  eval_injective (by ext x; simp [f2_mul_self])

lemma one_add_mul_self {m : ℕ} (f : BoolPoly m) : (1 + f) * f = 0 := by
  rw [add_mul, one_mul, mul_self, add_self]

@[simp] lemma eval_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m)
    (x : Fin m → F2) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp] lemma eval_finset_prod {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m)
    (x : Fin m → F2) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.prod_insert hi, ih]

/-! ## Algebraic Degree and Reed–Muller Codes `RM(D, m)` -/

/-- Predicate `deg(f) ≤ D` in `𝔹_m`. -/
def IsDegLe {m : ℕ} (D : ℕ) (f : BoolPoly m) : Prop :=
  ∀ I : Finset (Fin m), D < I.card → f.coeff I = 0

/-- Algebraic degree `deg(f) ∈ ℕ` for nonzero `f` (taking value `0` on `0`). -/
def algDeg {m : ℕ} (f : BoolPoly m) : ℕ :=
  (Finset.univ.filter fun I => f.coeff I ≠ 0).sup Finset.card

/-- Extended algebraic degree in `WithBot ℕ`, with `algDegBot 0 = ⊥` (`-∞`). -/
def algDegBot {m : ℕ} (f : BoolPoly m) : WithBot ℕ :=
  (Finset.univ.filter fun I => f.coeff I ≠ 0).sup (fun I => (I.card : WithBot ℕ))

lemma algDeg_le_iff {m : ℕ} {D : ℕ} {f : BoolPoly m} :
    algDeg f ≤ D ↔ IsDegLe D f := by
  unfold algDeg IsDegLe
  rw [Finset.sup_le_iff]
  constructor
  · intro h I hcard
    by_contra hne
    exact Nat.not_le_of_gt hcard (h I (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hne⟩))
  · intro h I hmem
    by_contra hnot
    exact (Finset.mem_filter.mp hmem).2 (h I (Nat.lt_of_not_le hnot))

lemma le_algDeg_of_coeff_ne_zero {m : ℕ} {f : BoolPoly m} {I : Finset (Fin m)}
    (h : f.coeff I ≠ 0) : I.card ≤ algDeg f :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h⟩)

lemma isDegLe_zero {m : ℕ} (D : ℕ) : IsDegLe D (0 : BoolPoly m) :=
  fun _ _ => rfl

lemma isDegLe_one {m : ℕ} (D : ℕ) : IsDegLe D (1 : BoolPoly m) := by
  intro I hI
  have hne : I ≠ ∅ := (Finset.card_pos.mp (Nat.zero_lt_of_lt hI)).ne_empty
  simp [hne]

lemma isDegLe_mono {m : ℕ} {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) {f : BoolPoly m} (hf : IsDegLe D₁ f) :
    IsDegLe D₂ f :=
  fun I hI => hf I (lt_of_le_of_lt h hI)

lemma isDegLe_add {m : ℕ} {D : ℕ} {f g : BoolPoly m} (hf : IsDegLe D f) (hg : IsDegLe D g) :
    IsDegLe D (f + g) := by
  intro I hI; simp [hf I hI, hg I hI]

lemma isDegLe_smul {m : ℕ} {D : ℕ} (c : F2) {f : BoolPoly m} (hf : IsDegLe D f) :
    IsDegLe D (c • f) := by
  intro I hI; simp [hf I hI]

lemma isDegLe_monom {m : ℕ} (S : Finset (Fin m)) : IsDegLe S.card (monom S) := by
  intro I hI
  have hne : I ≠ S := fun h => (ne_of_gt hI) (h ▸ rfl)
  simp [monom, hne]

lemma isDegLe_var {m : ℕ} (i : Fin m) : IsDegLe 1 (var i) := by
  simpa [var] using isDegLe_monom ({i} : Finset (Fin m))

lemma isDegLe_mul {m : ℕ} {d₁ d₂ : ℕ} {f g : BoolPoly m}
    (hf : IsDegLe d₁ f) (hg : IsDegLe d₂ g) :
    IsDegLe (d₁ + d₂) (f * g) := by
  intro I hI
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hunion : p.1 ∪ p.2 = I := (Finset.mem_filter.mp hp).2
  have hcard : I.card ≤ p.1.card + p.2.card := by
    rw [← hunion]; exact Finset.card_union_le p.1 p.2
  by_cases h1 : d₁ < p.1.card
  · simp [hf p.1 h1]
  · have h2 : d₂ < p.2.card := by omega
    simp [hg p.2 h2]

lemma isDegLe_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι) {D : ℕ} (f : ι → BoolPoly m)
    (hf : ∀ i ∈ s, IsDegLe D (f i)) :
    IsDegLe D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isDegLe_zero D
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact isDegLe_add (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma isDegLe_finset_prod {m : ℕ} {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → BoolPoly m)
    (hf : ∀ i ∈ s, IsDegLe (d i) (f i)) :
    IsDegLe (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDegLe_one 0
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact isDegLe_mul (hf i (Finset.mem_insert_self i s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end BoolPoly

/-! ## Reed–Muller Submodule `RM(D, m)` and Dimension `M(D, m)` -/

/-- Reed–Muller dimension `M(D, m) = ∑_{j=0}^D binom(m, j)` for `D ≤ m`, and `2^m` for `D > m`. -/
def rmDim (D m : ℕ) : ℕ :=
  if D ≤ m then ∑ j ∈ Finset.range (D + 1), m.choose j else 2 ^ m

lemma rmDim_eq_sum_of_le {D m : ℕ} (h : D ≤ m) :
    rmDim D m = ∑ j ∈ Finset.range (D + 1), m.choose j := by
  simp [rmDim, h]

lemma card_monomLe (D m : ℕ) :
    Fintype.card {I : Finset (Fin m) // I.card ≤ D} = rmDim D m := by
  have hcard : Fintype.card {I : Finset (Fin m) // I.card ≤ D} =
      ((Finset.univ : Finset (Finset (Fin m))).filter fun I => I.card ≤ D).card :=
    Fintype.card_of_subtype _ (fun _ => by simp)
  rw [hcard]
  by_cases hDm : D ≤ m
  · rw [rmDim_eq_sum_of_le hDm]
    have hbi : ((Finset.univ : Finset (Finset (Fin m))).filter fun I => I.card ≤ D) =
        (Finset.range (D + 1)).biUnion (fun j => (Finset.univ : Finset (Fin m)).powersetCard j) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨I.card, Nat.lt_succ_of_le h, Finset.subset_univ I, rfl⟩,
        fun ⟨j, hj, _, hEq⟩ => hEq ▸ Nat.le_of_lt_succ hj⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I h₁ h₂
      rw [Finset.mem_powersetCard] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  · simp only [rmDim, if_neg hDm]
    have hall : ((Finset.univ : Finset (Finset (Fin m))).filter fun I => I.card ≤ D) =
        Finset.univ := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hIm : I.card ≤ m := by simpa using Finset.card_le_univ I
      omega
    rw [hall]
    simp

lemma rmDim_pos (D m : ℕ) : 1 ≤ rmDim D m := by
  rw [← card_monomLe]
  exact Fintype.card_pos_iff.mpr ⟨⟨∅, by simp⟩⟩

/-- Binary Reed–Muller code `RM(D, m) ⊆ 𝔹_m` as an `𝔽₂`-linear submodule. -/
def RM (D m : ℕ) : Submodule F2 (BoolPoly m) where
  carrier := {f | BoolPoly.IsDegLe D f}
  add_mem' hf hg := BoolPoly.isDegLe_add hf hg
  zero_mem' := BoolPoly.isDegLe_zero D
  smul_mem' c _ hf := BoolPoly.isDegLe_smul c hf

/-- Linear isomorphism `Coeff : RM(D, m) ≃ₗ[𝔽₂] 𝔽₂^{M(D, m)}` onto ANF coefficients of degree `≤ D`. -/
def rmCoeffEquiv (D m : ℕ) :
    RM D m ≃ₗ[F2] ({I : Finset (Fin m) // I.card ≤ D} → F2) where
  toFun f J := f.1.coeff J.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨⟨fun I => if h : I.card ≤ D then c ⟨I, h⟩ else 0⟩, by
    intro I hI
    simp [Nat.not_le_of_gt hI]⟩
  left_inv f := by
    ext I
    dsimp
    split_ifs with h
    · rfl
    · exact (f.2 I (Nat.lt_of_not_le h)).symm
  right_inv c := by
    ext J
    dsimp
    exact dif_pos J.2

instance (D m : ℕ) : Fintype (RM D m) :=
  Fintype.ofEquiv ({I : Finset (Fin m) // I.card ≤ D} → F2) (rmCoeffEquiv D m).symm.toEquiv

instance (D m : ℕ) : Nonempty (RM D m) := ⟨0⟩

lemma card_RM (D m : ℕ) : Fintype.card (RM D m) = 2 ^ rmDim D m := by
  rw [Fintype.card_congr (rmCoeffEquiv D m).toEquiv]
  simp [Fintype.card_pi, card_monomLe]

/-! ## Plotkin Minimum Distance `2^{m - D}` of `RM(D, m)` -/

private def splitPoly0 {m : ℕ} (f : BoolPoly (m + 1)) : BoolPoly m :=
  ⟨fun I => f.coeff (I.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)⟩

private def splitPoly1 {m : ℕ} (f : BoolPoly (m + 1)) : BoolPoly m :=
  ⟨fun I => f.coeff (insert (Fin.last m) (I.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩))⟩

private lemma splitPoly_eval {m : ℕ} (f : BoolPoly (m + 1)) (x : Fin (m + 1) → F2) :
    f.eval x = (splitPoly0 f).eval (fun i => x i.castSucc) +
      x (Fin.last m) * (splitPoly1 f).eval (fun i => x i.castSucc) := by
  classical
  unfold BoolPoly.eval splitPoly0 splitPoly1
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have hpart : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
      (Finset.univ : Finset (Finset (Fin m))).image (fun I => I.map emb) ∪
      (Finset.univ : Finset (Finset (Fin m))).image (fun I => insert (Fin.last m) (I.map emb)) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    let I : Finset (Fin m) := Finset.univ.filter (fun i => i.castSucc ∈ S)
    have hmap : I.map emb = S.erase (Fin.last m) := by
      ext j
      simp only [I, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hiS, rfl⟩
        exact ⟨Fin.castSucc_ne_last i, hiS⟩
      · rintro ⟨hne, hjS⟩
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
        exact ⟨i, hjS, rfl⟩
    by_cases hlast : Fin.last m ∈ S
    · right; refine ⟨I, ?_⟩; rw [hmap, Finset.insert_erase hlast]
    · left; refine ⟨I, ?_⟩; rw [hmap, Finset.erase_eq_of_notMem hlast]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Finset (Fin m))).image (fun I => I.map emb))
      ((Finset.univ : Finset (Finset (Fin m))).image (fun I => insert (Fin.last m) (I.map emb))) := by
    rw [Finset.disjoint_left]
    intro S h0 h1
    rw [Finset.mem_image] at h0 h1
    obtain ⟨I0, _, rfl⟩ := h0
    obtain ⟨I1, _, hEq⟩ := h1
    have hmem : Fin.last m ∈ I0.map emb := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_map] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact Fin.castSucc_ne_last i hi
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  have hinj0 : Function.Injective (fun I : Finset (Fin m) => I.map emb) := by
    intro I₁ I₂ h
    ext i
    have := Finset.ext_iff.mp h (emb i)
    simpa using this
  have hinj1 : Function.Injective (fun I : Finset (Fin m) => insert (Fin.last m) (I.map emb)) := by
    intro I₁ I₂ h
    ext i
    have := Finset.ext_iff.mp h (emb i)
    have hne : emb i ≠ Fin.last m := Fin.castSucc_ne_last i
    simpa [hne] using this
  rw [Finset.sum_image (fun _ _ _ _ h => hinj0 h),
      Finset.sum_image (fun _ _ _ _ h => hinj1 h), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.prod_map]; rfl
  · refine Finset.sum_congr rfl fun I _ => ?_
    have hnot : Fin.last m ∉ I.map emb := by
      rw [Finset.mem_map]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
    rw [Finset.prod_insert hnot, Finset.prod_map]
    dsimp [emb]
    ring

private lemma splitPoly_eq_zero_iff {m : ℕ} (f : BoolPoly (m + 1)) :
    f = 0 ↔ splitPoly0 f = 0 ∧ splitPoly1 f = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    apply BoolPoly.eval_injective
    ext x
    rw [splitPoly_eval, h0, h1]
    simp

private lemma exists_eval_ne_zero {m : ℕ} {f : BoolPoly m} (hf : f ≠ 0) :
    1 ≤ (Finset.univ.filter fun x : Fin m → F2 => f.eval x ≠ 0).card := by
  by_contra hnot
  have hemp : (Finset.univ.filter fun x : Fin m → F2 => f.eval x ≠ 0) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  apply hf
  apply BoolPoly.eval_injective
  ext x
  have : x ∉ Finset.univ.filter (fun y : Fin m → F2 => f.eval y ≠ 0) := by simp [hemp]
  simpa using this

/-- Plotkin minimum distance of `RM(D, m)`: every nonzero `f ∈ RM(D, m)` with `D ≤ m`
evaluates to `1` on at least `2^{m - D}` points of `𝔽₂^m`. -/
theorem rm_min_dist : ∀ {m D : ℕ}, D ≤ m → ∀ {f : BoolPoly m},
    BoolPoly.IsDegLe D f → f ≠ 0 →
    2 ^ (m - D) ≤ (Finset.univ.filter fun x : Fin m → F2 => f.eval x ≠ 0).card
  | 0, D, hDm, f, _, hf0 => by
      have hD0 : D = 0 := Nat.eq_zero_of_le_zero hDm
      subst hD0
      simpa using exists_eval_ne_zero hf0
  | m + 1, D, hDm, f, hfD, hf0 => by
      let f0 := splitPoly0 f
      let f1 := splitPoly1 f
      have hf0_deg : BoolPoly.IsDegLe D f0 := by
        intro I hI
        apply hfD
        simpa [splitPoly0] using hI
      have hsplit_count :
          (Finset.univ.filter fun x : Fin (m + 1) → F2 => f.eval x ≠ 0).card =
            (Finset.univ.filter fun y : Fin m → F2 => f0.eval y ≠ 0).card +
            (Finset.univ.filter fun y : Fin m → F2 => (f0 + f1).eval y ≠ 0).card := by
        let snocE : (Fin m → F2) × F2 ≃ (Fin (m + 1) → F2) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun x => (fun i => x i.castSucc, x (Fin.last m))
            left_inv := fun p => by ext <;> simp
            right_inv := fun x => Fin.snoc_init_self x }
        have hbij :
            (Finset.univ.filter fun x : Fin (m + 1) → F2 => f.eval x ≠ 0).card =
              (Finset.univ.filter fun p : (Fin m → F2) × F2 => f.eval (snocE p) ≠ 0).card := by
          refine Finset.card_bij (fun x _ => snocE.symm x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            simpa using hx
          · intro x₁ _ x₂ _ h; exact snocE.symm.injective h
          · intro p hp
            refine ⟨snocE p, ?_, snocE.symm_apply_apply p⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
        have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
        rw [huniv, Finset.sum_pair f2_one_ne_zero.symm]
        congr 1
        · rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hev : f.eval (Fin.snoc y 0) = f0.eval y := by
            rw [splitPoly_eval]; simp [f0]
          change (if f.eval (Fin.snoc y 0) ≠ 0 then 1 else 0) = _
          rw [hev]
        · rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hev : f.eval (Fin.snoc y 1) = (f0 + f1).eval y := by
            rw [splitPoly_eval]; simp [f0, f1]
          change (if f.eval (Fin.snoc y 1) ≠ 0 then 1 else 0) = _
          rw [hev]
      rw [hsplit_count]
      by_cases hf1_zero : f1 = 0
      · have hf0_ne : f0 ≠ 0 := fun h => hf0 ((splitPoly_eq_zero_iff f).mpr ⟨h, hf1_zero⟩)
        have hD_or : D = m + 1 ∨ D ≤ m := by omega
        rcases hD_or with hEq | hDm'
        · rw [hEq, Nat.sub_self, pow_zero]
          have hpos := exists_eval_ne_zero hf0_ne
          omega
        · have ih := rm_min_dist hDm' hf0_deg hf0_ne
          have hsame : f0 + f1 = f0 := by rw [hf1_zero, add_zero]
          rw [hsame]
          have hpow : 2 ^ (m + 1 - D) = 2 ^ (m - D) + 2 ^ (m - D) := by
            have : m + 1 - D = (m - D) + 1 := by omega
            rw [this, pow_succ]; ring
          omega
      · cases D with
        | zero =>
            exfalso; apply hf1_zero; ext I
            have hcard : 0 < (insert (Fin.last m)
                (I.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)).card :=
              Finset.card_pos.mpr ⟨Fin.last m, Finset.mem_insert_self _ _⟩
            exact hfD _ hcard
        | succ D' =>
            have hD'm : D' ≤ m := Nat.le_of_succ_le_succ hDm
            have hf1_deg : BoolPoly.IsDegLe D' f1 := by
              intro I hI
              apply hfD
              have hnot : Fin.last m ∉ I.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
                rw [Finset.mem_map]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
              omega
            by_cases hsum0 : f0 + f1 = 0
            · have hf0_eq : f0 = f1 := by
                have := congrArg (fun g => g + f1) hsum0
                simpa [add_assoc, BoolPoly.add_self] using this
              have ih := rm_min_dist hD'm (hf0_eq ▸ hf1_deg) (hf0_eq ▸ hf1_zero)
              have hsub : m + 1 - (D' + 1) = m - D' := by omega
              rw [hsub]
              omega
            · by_cases hf0_zero : f0 = 0
              · have hsum_eq : f0 + f1 = f1 := by rw [hf0_zero, zero_add]
                have ih := rm_min_dist hD'm hf1_deg hf1_zero
                rw [hsum_eq]
                have hsub : m + 1 - (D' + 1) = m - D' := by omega
                rw [hsub]
                omega
              · have hD_or : D' + 1 = m + 1 ∨ D' + 1 ≤ m := by omega
                rcases hD_or with hEq | hlt
                · rw [hEq, Nat.sub_self, pow_zero]
                  have hpos := exists_eval_ne_zero hf0_zero
                  omega
                · have hf1_deg' : BoolPoly.IsDegLe (D' + 1) f1 :=
                    BoolPoly.isDegLe_mono (Nat.le_succ D') hf1_deg
                  have ih0 := rm_min_dist hlt hf0_deg hf0_zero
                  have ih1 := rm_min_dist hlt (BoolPoly.isDegLe_add hf0_deg hf1_deg') hsum0
                  have hpow : 2 ^ (m + 1 - (D' + 1)) =
                      2 ^ (m - (D' + 1)) + 2 ^ (m - (D' + 1)) := by
                    have : m + 1 - (D' + 1) = (m - (D' + 1)) + 1 := by omega
                    rw [this, pow_succ]; ring
                  omega

/-- Probabilistic form of RM minimum distance: for nonzero `f ∈ RM(D, m)`,
`Pr_{x ← Unif(𝔽₂^m)}[f(x) = 1] ≥ (1/2)^D`. -/
lemma rm_prob_eval_eq_one_ge {m D : ℕ} {f : BoolPoly m}
    (hfD : BoolPoly.IsDegLe D f) (hf0 : f ≠ 0) :
    ((1 / 2 : ℝ) ^ D) ≤ (FinDist.unifType (Fin m → F2)).prob (fun x => f.eval x = 1) := by
  rw [FinDist.prob_fintype]
  simp only [FinDist.pmf_unifType, Finset.sum_const, nsmul_eq_mul, Fintype.card_pi, ZMod.card]
  have hfilt_eq : (Finset.univ.filter fun x : Fin m → F2 => f.eval x = 1) =
      (Finset.univ.filter fun x : Fin m → F2 => f.eval x ≠ 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases f2_eq_zero_or_one (f.eval x) with h | h <;> simp [h]
  rw [hfilt_eq]
  have hprod : ((∏ _i : Fin m, 2 : ℕ) : ℝ) = (2 : ℝ) ^ m := by simp
  rw [hprod]
  by_cases hDm : D ≤ m
  · have hdist := rm_min_dist hDm hfD hf0
    have hm : (m - D) + D = m := Nat.sub_add_cancel hDm
    calc
      ((1 / 2 : ℝ) ^ D)
        = ((2 : ℝ) ^ (m - D)) * (((2 : ℝ) ^ m)⁻¹) := by
            have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
            have h2d : (2 : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by norm_num)
            rw [one_div, inv_pow]
            field_simp [h2m, h2d]
            rw [← pow_add, Nat.add_comm D (m - D), hm]
      _ ≤ ((Finset.univ.filter fun x : Fin m → F2 => f.eval x ≠ 0).card : ℝ) *
            (((2 : ℝ) ^ m)⁻¹) := by
            gcongr
            exact_mod_cast hdist
  · have hpos := exists_eval_ne_zero hf0
    have hmlt : m < D := Nat.lt_of_not_le hDm
    calc
      ((1 / 2 : ℝ) ^ D) ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hmlt.le
      _ = 1 * (((2 : ℝ) ^ m)⁻¹) := by rw [one_mul, one_div, inv_pow]
      _ ≤ ((Finset.univ.filter fun x : Fin m → F2 => f.eval x ≠ 0).card : ℝ) *
            (((2 : ℝ) ^ m)⁻¹) := by
            gcongr
            exact_mod_cast hpos

/-! ## Dual Reed–Muller Distance `2^{D+1}` and Bounded-Query Independence -/

/-- Dual-RM parity separation: for every `D, m` and every nonempty set `X ⊆ 𝔽₂^m` of size
`|X| ≤ 2^{D+1} - 1`, some polynomial `f ∈ RM(D, m)` sums to `1 mod 2` over `X`. -/
theorem rm_dual_exists_odd_sum :
    ∀ (D : ℕ) {m : ℕ} (X : Finset (Fin m → F2)),
      X.Nonempty → X.card ≤ 2 ^ (D + 1) - 1 →
      ∃ f : BoolPoly m, BoolPoly.IsDegLe D f ∧ (∑ x ∈ X, f.eval x) = 1
  | 0, m, X, hne, hle => by
      have hcard : X.card = 1 := by
        have hpos := hne.card_pos
        have : 2 ^ 1 - 1 = 1 := rfl
        omega
      obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨1, BoolPoly.isDegLe_one 0, by simp⟩
  | D + 1, m, X, hne, hle => by
      by_cases hodd : (X.card : F2) = 1
      · refine ⟨1, BoolPoly.isDegLe_one (D + 1), ?_⟩
        simpa using hodd
      · have heven : (X.card : F2) = 0 := by
          rcases f2_eq_zero_or_one (X.card : F2) with h | h
          · exact h
          · exact (hodd h).elim
        have hgt1 : 1 < X.card := by
          have hpos := hne.card_pos
          by_contra hle1
          have h1 : X.card = 1 := by omega
          rw [h1] at heven
          exact f2_one_ne_zero heven
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
        have hex_coord : ∃ i₀ : Fin m, u i₀ ≠ v i₀ := by
          by_contra hall
          apply huv
          ext i
          by_contra hne_i
          exact hall ⟨i, hne_i⟩
        obtain ⟨i₀, hi₀⟩ := hex_coord
        let X₀ := X.filter (fun x => x i₀ = 0)
        let X₁ := X.filter (fun x => x i₀ = 1)
        have hpart : X = X₀ ∪ X₁ := by
          ext x
          simp only [X₀, X₁, Finset.mem_union, Finset.mem_filter]
          rcases f2_eq_zero_or_one (x i₀) with hx | hx <;> simp [hx]
        have hdisj : Disjoint X₀ X₁ := by
          rw [Finset.disjoint_left]
          intro x hx₀ hx₁
          simp only [X₀, X₁, Finset.mem_filter] at hx₀ hx₁
          exact f2_one_ne_zero (hx₁.2.symm.trans hx₀.2)
        have hcard_sum : X.card = X₀.card + X₁.card := by
          conv_lhs => rw [hpart]
          exact Finset.card_union_of_disjoint hdisj
        have hX₀_ne : X₀.Nonempty := by
          rcases f2_eq_zero_or_one (u i₀) with hu0 | hu1
          · exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
          · rcases f2_eq_zero_or_one (v i₀) with hv0 | hv1
            · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv0⟩⟩
            · exact (hi₀ (hu1.trans hv1.symm)).elim
        have hX₁_ne : X₁.Nonempty := by
          rcases f2_eq_zero_or_one (u i₀) with hu0 | hu1
          · rcases f2_eq_zero_or_one (v i₀) with hv0 | hv1
            · exact (hi₀ (hu0.trans hv0.symm)).elim
            · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv1⟩⟩
          · exact ⟨u, Finset.mem_filter.mpr ⟨hu, hu1⟩⟩
        have hhalf : X₁.card ≤ 2 ^ (D + 1) - 1 ∨ X₀.card ≤ 2 ^ (D + 1) - 1 := by
          have hpow : 2 ^ (D + 2) = 2 * 2 ^ (D + 1) := by ring
          have hpos : 1 ≤ 2 ^ (D + 1) := Nat.one_le_pow _ _ (by decide)
          omega
        rcases hhalf with h1 | h0
        · obtain ⟨g, hgD, hgsum⟩ := rm_dual_exists_odd_sum D X₁ hX₁_ne h1
          refine ⟨BoolPoly.var i₀ * g, ?_, ?_⟩
          · simpa [Nat.add_comm 1 D] using BoolPoly.isDegLe_mul (BoolPoly.isDegLe_var i₀) hgD
          · conv_lhs => rw [hpart]
            rw [Finset.sum_union hdisj]
            have hsum0 : (∑ x ∈ X₀, (BoolPoly.var i₀ * g).eval x) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hx0 : x i₀ = 0 := (Finset.mem_filter.mp hx).2
              simp [hx0]
            have hsum1 : (∑ x ∈ X₁, (BoolPoly.var i₀ * g).eval x) = ∑ x ∈ X₁, g.eval x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx1 : x i₀ = 1 := (Finset.mem_filter.mp hx).2
              simp [hx1]
            rw [hsum0, zero_add, hsum1, hgsum]
        · obtain ⟨g, hgD, hgsum⟩ := rm_dual_exists_odd_sum D X₀ hX₀_ne h0
          have hdeg_lin : BoolPoly.IsDegLe 1 (1 + BoolPoly.var i₀) :=
            BoolPoly.isDegLe_add (BoolPoly.isDegLe_one 1) (BoolPoly.isDegLe_var i₀)
          refine ⟨(1 + BoolPoly.var i₀) * g, ?_, ?_⟩
          · simpa [Nat.add_comm 1 D] using BoolPoly.isDegLe_mul hdeg_lin hgD
          · conv_lhs => rw [hpart]
            rw [Finset.sum_union hdisj]
            have hsum0 : (∑ x ∈ X₀, ((1 + BoolPoly.var i₀) * g).eval x) = ∑ x ∈ X₀, g.eval x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx0 : x i₀ = 0 := (Finset.mem_filter.mp hx).2
              simp [hx0]
            have hsum1 : (∑ x ∈ X₁, ((1 + BoolPoly.var i₀) * g).eval x) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hx1 : x i₀ = 1 := (Finset.mem_filter.mp hx).2
              have h11 : (1 : F2) + 1 = 0 := by decide
              simp [hx1, h11]
            rw [hsum0, hsum1, add_zero, hgsum]

/-- Fourier character orthogonality over `𝔽₂^t`:
`∑_{c ∈ 𝔽₂^t} (-1)^{⟨c, z⟩} = 2^t` if `z = 0`, and `0` otherwise. -/
theorem sum_charF2_dot {t : ℕ} (z : Fin t → F2) :
    (∑ c : Fin t → F2, charF2 (dot c z)) = if z = 0 then (2 : ℝ) ^ t else 0 := by
  have hprod : ∀ c : Fin t → F2, charF2 (dot c z) = ∏ r : Fin t, charF2 (c r * z r) := by
    intro c
    unfold dot
    induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
    | empty => simp [charF2_zero]
    | @insert r s hr ih =>
        rw [Finset.sum_insert hr, Finset.prod_insert hr, charF2_add, ih]
  simp_rw [hprod]
  have hps := (Fintype.prod_sum (fun (r : Fin t) (b : F2) => charF2 (b * z r))).symm
  rw [hps]
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  by_cases hz : z = 0
  · subst hz
    simp only [if_true]
    calc
      (∏ r : Fin t, ∑ b : F2, charF2 (b * (0 : Fin t → F2) r))
        = ∏ _r : Fin t, (2 : ℝ) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [huniv, Finset.sum_pair f2_one_ne_zero.symm]
            norm_num [charF2_zero]
      _ = (2 : ℝ) ^ t := by simp
  · rw [if_neg hz]
    have hex : ∃ r₀ : Fin t, z r₀ ≠ 0 := by
      by_contra hall
      apply hz; ext r; by_contra hne; exact hall ⟨r, hne⟩
    obtain ⟨r₀, hr₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rcases f2_eq_zero_or_one (z r₀) with h0 | h1
    · exact (hr₀ h0).elim
    · rw [h1, huniv, Finset.sum_pair f2_one_ne_zero.symm]
      norm_num [charF2_zero, charF2_one]

/-- Fourier-duality surjectivity criterion over `𝔽₂^t` (using zero dimension theory). -/
private lemma surjective_of_forall_dot_ne_zero {V : Type*} [AddCommGroup V] [Fintype V]
    {t : ℕ} (L : V →+ (Fin t → F2))
    (hsep : ∀ c : Fin t → F2, c ≠ 0 → ∃ v : V, dot c (L v) ≠ 0) :
    Function.Surjective L := by
  intro y
  have hchar_cancel : ∀ c : Fin t → F2, c ≠ 0 → (∑ v : V, charF2 (dot c (L v))) = 0 := by
    intro c hc0
    obtain ⟨v₀, hv₀⟩ := hsep c hc0
    have hv₀_one : dot c (L v₀) = 1 := by
      rcases f2_eq_zero_or_one (dot c (L v₀)) with h0 | h1
      · exact (hv₀ h0).elim
      · exact h1
    have hshift : (∑ v : V, charF2 (dot c (L (v + v₀)))) =
        ∑ w : V, charF2 (dot c (L w)) :=
      Fintype.sum_equiv (Equiv.addRight v₀)
        (fun v => charF2 (dot c (L (v + v₀))))
        (fun w => charF2 (dot c (L w))) (fun _ => rfl)
    have hneg : (∑ v : V, charF2 (dot c (L (v + v₀)))) = -(∑ v : V, charF2 (dot c (L v))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_add, dot_add_right, charF2_add, hv₀_one, charF2_one]
      ring
    linarith
  have hcount : ((2 : ℝ) ^ t) * ((Finset.univ.filter fun v : V => L v = y).card : ℝ) =
      (Fintype.card V : ℝ) := by
    calc
      ((2 : ℝ) ^ t) * ((Finset.univ.filter fun v : V => L v = y).card : ℝ)
        = ∑ v : V, if L v - y = 0 then (2 : ℝ) ^ t else 0 := by
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hEq : L v = y
            · simp [hEq]
            · simp [hEq, sub_ne_zero.mpr hEq]
      _ = ∑ v : V, ∑ c : Fin t → F2, charF2 (dot c (L v - y)) := by
            refine Finset.sum_congr rfl fun v _ => (sum_charF2_dot (L v - y)).symm
      _ = ∑ c : Fin t → F2, charF2 (dot c (-y)) * (∑ v : V, charF2 (dot c (L v))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [sub_eq_add_neg, dot_add_right, charF2_add, mul_comm]
      _ = charF2 (dot 0 (-y)) * (∑ _v : V, charF2 (dot 0 (L _v))) := by
            rw [Finset.sum_eq_single (0 : Fin t → F2)]
            · intro c _ hc0; rw [hchar_cancel c hc0, mul_zero]
            · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
      _ = (Fintype.card V : ℝ) := by
            simp [charF2_zero]
  have hpos_V : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hcard_pos : 0 < (Finset.univ.filter fun v : V => L v = y).card := by
    by_contra h0
    have hzero : (Finset.univ.filter fun v : V => L v = y).card = 0 := by omega
    rw [hzero, Nat.cast_zero, mul_zero] at hcount
    linarith
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨v, (Finset.mem_filter.mp hv).2⟩

/-- Multi-point additive evaluation map `RM(D, m) →+ 𝔽₂^t`. -/
def rmMultiEvalAddHom (D m : ℕ) {t : ℕ} (pts : Fin t → (Fin m → F2)) :
    RM D m →+ (Fin t → F2) where
  toFun Q r := Q.1.eval (pts r)
  map_zero' := by ext r; simp
  map_add' _ _ := by ext r; simp

/-- Multi-point linear evaluation map `RM(D, m) →ₗ[𝔽₂] 𝔽₂^t`. -/
def rmMultiEvalLin (D m : ℕ) {t : ℕ} (pts : Fin t → (Fin m → F2)) :
    RM D m →ₗ[F2] (Fin t → F2) where
  toFun Q r := Q.1.eval (pts r)
  map_add' _ _ := by ext r; simp
  map_smul' _ _ := by ext r; simp

/-- Surjectivity of multi-point evaluation of `RM(D, m)` on at most `2^{D+1} - 1` distinct points. -/
theorem rm_dual_eval_surjective {D m t : ℕ} (pts : Fin t → (Fin m → F2))
    (hinj : Function.Injective pts) (ht : t ≤ 2 ^ (D + 1) - 1) :
    Function.Surjective (rmMultiEvalLin D m pts) := by
  change Function.Surjective (rmMultiEvalAddHom D m pts)
  refine surjective_of_forall_dot_ne_zero (rmMultiEvalAddHom D m pts) ?_
  intro c hc0
  let S : Finset (Fin t) := Finset.univ.filter (fun r => c r ≠ 0)
  have hSne : S.Nonempty := by
    have : ∃ r, c r ≠ 0 := by
      by_contra hall
      apply hc0
      ext r
      by_contra hne_r
      exact hall ⟨r, hne_r⟩
    obtain ⟨r, hr⟩ := this
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let X : Finset (Fin m → F2) := S.image pts
  have hXne : X.Nonempty := hSne.image pts
  have hXcard : X.card ≤ 2 ^ (D + 1) - 1 := by
    rw [Finset.card_image_of_injective S hinj]
    exact (Finset.card_le_univ S).trans (by simpa using ht)
  obtain ⟨f, hfD, hfsum⟩ := rm_dual_exists_odd_sum D X hXne hXcard
  refine ⟨⟨f, hfD⟩, ?_⟩
  have hone : dot c (rmMultiEvalAddHom D m pts ⟨f, hfD⟩) = 1 := by
    unfold dot rmMultiEvalAddHom
    dsimp
    calc
      (∑ r : Fin t, c r * f.eval (pts r))
        = ∑ r ∈ S, f.eval (pts r) := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · refine Finset.sum_congr rfl fun r hr => ?_
              have hcr : c r ≠ 0 := (Finset.mem_filter.mp hr).2
              rcases f2_eq_zero_or_one (c r) with h0 | h1
              · exact (hcr h0).elim
              · simp [h1]
            · intro r _ hrnot
              have hcr0 : c r = 0 := by
                by_contra hne
                exact hrnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
              simp [hcr0]
      _ = ∑ x ∈ X, f.eval x := by
            symm
            exact Finset.sum_image (fun _ _ _ _ h => hinj h)
      _ = 1 := hfsum
  rw [hone]
  exact f2_one_ne_zero

/-- Dual-RM `(2^{D+1} - 1)`-wise independence: under `Q ← Unif(RM(D, m))`, evaluations at any
`t ≤ 2^{D+1} - 1` distinct points in `𝔽₂^m` are mutually independent uniform bits. -/
theorem rm_dual_indep {D m t : ℕ} (pts : Fin t → (Fin m → F2))
    (hinj : Function.Injective pts) (ht : t ≤ 2 ^ (D + 1) - 1) :
    (FinDist.unifType (RM D m)).map (fun Q r => Q.1.eval (pts r)) =
      FinDist.unifType (Fin t → F2) :=
  FinDist.map_surjective_addHom_unifType (rmMultiEvalAddHom D m pts)
    (rm_dual_eval_surjective pts hinj ht)

/-! ## Restrictions, Projections, and Exterior Algebra `Λ^D(𝔽₂^m)` -/

/-- Variable restriction `f|_A` obtained by setting `x_i = 0` outside `emb : Fin s ↪ Fin m`. -/
def restrictPoly {s m : ℕ} (emb : Fin s ↪ Fin m) (f : BoolPoly m) : BoolPoly s :=
  ⟨fun I => f.coeff (I.map emb)⟩

lemma isDegLe_restrictPoly {s m D : ℕ} (emb : Fin s ↪ Fin m) {f : BoolPoly m}
    (hf : BoolPoly.IsDegLe D f) :
    BoolPoly.IsDegLe D (restrictPoly emb f) := by
  intro I hI
  apply hf
  simpa [Finset.card_map] using hI

/-- Low-degree ANF slice `π_{≤ d}(f)`. -/
def lowDegPart (d : ℕ) {m : ℕ} (f : BoolPoly m) :
    {I : Finset (Fin m) // I.card ≤ d} → F2 :=
  fun I => f.coeff I.1

/-- Homogeneous degree-`D` exterior form space `Λ^D(𝔽₂^m)`. -/
abbrev ExtForm (D m : ℕ) :=
  {I : Finset (Fin m) // I.card = D} → F2

/-- Homogeneous top-degree projection `π_D(f) ∈ Λ^D(𝔽₂^m)`. -/
def homogPart (D : ℕ) {m : ℕ} (f : BoolPoly m) : ExtForm D m :=
  fun I => f.coeff I.1

lemma homogPart_add (D : ℕ) {m : ℕ} (f g : BoolPoly m) :
    homogPart D (f + g) = homogPart D f + homogPart D g := rfl

lemma homogPart_zero_of_isDegLe {d D m : ℕ} (hd : d < D) {f : BoolPoly m}
    (hf : BoolPoly.IsDegLe d f) :
    homogPart D f = 0 := by
  ext I
  have hgt : d < I.1.card := by rw [I.2]; exact hd
  exact hf I.1 hgt

private lemma card_sdiff_eq_of_subset {m d₁ d₂ : ℕ} {I A : Finset (Fin m)}
    (hI : I.card = d₁ + d₂) (hsub : A ⊆ I) (hA : A.card = d₁) :
    (I \ A).card = d₂ := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hI, hA, Nat.add_sub_cancel_left]

/-- Exterior product `α ∧ β ∈ Λ^{d₁ + d₂}(𝔽₂^m)` in characteristic two. -/
def extWedge {d₁ d₂ m : ℕ} (α : ExtForm d₁ m) (β : ExtForm d₂ m) : ExtForm (d₁ + d₂) m :=
  fun I =>
    ∑ A ∈ (I.1.powersetCard d₁).attach,
      α ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
      β ⟨I.1 \ A.1, card_sdiff_eq_of_subset I.2
        (Finset.mem_powersetCard.mp A.2).1 (Finset.mem_powersetCard.mp A.2).2⟩

lemma extWedge_add_left {d₁ d₂ m : ℕ} (α₁ α₂ : ExtForm d₁ m) (β : ExtForm d₂ m) :
    extWedge (α₁ + α₂) β = extWedge α₁ β + extWedge α₂ β := by
  ext I
  unfold extWedge
  simp_rw [Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

lemma extWedge_add_right {d₁ d₂ m : ℕ} (α : ExtForm d₁ m) (β₁ β₂ : ExtForm d₂ m) :
    extWedge α (β₁ + β₂) = extWedge α β₁ + extWedge α β₂ := by
  ext I
  unfold extWedge
  simp_rw [Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

@[simp]
lemma extWedge_zero_left {d₁ d₂ m : ℕ} (β : ExtForm d₂ m) :
    extWedge (0 : ExtForm d₁ m) β = 0 := by
  ext I; simp [extWedge]

@[simp]
lemma extWedge_zero_right {d₁ d₂ m : ℕ} (α : ExtForm d₁ m) :
    extWedge α (0 : ExtForm d₂ m) = 0 := by
  ext I; simp [extWedge]

/-- Top-degree product compatibility: for `f ∈ RM(d₁, m)` and `g ∈ RM(d₂, m)`,
`π_{d₁ + d₂}(f · g) = π_{d₁}(f) ∧ π_{d₂}(g)`. -/
theorem homogPart_mul {d₁ d₂ m : ℕ} {f g : BoolPoly m}
    (hf : BoolPoly.IsDegLe d₁ f) (hg : BoolPoly.IsDegLe d₂ g) :
    homogPart (d₁ + d₂) (f * g) = extWedge (homogPart d₁ f) (homogPart d₂ g) := by
  ext ⟨I, hI⟩
  unfold homogPart extWedge
  dsimp
  rw [BoolPoly.mul_coeff, Finset.sum_attach (I.powersetCard d₁)
    (fun A => f.coeff A * g.coeff (I \ A))]
  let img := (I.powersetCard d₁).image (fun A => (A, I \ A))
  have hsub : img ⊆ (Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
      (fun p => p.1 ∪ p.2 = I) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨A, hA, rfl⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.union_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    intro A₁ _ A₂ _ hEq
    exact (Prod.mk.inj hEq).1
  · intro p hp hnot
    have hunion : p.1 ∪ p.2 = I := (Finset.mem_filter.mp hp).2
    by_cases h1 : d₁ < p.1.card
    · simp [hf p.1 h1]
    · by_cases h2 : d₂ < p.2.card
      · simp [hg p.2 h2]
      · exfalso; apply hnot
        have hsum_le : d₁ + d₂ ≤ p.1.card + p.2.card := by
          rw [← hI, ← hunion]
          exact Finset.card_union_le p.1 p.2
        have hc1 : p.1.card = d₁ := by omega
        have hc2 : p.2.card = d₂ := by omega
        have hinter0 : (p.1 ∩ p.2).card = 0 := by
          have := Finset.card_union_add_card_inter p.1 p.2
          rw [hunion, hI, hc1, hc2] at this
          omega
        have hdisj : Disjoint p.1 p.2 :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
        have hp2 : p.2 = I \ p.1 := by
          rw [← hunion]
          exact (Finset.union_sdiff_cancel_left hdisj).symm
        have hp1_sub : p.1 ⊆ I := by rw [← hunion]; exact Finset.subset_union_left
        rw [Finset.mem_image]
        exact ⟨p.1, Finset.mem_powersetCard.mpr ⟨hp1_sub, hc1⟩, Prod.ext rfl hp2.symm⟩

/-- Alternating property in characteristic two: `α ∧ α = 0` for every `d ≥ 1` and `α ∈ Λ^d(𝔽₂^m)`. -/
theorem extWedge_self {d m : ℕ} (hd : 1 ≤ d) (α : ExtForm d m) :
    extWedge α α = 0 := by
  ext ⟨I, hI⟩
  change (∑ A ∈ (I.powersetCard d).attach,
      α ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
      α ⟨I \ A.1, card_sdiff_eq_of_subset hI
        (Finset.mem_powersetCard.mp A.2).1 (Finset.mem_powersetCard.mp A.2).2⟩) = 0
  let inv : {A // A ∈ I.powersetCard d} → {A // A ∈ I.powersetCard d} := fun A =>
    ⟨I \ A.1, Finset.mem_powersetCard.mpr ⟨sdiff_subset,
      card_sdiff_eq_of_subset hI (Finset.mem_powersetCard.mp A.2).1
        (Finset.mem_powersetCard.mp A.2).2⟩⟩
  refine Finset.sum_involution (fun A _ => inv A) ?_ ?_ ?_ ?_
  · intro A _
    have hsdiff : I \ (I \ A.1) = A.1 :=
      Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp A.2).1
    dsimp [inv]
    have hEq : (⟨I \ (I \ A.1), card_sdiff_eq_of_subset hI
        (Finset.mem_powersetCard.mp (inv A).2).1
        (Finset.mem_powersetCard.mp (inv A).2).2⟩ :
        {S : Finset (Fin m) // S.card = d}) =
      ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ := Subtype.ext hsdiff
    rw [hEq, mul_comm, f2_add_self]
  · intro A _ _ hEq
    have hval : I \ A.1 = A.1 := congrArg Subtype.val hEq
    have hcard : A.1.card = d := (Finset.mem_powersetCard.mp A.2).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.1.card)
    have hx' : x ∈ I \ A.1 := by rw [hval]; exact hx
    exact (Finset.mem_sdiff.mp hx').2 hx
  · intro A _; exact Finset.mem_univ (inv A)
  · intro A _
    apply Subtype.ext
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp A.2).1


/-! ### 1. Exact Minimum Distance and Dual Code of Reed–Muller (`background.tex:21`) -/

theorem rm_min_dist_exact {m D : ℕ} (hDm : D ≤ m) :
    (∀ f : RM D m, f.1 ≠ 0 →
      2 ^ (m - D) ≤ (Finset.univ.filter fun x : Fin m → F2 => f.1.eval x ≠ 0).card) ∧
    (∃ f : RM D m, f.1 ≠ 0 ∧
      (Finset.univ.filter fun x : Fin m → F2 => f.1.eval x ≠ 0).card = 2 ^ (m - D)) := by
  refine ⟨fun f hf => rm_min_dist hDm f.2 hf, ?_⟩
  have hcard_univ : D ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hDm
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard_univ
  let f0 : BoolPoly m := BoolPoly.monom S
  have hf_deg : BoolPoly.IsDegLe D f0 := by
    intro I hI
    dsimp [f0, BoolPoly.monom]
    split_ifs with hIS
    · subst hIS; omega
    · rfl
  have hf_ne : f0 ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff S) h0
    simp [f0, BoolPoly.monom] at this
  refine ⟨⟨f0, hf_deg⟩, hf_ne, ?_⟩
  have heval : ∀ x : Fin m → F2, f0.eval x ≠ 0 ↔ ∀ i ∈ S, x i = 1 := by
    intro x
    dsimp [f0, BoolPoly.eval, BoolPoly.monom]
    rw [Finset.sum_eq_single S (fun I _ hIS => by simp [hIS])
      (fun hnot => (hnot (Finset.mem_univ S)).elim), if_pos rfl, one_mul]
    constructor
    · intro hne i hi
      rcases f2_eq_zero_or_one (x i) with hx0 | hx1
      · exfalso; exact hne (Finset.prod_eq_zero hi hx0)
      · exact hx1
    · intro hall
      rw [Finset.prod_eq_one (fun i hi => hall i hi)]
      exact f2_one_ne_zero
  let Sc := (Finset.univ : Finset (Fin m)) \ S
  have hSc_card : Sc.card = m - D := by
    dsimp [Sc]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hScard]
  have hbij : (Finset.univ.filter fun x : Fin m → F2 => f0.eval x ≠ 0).card =
      Fintype.card (Sc → F2) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => fun j : Sc => x j.1)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun g _ => ?_)
    · rw [Finset.mem_filter] at hx₁ hx₂
      have h1 := (heval x₁).mp hx₁.2
      have h2 := (heval x₂).mp hx₂.2
      ext i
      by_cases hi : i ∈ S
      · rw [h1 i hi, h2 i hi]
      · have hiSc : i ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact congrFun heq ⟨i, hiSc⟩
    · let x : Fin m → F2 := fun i =>
        if hi : i ∈ S then 1 else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (heval x).mpr fun i hi => dif_pos hi⟩, ?_⟩
      ext ⟨i, hiSc⟩
      have hi : i ∉ S := (Finset.mem_sdiff.mp hiSc).2
      exact dif_neg hi
  rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe, hSc_card]

private lemma sum_eval_eq_coeff_univ {m : ℕ} (h : BoolPoly m) :
    (∑ x : Fin m → F2, h.eval x) = h.coeff Finset.univ := by
  unfold BoolPoly.eval
  rw [Finset.sum_comm]
  have hmon : ∀ I : Finset (Fin m),
      (∑ x : Fin m → F2, ∏ i ∈ I, x i) = if I = Finset.univ then 1 else 0 := by
    intro I
    have hrew : ∀ x : Fin m → F2,
        (∏ i ∈ I, x i) = ∏ i : Fin m, (if i ∈ I then x i else 1) := by
      intro x
      rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => if_neg hi)]
      exact Finset.prod_congr rfl fun i hi => (if_pos hi).symm
    simp_rw [hrew]
    rw [(Fintype.prod_sum (fun (i : Fin m) (b : F2) => if i ∈ I then b else 1)).symm]
    have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
    by_cases hI : I = Finset.univ
    · subst hI
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [huniv, Finset.sum_pair f2_one_ne_zero.symm, if_pos (Finset.mem_univ i), if_pos (Finset.mem_univ i)]
      decide
    · rw [if_neg hI]
      have hex : ∃ i₀ : Fin m, i₀ ∉ I := by
        by_contra hall; push Not at hall; exact hI (Finset.eq_univ_of_forall hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [huniv, Finset.sum_pair f2_one_ne_zero.symm, if_neg hi₀, if_neg hi₀]
      decide
  calc
    (∑ I : Finset (Fin m), ∑ x : Fin m → F2, h.coeff I * ∏ i ∈ I, x i)
      = ∑ I : Finset (Fin m), h.coeff I * (∑ x : Fin m → F2, ∏ i ∈ I, x i) := by
          refine Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ I : Finset (Fin m), h.coeff I * (if I = Finset.univ then 1 else 0) := by
          simp_rw [hmon]
    _ = h.coeff Finset.univ := by
          rw [Finset.sum_eq_single Finset.univ (fun I _ hne => by simp [hne])
            (fun hnot => (hnot (Finset.mem_univ _)).elim)]
          simp

/-- **Reed–Muller Dual Code Identity (`background.tex:21`)**:
For `0 ≤ D < m`, `RM(D, m)^⊥ = RM(m - D - 1, m)`. -/
theorem rm_dual_code_iff {m D : ℕ} (hDm : D < m) (g : BoolPoly m) :
    (∀ f : RM D m, (∑ x : Fin m → F2, f.1.eval x * g.eval x) = 0) ↔
      BoolPoly.IsDegLe (m - D - 1) g := by
  constructor
  · intro horth J hJgt
    have hJD : m - J.card ≤ D := by omega
    let Jc := (Finset.univ : Finset (Fin m)) \ J
    have hJc_card : Jc.card = m - J.card := by
      dsimp [Jc]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
    let fJ : BoolPoly m := ∏ i ∈ Jc, (1 + BoolPoly.var i)
    have hfJ_deg : BoolPoly.IsDegLe D fJ := by
      have hp := BoolPoly.isDegLe_finset_prod Jc (fun _ => 1)
        (fun i => 1 + BoolPoly.var i)
        (fun i _ => BoolPoly.isDegLe_add (BoolPoly.isDegLe_one 1) (BoolPoly.isDegLe_var i))
      have hsum : (∑ _i ∈ Jc, 1) = m - J.card := by simp [hJc_card]
      rw [hsum] at hp
      exact BoolPoly.isDegLe_mono hJD hp
    have hfJ_eval : ∀ x : Fin m → F2,
        fJ.eval x = if (Finset.univ.filter fun i => x i ≠ 0) ⊆ J then 1 else 0 := by
      intro x
      dsimp [fJ]
      rw [BoolPoly.eval_finset_prod]
      by_cases hsub : (Finset.univ.filter fun i => x i ≠ 0) ⊆ J
      · rw [if_pos hsub]
        refine Finset.prod_eq_one fun i hi => ?_
        have hiJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
        have hx0 : x i = 0 := by
          by_contra hne
          exact hiJ (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        simp [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_var, hx0]
      · rw [if_neg hsub]
        rw [Finset.not_subset] at hsub
        obtain ⟨i₀, hi₀_supp, hi₀J⟩ := hsub
        have hx1 : x i₀ = 1 := by
          have hne := (Finset.mem_filter.mp hi₀_supp).2
          rcases f2_eq_zero_or_one (x i₀) with h0 | h1
          · exact (hne h0).elim
          · exact h1
        refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀J⟩) ?_
        have h11 : (1 : F2) + 1 = 0 := by decide
        simp [BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_var, hx1, h11]
    have h0 := horth ⟨fJ, hfJ_deg⟩
    have hsum_eq : (∑ x : Fin m → F2, fJ.eval x * g.eval x) = g.coeff J := by
      calc
        (∑ x : Fin m → F2, fJ.eval x * g.eval x)
          = ∑ x ∈ Finset.univ.filter (fun x : Fin m → F2 =>
              (Finset.univ.filter fun i => x i ≠ 0) ⊆ J), g.eval x := by
              simp_rw [hfJ_eval, ite_mul, one_mul, zero_mul, Finset.sum_filter]
        _ = ∑ K ∈ J.powerset, g.eval (indVec K) := by
              symm
              refine Finset.sum_bij (fun K _ => indVec K) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro K hK
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
                have hne := (Finset.mem_filter.mp hi).2
                have hiK : i ∈ K := by
                  by_contra hnot; simp [indVec, hnot] at hne
                exact (Finset.mem_powerset.mp hK) hiK
              · intro K₁ _ K₂ _ heq
                ext i
                have := congrFun heq i
                by_cases h1 : i ∈ K₁ <;> by_cases h2 : i ∈ K₂ <;> simp [indVec, h1, h2] at this ⊢
              · intro x hx
                rw [Finset.mem_filter] at hx
                let K := Finset.univ.filter fun i => x i ≠ 0
                refine ⟨K, Finset.mem_powerset.mpr hx.2, ?_⟩
                ext i
                dsimp [K, indVec]
                rcases f2_eq_zero_or_one (x i) with h0 | h1
                · simp [h0]
                · simp [h1]
        _ = (BoolPoly.ofEval g.eval).coeff J := rfl
        _ = g.coeff J := by rw [BoolPoly.ofEval_eval]
    exact hsum_eq.symm.trans h0
  · intro hg f
    have hmul_deg : BoolPoly.IsDegLe (D + (m - D - 1)) (f.1 * g) :=
      BoolPoly.isDegLe_mul f.2 hg
    have hev : (∑ x : Fin m → F2, f.1.eval x * g.eval x) = (f.1 * g).coeff Finset.univ := by
      rw [← sum_eval_eq_coeff_univ (f.1 * g)]
      exact Finset.sum_congr rfl fun x _ => (BoolPoly.eval_mul f.1 g x).symm
    rw [hev]
    apply hmul_deg
    simp only [Finset.card_univ, Fintype.card_fin]
    omega


end RMCompactHE
