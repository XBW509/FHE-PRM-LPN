import RMCompactHE.WallaceBoot

/-! Validity trace for Theorem 7.2. The extra Prop is a mathematical
observation of a run, never an input to the evaluated circuit. -/
noncomputable section
namespace RMCompactHE
open scoped Classical

private theorem trace_pi_map {α β : Type*} {m : ℕ} (ds : Fin m → FinDist α) (f : α → β) :
    (FinDist.piFin ds).map (fun xs i => f (xs i)) =
      FinDist.piFin (fun i => (ds i).map f) := by
  induction m with
  | zero =>
    ext xs
    have he : (fun i : Fin 0 => f (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → β) :=
      funext fun i => Fin.elim0 i
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    simp only [FinDist.piFin, FinDist.prob, FinDist.expect_pure, he]
    split_ifs <;> rfl
  | succ m ih =>
    rw [FinDist.piFin, FinDist.piFin, ← ih (fun i => ds i.succ)]
    ext xs
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
    simp only [FinDist.prob_map, FinDist.prob_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ fun a _ => ?_
    have he : ∀ ys : Fin m → α, (fun i => f ((Fin.cons a ys : Fin (m+1) → α) i)) =
        (Fin.cons (f a) (fun i => f (ys i)) : Fin (m+1) → β) := by
      intro ys
      funext i
      cases i using Fin.cases <;> simp
    simp only [he]

def traceGate {a n₀ w : ℕ} (cfg : EncodingConfig a n₀)
    (δ : ℝ) (S : Matrix (Fin (2^a)) (Fin (2^a)) F2) (v : Fin w → F2)
    (evk : LevelEvk a n₀ cfg) (cts : Fin w → Ct (2^a) (2^a)) :
    GateOp w → FinDist (Ct (2^a) (2^a) × Prop)
  | .pass i => (evalGateHom cfg evk cts (.pass i)).map fun c => (c, True)
  | .xorGate i j => (evalGateHom cfg evk cts (.xorGate i j)).map fun c => (c, True)
  | .nandGate i j =>
    (evalRef cfg evk.K_ref (cts i)).bind fun c₀ =>
      (evalRef cfg evk.K_ref (cts j)).bind fun c₁ =>
        cfg.randNandDist.map fun ρ =>
          (evalKeySwitchAt evk.K_nand (packTwoCtVars c₀ c₁ ρ),
           ValidCt δ S (v i) c₀ ∧ ValidCt δ S (v j) c₁)

theorem traceGate_forget {a n₀ w : ℕ} (cfg : EncodingConfig a n₀)
    (δ : ℝ) (S : Matrix (Fin (2^a)) (Fin (2^a)) F2) (v : Fin w → F2)
    (evk : LevelEvk a n₀ cfg) (cts : Fin w → Ct (2^a) (2^a)) (g : GateOp w) :
    (traceGate cfg δ S v evk cts g).map Prod.fst = evalGateHom cfg evk cts g := by
  ext x
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  cases g <;> simp only [traceGate, evalGateHom, evalNAND, FinDist.prob_bind, FinDist.prob_map]

abbrev TraceLayer (n w : ℕ) := (Fin w → Ct n n) × Prop

def traceOK {n w : ℕ} (δ : ℝ) (S : Matrix (Fin n) (Fin n) F2)
    (v : Fin w → F2) (state : TraceLayer n w) : Prop :=
  state.2 ∧ ∀ i, ValidCt δ S (v i) (state.1 i)

def traceStep {a n₀ w w' : ℕ} (cfg : EncodingConfig a n₀)
    (δmid δinv : ℝ) (Sin Smid : Matrix (Fin (2^a)) (Fin (2^a)) F2)
    (v : Fin w → F2) (gates : Fin w' → GateOp w) (evk : LevelEvk a n₀ cfg)
    (prev : TraceLayer (2^a) w) : FinDist (TraceLayer (2^a) w') :=
  (FinDist.piFin fun j => traceGate cfg δmid Smid v evk prev.1 (gates j)).map fun rows =>
    (fun j => (rows j).1, traceOK δinv Sin v prev ∧ ∀ j, (rows j).2)

theorem traceStep_forget {a n₀ w w' : ℕ} (cfg : EncodingConfig a n₀)
    (δmid δinv : ℝ) (Sin Smid : Matrix (Fin (2^a)) (Fin (2^a)) F2)
    (v : Fin w → F2) (gates : Fin w' → GateOp w) (evk : LevelEvk a n₀ cfg)
    (prev : TraceLayer (2^a) w) :
    (traceStep cfg δmid δinv Sin Smid v gates evk prev).map Prod.fst =
      FinDist.piFin (fun j => evalGateHom cfg evk prev.1 (gates j)) := by
  have h := trace_pi_map (fun j => traceGate cfg δmid Smid v evk prev.1 (gates j)) Prod.fst
  simp only [traceGate_forget] at h
  refine Eq.trans ?_ h
  ext x
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  simp only [traceStep, FinDist.prob_map]

def traceLayers {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    (δmid δinv : ℝ) (S : Fin (L+1) → Matrix (Fin (2^a)) (Fin (2^a)) F2)
    (Smid : Fin L → Matrix (Fin (2^a)) (Fin (2^a)) F2) (b : Fin μ → F2)
    (lvls : Fin L → LevelEvk a n₀ cfg) (C : LayeredCircuit μ L)
    (cts₀ : Fin μ → Ct (2^a) (2^a)) :
    ∀ t : Fin (L+1), FinDist (TraceLayer (2^a) (C.width t))
  | ⟨0, _⟩ => FinDist.pure (fun i => cts₀ (Fin.cast C.width_zero i), True)
  | ⟨t+1, ht⟩ =>
    let τ : Fin L := ⟨t, Nat.lt_succ_iff.mp ht⟩
    (traceLayers cfg δmid δinv S Smid b lvls C cts₀ ⟨t, Nat.lt_of_succ_lt ht⟩).bind fun prev =>
      traceStep cfg δmid δinv (S τ.castSucc) (Smid τ)
        (C.layerVals b τ.castSucc) (C.gates τ) (lvls τ) prev

/-- Erasure equality for the joint law of the *entire* layer, conditional
on the keys. This also preserves correlations between wires. -/
theorem traceLayers_forget {a n₀ μ L : ℕ} (cfg : EncodingConfig a n₀)
    (δmid δinv : ℝ) (S : Fin (L+1) → Matrix (Fin (2^a)) (Fin (2^a)) F2)
    (Smid : Fin L → Matrix (Fin (2^a)) (Fin (2^a)) F2) (b : Fin μ → F2)
    (lvls : Fin L → LevelEvk a n₀ cfg) (C : LayeredCircuit μ L)
    (cts₀ : Fin μ → Ct (2^a) (2^a)) (t : Fin (L+1)) :
    (traceLayers cfg δmid δinv S Smid b lvls C cts₀ t).map Prod.fst =
      evalLayersHom cfg lvls C cts₀ t := by
  obtain ⟨t,ht⟩ := t
  induction t with
  | zero =>
    ext x
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf, FinDist.prob_map]
    simp only [traceLayers, evalLayersHom, FinDist.prob, FinDist.expect_pure]
  | succ t ih =>
    rw [traceLayers, evalLayersHom, ← ih (Nat.lt_of_succ_lt ht)]
    ext x
    rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
    simp only [FinDist.prob_map, FinDist.prob_bind, FinDist.expect_map]
    refine FinDist.expect_congr _ fun prev _ => ?_
    rw [← FinDist.prob_map (Prod.fst (β := Prop)) _ (fun y => y = x), traceStep_forget]

end RMCompactHE
