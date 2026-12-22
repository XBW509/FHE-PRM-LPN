import RMCompactHE.Construction

/-! Algorithm 1. The transmitted word contains exactly the two bit vectors.
The dependent pair records the word's length, with no extra fresh/evaluated tag. -/
noncomputable section
namespace RMCompactHE

abbrev PaperWord := Σ k : ℕ, Fin k → F2

def packPaperCt {m n : ℕ} (c : Ct m n) : PaperWord :=
  ⟨m + n, Fin.append c.1 c.2⟩

/-- Key generation restricted to the domain in Algorithm 1. -/
def paperKeyGen {a n₀ : ℕ} (h : 2 ^ a < n₀) (cfg : EncodingConfig a n₀) (L : ℕ) :=
  leveledKeyGen (Nat.zero_lt_of_lt h : 1 ≤ n₀) cfg L

/-- Encryption transmits the untagged concatenation of the two components. -/
def paperEnc {n₀ n : ℕ} (h : n < n₀) (pk : PubKey n₀ n) (b : F2) : FinDist PaperWord :=
  (encDist (Nat.zero_lt_of_lt h : 1 ≤ n₀) pk b).map packPaperCt

def readPaperCt (m n : ℕ) (bits : Fin (m+n) → F2) : Ct m n :=
  (fun i => bits (Fin.castAdd n i), fun j => bits (Fin.natAdd m j))

@[simp] theorem readPaperCt_append {m n : ℕ} (c : Ct m n) :
    readPaperCt m n (Fin.append c.1 c.2) = c := by
  ext i <;> simp [readPaperCt]

/-- A malformed length is outside the paper's decryption domain. -/
def paperDec {n₀ n : ℕ} (sk : FullSecKey n₀ n) (word : PaperWord) : Option F2 :=
  if h : word.1 = n₀ + n then
    some (decWithKey sk.1 (readPaperCt n₀ n (h ▸ word.2)))
  else if h : word.1 = n + n then
    some (decWithKey sk.2 (readPaperCt n n (h ▸ word.2)))
  else none

theorem paperDec_fresh {n₀ n : ℕ} (sk : FullSecKey n₀ n) (c : Ct n₀ n) :
    paperDec sk (packPaperCt c) = some (decWithKey sk.1 c) := by
  simp [paperDec, packPaperCt]

theorem paperDec_eval {n₀ n : ℕ} (h : n < n₀) (sk : FullSecKey n₀ n) (c : Ct n n) :
    paperDec sk (packPaperCt c) = some (decWithKey sk.2 c) := by
  simp [paperDec, packPaperCt, h.ne]

theorem paperDec_on_encryption {n₀ n : ℕ} (h : n < n₀)
    (pk : PubKey n₀ n) (sk : FullSecKey n₀ n) (b : F2) :
    (paperEnc h pk b).prob (fun w => paperDec sk w ≠ some b) =
      (encDist (Nat.zero_lt_of_lt h : 1 ≤ n₀) pk b).prob (fun c => decWithKey sk.1 c ≠ b) := by
  simp [paperEnc, FinDist.prob_map, paperDec_fresh]

theorem paperDec_on_evaluation {a n₀ μ L : ℕ} (h : 2^a < n₀)
    (cfg : EncodingConfig a n₀) (C : LayeredCircuit μ L) (b : Fin μ → F2) :
    ((paperKeyGen h cfg L).bind fun ⟨pk, evk, sk⟩ =>
      (FinDist.piFin fun i => encDist (Nat.zero_lt_of_lt h) pk (b i)).bind fun fresh =>
        (leveledEval cfg evk C fresh).map fun c => (sk, packPaperCt c)).prob
          (fun q => paperDec q.1 q.2 ≠ some (C.eval b)) =
    ((leveledKeyGen (Nat.zero_lt_of_lt h) cfg L).bind fun ⟨pk, evk, sk⟩ =>
      (FinDist.piFin fun i => encDist (Nat.zero_lt_of_lt h) pk (b i)).bind fun fresh =>
        (leveledEval cfg evk C fresh).map fun c => (sk, c)).prob
          (fun q => decWithKey q.1.2 q.2 ≠ C.eval b) := by
  simp only [paperKeyGen, FinDist.prob_bind, FinDist.prob_map, paperDec_eval h,
    ne_eq, Option.some.injEq]

/-- Transport both decoding experiments, for arbitrary joint laws of keys and
ciphertexts. In particular no independence of keys and ciphertexts is needed. -/
theorem paper_algorithm_one {n₀ n : ℕ} (h : n < n₀)
    (fresh : FinDist (FullSecKey n₀ n × Ct n₀ n))
    (evaluated : FinDist (FullSecKey n₀ n × Ct n n)) (b : F2) :
    ((fresh.map (fun x => (x.1, packPaperCt x.2))).prob
        (fun x => paperDec x.1 x.2 ≠ some b) =
      fresh.prob (fun x => decWithKey x.1.1 x.2 ≠ b)) ∧
    ((evaluated.map (fun x => (x.1, packPaperCt x.2))).prob
        (fun x => paperDec x.1 x.2 ≠ some b) =
      evaluated.prob (fun x => decWithKey x.1.2 x.2 ≠ b)) := by
  constructor
  · rw [FinDist.prob_map]
    simp [paperDec_fresh]
  · rw [FinDist.prob_map]
    simp [paperDec_eval h]

end RMCompactHE
