import RMCompactHE.WallaceBoot

/-! The full key-generation transcripts in Theorem 7.3, paired with their
public API outputs. Projecting away the internal matrices recovers exactly
the original joint distributions. -/
noncomputable section
namespace RMCompactHE

abbrev InternalMatrix (a : ℕ) := Matrix (Fin (2^a)) (Fin (2^a)) F2

def cyclicFHEKeyGenTranscript {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    FinDist ((PubKey n₀ (2 ^ a) × CyclicFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a)) ×
      InternalMatrix a × InternalMatrix a × InternalMatrix a) :=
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
                ((pk,
                 { K_in := K_in
                   evk₁ := { K_xor := K_xor₁, K_ref := K_ref₁, K_nand := K_nand₁ }
                   evk₂ := { K_xor := K_xor₂, K_ref := K_ref₂, K_nand := K_nand₂ } },
                 (S_init, S₁)), S₂, S_mid₁, S_mid₂)

theorem cyclicFHEKeyGenTranscript_forget {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) :
    (cyclicFHEKeyGenTranscript hn₀ cfg).map Prod.fst = cyclicFHEKeyGen hn₀ cfg := by
  ext x
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  simp only [cyclicFHEKeyGenTranscript, cyclicFHEKeyGen, FinDist.prob_bind, FinDist.prob_map]

def bootFHEKeyGenTranscript {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) :
    FinDist ((PubKey n₀ (2 ^ a) × BootFHEEvk a n₀ cfg × FullSecKey n₀ (2 ^ a)) ×
      (Fin (bootDepth a + 1 + 1) → InternalMatrix a) ×
      (Fin (bootDepth a + 1) → InternalMatrix a)) :=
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
                ((pk,
                 { K_in := K_in, levels := lvls, bk := bk },
                 (S_init, S_lvl ⟨bootDepth a, by dsimp [L_tot]; omega⟩)), S_lvl, S_mid)

theorem bootFHEKeyGenTranscript_forget {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) :
    (bootFHEKeyGenTranscript hn₀ cfg).map Prod.fst = bootFHEKeyGen hn₀ cfg := by
  ext x
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  simp only [bootFHEKeyGenTranscript, bootFHEKeyGen, FinDist.prob_bind, FinDist.prob_map]

def leveledKeyGenTranscript {a n₀ : ℕ} (hn₀ : 1 ≤ n₀) (cfg : EncodingConfig a n₀) (L : ℕ) :
    FinDist ((PubKey n₀ (2 ^ a) × FullLeveledEvk a n₀ cfg L × FullSecKey n₀ (2 ^ a)) ×
      (Fin (L+1) → InternalMatrix a) × (Fin L → InternalMatrix a)) :=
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
              ((pk, { K_in := K_in, levels := lvls }, (S_init, S_lvl (Fin.last L))), S_lvl, S_mid)

theorem leveledKeyGenTranscript_forget {a n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (cfg : EncodingConfig a n₀) (L : ℕ) :
    (leveledKeyGenTranscript hn₀ cfg L).map Prod.fst = leveledKeyGen hn₀ cfg L := by
  ext x
  rw [← FinDist.prob_eq_pmf, ← FinDist.prob_eq_pmf]
  simp only [leveledKeyGenTranscript, leveledKeyGen, FinDist.prob_bind, FinDist.prob_map]

/-- A strategy may see the original fresh ciphertext as well as the
converted ciphertext. Only the latter is used to feed the next circuit. -/
structure ReuseView (Fresh CT : Type) where
  Seen : Type
  fresh : Fresh → CT → Seen
  hop : CT → Seen
  input : Seen → CT
  input_fresh : ∀ f c, input (fresh f c) = c
  input_hop : ∀ c, input (hop c) = c

def fullReuseView (Fresh CT : Type) : ReuseView Fresh CT :=
  ⟨Option Fresh × CT, fun f c => (some f,c), fun c => (none,c), Prod.snd,
    fun _ _ => rfl, fun _ => rfl⟩

def convertedReuseView (Fresh CT : Type) : ReuseView Fresh CT :=
  ⟨CT, fun _ c => c, id, id, fun _ _ => rfl, fun _ => rfl⟩

end RMCompactHE
