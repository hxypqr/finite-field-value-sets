import MerelyTrue.FiniteFieldValueSets.MobiusMain

/-!
# Sequences with Möbius ratio dynamics

This file proves the paper's passage from a ratio recurrence to many internal
transitions.  Index ranges and every denominator condition are explicit.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {F : Type*} [Field F] [DecidableEq F]

/-- Values `u₀,…,u_K` as a finite set. -/
def sequenceValueSet (u : ℕ → F) (K : ℕ) : Finset F :=
  (Finset.range (K + 1)).image u

/-- Distinct adjacent pairs usable as transitions: indices `0 ≤ n < K-1`,
so that `u_{n+2}` still lies in the block ending at `K`. -/
def adjacentPairSet (u : ℕ → F) (K : ℕ) : Finset (F × F) :=
  (Finset.range (K - 1)).image fun n ↦ (u n, u (n + 1))

def sequenceRatio (u : ℕ → F) (n : ℕ) : F :=
  u (n + 1) / u n

omit [Field F] in
theorem mem_sequenceValueSet
    {u : ℕ → F} {K n : ℕ} (hn : n ≤ K) :
    u n ∈ sequenceValueSet u K := by
  exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩

omit [DecidableEq F] in
/-- One ratio-recurrence step is exactly one denominator-valid internal
Möbius transition. -/
theorem mobiusTransition_eq_of_ratio_recurrence
    (C : MobiusCoefficients F) (u : ℕ → F) {n : ℕ}
    (hx : u n ≠ 0) (ha : u (n + 1) ≠ 0)
    (hratioDen : C.gamma * sequenceRatio u n + C.delta ≠ 0)
    (hrec : sequenceRatio u (n + 1) =
      (C.alpha * sequenceRatio u n + C.beta) /
        (C.gamma * sequenceRatio u n + C.delta)) :
    mobiusValid C (u (n + 1)) (u n) ∧
      mobiusTransition C (u (n + 1)) (u n) = u (n + 2) := by
  let x := u n
  let a := u (n + 1)
  have hx' : x ≠ 0 := by simpa [x] using hx
  have hvalid : C.gamma * a + C.delta * x ≠ 0 := by
    intro hzero
    apply hratioDen
    change C.gamma * (a / x) + C.delta = 0
    calc
      C.gamma * (a / x) + C.delta =
          (C.gamma * a + C.delta * x) / x := by
            simp only [div_eq_mul_inv, add_mul]
            rw [mul_assoc C.delta x x⁻¹, mul_inv_cancel₀ hx', mul_one]
            ring
      _ = 0 := by rw [hzero]; simp
  constructor
  · exact hvalid
  · change mobiusTransition C a x = u (n + 2)
    have hfraction :
        (C.alpha * a + C.beta * x) / (C.gamma * a + C.delta * x) =
          (C.alpha * (a / x) + C.beta) /
            (C.gamma * (a / x) + C.delta) := by
      apply (div_eq_div_iff hvalid hratioDen).2
      simp only [sequenceRatio, x, a]
      field_simp [hx]
    have hrec' :
        u (n + 2) / a =
          (C.alpha * (a / x) + C.beta) /
            (C.gamma * (a / x) + C.delta) := by
      simpa [sequenceRatio, x, a, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using hrec
    unfold mobiusTransition
    rw [hfraction, ← hrec']
    exact mul_div_cancel₀ _ ha

/-- Every distinct adjacent pair in the allowed range is an internal
transition for the value set. -/
theorem adjacentPairSet_subset_mobiusTransitions
    (C : MobiusCoefficients F) (u : ℕ → F) (K : ℕ)
    (hnonzero : ∀ n ≤ K, u n ≠ 0)
    (hratioDen : ∀ n < K - 1,
      C.gamma * sequenceRatio u n + C.delta ≠ 0)
    (hrec : ∀ n < K - 1,
      sequenceRatio u (n + 1) =
        (C.alpha * sequenceRatio u n + C.beta) /
          (C.gamma * sequenceRatio u n + C.delta)) :
    adjacentPairSet u K ⊆
      internalTransitionPairs (sequenceValueSet u K) (sequenceValueSet u K)
        (mobiusGood (sequenceValueSet u K) C) := by
  intro xa hxa
  rcases Finset.mem_image.mp hxa with ⟨n, hn, rfl⟩
  have hnlt : n < K - 1 := Finset.mem_range.mp hn
  have hnK : n ≤ K := by omega
  have hn1K : n + 1 ≤ K := by omega
  have hn2K : n + 2 ≤ K := by omega
  have hstep := mobiusTransition_eq_of_ratio_recurrence C u
    (hnonzero n hnK) (hnonzero (n + 1) hn1K)
    (hratioDen n hnlt) (hrec n hnlt)
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_product.mpr
      ⟨mem_sequenceValueSet hnK, mem_sequenceValueSet hn1K⟩
  · exact ⟨hstep.1, hstep.2.symm ▸ mem_sequenceValueSet hn2K⟩

theorem mobiusTransitionCount_ge_adjacentPairSet_card
    (C : MobiusCoefficients F) (u : ℕ → F) (K : ℕ)
    (hnonzero : ∀ n ≤ K, u n ≠ 0)
    (hratioDen : ∀ n < K - 1,
      C.gamma * sequenceRatio u n + C.delta ≠ 0)
    (hrec : ∀ n < K - 1,
      sequenceRatio u (n + 1) =
        (C.alpha * sequenceRatio u n + C.beta) /
          (C.gamma * sequenceRatio u n + C.delta)) :
    (adjacentPairSet u K).card ≤
      internalTransitionCount (sequenceValueSet u K) (sequenceValueSet u K)
        (mobiusGood (sequenceValueSet u K) C) := by
  exact Finset.card_le_card
    (adjacentPairSet_subset_mobiusTransitions C u K hnonzero hratioDen hrec)

/-- Root-free sequence version of the abstract Möbius theorem. -/
theorem ratio_dynamics_value_set_power_saving
    {p q B K : ℕ} [Fact p.Prime]
    (C : MobiusCoefficients (ZMod p)) (u : ℕ → ZMod p)
    (hnonzero : ∀ n ≤ K, u n ≠ 0)
    (hratioDen : ∀ n < K - 1,
      C.gamma * sequenceRatio u n + C.delta ≠ 0)
    (hrec : ∀ n < K - 1,
      sequenceRatio u (n + 1) =
        (C.alpha * sequenceRatio u n + C.beta) /
          (C.gamma * sequenceRatio u n + C.delta))
    (hK : 1 ≤ K) (hq : 1 ≤ q) (hB : 1 ≤ B)
    (hBourgain : BourgainClearedSpecialization p q B (sequenceValueSet u K) C) :
    (min (adjacentPairSet u K).card p) ^ (6 * q) ≤
      B ^ 3 * (sequenceValueSet u K).card ^ (12 * q - 3) := by
  have hVne : (sequenceValueSet u K).Nonempty := by
    exact ⟨u 0, mem_sequenceValueSet (by omega)⟩
  have hmain := mobius_value_set_power_saving C (sequenceValueSet u K)
    (fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
      exact hnonzero n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
    hVne hq hB hBourgain
  exact (Nat.pow_le_pow_left
      (min_le_min_right p
        (mobiusTransitionCount_ge_adjacentPairSet_card C u K
          hnonzero hratioDen hrec)) (6 * q)).trans hmain

end MerelyTrue.FiniteFieldValueSets
