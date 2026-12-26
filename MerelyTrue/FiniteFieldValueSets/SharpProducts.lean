import MerelyTrue.FiniteFieldValueSets.SharpQuadratic

/-! # Products whose successive ratios evolve affinely -/

namespace MerelyTrue.FiniteFieldValueSets
open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Absorb both truncation of endpoints and the short initial cases. -/
lemma sharp_absorb {M N d m : ℕ} (hm : 0 < m) (hN : N ≤ d * max 1 M)
    (hM : M^6 ≤ 686 * m^11) : N^6 ≤ d^6 * 686 * m^11 := by
  have hmax : (max 1 M)^6 ≤ 686 * m^11 := by
    rcases max_choice 1 M with h|h
    · rw [h, one_pow]
      exact Nat.succ_le_of_lt (by positivity)
    · rwa [h]
  refine (Nat.pow_le_pow_left hN 6).trans ?_
  rw [mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ hmax

/-- A block of N products starts with the empty product. The hypotheses are
only needed at indices used by the block. -/
theorem sharp_affine_products (hST : SharpIncidence p)
    (N : ℕ) (hN : 1 ≤ N) (hNp : N ≤ p)
    (ρ : ℕ → ZMod p) (α β : ZMod p) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hne : ∀ n, n+1 < N → ρ n ≠ 0)
    (hinj : Set.InjOn ρ (↑(range (N - 2)) : Set ℕ))
    (haff : ∀ n, n+2 < N → ρ (n+1) = α * ρ n + β) :
    N^6 ≤ 4^6 * 686 * ((range N).image (fun n => ∏ i ∈ range n, ρ i)).card^11 := by
  let u := fun n => ∏ i ∈ range n, ρ i
  let I := range (N-2)
  let A := (range N).image u
  have hu (n : ℕ) (hn : n < N) : u n ≠ 0 := by
    exact prod_ne_zero_iff.mpr fun i hi => hne i (by have := mem_range.mp hi; omega)
  have hmem (n : ℕ) (hn : n < N) : u n ∈ A := mem_image_of_mem _ (mem_range.mpr hn)
  have hs (n : ℕ) : u (n+1) = u n * ρ n := prod_range_succ ρ n
  let t := fun n => β * u (n+1)
  have ht : (I.image t).card ≤ A.card := by
    refine (card_le_card (t := A.image (β * ·)) ?_).trans card_image_le
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    have := mem_range.mp hn
    exact mem_image_of_mem _ (hmem (n+1) (by omega))
  have hi : Set.InjOn (fun n => (u n, t n)) (I : Set ℕ) := by
    intro n hn j hj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply hinj hn hj
    have hn' := mem_range.mp hn
    unfold t at h₂
    rw [hs, hs, ← h₁] at h₂
    exact mul_left_cancel₀ (hu n (by omega)) (mul_left_cancel₀ hβ h₂)
  have hstep (n : ℕ) (hn : n ∈ I) :
      u n ∈ A ∧ u n ≠ 0 ∧ quadraticCoeff (α/β^2) 0 0 (t n) ≠ 0 ∧
      t n + quadraticCoeff (α/β^2) 0 0 (t n) / u n ∈ A := by
    have hn' := mem_range.mp hn
    have h₀ := hu n (by omega)
    have h₁ := hu (n+1) (by omega)
    have hq : quadraticCoeff (α/β^2) 0 0 (t n) = α * (u (n+1))^2 := by
      simp only [t, quadraticCoeff, zero_mul, add_zero]
      field_simp
    rw [hq]
    refine ⟨hmem n (by omega), h₀, mul_ne_zero hα (pow_ne_zero _ h₁), ?_⟩
    have he : u (n+2) = t n + α * (u (n+1))^2 / u n := by
      unfold t
      rw [hs (n+1), haff n (by omega), hs n]
      field_simp
      ring
    rw [← he]
    exact hmem _ (by omega)
  have h := sharp_quadratic_transitions hST I A u t (α/β^2) 0 0
    (div_ne_zero hα (pow_ne_zero _ hβ)) ht hi hstep
  rw [show I.card = N-2 from card_range _, min_eq_left (by omega : N-2 ≤ p)] at h
  exact sharp_absorb (card_pos.mpr ⟨_,hmem 0 hN⟩) (by omega) h

lemma sharp_nat_nonzero {n : ℕ} (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hnp

lemma sharp_nat_inj {n j : ℕ} (hn : n < p) (hj : j < p)
    (h : (n : ZMod p) = j) : n = j := by
  simpa only [ZMod.val_natCast_of_lt hn, ZMod.val_natCast_of_lt hj] using
    congrArg ZMod.val h

end MerelyTrue.FiniteFieldValueSets
