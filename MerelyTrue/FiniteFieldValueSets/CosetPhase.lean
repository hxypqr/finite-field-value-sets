import Mathlib

/-! # A single difference works at every nonzero triple frequency

The exponent polynomial is (a₀ + a₁ X + a₂ X²)(1 + X + ... + X^(h−1)).
Its first nonzero coefficient survives over any residue ring.
-/

namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

abbrev Triple (d : ℕ) := ZMod d × ZMod d × ZMod d

variable {d : ℕ}

def phase (a b : Triple d) (v : ℕ → ZMod d) (n : ℕ) : ZMod d :=
  a.1*(v n-b.1) + a.2.1*(v (n+1)-b.2.1) + a.2.2*(v (n+2)-b.2.2)

def exponent (a : Triple d) (h i : ℕ) : ZMod d :=
  (if i < h then a.1 else 0) +
  (if 1 ≤ i ∧ i < 1+h then a.2.1 else 0) +
  (if 2 ≤ i ∧ i < 2+h then a.2.2 else 0)

theorem exponent_nonzero (a : Triple d) (ha : a ≠ 0) {h : ℕ} (hh : 0 < h) :
    ∃ i < h+2, exponent a h i ≠ 0 := by
  by_cases h₀ : a.1 = 0
  · by_cases h₁ : a.2.1 = 0
    · have h₂ : a.2.2 ≠ 0 := by
        intro he
        exact ha (Prod.ext h₀ (Prod.ext h₁ he))
      exact ⟨2,by omega,by simp [exponent,h₀,h₁,h₂,hh]⟩
    · exact ⟨1,by omega,by simp [exponent,h₀,h₁,hh]⟩
  · exact ⟨0,by omega,by simp [exponent,h₀,hh]⟩

private lemma sum_window (g : ℕ → ZMod d) (a : ZMod d) (h j : ℕ) (hj : j ≤ 2) :
    (∑ i ∈ range (h+2), (if j ≤ i ∧ i < j+h then a else (0 : ZMod d)) * g i) =
      a * ∑ k ∈ range h, g (j+k) := by
  simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  congr 1
  symm
  refine sum_bij (fun k _ => j+k) ?_ (fun _ _ _ _ he => Nat.add_left_cancel he) ?_
    (fun _ _ => rfl)
  · intro k hk
    simp only [mem_range] at hk
    simp only [mem_filter, mem_range]
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    exact ⟨i-j,mem_range.mpr (by omega),by omega⟩

lemma difference_expansion (a b : Triple d) (v g : ℕ → ZMod d) (n h : ℕ)
    (hstep : ∀ i < h+2, v (n+i+1)-v (n+i) = g i) :
    phase a b v (n+h) - phase a b v n =
      ∑ i ∈ range (h+2), exponent a h i * g i := by
  have hw (j : ℕ) (hj : j ≤ 2) : ∑ k ∈ range h, g (j+k) = v (n+h+j)-v (n+j) := by
    have hs := sum_range_sub (fun i => v (n+j+i)) h
    rw [show n+h+j = n+j+h by omega]
    simp only [Nat.add_zero] at hs
    refine Eq.trans ?_ hs
    refine sum_congr rfl fun k hk => ?_
    have he := hstep (j+k) (by have := mem_range.mp hk; omega)
    simpa only [Nat.add_assoc] using he.symm
  have h₀ := sum_window g a.1 h 0 (by decide)
  simp only [Nat.zero_le, true_and, zero_add] at h₀
  have h0 := hw 0 (by decide)
  simp only [zero_add, Nat.add_zero] at h0
  simp only [exponent, add_mul, sum_add_distrib, h₀, h0,
    sum_window g a.2.1 h 1 (by decide), sum_window g a.2.2 h 2 (by decide),
    hw 1 (by decide), hw 2 (by decide)]
  unfold phase
  ring

end MerelyTrue.FiniteFieldValueSets.Coset
