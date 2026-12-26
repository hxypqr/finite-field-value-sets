import MerelyTrue.FiniteFieldValueSets.SharpSigned
import MerelyTrue.FiniteFieldValueSets.SharpPochhammer

/-! # Theorem 1.2 (iii) and (iv) with exponent 6/11

Use Mathlib's derangement numbers and the explicit sum of falling
factorials for ordered subsets. Together with SharpPochhammer this covers
the four applications of the sharp reciprocal-affine estimate.
-/

namespace MerelyTrue.FiniteFieldValueSets
open Finset

variable {p : ℕ} [Fact p.Prime]

theorem sharp_derangements (hST : SharpIncidence p) :
    p^6 ≤ 16^6 * 686 * ((range p).image (fun n => (numDerangements n : ZMod p))).card^11 := by
  refine sharp_signed_recurrence hST _ (fun n => (-1:ZMod p)^(n+1)) (-1)
    (Or.inr rfl) ?_ ?_ ?_
  · intro n
    rcases Nat.even_or_odd (n+1) with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  · intro n
    rw [pow_succ _ (n+1), mul_comm]
  · intro n
    have h := congrArg (Int.cast : ℤ → ZMod p) (numDerangements_succ n)
    push_cast at h
    rw [h, pow_succ]
    ring

def orderedSubsetNumber (n : ℕ) : ℕ :=
  ∑ k ∈ range (n+1), n.descFactorial k

theorem orderedSubsetNumber_eq (n : ℕ) :
    orderedSubsetNumber n = ∑ k ∈ range (n+1), n.factorial / (n-k).factorial := by
  exact sum_congr rfl fun k hk => Nat.descFactorial_eq_div (Nat.le_of_lt_succ (mem_range.mp hk))

theorem orderedSubsetNumber_succ (n : ℕ) :
    orderedSubsetNumber (n+1) = (n+1)*orderedSubsetNumber n + 1 := by
  unfold orderedSubsetNumber
  rw [sum_range_succ', Nat.descFactorial_zero, mul_sum]
  simp only [Nat.succ_descFactorial_succ]

theorem sharp_ordered_subsets (hST : SharpIncidence p) :
    p^6 ≤ 16^6 * 686 *
      ((range p).image (fun n => (orderedSubsetNumber n : ZMod p))).card^11 := by
  refine sharp_signed_recurrence hST _ (fun _ => 1) 1 (Or.inl rfl)
    (fun _ => Or.inl rfl) (by simp) ?_
  intro n
  rw [orderedSubsetNumber_succ]
  push_cast
  rfl

end MerelyTrue.FiniteFieldValueSets
