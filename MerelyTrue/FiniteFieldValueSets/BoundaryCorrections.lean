import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Decide
import Lean.Elab.Tactic.Omega

/-!
# Boundary corrections for fixed binomial rows

The manuscript's two explicit boundary-row formulas are correct for odd
primes, but the phrase "for every prime" accidentally includes `p = 2`.
This file records the characteristic-two counterexample by direct finite
computation and provides small assumption interfaces for corrected statements.

No value-set lower bound or external result is assumed here.
-/

namespace MerelyTrue.FiniteFieldValueSets

/-! ## Direct computation of the two rows over `ZMod 2` -/

/-- Distinct residues occurring in row `N` of Pascal's triangle modulo `p`. -/
def binomialRowResidues (p N : ℕ) : Finset (ZMod p) :=
  (Finset.range (N + 1)).image fun n ↦ (Nat.choose N n : ZMod p)

/-- For `p = 2`, the row indexed by `p - 2 = 0` is the singleton `{1}`. -/
theorem characteristicTwo_row_p_minus_two_eq :
    binomialRowResidues 2 0 = {1} := by
  decide

/-- Consequently the `N = 0` boundary row has one distinct residue. -/
theorem characteristicTwo_row_p_minus_two_card :
    (binomialRowResidues 2 0).card = 1 := by
  decide

/-- For `p = 2`, the row indexed by `p - 1 = 1` is also the singleton `{1}`:
both binomial coefficients are equal to one. -/
theorem characteristicTwo_row_p_minus_one_eq :
    binomialRowResidues 2 1 = {1} := by
  decide

/-- Consequently the `N = 1` boundary row also has one distinct residue. -/
theorem characteristicTwo_row_p_minus_one_card :
    (binomialRowResidues 2 1).card = 1 := by
  decide

/-- The first displayed boundary formula, interpreted with natural-number
division, fails at `p = 2`: its proposed right-hand side is zero. -/
theorem characteristicTwo_p_minus_two_formula_fails :
    (binomialRowResidues 2 (2 - 2)).card ≠ (2 - 1) / 2 := by
  decide

/-- The claim that the `p - 1` row has two values also fails at `p = 2`. -/
theorem characteristicTwo_p_minus_one_formula_fails :
    (binomialRowResidues 2 (2 - 1)).card ≠ 2 := by
  decide

/-! ## Minimal interfaces for corrected statements -/

/-- The prime-modulus assumption actually needed by the two boundary formulas:
the modulus is prime and is not `2`. -/
structure OddPrime (p : ℕ) : Prop where
  prime : Nat.Prime p
  ne_two : p ≠ 2

namespace OddPrime

/-- An odd prime is odd in the usual natural-number sense. -/
theorem odd {p : ℕ} (hp : OddPrime p) : Odd p :=
  hp.prime.odd_of_ne_two hp.ne_two

/-- Equivalently, the smallest possible odd prime is at least three. -/
theorem three_le {p : ℕ} (hp : OddPrime p) : 3 ≤ p :=
  hp.prime.odd_iff.mp hp.odd

end OddPrime

/-- `OddPrime p` can be supplied equivalently as primality together with the
minimal numerical condition `3 ≤ p`. -/
theorem oddPrime_iff_prime_and_three_le (p : ℕ) :
    OddPrime p ↔ Nat.Prime p ∧ 3 ≤ p := by
  constructor
  · intro hp
    exact ⟨hp.prime, hp.three_le⟩
  · rintro ⟨hp, hp3⟩
    exact ⟨hp, by omega⟩

/-- Ring-level interface for excluding characteristic two.  Later algebraic
statements can request this property without mentioning a particular modulus. -/
def TwoNeZero (R : Type*) [NonAssocSemiring R] : Prop :=
  (2 : R) ≠ 0

/-- An odd prime modulus supplies the ring-level condition `(2 : ZMod p) ≠ 0`. -/
theorem OddPrime.zmod_twoNeZero {p : ℕ} (hp : OddPrime p) :
    TwoNeZero (ZMod p) := by
  rw [TwoNeZero]
  intro hzero
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp.prime Nat.prime_two).mp hdiv
  exact hp.ne_two hp2

/-- Unbundled version of the same interface, convenient when primality and
the exclusion of `2` are already separate hypotheses. -/
theorem zmod_two_ne_zero_of_prime_ne_two
    {p : ℕ} (hprime : Nat.Prime p) (hne : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  exact (OddPrime.mk hprime hne).zmod_twoNeZero

end MerelyTrue.FiniteFieldValueSets
