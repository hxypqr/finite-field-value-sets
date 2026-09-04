import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite second-moment bookkeeping for internal transitions

This module contains the common Cauchy--Schwarz argument used by both branches
of Xiyu Hu's paper *Lower bounds for some value sets over finite fields*.
It is deliberately independent of the formula for a transition and of every
incidence-geometric input.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {X P : Type*} [DecidableEq X] [DecidableEq P]

/-- The selected parameterized transitions whose input lies in `A`. -/
def internalTransitionPairs
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] : Finset (X × P) :=
  (A ×ˢ params).filter fun xp ↦ good xp.1 xp.2

/-- Number of internal transitions. -/
def internalTransitionCount
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] : ℕ :=
  (internalTransitionPairs A params good).card

/-- Number of successful parameters at the fixed input `x`. -/
def responseCount
    (params : Finset P) (good : X → P → Prop) (x : X)
    [DecidableRel good] : ℕ :=
  (params.filter fun p ↦ good x p).card

/-- Number of inputs at which two fixed parameters are both successful. -/
def coincidenceCount
    (A : Finset X) (good : X → P → Prop) (a b : P)
    [DecidableRel good] : ℕ :=
  (A.filter fun x ↦ good x a ∧ good x b).card

/-- The second moment of the response counts. -/
def secondMoment
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] : ℕ :=
  ∑ x ∈ A, responseCount params good x ^ 2

omit [DecidableEq X] [DecidableEq P] in
theorem internalTransitionCount_eq_sum_response
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] :
    internalTransitionCount A params good =
      ∑ x ∈ A, responseCount params good x := by
  unfold internalTransitionCount internalTransitionPairs
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _hx
  rw [responseCount, Finset.card_filter]

omit [DecidableEq X] [DecidableEq P] in
/-- Cauchy--Schwarz for an arbitrary finite family of internal transitions. -/
theorem internalTransitionCount_sq_le_card_mul_secondMoment
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] :
    internalTransitionCount A params good ^ 2 ≤
      A.card * secondMoment A params good := by
  rw [internalTransitionCount_eq_sum_response, secondMoment]
  exact sq_sum_le_card_mul_sum_sq

omit [DecidableEq X] [DecidableEq P] in
theorem secondMoment_eq_sum_coincidence
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] :
    secondMoment A params good =
      ∑ a ∈ params, ∑ b ∈ params, coincidenceCount A good a b := by
  have hleft : secondMoment A params good =
      ∑ x ∈ A, (∑ a ∈ params, if good x a then 1 else 0) ^ 2 := by
    unfold secondMoment
    apply Finset.sum_congr rfl
    intro x _hx
    rw [responseCount, Finset.card_filter]
  have hright :
      (∑ a ∈ params, ∑ b ∈ params, coincidenceCount A good a b) =
        ∑ a ∈ params, ∑ b ∈ params, ∑ x ∈ A,
          if good x a ∧ good x b then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro a _ha
    apply Finset.sum_congr rfl
    intro b _hb
    rw [coincidenceCount, Finset.card_filter]
  rw [hleft, hright]
  simp_rw [pow_two, Finset.sum_mul_sum]
  have hite (Q R : Prop) [Decidable Q] [Decidable R] :
      (if Q then (1 : ℕ) else 0) * (if R then 1 else 0) =
        if Q ∧ R then 1 else 0 := by
    by_cases hQ : Q <;> by_cases hR : R <;> simp [hQ, hR]
  simp_rw [hite]
  let f : X → P → P → ℕ := fun x a b ↦
    if good x a ∧ good x b then 1 else 0
  have hreorder :
      (∑ x ∈ A, ∑ a ∈ params, ∑ b ∈ params, f x a b) =
        ∑ a ∈ params, ∑ b ∈ params, ∑ x ∈ A, f x a b := by
    calc
      _ = ∑ a ∈ params, ∑ x ∈ A, ∑ b ∈ params, f x a b := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _ha
        exact Finset.sum_comm
  simpa [f] using hreorder

omit [DecidableEq X] [DecidableEq P] in
/-- The complete common-input second-moment inequality. -/
theorem internalTransitionCount_sq_le_card_mul_sum_coincidence
    (A : Finset X) (params : Finset P) (good : X → P → Prop)
    [DecidableRel good] :
    internalTransitionCount A params good ^ 2 ≤
      A.card *
        (∑ a ∈ params, ∑ b ∈ params, coincidenceCount A good a b) := by
  rw [← secondMoment_eq_sum_coincidence]
  exact internalTransitionCount_sq_le_card_mul_secondMoment A params good

end MerelyTrue.FiniteFieldValueSets
