import MerelyTrue.FiniteFieldValueSets

open MerelyTrue.FiniteFieldValueSets

/-!
Kernel-axiom audit for representative endpoints of every proof branch.

The external literature inputs occur as ordinary hypotheses or propositions,
so they do not appear as project axioms.  In Mathlib's classical set/quotient
infrastructure the expected output is limited to `propext`,
`Classical.choice`, and `Quot.sound` (some computational boundary theorems may
use fewer).
-/

#print axioms affine_cleared_eight_fifteenths
#print axioms mobiusTransitionCount_sq_le_card_mul_card_sq_add_incidence
#print axioms mobius_value_set_power_saving
#print axioms ratio_dynamics_value_set_power_saving
#print axioms projectiveTransition_pair_fiber_card_le
#print axioms matrixProjectiveAction_H
#print axioms realizedHSet_card
#print axioms realizedHSet_proper_coset_card_le
#print axioms affineRatio_eliminate
#print axioms zeroSpacing_goodAdjacent
#print axioms binomialRatio_succ_mobius
#print axioms characteristicTwo_p_minus_two_formula_fails
#print axioms characteristicTwo_p_minus_one_formula_fails

#check StevensDeZeeuwTheorem4PrimeField
#check Bourgain2012Proposition1PrimeField
#check SL2PerfectnessPrimeField
#check DicksonCosetClassificationInput
#check QuotientActionCompatibility
