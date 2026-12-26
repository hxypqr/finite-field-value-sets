import MerelyTrue
open Finset MerelyTrue.FiniteFieldValueSets

example (p : ℕ) [Fact p.Prime] :
    (p : ℝ)^((6:ℝ)/11) ≤ (99:ℝ)^((3:ℝ)/11) *
      (((Ico 1 p).image (fun n => (n.factorial : ZMod p))).card : ℝ) :=
  factorial_lower_bound p

#print axioms IncidenceBounds.prime_field
#print axioms IncidenceBounds.subcritical
#print axioms MerelyTrue.SelfPower.theorem_1_1
#print axioms MerelyTrue.SelfPower.higher_powers
#print axioms MerelyTrue.SelfPower.local_intervals
#print axioms MerelyTrue.SelfPower.self_cosets
#print axioms Coset.ratio_cosets
#print axioms Coset.joint_subgroup
#print axioms Obstruction.exponent_constraint
#print axioms MerelyTrue.SelfPower.exponent_obstruction
#print axioms affine_weighted
#print axioms grid_obstruction
#print axioms Model.probability_all
#print axioms Model.probability_half
#print axioms Windows.local_windows
#print axioms Windows.three_windows
#print axioms Model.counter_self
#print axioms Model.exists_counter_self
#print axioms reciprocal_affine
#print axioms factorial_lower_bound
#print axioms theorem_1_2_i
#print axioms theorem_1_2_ii
#print axioms theorem_1_2_iii
#print axioms theorem_1_2_iv
#print axioms Quotient.theorem41
#print axioms Quotient.theorem13

open Lean Elab Command


set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut statements : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless ((`MerelyTrue).isPrefixOf m || (`MathCollab).isPrefixOf m || m == `Solution) do continue
    modules := modules + 1
    for name in data.constNames do
      count := count + 1
      let some decl := env.find? name | throwError "Missing {name} from {m}"
      if decl.isAxiom then throwError "Axiom in the project {name}"
      if decl.isTheorem then statements := statements + 1
      for ax in (← Lean.collectAxioms name) do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
  if modules == 0 || count == 0 then throwError "No MerelyTrue declarations found"
  logInfo m!"Checked {modules} modules and {count} declarations, including {statements} theorem declarations (generated declarations included)."
  logInfo m!"All axiom dependencies belong to {allowed}."
