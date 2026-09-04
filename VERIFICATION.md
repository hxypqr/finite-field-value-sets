# Verification procedure

## Locked environment

The intended reproducible environment is:

```text
Lean:    leanprover/lean4:v4.29.0
Mathlib: v4.29.0
Mathlib commit recorded by lake-manifest.json:
         8a178386ffc0f5fef0b77738bb5449d50efeea95
```

Do not replace the checked-in `lean-toolchain` or `lake-manifest.json` during
verification.

From the repository root:

```powershell
Get-Content .\lean-toolchain
lake env lean --version
```

Expected Lean version:

```text
Lean (version 4.29.0, ...)
```

## Reproducible build

With dependencies already present, run the complete library build:

```powershell
lake build
```

The following explicit command can be used to ensure that every new
finite-field value-set module is requested even if the top-level umbrella is
being inspected or revised:

```powershell
lake build MerelyTrue.FiniteFieldValueSets MerelyTrue.FiniteFieldValueSets.ExternalInputs MerelyTrue.FiniteFieldValueSets.TransitionCounting MerelyTrue.FiniteFieldValueSets.AffineAlgebra MerelyTrue.FiniteFieldValueSets.AffineCounting MerelyTrue.FiniteFieldValueSets.ExponentArithmetic MerelyTrue.FiniteFieldValueSets.AffineApplications MerelyTrue.FiniteFieldValueSets.MobiusAlgebra MerelyTrue.FiniteFieldValueSets.MobiusCounting MerelyTrue.FiniteFieldValueSets.ProjectiveEvaluation MerelyTrue.FiniteFieldValueSets.MobiusEscape MerelyTrue.FiniteFieldValueSets.SubgroupEscape MerelyTrue.FiniteFieldValueSets.MobiusMain MerelyTrue.FiniteFieldValueSets.RatioDynamics MerelyTrue.FiniteFieldValueSets.SequenceIdentities MerelyTrue.FiniteFieldValueSets.BoundaryCorrections
```

On a fresh machine, Lake may first fetch the revisions already fixed by
`lake-manifest.json`.  If a compatible Mathlib binary cache is available,
`lake exe cache get` may be run before the build; absence of that cache affects
build time, not the proof source or trust boundary.

Expected build result:

```text
All requested targets exit with status 0.
No Lean error is emitted.
```

## Placeholder and custom-axiom scan

Run from the Lean project directory:

```powershell
rg -n '^\s*(sorry|admit|axiom)\b' .\MerelyTrue\FiniteFieldValueSets .\MerelyTrue\FactorialResidues .\MerelyTrue\FiniteFieldValueSets.lean .\MerelyTrue.lean .\AuditFiniteFieldValueSets.lean
```

Expected result: no declaration is reported.  In particular:

- no `sorry`;
- no `admit`;
- no project-defined `axiom`.

The literature inputs in `ExternalInputs.lean` must be definitions of
propositions passed explicitly to conditional theorems, not global axioms.

## Kernel axiom audit

Run the delivered audit file after the build:

```powershell
lake env lean AuditFiniteFieldValueSets.lean
```

Each `#print axioms` result is permitted to contain only the following
standard Lean/Mathlib foundational dependencies:

```text
propext
Classical.choice
Quot.sound
```

The output must not contain:

```text
sorryAx
MerelyTrue.<project-defined-axiom>
```

At minimum the final audit file should print axioms for the main assembly and
the main internal reductions in both branches, including:

```text
MerelyTrue.FiniteFieldValueSets.affine_cleared_eight_fifteenths
MerelyTrue.FiniteFieldValueSets.affineTransitionCount_sq_le_card_mul_mu_mul_card_sq_add_distinct
MerelyTrue.FiniteFieldValueSets.quadraticRepresentationFiber_card_le_two
MerelyTrue.FiniteFieldValueSets.mobius_value_set_power_saving
MerelyTrue.FiniteFieldValueSets.mobiusTransitionCount_sq_le_card_mul_card_sq_add_incidence
MerelyTrue.FiniteFieldValueSets.matrixProjectiveAction_H
MerelyTrue.FiniteFieldValueSets.realizedHSet_card
MerelyTrue.FiniteFieldValueSets.ratio_dynamics_value_set_power_saving
```

## Final recorded result

```text
STATUS: PASSED

Build command exit status:        0 (`lake --wfail build MerelyTrue.FiniteFieldValueSets`; 8264 jobs)
Placeholder/custom-axiom scan:    empty
Audit file exit status:           0 (`lake env lean AuditFiniteFieldValueSets.lean`)
#print axioms union:              `propext`, `Classical.choice`, `Quot.sound`
Warnings requiring action:        none (`--wfail` build passed)
Verification date/time:           2026-08-21 20:40:34 +08:00 (Asia/Shanghai)
Verifier:                          Codex
```

Acceptance requires all build and audit commands to exit successfully, an
empty placeholder/custom-axiom scan, and a `#print axioms` union contained in
exactly the three allowed standard names above.
