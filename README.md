# Lower Bounds for Value Sets over Finite Fields

Paper and partial Lean 4 formalization by **Xiyu Hu**:
*Lower bounds for some value sets over finite fields: incidence geometry and
Bourgain's group expansion theorem* (2026).

This private repository currently contains the Lean source and its audit
documents. The manuscript itself is intentionally not committed here.

The paper develops two transition principles for value sets over prime fields:

- a reciprocal-affine principle with exponent \(8/15\);
- a Möbius-transition principle that exceeds the square-root scale by an
  absolute exponent \(\eta>0\).

Applications include factorial residues, arithmetic Pochhammer products,
Gaussian \(q\)-factorials, derangement numbers, ordered subsets, rows of
Pascal's triangle, Catalan numbers, and central binomial coefficients.

The project is pinned to Lean `v4.29.0` and Mathlib `v4.29.0`.

> **Formalization status:** partial. The internal finite algebra, counting,
> transition, projective-action, subgroup-escape, and exponent-arithmetic
> layers are kernel checked. Deep results from incidence geometry and group
> expansion remain explicit external hypotheses. The repository therefore
> does not claim an unconditional Lean proof of every theorem in the paper.

## Checked theorem architecture

The reciprocal-affine branch is formalized through the cleared-power theorem
`affine_cleared_eight_fifteenths`. It combines transition counts, quotient
multiplicity, Cartesian-product incidence aggregation, and the final
eighth-versus-fifteenth-power inequality.

The Möbius branch is formalized through `mobius_value_set_power_saving` and
the ratio-dynamics bridge `ratio_dynamics_value_set_power_saving`. It includes
matrix algebra, poles and the point at infinity, projective evaluation fibers,
subgroup escape, incidence aggregation, and the final power-saving step.

## Kernel-checked scope

- finite transition sets and their exact counting identities;
- finite Cauchy--Schwarz and second-moment rearrangements;
- reciprocal-affine maps, inverses, line quotients, and multiplicity bounds;
- affine incidence aggregation and the cleared \(8/15\) exponent arithmetic;
- Möbius matrix algebra and projective action, including poles and infinity;
- evaluation-fiber bounds and the internal subgroup-escape reduction;
- the cleared \(1/2+\eta\) value-set conclusion, conditional on the external
  Bourgain specialization;
- ratio-dynamics bridges from structured sequences to Möbius transitions;
- key identities and local counting for the concrete sequence applications;
- characteristic-two boundary checks and the corrected odd-characteristic
  statements;
- reuse of the six previously checked factorial-residue modules.

All Lean source files are free of `sorry`, `admit`, `sorryAx`, and
project-defined `axiom` declarations.

## Honest external boundary

The project represents cited results as exact propositions or explicit theorem
parameters. In particular, it does not formalize the proofs of the underlying
Stevens--de Zeeuw incidence theorem, Bourgain's expansion-based incidence
theorem, the required Dickson-classification consequences, or perfectness of
the relevant special linear groups.

The two main numerical conclusions are checked conditional assemblies: a
caller must supply the corresponding external incidence input. Several
sequence modules establish their algebraic identities and local transition
counts without yet assembling every application into a final unconditional
top-level theorem.

See [the formalization status](FORMALIZATION_STATUS.md) and
[the external-theorem audit](EXTERNAL_THEOREM_AUDIT.md) for the precise trust
boundary.

## Repository layout

- `MerelyTrue/FiniteFieldValueSets/`: 15 modules for the new formalization;
- `MerelyTrue/FiniteFieldValueSets.lean`: unified import for those modules;
- `MerelyTrue/FactorialResidues/`: six reused factorial-residue modules;
- `AuditFiniteFieldValueSets.lean`: representative kernel-axiom audit;
- `FORMALIZATION_STATUS.md`: theorem-by-theorem coverage report;
- `DEPENDENCY_MAP.md`: dependency map for the affine and Möbius branches;
- `EXTERNAL_THEOREM_AUDIT.md`: statement and trust-boundary audit;
- `MATHEMATICAL_CORRECTIONS.md`: corrections exposed by formalization;
- `VERIFICATION.md`: reproducible build and audit record.

## Build and audit

```powershell
lake build MerelyTrue.FiniteFieldValueSets
lake env lean AuditFiniteFieldValueSets.lean
```

For the complete library, run:

```powershell
lake build
```

The checked `lean-toolchain` and `lake-manifest.json` fix the Lean and Mathlib
versions used by the project.

## Repository standard

The repository follows the same reproducibility pattern as the author's other
Lean projects: the toolchain and dependency manifest are committed, the Lean
source is licensed under Apache 2.0, and GitHub Actions builds the project,
rejects proof placeholders and project axioms, and audits representative main
declarations for `sorryAx`.

## AI assistance disclosure

OpenAI's ChatGPT/Codex assisted with exploratory proof development, algebraic
and literature checks, exposition, LaTeX preparation, and the Lean
formalization. The AI system is not an author. Xiyu Hu is the sole author and
assumes responsibility for the mathematical content.

## Licensing

The Lean source is licensed under the [Apache License 2.0](LICENSE). No
manuscript source or compiled manuscript is included in this repository.
