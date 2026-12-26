# Lower bounds for value sets over prime fields

Lean 4 formalization of [Xiyu Hu, *Lower bounds for value sets over prime fields: incidences, expansion, and arithmetic projections*](https://arxiv.org/abs/2609.05652v2). The manuscript is not distributed here.

## What the endpoints say

| Paper | Lean entry point | Mathematical inputs beyond mathlib |
| --- | --- | --- |
| Theorem 1.1, self-powers | [SelfPower.theorem_1_1](MerelyTrue/FiniteFieldValueSets/SelfPower.lean) | [KatzTao](MerelyTrue/FiniteFieldValueSets/SelfProjection.lean), a sum–difference theorem for rational slopes |
| Factorials | [factorial_lower_bound](MerelyTrue/FiniteFieldValueSets/Applications.lean) | None left as hypotheses |
| Theorem 1.2 (i)–(iv) | [theorem_1_2_i through theorem_1_2_iv](MerelyTrue/FiniteFieldValueSets/Applications.lean) | None left as hypotheses |
| Theorem 1.3, including exceptional rows | [Quotient.theorem13](MerelyTrue/FiniteFieldValueSets/QuotientMain.lean) | [WarrenWheeler](MerelyTrue/FiniteFieldValueSets/QuotientIncidence.lean), an incidence inequality for separated projective maps |
| Theorem 1.4 (i), self-powers in cosets | [SelfPower.self_cosets](MerelyTrue/FiniteFieldValueSets/SelfCosets.lean) | Katz–Tao and [Pólya–Vinogradov](MerelyTrue/FiniteFieldValueSets/SelfCharacters.lean) |
| Theorem 1.4 (ii), ratio recurrences in cosets | [Coset.ratio_cosets](MerelyTrue/FiniteFieldValueSets/CosetApplications.lean) | [Incomplete Weil bound](MerelyTrue/FiniteFieldValueSets/CosetWeil.lean) and Warren–Wheeler |
| Theorem 3.1, multiplicity estimate, and Proposition 3.5 | [reciprocal_affine](MerelyTrue/FiniteFieldValueSets/Applications.lean) | None left as hypotheses |
| Weighted bound of Theorem 3.1 | [affine_weighted](MerelyTrue/FiniteFieldValueSets/WeightedAffine.lean) | None |
| Grid obstruction | [grid_obstruction](MerelyTrue/FiniteFieldValueSets/GridObstruction.lean) | None |
| Translation obstruction | [Obstruction.exponent_constraint](MerelyTrue/FiniteFieldValueSets/Sharpness.lean) | None |
| Theorem 4.1, including the small-set regime | [Quotient.theorem41](MerelyTrue/FiniteFieldValueSets/QuotientMain.lean) | The same Warren–Wheeler input |
| Section 6, probability and covering | [Model.cover_probabilities](MerelyTrue/FiniteFieldValueSets/ModelDensity.lean) | None |
| Section 6, legal windows | [Windows.local_windows](MerelyTrue/FiniteFieldValueSets/Windows.lean) and [Windows.three_windows](MerelyTrue/FiniteFieldValueSets/WindowsThree.lean) | None |
| Section 6, finite self-power model | [Model.counter_self and Model.exists_counter_self](MerelyTrue/FiniteFieldValueSets/ModelCounter.lean) | None |

The factorial theorem is valid for **every prime**, including 2. With $A_p=\{n! \bmod p:1\le n<p\}$, Lean proves

$$p^6 \le 99^3 |A_p|^{11}.$$

[Lewko.lean](MerelyTrue/FiniteFieldValueSets/Lewko.lean) connects the actual transition graphs to a formal proof of the subcritical incidence bound. The other four applications use its full prime-field counterpart via a layer sum and concavity. The reciprocal-affine endpoint provides both $L^6\le343\mu m^{11}$ and $L^8\le343\mu m^{15}$. No conjectural incidence proposition occurs among the hypotheses of these endpoints. The older conditional proofs remain available for comparison.

Section 2 also covers [higher powers](MerelyTrue/FiniteFieldValueSets/SelfHigher.lean), [long intervals](MerelyTrue/FiniteFieldValueSets/SelfLocal.lean), and the [finite-slope digit obstruction](MerelyTrue/FiniteFieldValueSets/SelfDigits.lean). The [joint-coset estimate](MerelyTrue/FiniteFieldValueSets/CosetSubgroup.lean) uses concrete subgroups of the unit group. The shift argument, non-power certificate, and character expansion are checked internally.

The self-power proof constructs the small prime of large order and the integer lift internally. The exponent uses the root of the cubic in the manuscript. The explicit projective estimates give $43/84$ and $20/39$, with $\eta=1/84$ admissible in the stated maximum. The older independent expansion route is also retained. A theorem taking an external result as an argument verifies an implication. Its axiom report does not prove that argument.

## Reproducing the checks

Use Python 3, Git, and elan. The project pins Lean and mathlib to v4.32.1. Run from the repository root.

```sh
python scripts/prepare_incidence.py
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The preparation script checks out [M. Lewko's formalization](https://github.com/mrklwk/szemeredi-trotter-lean/tree/844228bc6c042e59373888d1b69f4e215d1c00e4) as a separate Lake dependency. It checks the revision, adapts a polynomial import and two coefficient rewrites, and removes a redundant tactic. Lake may warn about local changes to this checkout. Its statements are unchanged. The external project retains its own [AGPL-3.0 license](https://github.com/mrklwk/szemeredi-trotter-lean/blob/844228bc6c042e59373888d1b69f4e215d1c00e4/LICENSE).

[Audit.lean](Audit.lean) traverses the project and the imported incidence proof, rejecting axioms outside `propext`, `Classical.choice`, and `Quot.sound`. [Replay.lean](Replay.lean) collects the logical declarations of both projects and rechecks them in a fresh mathlib environment. See [Verification.txt](Verification.txt) for the audit output, [Formalization status](FORMALIZATION_STATUS.md) for the proof routes, and [External theorem audit](EXTERNAL_THEOREM_AUDIT.md) for the remaining hypotheses.

## Credits

The paper is by Xiyu Hu. The Lean development and verification tooling were produced with substantial AI assistance. The external incidence formalization is credited separately above.
