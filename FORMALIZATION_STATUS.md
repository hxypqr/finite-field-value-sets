# Formalization status for arXiv:2609.05652v2

The [endpoint table](README.md) links to each of the four principal results and identifies the external hypotheses. There is no blanket assumption that the manuscript is correct.

## Section 2

The self-power argument covers slope normalization, lifting, a small prime of large multiplicative order, the interval reductions, higher powers and the finite-slope obstruction. The rational projection inequality of Katz–Tao remains an input. The small-prime argument and the digit construction are independent of this input.

## Section 3

The sharper incidence proof is connected directly through [Lewko](MerelyTrue/FiniteFieldValueSets/Lewko.lean). For nonidentity multiplicities the project sums over integer levels and uses concavity. The related fourth-moment argument gives the energy estimate with coefficient 6 and the grid construction gives at least $m^{8/3}/12$ incidences. The translation family tests the exponent relation $\kappa\ge2s-1$. Both obstructions concern the generic transition argument.

The arithmetic progression, Gaussian factorial, derangement and ordered-subset applications are proved in cleared powers, with explicit constants. The separate factorial endpoint uses the image of the interval from 1 through $p-1$ and handles $p=2$.

## Sections 4 and 5

[QuotientSurface](MerelyTrue/FiniteFieldValueSets/QuotientSurface.lean) and [QuotientEnergy](MerelyTrue/FiniteFieldValueSets/QuotientEnergy.lean) control overlaps and energy. The quantitative route via the Warren–Wheeler input supplies $\eta=1/84$ in the maximum, so the main endpoint needs no independent expansion input. The separate older qualitative route has additional hypotheses. The two coset estimates use actual subgroups and cosets. The van der Corput and character arguments use an explicit nonzero residue witness for the rational-product divisor.

## Section 6

The finite random-set model proves both probability bounds, both short-window constructions, the exclusion of long windows, the three-term consequence, and the finite-scale self-power model. Its values $U_n$ are free as in the paper. The construction makes no claim that those values form a full chronological orbit.

## Scope

The results follow the theorem statements. Alternate arguments and stronger bounds are used in places. The project does not certify every historical claim, cited result, or alternative proof in the manuscript. The earlier coverage report is [preserved at the original revision](https://github.com/hxypqr/finite-field-value-sets/blob/eec34dce675ce42bbbf0c23f0e66739537b7ff4b/FORMALIZATION_STATUS.md).
