# External inputs for the four v2 main theorems

| Input | Exact type | Used by |
| --- | --- | --- |
| Katz–Tao | [KatzTao](MerelyTrue/FiniteFieldValueSets/SelfProjection.lean) supplies finite rational slopes and a uniform projection bound for every exponent above the cubic threshold. | 1.1 and 1.4(i) |
| Pólya–Vinogradov | [PolyaVinogradov](MerelyTrue/FiniteFieldValueSets/SelfCharacters.lean) bounds nonprincipal multiplicative character sums on intervals of nonzero residues. | 1.4(i) |
| Warren–Wheeler | [WarrenWheeler](MerelyTrue/FiniteFieldValueSets/QuotientIncidence.lean) gives a tenth-power bound for a rectangular grid and a separated family of determinant-one representatives. | 1.3 and 1.4(ii) |
| Incomplete Weil estimate | [IncompleteWeil](MerelyTrue/FiniteFieldValueSets/CosetWeil.lean) bounds interval sums of shifted rational products with a nonzero divisor residue. This input includes the completion step. | 1.4(ii) |

Theorem 1.2 and the factorial bound require none of these inputs. The two Lewko incidence theorems used there are imported proofs and participate in kernel replay. The explicit projective exponents suffice for the current Theorem 1.3.

> **Earlier proof routes.** The material below documents the initial implementation. The current v2 results use the quantitative route and the checked incidence theorem. See the [endpoint table](README.md) for the current dependencies.

# External theorem audit

This note identifies the results that are intentionally outside the proved
Lean core of the finite-field value-set development.  The corresponding Lean
declarations are propositions passed to downstream theorems as hypotheses;
they are **not** project axioms and are not claimed to have been proved by the
Lean kernel.

## Trust model

- `def ... : Prop` records the precise mathematical claim expected from the
  literature.
- An internal theorem taking `hExternal : ExternalClaim` is fully checked
  conditional on that hypothesis.
- The present package does not manufacture a proof of an external claim with
  `axiom`, `sorry`, or `admit`.
- Consequently, the trusted mathematical boundary consists of the published
  results below, the assertion that each Lean proposition faithfully
  specializes its source, and the explicitly unclosed specialization or
  representation bridges (`hIncidence`, `BourgainClearedSpecialization`, and
  `QuotientActionCompatibility`) described below.

The published-result interfaces are in
`MerelyTrue/FiniteFieldValueSets/ExternalInputs.lean` and
`MerelyTrue/FiniteFieldValueSets/SubgroupEscape.lean`; the currently unclosed
specialization or representation bridges occur explicitly in
`AffineCounting.lean`, `MobiusEscape.lean`, and `MobiusMain.lean`.

## 1. Stevens--de Zeeuw, Theorem 4

### Source statement used

Let \(F\) be a field, let \(X,Y\subset F\) with
\(x=|X|\le y=|Y|\), and let \(\mathcal L\) be a set of \(N\) distinct
affine lines in \(F^2\).  Assume

\[
xy^2\le N^3.
\]

If \(F\) has positive characteristic \(p\), also assume

\[
xN\ll p^2,
\]

where the implicit small constant is absolute.  Then

\[
I(X\times Y,\mathcal L)
 \ll x^{3/4}y^{1/2}N^{3/4}+N,
\]

with an absolute implied constant.

Primary source:

- Sophie Stevens and Frank de Zeeuw, *An improved point-line incidence bound
  over arbitrary fields*, Theorem 4,
  [arXiv:1609.06284](https://arxiv.org/abs/1609.06284),
  [published DOI](https://doi.org/10.1112/blms.12077).

### Lean interface

`StevensDeZeeuwTheorem4PrimeField` is the prime-field specialization.  It
asserts the existence of absolute positive constants `c₀ C₀`, outside all
quantifiers in `p`, `X`, `Y`, and `lines`.  Its hypotheses are:

- `[Fact p.Prime]` and sets in `ZMod p`;
- nonempty `X,Y` (a harmless restriction of the source theorem);
- `GeometricallyDistinct lines`, preventing two data records from denoting
  the same geometric line;
- `X.card ≤ Y.card`;
- `X.card * Y.card^2 ≤ lines.card^3`;
- `X.card * lines.card ≤ c₀ * p^2`.

The conclusion uses real powers and the exact exponents \(3/4,1/2,3/4\).

### Trust boundary

The finite incidence count, line representation, geometric-distinctness
predicate, and all subsequent second-moment bookkeeping are defined and
checked in Lean.  A proof term of `StevensDeZeeuwTheorem4PrimeField` is the
external input.  The interface does not claim the stronger, threshold-free
condition \(xN\le p^2\); the absolute small constant `c₀` is retained.

## 2. Bourgain 2012, Proposition 1

### Source statement used

For every \(\varepsilon>0\) and \(r>1\), there is
\(\sigma=\sigma(\varepsilon,r)>0\) such that, for sufficiently large primes
\(p\) and sufficiently large \(|A|\), the following holds.  Let
\(A\subset\mathbb F_p\) and \(S\subset SL_2(\mathbb F_p)\).  Assume

\[
|A|<p^{1-\varepsilon},\qquad
\log |A|<r\log |S|,
\]

and, for every proper subgroup \(H<SL_2(\mathbb F_p)\) and every
\(g\in SL_2(\mathbb F_p)\),

\[
|S\cap gH|<|S|^{1-\varepsilon}.
\]

For

\[
g=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad
\Gamma_g=\{(x,y):cxy-ax+dy-b=0\},
\]

one has

\[
\#\{(x,y,g)\in A\times A\times S:(x,y)\in\Gamma_g\}
 < |A|^{1-\sigma}|S|.
\]

Primary source:

- Jean Bourgain, *A modular Szemerédi--Trotter theorem for hyperbolas*,
  Proposition 1,
  [journal PDF](https://www.numdam.org/item/10.1016/j.crma.2012.09.011.pdf),
  [arXiv:1208.4008](https://arxiv.org/abs/1208.4008).

### Lean interface

`Bourgain2012Proposition1PrimeField` retains:

- arbitrary `eps > 0` and `r > 1`;
- a saving `sigma > 0` depending on them;
- explicit existential thresholds `p₀` and `A₀` depending on them;
- all proper subgroups and all **left** cosets;
- the curve equation exactly as above;
- the strict power-saving conclusion without an added constant factor.

`leftCosetIntersectionCard S g H` is the cardinality of
`S ∩ gH`, expressed as `g⁻¹ * s ∈ H`.

### Trust boundary

The curve-incidence count and coset-intersection count are Lean definitions.
A proof term of `Bourgain2012Proposition1PrimeField` remains external.  In
particular, neither “\(p\) large” nor `1 ≪ |A|` has been silently strengthened
to a theorem for all primes or all nonempty sets.  The small cases and the
threshold-absorption argument must still be supplied when converting the
conditional estimate into an asymptotic value-set statement; they are part of
the currently unclosed Bourgain-specialization bridge.

## 3. Dickson classification: exact consequence required

### Source statement used

For a prime \(p\ge5\), every proper subgroup of
\(PSL_2(\mathbb F_p)\) is contained in one of:

1. a Borel subgroup, stabilizing one point of
   \(\mathbb P^1(\mathbb F_p)\);
2. the normalizer of a split or nonsplit torus, preserving an unordered pair
   of points of \(\mathbb P^1(\mathbb F_{p^2})\);
3. an exceptional subgroup isomorphic to a subgroup of
   \(A_4,S_4\), or \(A_5\), hence of order at most \(60\).

There are no subfield-subgroup cases because the base field is the prime
field.  Lifting an exceptional projective subgroup through
\(SL_2\to PSL_2\) gives the bound \(120\).

Sources:

- L. E. Dickson, *Linear Groups: With an Exposition of the Galois Field
  Theory* (1901),
  [Internet Archive scan](https://archive.org/details/lineargroupswith00dickuoft).
- Harald Helfgott, *Growth and generation in \(SL_2(\mathbb Z/p\mathbb Z)\)*,
  for a modern subgroup discussion,
  [DOI](https://doi.org/10.4007/annals.2008.167.601).

### Lean interface

`CosetControl acts C` records only the consequence used by counting:

- `point`: every element of `C` sends one prescribed point to one prescribed
  target;
- `pair`: every element sends one prescribed point to one of two prescribed
  targets;
- `exceptional`: `C.card ≤ 120`.

`DicksonCosetClassificationInput acts S` asserts that, for every proper
subgroup `K` and every left coset representative `g`, the intersection
`S ∩ gK` has one of these controls.  The theorem
`subgroup_coset_intersection_card_le` then proves internally that an
evaluation-fiber bound `≤ 2m` implies the coset bound `≤ 4m + 120`.

### Trust boundary

`DicksonCosetClassificationInput` is a tailored consequence and is weaker
than a full formalization of Dickson's classification.  Supplying it for the
concrete `SL₂` action is external.  The deductions `2m`, `4m`, and `120`, and
their assembly into `4m + 120`, are checked internally.

The additional proposition `QuotientActionCompatibility` in
`MobiusEscape.lean` is a representation bridge: it identifies the project's
selected finite family `HSet V C` with the ambient group action.  Faithfulness
is required only on that selected family, and agreement between the ambient
action and the standard matrix action only for parameters in `V`.  The matrix
identity identifying that standard action with `T_b ∘ T_a⁻¹` is proved
internally rather than included in this interface.

This scoped interface can be instantiated in the intended nonsplit-torus
setup with projective points over an extension field and the selected matrices
coming from the base field.  The present development does **not**, however,
encode the base field and extension field as separate types or prove the
scalar-extension and `HSet` transport needed for that concrete instance.
Supplying that instance remains part of the explicit representation bridge;
the proposition is passed as a hypothesis rather than installed as an axiom.

## 4. Perfectness of \(SL_2(\mathbb F_p)\)

### Statement used

For every prime \(p\ge5\), the group \(SL_2(\mathbb F_p)\) is perfect.

The paper uses this as follows.  If a proper subgroup
\(K<SL_2(\mathbb F_p)\) had full image in \(PSL_2(\mathbb F_p)\), then
\(K\{\pm I\}=SL_2\), so \([SL_2:K]\le2\).  A proper such subgroup would be
normal of index two, yielding a nontrivial abelian quotient, contrary to
perfectness.  Therefore the projective image of a proper `SL₂` subgroup is
proper, allowing Dickson's classification to be applied.

### Lean interface and trust boundary

`SL2PerfectnessPrimeField` states

```text
∀ p [Fact p.Prime], 5 ≤ p → Group.IsPerfect (SL2 p).
```

It is a proposition, not an axiom.  Its proof is external in this package;
the elementary index-two contradiction that consumes it belongs to the
internal/external bridge.  No assertion is made for `p = 2` or `p = 3`.

## 5. Bézout's theorem

### Source statement required by the manuscript

Over an algebraically closed field, two projective plane curves of degrees
\(d_1,d_2\) with no common irreducible component have total intersection
multiplicity \(d_1d_2\).  In particular, the number of distinct affine
intersection points is at most \(d_1d_2\).

For the manuscript's affine-curve multiplicity criterion, `Γ` is irreducible
and the no-stabilizer assumption gives `Γ ≠ g⁻¹Γ` for nonidentity `g`.
Their projective closures therefore have no common irreducible component, so
the number of parameter points in `Γ ∩ g⁻¹Γ` is at most `d²`.

A standard modern reference is the
[Stacks Project, intersection theory](https://stacks.math.columbia.edu/tag/0B01).

### Lean interface and trust boundary

The current core applications use the explicit quadratic-parameter argument,
not the manuscript's optional general affine-curve criterion.  Consequently,
the delivery does not introduce a global Bézout axiom.  If that criterion is
connected later, the external interface must explicitly quantify:

- an algebraically closed coefficient field;
- projective closures of two plane curves;
- degree bounds;
- absence of a common irreducible component;
- the resulting finite intersection-cardinality bound.

Merely assuming that two arbitrary reducible curves are unequal would be an
incorrect weakening of Bézout's hypotheses.

## Summary of the trusted boundary

| Input | Lean representation | Kernel status |
|---|---|---|
| Stevens--de Zeeuw Theorem 4 | `StevensDeZeeuwTheorem4PrimeField` | explicit hypothesis |
| Bourgain Proposition 1 | `Bourgain2012Proposition1PrimeField` | explicit hypothesis |
| Dickson consequence | `DicksonCosetClassificationInput` | explicit hypothesis |
| `SL₂` perfectness | `SL2PerfectnessPrimeField` | explicit hypothesis |
| Quotient representation/action compatibility | `QuotientActionCompatibility C V realize groupAction` | explicit hypothesis, scoped to faithfulness on `HSet V C` and ambient-action agreement with the standard matrix action for parameters in `V` |
| Cleared affine incidence specialization | `hIncidence` in `affine_cleared_eight_fifteenths` | explicit, currently unclosed bridge from Stevens--de Zeeuw |
| Cleared Möbius/Bourgain specialization | `BourgainClearedSpecialization` | explicit, currently unclosed bridge from Bourgain plus threshold handling |
| Bézout | not installed globally; required only for optional curve criterion | external if later connected |
| Concrete second moments, matrix algebra, fiber counts, and coset arithmetic | ordinary Lean theorems | proved internally |
| Standard action of `H_{a,b}` equals `T_b ∘ T_a⁻¹` | `matrixProjectiveAction_H` | proved internally, including pole and infinity branches |
| Exact realized quotient-family cardinality | `realizedHSet_card_eq_HSet_card`, `realizedHSet_card` | proved internally, conditional on the scoped `QuotientActionCompatibility` hypothesis |
