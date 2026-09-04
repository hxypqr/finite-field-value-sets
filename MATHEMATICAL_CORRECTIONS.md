# Mathematical corrections and formalization conventions

This note records issues found while auditing the manuscript and the precise
conventions adopted in the Lean development.  The goal is to correct domains
and proof gaps without changing the intended large-prime results.

## 1. The two binomial boundary formulas must exclude `p = 2`

### Manuscript issue

The boundary part of the fixed-row theorem is introduced with “for every
prime”.  At `p = 2`:

- `N = p - 2 = 0`, and row zero has residue set `{1}`, of cardinality `1`;
- `N = p - 1 = 1`, and row one is `(1,1)`, again with residue set `{1}` and
  cardinality `1`.

Thus the claims `(p-1)/2` and `2` are not valid at `p=2` (and `(p-1)/2` is not
even an integer in the paper's displayed ordinary arithmetic).

### Adopted correction

The two exact boundary formulas are stated only for odd primes, equivalently
for primes `p ≥ 3` or primes `p ≠ 2`.  The main power-saving assertion for
`1 ≤ N ≤ p-3` is unchanged and is vacuous at `p=2`.

`BoundaryCorrections.lean` mechanically computes both `ZMod 2` rows, proves
their cardinalities are one, records failure of the two proposed formulas,
and supplies `OddPrime` and `TwoNeZero` interfaces.

## 2. The quadratic reciprocal argument needs odd characteristic

### Manuscript issue

For

\[
Q(t)=ct^2+dt+e,
\]

a fixed quotient imposes

\[
Q(\lambda t+\tau)=\lambda Q(t).
\]

The manuscript says this polynomial can vanish identically only when
`λ=1, τ=0`, citing the coefficients

\[
c\lambda(\lambda-1),\qquad 2c\lambda\tau.
\]

In characteristic two the second coefficient vanishes automatically, and a
nontrivial translation can stabilize a quadratic.  The coefficient argument
is therefore not valid over arbitrary characteristic-two fields.

### Adopted correction

The general quadratic-fiber theorem in `AffineAlgebra.lean` explicitly
assumes `(2 : F) ≠ 0`, in addition to the nonzero leading coefficient and
nonzero quotient slope.  Small prime `p=2` cases, when relevant, must be
handled separately by finite computation; they are not justified by the
odd-characteristic polynomial argument.

## 3. Möbius poles must not be represented by field division alone

### Manuscript issue

The transition count correctly requires

\[
\gamma a+\delta x\ne0,
\]

but later displayed definitions of selected transitions and coincidence
counts sometimes omit the condition, relying implicitly on the projective
interpretation that a pole maps to `∞`, not into the finite value set.

In Lean, division is total and `z / 0 = 0`; omitting the condition would
change the mathematical relation.

### Adopted correction

- `MobiusCounting.lean` uses an explicit `mobiusValid` denominator predicate.
- Finite transition counts carry this predicate.
- `ProjectiveEvaluation.lean` and `MobiusEscape.lean` define a genuine
  affine-plus-infinity action, with separate pole and infinity branches.
- Function-level ratio identities in `SequenceIdentities.lean` list every
  denominator nonzero hypothesis explicitly.

No proof may infer the paper's partial rational map from Lean's unguarded `/`.

## 4. The affine-ratio corollary needs a precise index range

### Manuscript issue

The affine-ratio corollary says that `L` adjacent pairs are distinct without
specifying the range.  To produce `u_{n+2}`, the usable transitions are only

\[
0\le n\le K-2,
\]

not the final pair `(u_{K-1},u_K)`.

### Adopted correction

`L` counts distinct pairs only in the range for which the next sequence term
and the ratio recurrence are available.  Alternatively, if one starts by
counting all adjacent pairs, one first discards the final pair and adjusts the
absolute constant.  `AffineApplications.lean` formalizes the local algebra
with explicit `u₀ ≠ 0` and `u₁ ≠ 0` hypotheses.

## 5. Pochhammer products require a small-block split when `p ∣ d`

### Manuscript issue

The proof applies the affine ratio recurrence with `β=d`, whose hypotheses
require `d ≠ 0` in the prime field.  For an arbitrary detailed proposition,
an integer `d` can be divisible by `p`.

### Adopted correction

Split before applying the recurrence:

- if the block has at least two nontrivial steps, its factors are distinct
  integers in `{1,...,p-1}`, which forces `0 < d < p`, hence `d ≠ 0 mod p`;
- if `p ∣ d`, then under the paper's factor-range definition the available
  block is bounded, and the value-set estimate is absorbed into the absolute
  small-case constant.

For the introductory asymptotic statement, `r,d` are fixed and `p` is
sufficiently large, so eventually `p>d` automatically.

## 6. The `q`-integer nonzero sentence must exclude `[0]_g`

### Manuscript issue

The sentence “all terms in the definition are nonzero” is literally false
because

\[
[0]_g=(1-g^0)/(1-g)=0.
\]

### Adopted correction

The required assertion is only

\[
[j]_g\ne0\quad(1\le j<L=\operatorname{ord}(g)),
\]

so every factor occurring in `[n]_g!` for `0 ≤ n ≤ L-1` is nonzero; by
definition `[0]_g! = 1`.  `AffineApplications.lean` proves the algebraic
identity

\[
[n+2]_g=1+g[n+1]_g
\]

under the explicit condition `g ≠ 1`, without asserting `[0]_g ≠ 0`.

## 7. “Internal transitions” must denote a quantified finite set

### Manuscript issue

One paragraph defines an internal transition relative to an auxiliary set
`E`, while the following theorem says merely that there are at least `M`
internal transitions without quantifying `E`.

### Adopted correction

The total transition set is explicitly

\[
\{(x,\theta):x\in A\cap\mathbb F_p^\times,
                 T_\theta(x)\in A\},
\]

or an explicitly selected finite subset of it.  `TransitionCounting.lean`
defines `internalTransitionPairs` and its cardinality, so all later uses make
the finite family and success predicate parameters of the statement.

## 8. “Admissible index” is replaced by explicit denominator conditions

### Manuscript issue

The Catalan and central-binomial ratio lemmas use “for every admissible `n`”,
which does not by itself state which finite-field denominators are invertible.

### Adopted correction

`SequenceIdentities.lean` proves the binomial, Catalan, and central-binomial
Möbius identities over an arbitrary field.  Each theorem lists separately:

- the denominator of the current ratio;
- the denominator of the next ratio;
- the denominator of the Möbius expression.

The application to an index interval must prove these conditions from its
numeric bounds and characteristic assumptions.

## 9. External largeness thresholds are retained

### Manuscript issue to avoid in formalization

Bourgain's theorem is only stated for sufficiently large `p` and
`1 ≪ |A|`.  Treating it as threshold-free would strengthen the cited result.

### Adopted correction

`Bourgain2012Proposition1PrimeField` contains explicit existential thresholds
`p₀,A₀`.  Any theorem advertised for all primes handles the finite exceptional
range separately by decreasing an absolute constant.  The Lean interface does
not erase the thresholds.

## 10. General affine-curve multiplicity retains the full Bézout hypotheses

### Manuscript issue to avoid in formalization

For reducible curves, mere inequality of two curves does not imply a finite
intersection; they may share a component.

### Adopted correction

The manuscript's argument is valid because its curve is irreducible and no
nonidentity left translate stabilizes it.  If the optional curve criterion is
formalized later, it will require algebraic closure/projective closure, degree
bounds, and no common irreducible component explicitly.  No unrestricted
“different curves have at most `d²` intersections” axiom is included.

## Status summary

| Issue | Correction status |
|---|---|
| `p=2` binomial boundary | mechanically proved and isolated |
| characteristic-two quadratic gap | odd-characteristic hypothesis explicit |
| Möbius poles | denominator predicate and projective action explicit |
| affine adjacent-pair range | usable range stated explicitly |
| `p ∣ d` in Pochhammer proof | small-block case split required |
| `[0]_g` wording | corrected to `1 ≤ j < L` |
| transition-set quantification | explicit finite-set definitions |
| vague admissible indices | explicit denominator hypotheses |
| Bourgain thresholds | retained in external interface |
| Bézout common-component condition | documented; no overstrong axiom |
