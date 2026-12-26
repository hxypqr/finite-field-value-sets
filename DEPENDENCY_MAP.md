> **Earlier proof routes.** The material below documents the initial implementation. The current v2 results use the quantitative route and the checked incidence theorem. See the [endpoint table](README.md) for the current dependencies.

# Proof dependency map

The development has two parallel transition-quotient pipelines.  Green nodes
are proved internally by Lean.  Orange nodes are published inputs or explicit
`Prop` interfaces: they are hypotheses to checked theorems, not project
axioms.  Blue nodes are the resulting root-free value-set bounds.

```mermaid
flowchart LR
  classDef internal fill:#e8f5e9,stroke:#2e7d32,color:#183b1d,stroke-width:2px;
  classDef external fill:#fff3e0,stroke:#ef6c00,color:#5d2900,stroke-width:2px;
  classDef result fill:#e3f2fd,stroke:#1565c0,color:#0b315f,stroke-width:2px;

  subgraph A["Reciprocal-affine branch"]
    A0["Sequence identities and applications<br/>AffineApplications<br/>SequenceIdentities"]:::internal
    A1["Internal transitions<br/>TransitionCounting"]:::internal
    A2["Cauchy--Schwarz second moment<br/>TransitionCounting<br/>AffineCounting"]:::internal
    A3["Tη ∘ Tθ⁻¹ is an affine line<br/>quotient fibers have multiplicity ≤ μ<br/>AffineAlgebra"]:::internal
    A4["Deduplicate/aggregate quotient lines<br/>AffineCounting"]:::internal
    AE["Stevens--de Zeeuw Theorem 4<br/>StevensDeZeeuwTheorem4PrimeField<br/>ExternalInputs"]:::external
    AI["Cleared incidence specialization hIncidence<br/>(characteristic condition retained)"]:::external
    A5["Cleared exponent arithmetic<br/>ExponentArithmetic"]:::internal
    AR["(min M p)^8 ≤ C μ^4 |A|^15<br/>exponent 8/15<br/>affine_cleared_eight_fifteenths"]:::result

    A0 --> A1 --> A2
    A3 --> A4
    A2 --> A4
    AE -. "published input specialized" .-> AI
    A4 --> A5
    AI -. "explicit hypothesis" .-> A5
    A5 --> AR
  end
```

In ordinary mathematical notation, the first line is

```text
sequence / reciprocal transition
  → selected internal transitions
  → common-input second moment
  → relative affine quotient lines
  → bounded quotient multiplicity
  → Stevens--de Zeeuw Cartesian-product incidence
  → L² ≲ μ |A|^(15/4)
  → |A| ≳ L^(8/15) μ^(-4/15).
```

The Lean conclusion is kept root-free as an inequality of natural-number
powers.  `AffineCounting.affine_cleared_eight_fifteenths` accepts the cleared
incidence estimate as its sole geometric hypothesis; all transition algebra,
second-moment aggregation, multiplicity bookkeeping, characteristic-case
split, and exponent arithmetic are checked internally.

```mermaid
flowchart LR
  classDef internal fill:#e8f5e9,stroke:#2e7d32,color:#183b1d,stroke-width:2px;
  classDef external fill:#fff3e0,stroke:#ef6c00,color:#5d2900,stroke-width:2px;
  classDef result fill:#e3f2fd,stroke:#1565c0,color:#0b315f,stroke-width:2px;

  subgraph M["Möbius-ratio branch"]
    M0["ρ(n+1) = φ(ρn)<br/>usable adjacent pairs<br/>RatioDynamics<br/>SequenceIdentities"]:::internal
    M1["u(n+2) = T_{u(n+1)}(u n)<br/>poles explicitly excluded<br/>RatioDynamics / MobiusCounting"]:::internal
    M2["Explicit G_a and H_{a,b}<br/>det H = 1; off-diagonal injectivity<br/>MobiusAlgebra"]:::internal
    M3["Cauchy--Schwarz and matrix-curve incidence<br/>MobiusCounting / TransitionCounting"]:::internal
    M4["Projective transition-pair fibers ≤ 2|V|<br/>ProjectiveEvaluation"]:::internal
    HC["Scoped representation compatibility<br/>faithful only on HSet(V,C); ambient action = standard matrix action<br/>QuotientActionCompatibility"]:::external
    M4R["Internal H action = T_b∘T_a⁻¹; conditional realized-family consequences<br/>evaluation fibers ≤ 2|V| and |S|=|V|(|V|-1)<br/>MobiusEscape / MobiusMain"]:::internal
    DE["Dickson classification consequence<br/>DicksonCosetClassificationInput<br/>SubgroupEscape"]:::external
    PE["SL₂(Fp) perfect for p ≥ 5<br/>SL2PerfectnessPrimeField<br/>ExternalInputs"]:::external
    M5["Proper-coset escape ≤ 4|V|+120<br/>SubgroupEscape / MobiusEscape"]:::internal
    BE["Bourgain 2012 Proposition 1<br/>Bourgain2012Proposition1PrimeField<br/>ExternalInputs"]:::external
    BS["Cleared Bourgain specialization<br/>BourgainClearedSpecialization<br/>MobiusMain"]:::external
    M6["Cleared exponent arithmetic<br/>ExponentArithmetic / MobiusMain"]:::internal
    MR["(min M p)^(6q) ≤ C^3 |V|^(12q-3)<br/>2q/(4q-1) = 1/2 + 1/(2(4q-1))<br/>ratio_dynamics_value_set_power_saving"]:::result

    M0 --> M1
    M1 --> M3
    M2 --> M3
    M2 --> M4R
    M4 --> M4R
    HC -. "representation hypothesis" .-> M4R
    M4R --> M5
    DE -. "classification Prop" .-> M5
    PE -. "intended route to the Dickson input; bridge not formalized" .-> DE
    M5 -. "escape ingredient; power/threshold bridge unclosed" .-> BS
    M4R -. "exact-size ingredient; specialization unclosed" .-> BS
    BE -. "published input specialized" .-> BS
    M3 --> M6
    BS -. "explicit hypothesis" .-> M6
    M6 --> MR
  end
```

The second line in ordinary notation is

```text
Möbius evolution of consecutive ratios
  → internal transitions T_a
  → normalized relative matrices H_{a,b}
  → exact off-diagonal parameter count and second moment
  → projective evaluation fibers of size at most 2|V|
  → Dickson Borel/torus/exceptional alternatives
  → every proper-subgroup coset contains O(|V|) quotients
  → Bourgain hyperbola incidence saving
  → L² ≲ |V|^(4-σ)
  → |V| ≳ L^(1/2+η).
```

Here the root-free Lean exponent uses an integer `q ≥ 1` with saving `1/q`:

\[
\frac{2q}{4q-1}
=\frac12+\frac{1}{2(4q-1)}>\frac12.
\]

## Module index

| Module | Role | Status |
|---|---|---|
| `SequenceIdentities.lean` | Hypergeometric/binomial/Catalan ratio algebra | Lean internal |
| `AffineApplications.lean` | Affine-ratio elimination, zero spacing, derangement/ordered-subset/q-integer algebra | Lean internal |
| `TransitionCounting.lean` | Generic finite Cauchy--Schwarz and coincidence counts | Lean internal |
| `AffineAlgebra.lean` | Reciprocal-affine quotients and quadratic fiber bound | Lean internal |
| `AffineCounting.lean` | Affine incidence aggregation and root-free `8/15` assembly | Internal, conditional on `hIncidence` |
| `MobiusAlgebra.lean` | `G_a`, normalized `H_{a,b}`, determinant and injectivity | Lean internal |
| `MobiusCounting.lean` | Möbius second moment and matrix-curve incidence reduction | Lean internal |
| `ProjectiveEvaluation.lean` | Pole-safe projective action and quadratic evaluation fibers | Lean internal |
| `SubgroupEscape.lean` | Borel/torus/exceptional counting from `CosetControl` | Internal, conditional on Dickson interface |
| `MobiusEscape.lean` | Concrete quotient-family evaluation and coset escape | Internal, conditional on action/Dickson interfaces |
| `ExponentArithmetic.lean` | Root-free arithmetic for both exponents | Lean internal |
| `MobiusMain.lean` | Conditional abstract Möbius power saving | Internal, conditional on cleared Bourgain input |
| `RatioDynamics.lean` | Sequence-to-transition bridge and sequence power saving | Bridge internal; top power-saving theorem conditional on the cleared Bourgain input |
| `ExternalInputs.lean` | Exact SdZ, Bourgain, and `SL₂` perfectness propositions | External `Prop` boundary |
| `BoundaryCorrections.lean` | Characteristic-two counterexamples and odd-prime interfaces | Lean internal |
| `MerelyTrue/FiniteFieldValueSets.lean` | Unified import of all fifteen topical modules | Integration entry point |

## What the arrows do and do not claim

- A solid arrow denotes a theorem proved in Lean from the preceding data.
- A dashed orange arrow denotes a published input, a specialization of one,
  or a representation/classification compatibility proposition supplied as a
  hypothesis.
- The project does not contain an axiom asserting any orange node.
- The bridge from the full published incidence statements to the cleared
  natural-power specializations is part of the explicit external boundary in
  the current delivery.  The downstream algebra after those specializations
  is kernel-checked.
