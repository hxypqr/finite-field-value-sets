import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Exact interfaces for the published external inputs

The declarations in this file are *propositions*, not axioms.  They record the
meaning of the literature results used by the manuscript, so downstream main
theorems can receive the required published input explicitly.

The Stevens--de Zeeuw interface is the prime-field specialization of Theorem 4
of *An improved point-line incidence bound over arbitrary fields*.

The Bourgain interface is Proposition 1 of *A modular Szemerédi--Trotter
theorem for hyperbolas*.  In particular, it retains both largeness thresholds;
it does not silently strengthen "`p` large" or `1 ≪ |A|` to a threshold-free
statement.
-/

namespace MerelyTrue.FiniteFieldValueSets

/-- A concrete affine line `a x + b y = c`.  Scalar multiples may represent
the same geometric line; `GeometricallyDistinct` below rules this out inside a
line family. -/
@[ext]
structure GeneralAffineLine (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  nontrivial : a ≠ 0 ∨ b ≠ 0
deriving DecidableEq

def GeneralAffineLine.Incident {F : Type*} [Field F]
    (line : GeneralAffineLine F) (x y : F) : Prop :=
  line.a * x + line.b * y = line.c

def GeneralAffineLine.SameGeometricLine {F : Type*} [Field F]
    (line₁ line₂ : GeneralAffineLine F) : Prop :=
  ∀ x y, line₁.Incident x y ↔ line₂.Incident x y

/-- A finite family has no two distinct data records representing the same
geometric affine line. -/
def GeometricallyDistinct {F : Type*} [Field F]
    (lines : Finset (GeneralAffineLine F)) : Prop :=
  ∀ ℓ₁ ∈ lines, ∀ ℓ₂ ∈ lines,
    GeneralAffineLine.SameGeometricLine ℓ₁ ℓ₂ → ℓ₁ = ℓ₂

/-- Incidences of a Cartesian product with a set of affine lines. -/
noncomputable def cartesianLineIncidence {F : Type*} [Field F]
    (X Y : Finset F) (lines : Finset (GeneralAffineLine F)) : ℕ := by
  classical
  exact ((((X ×ˢ Y) ×ˢ lines).filter fun qℓ ↦
    qℓ.2.Incident qℓ.1.1 qℓ.1.2).card)

/-- One prime-field instance of Stevens--de Zeeuw, Theorem 4. -/
def StevensDeZeeuwAtPrime
    (c₀ C₀ : ℝ) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (X Y : Finset (ZMod p)) (lines : Finset (GeneralAffineLine (ZMod p))),
    X.Nonempty → Y.Nonempty → GeometricallyDistinct lines →
    X.card ≤ Y.card →
    X.card * Y.card ^ 2 ≤ lines.card ^ 3 →
    (X.card : ℝ) * lines.card ≤ c₀ * (p : ℝ) ^ 2 →
    (cartesianLineIncidence X Y lines : ℝ) ≤
      C₀ *
        (Real.rpow (X.card : ℝ) (3 / 4 : ℝ) *
          Real.rpow (Y.card : ℝ) (1 / 2 : ℝ) *
          Real.rpow (lines.card : ℝ) (3 / 4 : ℝ) +
          lines.card)

/-- Prime-field form of Stevens--de Zeeuw, Theorem 4.

The constants are absolute (outside all quantifiers in `p,X,Y,L`).  The real
powers are exactly `x^(3/4) y^(1/2) N^(3/4)`. -/
def StevensDeZeeuwTheorem4PrimeField : Prop :=
  ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (p : ℕ) (hp : Fact p.Prime),
      @StevensDeZeeuwAtPrime c₀ C₀ p hp

abbrev SL2 (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

/-- Bourgain's curve `cxy - ax + dy - b = 0`, for a determinant-one matrix
`[[a,b],[c,d]]`. -/
def bourgainCurveIncident {p : ℕ} (g : SL2 p) (x y : ZMod p) : Prop :=
  g (1 : Fin 2) (0 : Fin 2) * x * y -
      g (0 : Fin 2) (0 : Fin 2) * x +
      g (1 : Fin 2) (1 : Fin 2) * y -
      g (0 : Fin 2) (1 : Fin 2) = 0

noncomputable def bourgainIncidence {p : ℕ}
    (A : Finset (ZMod p)) (S : Finset (SL2 p)) : ℕ := by
  classical
  exact ((((A ×ˢ A) ×ˢ S).filter
    fun qg : (ZMod p × ZMod p) × SL2 p ↦
      bourgainCurveIncident qg.2 qg.1.1 qg.1.2).card)

/-- Cardinality of `S ∩ gH`, written without pointwise-set notation. -/
noncomputable def leftCosetIntersectionCard {G : Type*} [Group G]
    (S : Finset G) (g : G) (H : Subgroup G) : ℕ := by
  classical
  exact (S.filter fun s ↦ g⁻¹ * s ∈ H).card

/-- Prime-field form of Bourgain 2012, Proposition 1.

For each `eps>0` and `r>1`, the saving and both largeness thresholds may
depend on `eps,r`, but are uniform in `p,A,S`.  The subgroup condition ranges
over every left coset of every proper subgroup, exactly as in the source. -/
def Bourgain2012Proposition1PrimeField : Prop :=
  ∀ eps r : ℝ, 0 < eps → 1 < r →
    ∃ sigma : ℝ, 0 < sigma ∧
      ∃ p₀ A₀ : ℕ, 2 ≤ A₀ ∧
        ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
          ∀ (A : Finset (ZMod p)) (S : Finset (SL2 p)), A₀ ≤ A.card →
            (A.card : ℝ) < Real.rpow (p : ℝ) (1 - eps) →
            Real.log (A.card : ℝ) < r * Real.log (S.card : ℝ) →
            (∀ (H : Subgroup (SL2 p)), H ≠ ⊤ → ∀ g : SL2 p,
              (leftCosetIntersectionCard S g H : ℝ) <
                Real.rpow (S.card : ℝ) (1 - eps)) →
            (bourgainIncidence A S : ℝ) <
              Real.rpow (A.card : ℝ) (1 - sigma) * S.card

/-- The separate standard group-theoretic input used when passing from a
proper subgroup of `SL₂` to a proper projective image. -/
def SL2PerfectnessPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → Group.IsPerfect (SL2 p)

end MerelyTrue.FiniteFieldValueSets
