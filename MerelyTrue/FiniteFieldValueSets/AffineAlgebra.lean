import MerelyTrue.FactorialResidues.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots

/-!
# Reciprocal-affine transition algebra

This file isolates the algebraic part of the reciprocal-affine branch of
Xiyu Hu's value-set argument.  The incidence theorem is deliberately absent.

The last theorem is the finite-cardinality form of the quadratic-parameter
multiplicity bound.  The odd-characteristic hypothesis is explicit: in
characteristic two a nontrivial translation can stabilize a general quadratic
`c * t^2 + d * t + e`, so the unrestricted statement would be false.
-/

namespace MerelyTrue.FiniteFieldValueSets

open MerelyTrue.FactorialResidues
open Polynomial

variable {F : Type*} [Field F]

/-- Data for the map `x ↦ b + c / x`, with its reciprocal coefficient known
to be nonzero. -/
@[ext]
structure ReciprocalAffineParam (F : Type*) [Field F] where
  intercept : F
  coeff : F
  coeff_ne_zero : coeff ≠ 0

/-- The reciprocal-affine map `T_θ(x) = b_θ + c_θ / x`. -/
def reciprocalAffine (theta : ReciprocalAffineParam F) (x : F) : F :=
  theta.intercept + theta.coeff / x

/-- The inverse formula `T_θ⁻¹(u) = c_θ / (u - b_θ)`. -/
def reciprocalAffineInv (theta : ReciprocalAffineParam F) (u : F) : F :=
  theta.coeff / (u - theta.intercept)

/-- The affine line representing the relative map `T_eta ∘ T_theta⁻¹`. -/
def reciprocalAffineQuotientLine
    (theta eta : ReciprocalAffineParam F) : AffineLineData F where
  slope := eta.coeff / theta.coeff
  intercept := eta.intercept - (eta.coeff / theta.coeff) * theta.intercept

theorem reciprocalAffineInv_ne_zero
    (theta : ReciprocalAffineParam F) {u : F} (hu : u ≠ theta.intercept) :
    reciprocalAffineInv theta u ≠ 0 := by
  simp [reciprocalAffineInv, theta.coeff_ne_zero, sub_ne_zero.mpr hu]

/-- The displayed inverse is a left inverse on the whole field.  At `x = 0`
both sides use the field convention `0⁻¹ = 0`. -/
@[simp]
theorem reciprocalAffineInv_transition
    (theta : ReciprocalAffineParam F) (x : F) :
    reciprocalAffineInv theta (reciprocalAffine theta x) = x := by
  simp [reciprocalAffineInv, reciprocalAffine, theta.coeff_ne_zero]

/-- A reciprocal-affine map with nonzero reciprocal coefficient is injective. -/
theorem reciprocalAffine_injective (theta : ReciprocalAffineParam F) :
    Function.Injective (reciprocalAffine theta) := by
  intro x y hxy
  have := congrArg (reciprocalAffineInv theta) hxy
  simpa using this

/-- In particular, the map is injective on the nonzero inputs used in the
value-set argument. -/
theorem reciprocalAffine_injectiveOn_nonzero (theta : ReciprocalAffineParam F) :
    Set.InjOn (reciprocalAffine theta) {x : F | x ≠ 0} :=
  (reciprocalAffine_injective theta).injOn

/-- Exact affine linearization of a relative transition. -/
theorem reciprocalAffine_comp_inverse
    (theta eta : ReciprocalAffineParam F) (u : F) :
    reciprocalAffine eta (reciprocalAffineInv theta u) =
      (reciprocalAffineQuotientLine theta eta).eval u := by
  simp only [reciprocalAffine, reciprocalAffineInv, reciprocalAffineQuotientLine,
    AffineLineData.eval]
  field_simp [theta.coeff_ne_zero]
  ring

@[simp]
theorem reciprocalAffineQuotientLine_self (theta : ReciprocalAffineParam F) :
    reciprocalAffineQuotientLine theta theta = identityLine := by
  ext
  · simp [reciprocalAffineQuotientLine, identityLine, theta.coeff_ne_zero]
  · simp [reciprocalAffineQuotientLine, identityLine, theta.coeff_ne_zero]

/-- The identity relative line occurs exactly when the two parameter maps are
the same.  No odd-characteristic assumption is needed here. -/
theorem reciprocalAffineQuotientLine_eq_identity_iff
    (theta eta : ReciprocalAffineParam F) :
    reciprocalAffineQuotientLine theta eta = identityLine ↔ theta = eta := by
  constructor
  · intro hline
    have hslope : eta.coeff / theta.coeff = 1 := by
      simpa [reciprocalAffineQuotientLine, identityLine] using
        congrArg AffineLineData.slope hline
    have hcoeff : theta.coeff = eta.coeff :=
      ((div_eq_one_iff_eq theta.coeff_ne_zero).mp hslope).symm
    have hinterceptRaw :
        eta.intercept - (eta.coeff / theta.coeff) * theta.intercept = 0 := by
      simpa [reciprocalAffineQuotientLine, identityLine] using
        congrArg AffineLineData.intercept hline
    have hintercept : theta.intercept = eta.intercept := by
      have : eta.intercept - theta.intercept = 0 := by
        simpa [hslope] using hinterceptRaw
      exact (sub_eq_zero.mp this).symm
    exact ReciprocalAffineParam.ext hintercept hcoeff
  · rintro rfl
    exact reciprocalAffineQuotientLine_self theta

theorem reciprocalAffine_eq_iff
    (theta eta : ReciprocalAffineParam F) :
    reciprocalAffine theta = reciprocalAffine eta ↔ theta = eta := by
  constructor
  · intro hmap
    have hintercept : theta.intercept = eta.intercept := by
      simpa [reciprocalAffine] using congrFun hmap 0
    have hone := congrFun hmap 1
    have hcoeff : theta.coeff = eta.coeff := by
      simpa [reciprocalAffine, hintercept] using hone
    exact ReciprocalAffineParam.ext hintercept hcoeff
  · rintro rfl
    rfl

/-- Function-level version of the identity-quotient criterion. -/
theorem reciprocalAffineQuotientLine_eq_identity_iff_map_eq
    (theta eta : ReciprocalAffineParam F) :
    reciprocalAffineQuotientLine theta eta = identityLine ↔
      reciprocalAffine theta = reciprocalAffine eta := by
  rw [reciprocalAffineQuotientLine_eq_identity_iff,
    reciprocalAffine_eq_iff]

/-- A quadratic reciprocal coefficient `Q(t) = q₂t² + q₁t + q₀`. -/
def quadraticCoeff (q2 q1 q0 t : F) : F :=
  q2 * t ^ 2 + q1 * t + q0

/-- The relative line of the two quadratic parameters `t` and `s`. -/
def quadraticQuotientLine (q2 q1 q0 t s : F) : AffineLineData F where
  slope := quadraticCoeff q2 q1 q0 s / quadraticCoeff q2 q1 q0 t
  intercept := s -
    (quadraticCoeff q2 q1 q0 s / quadraticCoeff q2 q1 q0 t) * t

/-- The quadratic equation in `t` forced by a fixed quotient line. -/
noncomputable def quadraticQuotientPolynomial
    (q2 q1 q0 : F) (line : AffineLineData F) : F[X] :=
  C (q2 * line.slope * (line.slope - 1)) * X ^ 2 +
    C ((2 : F) * q2 * line.slope * line.intercept) * X +
    C (q2 * line.intercept ^ 2 + q1 * line.intercept + q0 - line.slope * q0)

@[simp]
theorem quadraticQuotientPolynomial_eval
    (q2 q1 q0 t : F) (line : AffineLineData F) :
    (quadraticQuotientPolynomial q2 q1 q0 line).eval t =
      quadraticCoeff q2 q1 q0 (line.slope * t + line.intercept) -
        line.slope * quadraticCoeff q2 q1 q0 t := by
  simp [quadraticQuotientPolynomial, quadraticCoeff]
  ring

theorem quadraticQuotientPolynomial_coeff_two
    (q2 q1 q0 : F) (line : AffineLineData F) :
    (quadraticQuotientPolynomial q2 q1 q0 line).coeff 2 =
      q2 * line.slope * (line.slope - 1) := by
  let a := q2 * line.slope * (line.slope - 1)
  let b := (2 : F) * q2 * line.slope * line.intercept
  let c := q2 * line.intercept ^ 2 + q1 * line.intercept + q0 - line.slope * q0
  change (C a * X ^ 2 + C b * X + C c).coeff 2 = a
  simp

theorem quadraticQuotientPolynomial_coeff_one
    (q2 q1 q0 : F) (line : AffineLineData F) :
    (quadraticQuotientPolynomial q2 q1 q0 line).coeff 1 =
      (2 : F) * q2 * line.slope * line.intercept := by
  let a := q2 * line.slope * (line.slope - 1)
  let b := (2 : F) * q2 * line.slope * line.intercept
  let c := q2 * line.intercept ^ 2 + q1 * line.intercept + q0 - line.slope * q0
  change (C a * X ^ 2 + C b * X + C c).coeff 1 = b
  simp

theorem quadraticQuotientPolynomial_natDegree_le_two
    (q2 q1 q0 : F) (line : AffineLineData F) :
    (quadraticQuotientPolynomial q2 q1 q0 line).natDegree ≤ 2 := by
  exact natDegree_quadratic_le

/-- In odd characteristic, the polynomial belonging to a nonidentity quotient
with nonzero slope is not the zero polynomial. -/
theorem quadraticQuotientPolynomial_ne_zero
    {q2 q1 q0 : F} {line : AffineLineData F}
    (hq2 : q2 ≠ 0) (htwo : (2 : F) ≠ 0) (hslope : line.slope ≠ 0)
    (hnon : line ≠ identityLine) :
    quadraticQuotientPolynomial q2 q1 q0 line ≠ 0 := by
  intro hzero
  have hcoeffTwo : q2 * line.slope * (line.slope - 1) = 0 := by
    have := congrArg (fun P : F[X] ↦ P.coeff 2) hzero
    simpa [quadraticQuotientPolynomial_coeff_two] using this
  have hslopeOne : line.slope = 1 := by
    have hsub : line.slope - 1 = 0 :=
      (mul_eq_zero.mp hcoeffTwo).resolve_left (mul_ne_zero hq2 hslope)
    exact sub_eq_zero.mp hsub
  have hcoeffOne : (2 : F) * q2 * line.slope * line.intercept = 0 := by
    have := congrArg (fun P : F[X] ↦ P.coeff 1) hzero
    simpa [quadraticQuotientPolynomial_coeff_one] using this
  have hinterceptZero : line.intercept = 0 :=
    (mul_eq_zero.mp hcoeffOne).resolve_left
      (mul_ne_zero (mul_ne_zero htwo hq2) hslope)
  apply hnon
  ext
  · simpa [identityLine] using hslopeOne
  · simpa [identityLine] using hinterceptZero

variable [DecidableEq F]

/-- Ordered quadratic parameters from `B²` that represent a fixed quotient
line. -/
def quadraticRepresentationFiber
    (B : Finset F) (q2 q1 q0 : F) (line : AffineLineData F) : Finset (F × F) :=
  (B ×ˢ B).filter fun ts ↦
    quadraticQuotientLine q2 q1 q0 ts.1 ts.2 = line

/-- Algebraic core of the quadratic reciprocal corollary: every nonidentity
quotient has at most two ordered parameter-value representations. -/
theorem quadraticRepresentationFiber_card_le_two
    {B : Finset F} {q2 q1 q0 : F} {line : AffineLineData F}
    (hq2 : q2 ≠ 0) (htwo : (2 : F) ≠ 0)
    (hQ : ∀ t ∈ B, quadraticCoeff q2 q1 q0 t ≠ 0)
    (hnon : line ≠ identityLine) :
    (quadraticRepresentationFiber B q2 q1 q0 line).card ≤ 2 := by
  classical
  by_cases hempty : quadraticRepresentationFiber B q2 q1 q0 line = ∅
  · simp [hempty]
  · obtain ⟨sample, hsample⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsampleData := Finset.mem_filter.mp hsample
    have hsampleB := Finset.mem_product.mp hsampleData.1
    have hsampleSlope :=
      congrArg AffineLineData.slope hsampleData.2
    have hlineSlope : line.slope ≠ 0 := by
      rw [← hsampleSlope]
      exact div_ne_zero (hQ sample.2 hsampleB.2) (hQ sample.1 hsampleB.1)
    let P : F[X] := quadraticQuotientPolynomial q2 q1 q0 line
    have hP : P ≠ 0 := by
      dsimp [P]
      exact quadraticQuotientPolynomial_ne_zero hq2 htwo hlineSlope hnon
    calc
      (quadraticRepresentationFiber B q2 q1 q0 line).card ≤
          P.roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun ts : F × F ↦ ts.1)
        · intro ts hts
          have htsData := Finset.mem_filter.mp hts
          have htsB := Finset.mem_product.mp htsData.1
          have hslope := congrArg AffineLineData.slope htsData.2
          have hintercept := congrArg AffineLineData.intercept htsData.2
          have hsecond : ts.2 = line.slope * ts.1 + line.intercept := by
            change quadraticCoeff q2 q1 q0 ts.2 /
                quadraticCoeff q2 q1 q0 ts.1 = line.slope at hslope
            change ts.2 -
                (quadraticCoeff q2 q1 q0 ts.2 /
                  quadraticCoeff q2 q1 q0 ts.1) * ts.1 = line.intercept at hintercept
            rw [hslope] at hintercept
            linear_combination hintercept
          have hcoeff :
              quadraticCoeff q2 q1 q0 ts.2 =
                line.slope * quadraticCoeff q2 q1 q0 ts.1 := by
            change quadraticCoeff q2 q1 q0 ts.2 /
                quadraticCoeff q2 q1 q0 ts.1 = line.slope at hslope
            exact (div_eq_iff (hQ ts.1 htsB.1)).mp hslope
          have hroot : P.eval ts.1 = 0 := by
            dsimp [P]
            rw [quadraticQuotientPolynomial_eval, ← hsecond, hcoeff, sub_self]
          exact Multiset.mem_toFinset.mpr <|
            (Polynomial.mem_roots hP).mpr hroot
        · intro x hx y hy hxy
          have hxData := Finset.mem_filter.mp hx
          have hyData := Finset.mem_filter.mp hy
          have hxSlope := congrArg AffineLineData.slope hxData.2
          have hySlope := congrArg AffineLineData.slope hyData.2
          have hxIntercept := congrArg AffineLineData.intercept hxData.2
          have hyIntercept := congrArg AffineLineData.intercept hyData.2
          have hxSecond : x.2 = line.slope * x.1 + line.intercept := by
            change quadraticCoeff q2 q1 q0 x.2 /
                quadraticCoeff q2 q1 q0 x.1 = line.slope at hxSlope
            change x.2 -
                (quadraticCoeff q2 q1 q0 x.2 /
                  quadraticCoeff q2 q1 q0 x.1) * x.1 = line.intercept at hxIntercept
            rw [hxSlope] at hxIntercept
            linear_combination hxIntercept
          have hySecond : y.2 = line.slope * y.1 + line.intercept := by
            change quadraticCoeff q2 q1 q0 y.2 /
                quadraticCoeff q2 q1 q0 y.1 = line.slope at hySlope
            change y.2 -
                (quadraticCoeff q2 q1 q0 y.2 /
                  quadraticCoeff q2 q1 q0 y.1) * y.1 = line.intercept at hyIntercept
            rw [hySlope] at hyIntercept
            linear_combination hyIntercept
          change x.1 = y.1 at hxy
          apply Prod.ext hxy
          rw [hxSecond, hySecond, hxy]
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 2 := by
        dsimp [P]
        exact quadraticQuotientPolynomial_natDegree_le_two q2 q1 q0 line

end MerelyTrue.FiniteFieldValueSets
