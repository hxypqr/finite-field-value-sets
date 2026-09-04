import MerelyTrue.FiniteFieldValueSets.MobiusAlgebra
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots

/-!
# Projective evaluation fibers for the Möbius family

This is the internal algebra behind the paper's evaluation lemma.  A custom
projective line is used so poles are represented by `infinity`; no statement
can accidentally treat division by zero as a finite value.
-/

namespace MerelyTrue.FiniteFieldValueSets

open Polynomial

variable {F : Type*} [Field F]

/-- The projective line in affine-plus-infinity coordinates. -/
inductive ProjectivePoint (F : Type*) where
  | finite : F → ProjectivePoint F
  | infinity : ProjectivePoint F
deriving DecidableEq, Repr

variable [DecidableEq F]

/-- Projective action of the paper's transition `T_a`. -/
def projectiveTransition (C : MobiusCoefficients F) (a : F) :
    ProjectivePoint F → ProjectivePoint F
  | .finite z =>
      if C.gamma * a + C.delta * z = 0 then .infinity
      else .finite (mobiusTransition C a z)
  | .infinity => .finite (C.beta * a / C.delta)

/-- The quadratic in `b` obtained after fixing a finite input `z` and finite
target `eta`. -/
noncomputable def evaluationPolynomial
    (C : MobiusCoefficients F) (z eta : F) : F[X] :=
  Polynomial.C C.alpha * X ^ 2 +
    Polynomial.C (C.beta * z - eta * C.gamma) * X -
      Polynomial.C (eta * C.delta * z)

omit [DecidableEq F] in
@[simp]
theorem evaluationPolynomial_eval
    (C : MobiusCoefficients F) (z eta b : F) :
    (evaluationPolynomial C z eta).eval b =
      C.alpha * b ^ 2 + (C.beta * z - eta * C.gamma) * b -
        eta * C.delta * z := by
  simp [evaluationPolynomial]

omit [DecidableEq F] in
theorem evaluationPolynomial_ne_zero
    (C : MobiusCoefficients F) (z eta : F) :
    evaluationPolynomial C z eta ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun P : F[X] ↦ P.coeff 2) hzero
  have : C.alpha = 0 := by
    simpa [evaluationPolynomial] using hcoeff
  exact C.alpha_ne_zero this

omit [DecidableEq F] in
theorem evaluationPolynomial_natDegree_le_two
    (C : MobiusCoefficients F) (z eta : F) :
    (evaluationPolynomial C z eta).natDegree ≤ 2 := by
  simpa [evaluationPolynomial, sub_eq_add_neg] using
    (Polynomial.natDegree_quadratic_le
      (a := C.alpha) (b := C.beta * z - eta * C.gamma)
      (c := -(eta * C.delta * z)))

theorem projectiveTransition_finite_eq_finite_iff
    (C : MobiusCoefficients F) (b z eta : F) :
    projectiveTransition C b (.finite z) = .finite eta ↔
      C.gamma * b + C.delta * z ≠ 0 ∧
        C.alpha * b ^ 2 + (C.beta * z - eta * C.gamma) * b -
          eta * C.delta * z = 0 := by
  by_cases hden : C.gamma * b + C.delta * z = 0
  · simp [projectiveTransition, hden]
  · simp only [projectiveTransition, hden, if_false, ProjectivePoint.finite.injEq]
    constructor
    · intro hval
      unfold mobiusTransition at hval
      have hcross :
          b * (C.alpha * b + C.beta * z) =
            eta * (C.gamma * b + C.delta * z) := by
        apply (div_eq_iff hden).mp
        simpa [mul_div_assoc] using hval
      constructor
      · exact hden
      · calc
          C.alpha * b ^ 2 + (C.beta * z - eta * C.gamma) * b -
              eta * C.delta * z =
              b * (C.alpha * b + C.beta * z) -
                eta * (C.gamma * b + C.delta * z) := by ring
          _ = 0 := by rw [hcross]; ring
    · intro hpoly
      unfold mobiusTransition
      have hcross :
          b * (C.alpha * b + C.beta * z) =
            eta * (C.gamma * b + C.delta * z) := by
        apply sub_eq_zero.mp
        calc
          b * (C.alpha * b + C.beta * z) -
              eta * (C.gamma * b + C.delta * z) =
              C.alpha * b ^ 2 + (C.beta * z - eta * C.gamma) * b -
                eta * C.delta * z := by ring
          _ = 0 := hpoly.2
      rw [← mul_div_assoc]
      exact (div_eq_iff hden).2 hcross

theorem projectiveTransition_finite_eq_infinity_iff
    (C : MobiusCoefficients F) (b z : F) :
    projectiveTransition C b (.finite z) = .infinity ↔
      C.gamma * b + C.delta * z = 0 := by
  by_cases hden : C.gamma * b + C.delta * z = 0 <;>
    simp [projectiveTransition, hden]

theorem projectiveTransition_infinity_eq_finite_iff
    (C : MobiusCoefficients F) (b eta : F) :
    projectiveTransition C b .infinity = .finite eta ↔
      C.beta * b / C.delta = eta := by
  simp [projectiveTransition]

@[simp]
theorem projectiveTransition_infinity_ne_infinity
    (C : MobiusCoefficients F) (b : F) :
    projectiveTransition C b .infinity ≠ .infinity := by
  simp [projectiveTransition]

/-- For a fixed projective input and target, at most two parameters `b` from a
finite set can realize that evaluation. -/
theorem projectiveTransition_fiber_card_le_two
    (C : MobiusCoefficients F) (V : Finset F) (z eta : ProjectivePoint F) :
    (V.filter fun b ↦ projectiveTransition C b z = eta).card ≤ 2 := by
  classical
  cases z with
  | finite z =>
      cases eta with
      | finite eta =>
          let P : F[X] := evaluationPolynomial C z eta
          calc
            (V.filter fun b ↦ projectiveTransition C b (.finite z) = .finite eta).card ≤
                P.roots.toFinset.card := by
              apply Finset.card_le_card_of_injOn (fun b : F ↦ b)
              · intro b hb
                have hbEq := (Finset.mem_filter.mp hb).2
                have hpoly := (projectiveTransition_finite_eq_finite_iff C b z eta).mp hbEq
                apply Multiset.mem_toFinset.mpr
                have hP : P ≠ 0 := by
                  dsimp [P]
                  exact evaluationPolynomial_ne_zero C z eta
                apply (Polynomial.mem_roots hP).mpr
                show P.eval b = 0
                simpa [P, evaluationPolynomial_eval] using hpoly.2
              · intro x _hx y _hy hxy
                exact hxy
            _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
            _ ≤ P.natDegree := Polynomial.card_roots' P
            _ ≤ 2 := by
              dsimp [P]
              exact evaluationPolynomial_natDegree_le_two C z eta
      | infinity =>
          have hleOne :
              (V.filter fun b ↦
                projectiveTransition C b (.finite z) = .infinity).card ≤ 1 := by
            apply Finset.card_le_one_iff.mpr
            intro b c hb hc
            have hb0 := (projectiveTransition_finite_eq_infinity_iff C b z).mp
              (Finset.mem_filter.mp hb).2
            have hc0 := (projectiveTransition_finite_eq_infinity_iff C c z).mp
              (Finset.mem_filter.mp hc).2
            apply mul_left_cancel₀ C.gamma_ne_zero
            calc
              C.gamma * b =
                  (C.gamma * b + C.delta * z) - C.delta * z := by ring
              _ = -C.delta * z := by rw [hb0]; ring
              _ = (C.gamma * c + C.delta * z) - C.delta * z := by
                rw [hc0]
                ring
              _ = C.gamma * c := by ring
          exact hleOne.trans (by decide)
  | infinity =>
      cases eta with
      | finite eta =>
          have hleOne :
              (V.filter fun b ↦
                projectiveTransition C b .infinity = .finite eta).card ≤ 1 := by
            apply Finset.card_le_one_iff.mpr
            intro b c hb hc
            have hbEq := (projectiveTransition_infinity_eq_finite_iff C b eta).mp
              (Finset.mem_filter.mp hb).2
            have hcEq := (projectiveTransition_infinity_eq_finite_iff C c eta).mp
              (Finset.mem_filter.mp hc).2
            have hquot : C.beta * b / C.delta = C.beta * c / C.delta :=
              hbEq.trans hcEq.symm
            have hscaled : C.beta * b = C.beta * c :=
              (div_left_inj' C.delta_ne_zero).mp hquot
            exact mul_left_cancel₀ C.beta_ne_zero hscaled
          exact hleOne.trans (by decide)
      | infinity =>
          simp [projectiveTransition]

/-- Evaluation lemma in the form used after fixing the first parameter.

The projective input `z a` may depend arbitrarily on `a`; in the paper it is
`T_a⁻¹(ξ)`.  Summing the uniform two-root bound over `a` gives `2|V|`. -/
theorem projectiveTransition_pair_fiber_card_le
    (C : MobiusCoefficients F) (V : Finset F)
    (z : F → ProjectivePoint F) (eta : ProjectivePoint F) :
    ((V ×ˢ V).filter fun ab ↦ projectiveTransition C ab.2 (z ab.1) = eta).card ≤
      2 * V.card := by
  classical
  rw [Finset.card_filter, Finset.sum_product]
  calc
    (∑ a ∈ V, ∑ b ∈ V,
        if projectiveTransition C b (z a) = eta then 1 else 0) =
        ∑ a ∈ V, (V.filter fun b ↦ projectiveTransition C b (z a) = eta).card := by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [Finset.card_filter]
    _ ≤ ∑ _a ∈ V, 2 := Finset.sum_le_sum fun a _ha ↦
      projectiveTransition_fiber_card_le_two C V (z a) eta
    _ = 2 * V.card := by simp [mul_comm]

end MerelyTrue.FiniteFieldValueSets
