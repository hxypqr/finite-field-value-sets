import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The matrix algebra of the Möbius transition family

This file formalizes the elementary internal algebra in the Möbius branch of
Xiyu Hu's finite-field value-set manuscript.  The incidence and subgroup
inputs used later in the paper do not occur here.

For coefficients `α, β, γ, δ` with all four coefficients and
`Δ = α * δ - β * γ` nonzero, the transition

`T_a(x) = a * (α * a + β * x) / (γ * a + δ * x)`

is represented by `G_a`.  We define the normalized relative matrix
`H_{a,b} = (a / b) • (G_b * G_a⁻¹)`, prove its displayed entry formula and
determinant-one normalization, and prove that `(a,b) ↦ H_{a,b}` is injective
for nonzero off-diagonal parameter pairs.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {F : Type*} [Field F]

/-- A lightweight `2 × 2` matrix type, sufficient for the explicit algebra in
the paper.  Entries are ordered by rows. -/
@[ext]
structure MobiusMatrix (F : Type*) where
  m11 : F
  m12 : F
  m21 : F
  m22 : F
deriving DecidableEq, Repr

namespace MobiusMatrix

/-- Determinant of a `2 × 2` matrix. -/
def det (M : MobiusMatrix F) : F := M.m11 * M.m22 - M.m12 * M.m21

/-- Scalar multiplication of all four entries. -/
def scale (c : F) (M : MobiusMatrix F) : MobiusMatrix F where
  m11 := c * M.m11
  m12 := c * M.m12
  m21 := c * M.m21
  m22 := c * M.m22

/-- Matrix multiplication. -/
def mul (M N : MobiusMatrix F) : MobiusMatrix F where
  m11 := M.m11 * N.m11 + M.m12 * N.m21
  m12 := M.m11 * N.m12 + M.m12 * N.m22
  m21 := M.m21 * N.m11 + M.m22 * N.m21
  m22 := M.m21 * N.m12 + M.m22 * N.m22

/-- The adjugate-over-determinant formula.  It agrees with the inverse when
the determinant is nonzero. -/
def inverse (M : MobiusMatrix F) : MobiusMatrix F where
  m11 := M.m22 / M.det
  m12 := -M.m12 / M.det
  m21 := -M.m21 / M.det
  m22 := M.m11 / M.det

/-- The finite-coordinate fractional-linear action of a matrix. -/
def act (M : MobiusMatrix F) (x : F) : F :=
  (M.m11 * x + M.m12) / (M.m21 * x + M.m22)

end MobiusMatrix

/-- The four nonzero coefficients and nonzero discriminant assumed in the
Möbius part of the paper. -/
structure MobiusCoefficients (F : Type*) [Field F] where
  alpha : F
  beta : F
  gamma : F
  delta : F
  alpha_ne_zero : alpha ≠ 0
  beta_ne_zero : beta ≠ 0
  gamma_ne_zero : gamma ≠ 0
  delta_ne_zero : delta ≠ 0
  discriminant_ne_zero : alpha * delta - beta * gamma ≠ 0

namespace MobiusCoefficients

/-- `Δ = αδ - βγ`. -/
def discriminant (C : MobiusCoefficients F) : F :=
  C.alpha * C.delta - C.beta * C.gamma

theorem discriminant_ne (C : MobiusCoefficients F) : C.discriminant ≠ 0 := by
  exact C.discriminant_ne_zero

end MobiusCoefficients

open MobiusMatrix

/-- The paper's transition `T_a(x)`. -/
def mobiusTransition (C : MobiusCoefficients F) (a x : F) : F :=
  a * ((C.alpha * a + C.beta * x) / (C.gamma * a + C.delta * x))

/-- The matrix `G_a` representing `T_a`. -/
def G (C : MobiusCoefficients F) (a : F) : MobiusMatrix F where
  m11 := C.beta * a
  m12 := C.alpha * a ^ 2
  m21 := C.delta
  m22 := C.gamma * a

theorem G_act (C : MobiusCoefficients F) (a x : F) :
    (G C a).act x = mobiusTransition C a x := by
  simp only [MobiusMatrix.act, G, mobiusTransition]
  ring

/-- The determinant calculation from the manuscript:
`det G_a = (βγ - αδ) a² = -Δ a²`. -/
theorem det_G (C : MobiusCoefficients F) (a : F) :
    (G C a).det = -C.discriminant * a ^ 2 := by
  simp only [MobiusMatrix.det, G, MobiusCoefficients.discriminant]
  ring

theorem det_G_ne_zero (C : MobiusCoefficients F) {a : F} (ha : a ≠ 0) :
    (G C a).det ≠ 0 := by
  rw [det_G]
  exact mul_ne_zero (neg_ne_zero.mpr C.discriminant_ne) (pow_ne_zero 2 ha)

/-- The displayed entry formula for the determinant-one relative matrix
`H_{a,b}`. -/
def H (C : MobiusCoefficients F) (a b : F) : MobiusMatrix F where
  m11 :=
    (C.alpha * C.delta * (b / a) - C.beta * C.gamma) / C.discriminant
  m12 := C.alpha * C.beta * (a - b) / C.discriminant
  m21 := C.gamma * C.delta * ((b - a) / (a * b)) / C.discriminant
  m22 :=
    (C.alpha * C.delta * (a / b) - C.beta * C.gamma) / C.discriminant

/-- The matrix expression `(a / b) • (G_b * G_a⁻¹)` occurring in the paper. -/
def normalizedRelative (C : MobiusCoefficients F) (a b : F) : MobiusMatrix F :=
  MobiusMatrix.scale (a / b)
    (MobiusMatrix.mul (G C b) (MobiusMatrix.inverse (G C a)))

/-- Direct multiplication of `G_b` by the inverse of `G_a` gives exactly the
displayed formula for `H_{a,b}`. -/
theorem normalizedRelative_eq_H (C : MobiusCoefficients F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    normalizedRelative C a b = H C a b := by
  ext <;>
    simp only [normalizedRelative, MobiusMatrix.scale, MobiusMatrix.mul,
      MobiusMatrix.inverse] <;>
    rw [det_G] <;>
    simp only [G, H] <;>
    field_simp [ha, hb, C.discriminant_ne] <;>
    ring

/-- The normalization in `H_{a,b}` has determinant one. -/
theorem det_H (C : MobiusCoefficients F) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (H C a b).det = 1 := by
  simp only [MobiusMatrix.det, H, MobiusCoefficients.discriminant]
  field_simp [ha, hb, C.discriminant_ne_zero]
  ring

/-- Equality of two off-diagonal normalized relative matrices determines both
ordered parameters.  This is the entrywise injectivity argument in the paper:
the upper-left entry determines `b/a`, and the upper-right entry then
determines `a`. -/
theorem H_pair_injective (C : MobiusCoefficients F)
    {a b c d : F}
    (ha : a ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hH : H C a b = H C c d) :
    a = c ∧ b = d := by
  have h11 := congrArg MobiusMatrix.m11 hH
  have h12 := congrArg MobiusMatrix.m12 hH
  simp only [H] at h11 h12
  have had : C.alpha * C.delta ≠ 0 :=
    mul_ne_zero C.alpha_ne_zero C.delta_ne_zero
  have habeta : C.alpha * C.beta ≠ 0 :=
    mul_ne_zero C.alpha_ne_zero C.beta_ne_zero
  have hratio : b / a = d / c := by
    have hnum := (div_left_inj' C.discriminant_ne).mp h11
    have hscaled :
        C.alpha * C.delta * (b / a) =
          C.alpha * C.delta * (d / c) := by
      calc
        C.alpha * C.delta * (b / a) =
            (C.alpha * C.delta * (b / a) - C.beta * C.gamma) +
              C.beta * C.gamma := by ring
        _ = (C.alpha * C.delta * (d / c) - C.beta * C.gamma) +
              C.beta * C.gamma := by rw [hnum]
        _ = C.alpha * C.delta * (d / c) := by ring
    apply mul_left_cancel₀ had
    exact hscaled
  have hdiff : a - b = c - d := by
    apply mul_left_cancel₀ habeta
    exact (div_left_inj' C.discriminant_ne).mp h12
  have hcross : b * c = d * a := by
    exact (div_eq_div_iff ha hc).mp hratio
  have hs : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hmul : (a - b) * c = (a - b) * a := by
    calc
      (a - b) * c = a * c - b * c := by ring
      _ = a * c - d * a := by rw [hcross]
      _ = (c - d) * a := by ring
      _ = (a - b) * a := by rw [hdiff]
  have hca : c = a := mul_left_cancel₀ hs hmul
  have hac : a = c := hca.symm
  have hbd : b = d := by
    have hsame : a - b = a - d := by simpa [hca] using hdiff
    calc
      b = a - (a - b) := by ring
      _ = a - (a - d) := by rw [hsame]
      _ = d := by ring
  exact ⟨hac, hbd⟩

/-- Set-theoretic packaging of `H_pair_injective`: `(a,b) ↦ H_{a,b}` is
injective on the nonzero off-diagonal pairs. -/
theorem H_injOn_offDiagonal (C : MobiusCoefficients F) :
    Set.InjOn (fun ab : F × F => H C ab.1 ab.2)
      {ab : F × F | ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ ab.1 ≠ ab.2} := by
  intro x hx y hy hxy
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Set.mem_setOf_eq] at hx hy
  obtain ⟨hac, hbd⟩ := H_pair_injective C
    hx.1 hy.1 hx.2.2 hxy
  exact Prod.ext hac hbd

end MerelyTrue.FiniteFieldValueSets
