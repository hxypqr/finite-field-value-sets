import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic identities for the sequence applications

This file isolates the elementary algebra used in the binomial, Catalan, and
central-binomial applications of the finite-field value-set manuscript.  It
contains no incidence-geometric or group-theoretic input.

All results hold over an arbitrary field.  Every theorem involving division
lists the required nonzero denominators explicitly, so none of the displayed
Möbius identities relies on the convention `0⁻¹ = 0`.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {F : Type*} [Field F]

/-! ## Translation conjugated by a linear-fractional map -/

/-- A lightweight `2 × 2` matrix used only for the explicit conjugation
calculation in this file. -/
@[ext]
structure SequenceMatrix (F : Type*) where
  m11 : F
  m12 : F
  m21 : F
  m22 : F
deriving DecidableEq, Repr

namespace SequenceMatrix

/-- Multiplication of two `2 × 2` matrices. -/
def mul (M N : SequenceMatrix F) : SequenceMatrix F where
  m11 := M.m11 * N.m11 + M.m12 * N.m21
  m12 := M.m11 * N.m12 + M.m12 * N.m22
  m21 := M.m21 * N.m11 + M.m22 * N.m21
  m22 := M.m21 * N.m12 + M.m22 * N.m22

/-- Determinant of a `2 × 2` matrix. -/
def det (M : SequenceMatrix F) : F :=
  M.m11 * M.m22 - M.m12 * M.m21

/-- Finite-coordinate fractional-linear action of a matrix. -/
def act (M : SequenceMatrix F) (t : F) : F :=
  (M.m11 * t + M.m12) / (M.m21 * t + M.m22)

end SequenceMatrix

open SequenceMatrix

/-- Matrix representing `f(t) = (A t + B) / (C t + D)`. -/
def linearFractionalMatrix (A B C D : F) : SequenceMatrix F where
  m11 := A
  m12 := B
  m21 := C
  m22 := D

/-- Matrix representing the translation `t ↦ t + 1`. -/
def translationMatrix : SequenceMatrix F where
  m11 := 1
  m12 := 1
  m21 := 0
  m22 := 1

/-- The adjugate of the matrix representing `f`. -/
def linearFractionalAdjugate (A B C D : F) : SequenceMatrix F where
  m11 := D
  m12 := -B
  m21 := -C
  m22 := A

/-- The numerator matrix for `f ∘ (t ↦ t + 1) ∘ f⁻¹`.

It is `det(F)` times the literal matrix conjugate `F U F⁻¹`, so it
represents the same fractional-linear map whenever `det(F) ≠ 0`.
-/
def translationConjugateMatrix (A B C D : F) : SequenceMatrix F where
  m11 := A * D - A * C - B * C
  m12 := A ^ 2
  m21 := -(C ^ 2)
  m22 := A * C + A * D - B * C

/-- Exact matrix multiplication behind the displayed conjugation formula:
`F U adj(F)` is the stated numerator matrix. -/
theorem linearFractional_mul_translation_mul_adjugate
    (A B C D : F) :
    SequenceMatrix.mul
        (SequenceMatrix.mul (linearFractionalMatrix A B C D) translationMatrix)
        (linearFractionalAdjugate A B C D) =
      translationConjugateMatrix A B C D := by
  ext <;>
    simp only [SequenceMatrix.mul, linearFractionalMatrix, translationMatrix,
      linearFractionalAdjugate, translationConjugateMatrix] <;>
    ring

/-- The determinant of the conjugated-translation numerator is
`(A D - B C)²`. -/
theorem det_translationConjugateMatrix (A B C D : F) :
    (translationConjugateMatrix A B C D).det = (A * D - B * C) ^ 2 := by
  simp only [SequenceMatrix.det, translationConjugateMatrix]
  ring

/-- The linear-fractional function represented by
`linearFractionalMatrix A B C D`. -/
def linearFractional (A B C D t : F) : F :=
  (A * t + B) / (C * t + D)

/-- The usual inverse-coordinate expression for a linear-fractional map. -/
def linearFractionalInverse (A B C D y : F) : F :=
  (D * y - B) / (A - C * y)

/-- Function-level form of the translation-conjugation formula.  The three
hypotheses record, respectively, the inverse-coordinate denominator, the
denominator after translating that coordinate, and the denominator of the
displayed conjugate. -/
theorem linearFractional_translation_conjugate
    (A B C D y : F)
    (hinv : A - C * y ≠ 0)
    (hshift : C * (linearFractionalInverse A B C D y + 1) + D ≠ 0)
    (hconj : -(C ^ 2) * y + (A * C + A * D - B * C) ≠ 0) :
    linearFractional A B C D
        (linearFractionalInverse A B C D y + 1) =
      (translationConjugateMatrix A B C D).act y := by
  unfold linearFractional SequenceMatrix.act
  simp only [translationConjugateMatrix]
  apply (div_eq_div_iff hshift hconj).2
  unfold linearFractionalInverse
  have hinv' : A - y * C ≠ 0 := by
    simpa only [mul_comm] using hinv
  field_simp [hinv']
  ring

/-! ## Fixed binomial rows -/

/-- The adjacent ratio `(N - n) / (n + 1)` in a fixed binomial row. -/
def binomialRatio (N n : F) : F :=
  (N - n) / (n + 1)

/-- The binomial-row ratio evolves by
`ρ ↦ (N ρ - 1) / (ρ + N + 2)`.

The assumptions explicitly assert that every denominator displayed on the
two sides is nonzero. -/
theorem binomialRatio_succ_mobius
    (N n : F)
    (hn1 : n + 1 ≠ 0)
    (hn2 : n + 2 ≠ 0)
    (hmob : binomialRatio N n + N + 2 ≠ 0) :
    binomialRatio N (n + 1) =
      (N * binomialRatio N n - 1) /
        (binomialRatio N n + N + 2) := by
  have hleft : n + 1 + 1 ≠ 0 := by
    intro hzero
    apply hn2
    calc
      n + 2 = n + 1 + 1 := by ring
      _ = 0 := hzero
  have hright : (N - n) / (n + 1) + N + 2 ≠ 0 := by
    simpa only [binomialRatio] using hmob
  unfold binomialRatio
  apply (div_eq_div_iff hleft hright).2
  field_simp [hn1]
  ring

/-! ## Catalan ratios -/

/-- The adjacent Catalan ratio `2(2n+1)/(n+2)`. -/
def catalanRatio (n : F) : F :=
  (2 * (2 * n + 1)) / (n + 2)

/-- The Catalan ratio evolves by `ρ ↦ (2ρ + 16) / (-ρ + 10)`. -/
theorem catalanRatio_succ_mobius
    (n : F)
    (hn2 : n + 2 ≠ 0)
    (hn3 : n + 3 ≠ 0)
    (hmob : -catalanRatio n + 10 ≠ 0) :
    catalanRatio (n + 1) =
      (2 * catalanRatio n + 16) / (-catalanRatio n + 10) := by
  have hleft : n + 1 + 2 ≠ 0 := by
    intro hzero
    apply hn3
    calc
      n + 3 = n + 1 + 2 := by ring
      _ = 0 := hzero
  have hright : -(2 * (2 * n + 1) / (n + 2)) + 10 ≠ 0 := by
    simpa only [catalanRatio] using hmob
  unfold catalanRatio
  apply (div_eq_div_iff hleft hright).2
  field_simp [hn2]
  ring

/-! ## Central binomial ratios -/

/-- The adjacent central-binomial ratio `2(2n+1)/(n+1)`. -/
def centralBinomialRatio (n : F) : F :=
  (2 * (2 * n + 1)) / (n + 1)

/-- The central-binomial ratio evolves by
`τ ↦ (2τ - 16) / (τ - 6)`. -/
theorem centralBinomialRatio_succ_mobius
    (n : F)
    (hn1 : n + 1 ≠ 0)
    (hn2 : n + 2 ≠ 0)
    (hmob : centralBinomialRatio n - 6 ≠ 0) :
    centralBinomialRatio (n + 1) =
      (2 * centralBinomialRatio n - 16) /
        (centralBinomialRatio n - 6) := by
  have hleft : n + 1 + 1 ≠ 0 := by
    intro hzero
    apply hn2
    calc
      n + 2 = n + 1 + 1 := by ring
      _ = 0 := hzero
  have hright : 2 * (2 * n + 1) / (n + 1) - 6 ≠ 0 := by
    simpa only [centralBinomialRatio] using hmob
  unfold centralBinomialRatio
  apply (div_eq_div_iff hleft hright).2
  field_simp [hn1]
  ring

end MerelyTrue.FiniteFieldValueSets
