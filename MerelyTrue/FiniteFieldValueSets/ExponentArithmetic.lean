import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Cleared-power arithmetic for the two value-set exponents

The analytic inputs in the paper contain fractional or non-explicit exponents.
This module isolates the completely elementary natural-number arithmetic that
turns the two second-moment estimates into root-free lower bounds.
-/

namespace MerelyTrue.FiniteFieldValueSets

/-- Arithmetic core of the reciprocal-affine `8/15` argument.

`incidence` is the incidence count of the distinct quotient lines and
`weighted` is the original parameter-weighted second moment.  The last
hypothesis is the fourth-power Stevens--de Zeeuw specialization in the range
where its characteristic restriction holds. -/
theorem affine_eight_fifteenths_arithmetic
    {p m transitions weighted incidence mu D K : ℕ}
    (hm : 0 < m) (hmu : 1 ≤ mu)
    (hCS : transitions ^ 2 ≤ m * weighted)
    (haggregate : weighted ≤ mu * (m ^ 2 + incidence))
    (hSdZ : D * m ^ 3 ≤ p ^ 2 →
      (m ^ 2 + incidence) ^ 4 ≤ K * m ^ 11) :
    (min transitions p) ^ 8 ≤
      (K + D ^ 4) * mu ^ 4 * m ^ 15 := by
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm)
  by_cases hchar : D * m ^ 3 ≤ p ^ 2
  · have hInc := hSdZ hchar
    have hW : weighted ^ 4 ≤ mu ^ 4 * (K * m ^ 11) := by
      calc
        weighted ^ 4 ≤ (mu * (m ^ 2 + incidence)) ^ 4 :=
          Nat.pow_le_pow_left haggregate 4
        _ = mu ^ 4 * (m ^ 2 + incidence) ^ 4 := by ring
        _ ≤ mu ^ 4 * (K * m ^ 11) := Nat.mul_le_mul_left _ hInc
    calc
      (min transitions p) ^ 8 ≤ transitions ^ 8 :=
        Nat.pow_le_pow_left (min_le_left _ _) 8
      _ = (transitions ^ 2) ^ 4 := by ring
      _ ≤ (m * weighted) ^ 4 := Nat.pow_le_pow_left hCS 4
      _ = m ^ 4 * weighted ^ 4 := by ring
      _ ≤ m ^ 4 * (mu ^ 4 * (K * m ^ 11)) := Nat.mul_le_mul_left _ hW
      _ = K * mu ^ 4 * m ^ 15 := by ring
      _ ≤ (K + D ^ 4) * mu ^ 4 * m ^ 15 := by
        simpa [mul_assoc] using
          Nat.mul_le_mul_right (mu ^ 4 * m ^ 15) (Nat.le_add_right K (D ^ 4))
  · have hp2 : p ^ 2 ≤ D * m ^ 3 := by omega
    have hmPow : m ^ 12 ≤ m ^ 15 := pow_le_pow_right' hmone (by omega)
    have hmuPow : 1 ≤ mu ^ 4 := one_le_pow₀ hmu
    calc
      (min transitions p) ^ 8 ≤ p ^ 8 :=
        Nat.pow_le_pow_left (min_le_right _ _) 8
      _ = (p ^ 2) ^ 4 := by ring
      _ ≤ (D * m ^ 3) ^ 4 := Nat.pow_le_pow_left hp2 4
      _ = D ^ 4 * m ^ 12 := by ring
      _ ≤ D ^ 4 * m ^ 15 := Nat.mul_le_mul_left _ hmPow
      _ ≤ D ^ 4 * (mu ^ 4 * m ^ 15) := by
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      _ ≤ (K + D ^ 4) * mu ^ 4 * m ^ 15 := by
        simpa [mul_assoc] using
          Nat.mul_le_mul_right (mu ^ 4 * m ^ 15) (Nat.le_add_left (D ^ 4) K)

/-- The small-set arithmetic in the Bourgain branch.

The integer `q ≥ 1` clears an unspecified positive saving: the external bound
has the form `(m² + I)^q ≤ C m^(3q-1)`.  The conclusion corresponds to
the exponent `2q/(4q-1) > 1/2`. -/
theorem mobius_small_set_arithmetic
    {m transitions incidence q C : ℕ}
    (hq : 1 ≤ q)
    (hCS : transitions ^ 2 ≤ m * (m ^ 2 + incidence))
    (hBourgain : (m ^ 2 + incidence) ^ q ≤ C * m ^ (3 * q - 1)) :
    transitions ^ (2 * q) ≤ C * m ^ (4 * q - 1) := by
  calc
    transitions ^ (2 * q) = (transitions ^ 2) ^ q := by ring
    _ ≤ (m * (m ^ 2 + incidence)) ^ q := Nat.pow_le_pow_left hCS q
    _ = m ^ q * (m ^ 2 + incidence) ^ q := by rw [mul_pow]
    _ ≤ m ^ q * (C * m ^ (3 * q - 1)) := Nat.mul_le_mul_left _ hBourgain
    _ = C * (m ^ q * m ^ (3 * q - 1)) := by ring
    _ = C * m ^ (q + (3 * q - 1)) := by rw [pow_add]
    _ = C * m ^ (4 * q - 1) := by (congr 2; omega)

/-- Root-free form of the abstract Möbius value-set exponent.

The Bourgain specialization is needed only when `m^4 < p^3`, i.e. when
`m < p^(3/4)`.  Cubing the small-set conclusion makes the complementary
large-set case entirely integral.  The exponent ratio is still
`2q/(4q-1) = 1/2 + 1/(2(4q-1))`. -/
theorem mobius_power_saving_arithmetic
    {p m transitions incidence q C : ℕ}
    (hm : 0 < m) (hq : 1 ≤ q) (hC : 1 ≤ C)
    (hCS : transitions ^ 2 ≤ m * (m ^ 2 + incidence))
    (hBourgain : m ^ 4 < p ^ 3 →
      (m ^ 2 + incidence) ^ q ≤ C * m ^ (3 * q - 1)) :
    (min transitions p) ^ (6 * q) ≤ C ^ 3 * m ^ (12 * q - 3) := by
  have hmone : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm)
  by_cases hsmall : m ^ 4 < p ^ 3
  · have hcore : transitions ^ (2 * q) ≤ C * m ^ (4 * q - 1) :=
      mobius_small_set_arithmetic hq hCS (hBourgain hsmall)
    calc
      (min transitions p) ^ (6 * q) ≤ transitions ^ (6 * q) :=
        Nat.pow_le_pow_left (min_le_left _ _) _
      _ = (transitions ^ (2 * q)) ^ 3 := by
        rw [← pow_mul]
        (congr 1; omega)
      _ ≤ (C * m ^ (4 * q - 1)) ^ 3 := Nat.pow_le_pow_left hcore 3
      _ = C ^ 3 * m ^ (12 * q - 3) := by
        rw [mul_pow, ← pow_mul]
        (congr 2; omega)
  · have hlarge : p ^ 3 ≤ m ^ 4 := by omega
    have hmExp : m ^ (8 * q) ≤ m ^ (12 * q - 3) := by
      exact pow_le_pow_right' hmone (by omega)
    have hCone : 1 ≤ C ^ 3 := one_le_pow₀ hC
    calc
      (min transitions p) ^ (6 * q) ≤ p ^ (6 * q) :=
        Nat.pow_le_pow_left (min_le_right _ _) _
      _ = (p ^ 3) ^ (2 * q) := by
        rw [← pow_mul]
        (congr 1; omega)
      _ ≤ (m ^ 4) ^ (2 * q) := Nat.pow_le_pow_left hlarge _
      _ = m ^ (8 * q) := by
        rw [← pow_mul]
        (congr 1; omega)
      _ ≤ m ^ (12 * q - 3) := hmExp
      _ ≤ C ^ 3 * m ^ (12 * q - 3) := by
        exact Nat.le_mul_of_pos_left _ (by positivity)

end MerelyTrue.FiniteFieldValueSets
