import MerelyTrue.FiniteFieldValueSets.MobiusCounting
import MerelyTrue.FiniteFieldValueSets.MobiusEscape
import MerelyTrue.FiniteFieldValueSets.ExponentArithmetic
import Mathlib.Algebra.Field.ZMod

/-!
# Conditional assembly of the abstract Möbius value-set theorem

All transition algebra, distinctness, pole handling, Cauchy--Schwarz, and
exponent arithmetic are proved internally.  The only remaining hypothesis is
a cleared-power specialization of Bourgain's published incidence theorem.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {F : Type*} [DecidableEq F]

/-- The diagonal parameter-pair set has exactly `|V|` elements. -/
theorem diagonalParameterPairs_card (V : Finset F) :
    (diagonalParameterPairs V).card = V.card := by
  apply Finset.card_nbij Prod.fst
  · intro ab hab
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
  · intro x hx y hy hxy
    have hxdiag := (Finset.mem_filter.mp hx).2
    have hydiag := (Finset.mem_filter.mp hy).2
    apply Prod.ext hxy
    calc
      x.2 = x.1 := hxdiag.symm
      _ = y.1 := hxy
      _ = y.2 := hydiag
  · intro a ha
    refine ⟨(a, a), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩

/-- There are exactly `m(m-1)` ordered non-diagonal pairs. -/
theorem offDiagonalParameterPairs_card (V : Finset F) :
    (offDiagonalParameterPairs V).card = V.card * (V.card - 1) := by
  have hoff : offDiagonalParameterPairs V = V.offDiag := by
    ext ab
    simp [offDiagonalParameterPairs, and_assoc]
  rw [hoff, Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]

variable [Field F]

/-- Exact quadratic size of the quotient-matrix set `S_V`. -/
theorem HSet_card
    (C : MobiusCoefficients F) {V : Finset F}
    (hV : ∀ z ∈ V, z ≠ 0) :
    (HSet V C).card = V.card * (V.card - 1) := by
  rw [HSet, Finset.card_image_iff.mpr]
  · exact offDiagonalParameterPairs_card V
  · intro x hx y hy hxy
    exact H_injOn_offDiagonalParameterPairs C hV hx hy hxy

/-- The faithfully realized quotient family in the ambient group also has
the exact quadratic cardinality `|V|(|V|-1)`. -/
theorem realizedHSet_card
    (C : MobiusCoefficients F) {V : Finset F}
    (hV : ∀ z ∈ V, z ≠ 0)
    {G₀ : Type*} [DecidableEq G₀]
    (realize : MobiusMatrix F → G₀)
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F)
    (hcompat : QuotientActionCompatibility C V realize groupAction) :
    (realizedHSet C V realize).card = V.card * (V.card - 1) := by
  rw [realizedHSet_card_eq_HSet_card C V realize groupAction hcompat,
    HSet_card C hV]

/-- Cleared rational-power consequence of Bourgain's Proposition 1 for this
specific quotient family.

For some integer `q≥1`, a positive real saving can be weakened to `1/q` and
cleared to the displayed inequality.  The hypothesis is required only in the
small-set range `|V|^4 < p^3`; all Bourgain thresholds and the finitely many
exceptions are absorbed into `K`.  This is an explicit external hypothesis,
not an axiom. -/
def BourgainClearedSpecialization
    (p q K : ℕ) [Fact p.Prime] (V : Finset (ZMod p))
    (C : MobiusCoefficients (ZMod p)) : Prop :=
  V.card ^ 4 < p ^ 3 →
    (V.card ^ 2 + matrixSetIncidence V (HSet V C)) ^ q ≤
      K * V.card ^ (3 * q - 1)

/-- Root-free form of the abstract Möbius value-set theorem.

Its exponent is
`6q/(12q-3) = 2q/(4q-1) = 1/2 + 1/(2(4q-1)) > 1/2`.
Every internal proof step is closed; only `hBourgain` is external. -/
theorem mobius_value_set_power_saving
    {p q K : ℕ} [Fact p.Prime]
    (C : MobiusCoefficients (ZMod p)) (V : Finset (ZMod p))
    (hV : ∀ z ∈ V, z ≠ 0) (hVne : V.Nonempty)
    (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hBourgain : BourgainClearedSpecialization p q K V C) :
    (min (internalTransitionCount V V (mobiusGood V C)) p) ^ (6 * q) ≤
      K ^ 3 * V.card ^ (12 * q - 3) := by
  apply mobius_power_saving_arithmetic
  · exact Finset.card_pos.mpr hVne
  · exact hq
  · exact hK
  · exact mobiusTransitionCount_sq_le_card_mul_card_sq_add_incidence C hV
  · exact hBourgain

end MerelyTrue.FiniteFieldValueSets
