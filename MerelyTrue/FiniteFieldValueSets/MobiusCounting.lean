import MerelyTrue.FiniteFieldValueSets.MobiusAlgebra
import MerelyTrue.FiniteFieldValueSets.TransitionCounting

/-!
# Finite counting for the Möbius transition family

This file connects the denominator-aware transition predicate to the
determinant-one matrices from `MobiusAlgebra`.  It contains only finite
bookkeeping and the internal matrix algebra.  Bourgain's incidence theorem is
not assumed here.

Every occurrence of a transition in a counted fiber carries the explicit pole
avoidance condition `γ * a + δ * x ≠ 0`; no proof below extracts information
from Lean's totalized value of division by zero.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {F : Type*} [Field F] [DecidableEq F]

/-- The transition `T_a` is valid at `x` precisely when its displayed
denominator is nonzero. -/
def mobiusValid (C : MobiusCoefficients F) (a x : F) : Prop :=
  C.gamma * a + C.delta * x ≠ 0

/-- A denominator-valid transition which lands back in `V`. -/
def mobiusGood (V : Finset F) (C : MobiusCoefficients F) (x a : F) : Prop :=
  mobiusValid C a x ∧ mobiusTransition C a x ∈ V

instance instDecidableMobiusGood
    (V : Finset F) (C : MobiusCoefficients F) :
    DecidableRel (mobiusGood V C) := by
  intro x a
  unfold mobiusGood mobiusValid
  infer_instance

/-- Bourgain's affine curve attached to `M = [[a,b],[c,d]]`:
`c*u*v - a*u + d*v - b = 0`. -/
def bourgainCurve (M : MobiusMatrix F) (u v : F) : Prop :=
  M.m21 * u * v - M.m11 * u + M.m22 * v - M.m12 = 0

instance instDecidableBourgainCurve (M : MobiusMatrix F) :
    DecidableRel (bourgainCurve M) := by
  intro u v
  unfold bourgainCurve
  infer_instance

/-- The finite set of incidences of one matrix curve with `V × V`. -/
def matrixCurvePoints (V : Finset F) (M : MobiusMatrix F) : Finset (F × F) :=
  (V ×ˢ V).filter fun uv ↦ bourgainCurve M uv.1 uv.2

/-- Incidence count for one matrix. -/
def matrixIncidence (V : Finset F) (M : MobiusMatrix F) : ℕ :=
  (matrixCurvePoints V M).card

/-- Incidence count for a finite set of matrices, with one count for each
distinct matrix. -/
def matrixSetIncidence (V : Finset F) (S : Finset (MobiusMatrix F)) : ℕ :=
  ∑ M ∈ S, matrixIncidence V M

/-- Ordered non-diagonal parameter pairs from `V`. -/
def offDiagonalParameterPairs (V : Finset F) : Finset (F × F) :=
  (V ×ˢ V).filter fun ab ↦ ab.1 ≠ ab.2

/-- Ordered diagonal parameter pairs from `V`. -/
def diagonalParameterPairs (V : Finset F) : Finset (F × F) :=
  (V ×ˢ V).filter fun ab ↦ ab.1 = ab.2

/-- The set `𝒮_V = {H_{a,b} : a,b ∈ V, a ≠ b}` from the paper. -/
def HSet (V : Finset F) (C : MobiusCoefficients F) :
    Finset (MobiusMatrix F) :=
  (offDiagonalParameterPairs V).image fun ab ↦ H C ab.1 ab.2

omit [DecidableEq F] in
/-- A nonzero-parameter Möbius transition is injective on its explicit valid
domain. -/
theorem mobiusTransition_injectiveOn_valid
    (C : MobiusCoefficients F) {a : F} (ha : a ≠ 0) :
    Set.InjOn (mobiusTransition C a) {x : F | mobiusValid C a x} := by
  intro x hx y hy hxy
  have hquot :
      (C.alpha * a + C.beta * x) / (C.gamma * a + C.delta * x) =
        (C.alpha * a + C.beta * y) / (C.gamma * a + C.delta * y) := by
    apply mul_left_cancel₀ ha
    exact hxy
  have hcross :
      (C.alpha * a + C.beta * x) * (C.gamma * a + C.delta * y) =
        (C.alpha * a + C.beta * y) * (C.gamma * a + C.delta * x) := by
    exact (div_eq_div_iff hx hy).mp hquot
  have hzero : a * C.discriminant * (y - x) = 0 := by
    calc
      a * C.discriminant * (y - x) =
          (C.alpha * a + C.beta * x) * (C.gamma * a + C.delta * y) -
            (C.alpha * a + C.beta * y) * (C.gamma * a + C.delta * x) := by
              simp only [MobiusCoefficients.discriminant]
              ring
      _ = 0 := by rw [hcross]; ring
  have had : a * C.discriminant ≠ 0 :=
    mul_ne_zero ha C.discriminant_ne
  have hyx : y - x = 0 := (mul_eq_zero.mp hzero).resolve_left had
  exact (sub_eq_zero.mp hyx).symm

omit [DecidableEq F] in
/-- Two denominator-valid transitions from a common input give a point on the
curve of the normalized relative matrix `H_{a,b}`. -/
theorem bourgainCurve_H_of_common_input
    (C : MobiusCoefficients F) {a b x : F}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hvalidA : mobiusValid C a x) (hvalidB : mobiusValid C b x) :
    bourgainCurve (H C a b)
      (mobiusTransition C a x) (mobiusTransition C b x) := by
  simp only [bourgainCurve, H, mobiusTransition,
    MobiusCoefficients.discriminant, mobiusValid] at *
  field_simp [ha, hb, C.discriminant_ne_zero, hvalidA, hvalidB]
  ring

/-- Each common-transition fiber injects into the incidences of its relative
matrix curve.  Both pole-avoidance conditions are extracted from `mobiusGood`
and used explicitly. -/
theorem mobiusCoincidence_le_matrixIncidence
    (C : MobiusCoefficients F) {V : Finset F} {a b : F}
    (hV : ∀ z ∈ V, z ≠ 0) (haV : a ∈ V) (hbV : b ∈ V) :
    coincidenceCount V (mobiusGood V C) a b ≤
      matrixIncidence V (H C a b) := by
  apply Finset.card_le_card_of_injOn
      (fun x ↦ (mobiusTransition C a x, mobiusTransition C b x))
  · intro x hx
    have hxdata := Finset.mem_filter.mp hx
    have hgoodA := hxdata.2.1
    have hgoodB := hxdata.2.2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr ⟨hgoodA.2, hgoodB.2⟩
    · exact bourgainCurve_H_of_common_input C
        (hV a haV) (hV b hbV) hgoodA.1 hgoodB.1
  · intro x hx y hy hxy
    have hxdata := Finset.mem_filter.mp hx
    have hydata := Finset.mem_filter.mp hy
    apply mobiusTransition_injectiveOn_valid C (hV a haV)
    · exact hxdata.2.1.1
    · exact hydata.2.1.1
    · exact congrArg Prod.fst hxy

/-- The map `(a,b) ↦ H_{a,b}` is injective on the finite non-diagonal pair
set whenever `V` contains no zero. -/
theorem H_injOn_offDiagonalParameterPairs
    (C : MobiusCoefficients F) {V : Finset F}
    (hV : ∀ z ∈ V, z ≠ 0) :
    Set.InjOn (fun ab : F × F ↦ H C ab.1 ab.2)
      (offDiagonalParameterPairs V : Set (F × F)) := by
  intro x hx y hy hxy
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  have hxdata := Finset.mem_filter.mp hx
  have hydata := Finset.mem_filter.mp hy
  have hxmem := Finset.mem_product.mp hxdata.1
  have hymem := Finset.mem_product.mp hydata.1
  obtain ⟨hac, hbd⟩ := H_pair_injective C
    (hV a hxmem.1) (hV c hymem.1) hxdata.2 hxy
  exact Prod.ext hac hbd

/-- The complete off-diagonal coincidence sum is bounded by the incidence of
the *set* of distinct `H` matrices.  `Finset.sum_image` uses the preceding
injectivity theorem, so no parameter multiplicity remains. -/
theorem offDiagonalCoincidenceSum_le_matrixSetIncidence
    (C : MobiusCoefficients F) {V : Finset F}
    (hV : ∀ z ∈ V, z ≠ 0) :
    (∑ ab ∈ offDiagonalParameterPairs V,
        coincidenceCount V (mobiusGood V C) ab.1 ab.2) ≤
      matrixSetIncidence V (HSet V C) := by
  unfold matrixSetIncidence HSet
  rw [Finset.sum_image (H_injOn_offDiagonalParameterPairs C hV)]
  apply Finset.sum_le_sum
  intro ab hab
  have habdata := Finset.mem_filter.mp hab
  have habmem := Finset.mem_product.mp habdata.1
  exact mobiusCoincidence_le_matrixIncidence C hV habmem.1 habmem.2

omit [Field F] in
/-- There are at most `|V|` diagonal ordered pairs. -/
theorem diagonalParameterPairs_card_le (V : Finset F) :
    (diagonalParameterPairs V).card ≤ V.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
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

/-- The diagonal coincidence contribution is at most `|V|²`. -/
theorem diagonalCoincidenceSum_le_card_sq
    (V : Finset F) (C : MobiusCoefficients F) :
    (∑ ab ∈ diagonalParameterPairs V,
        coincidenceCount V (mobiusGood V C) ab.1 ab.2) ≤ V.card ^ 2 := by
  calc
    (∑ ab ∈ diagonalParameterPairs V,
        coincidenceCount V (mobiusGood V C) ab.1 ab.2) ≤
        ∑ _ab ∈ diagonalParameterPairs V, V.card := by
          exact Finset.sum_le_sum fun _ab _hab ↦ Finset.card_filter_le _ _
    _ = (diagonalParameterPairs V).card * V.card := by simp
    _ ≤ V.card * V.card :=
      Nat.mul_le_mul_right V.card (diagonalParameterPairs_card_le V)
    _ = V.card ^ 2 := by ring

/-- Split the full second moment into diagonal and off-diagonal pairs, then
apply the two preceding bounds. -/
theorem sum_mobiusCoincidence_le_card_sq_add_incidence
    (C : MobiusCoefficients F) {V : Finset F}
    (hV : ∀ z ∈ V, z ≠ 0) :
    (∑ a ∈ V, ∑ b ∈ V, coincidenceCount V (mobiusGood V C) a b) ≤
      V.card ^ 2 + matrixSetIncidence V (HSet V C) := by
  let f : F × F → ℕ := fun ab ↦
    coincidenceCount V (mobiusGood V C) ab.1 ab.2
  have hsplit :
      (∑ ab ∈ V ×ˢ V, f ab) =
        (∑ ab ∈ offDiagonalParameterPairs V, f ab) +
          ∑ ab ∈ diagonalParameterPairs V, f ab := by
    simpa only [offDiagonalParameterPairs, diagonalParameterPairs, not_ne_iff]
      using (Finset.sum_filter_add_sum_filter_not
        (s := V ×ˢ V) (p := fun ab : F × F ↦ ab.1 ≠ ab.2) f).symm
  change (∑ a ∈ V, ∑ b ∈ V, f (a, b)) ≤
    V.card ^ 2 + matrixSetIncidence V (HSet V C)
  rw [← Finset.sum_product]
  rw [show (∑ ab ∈ V ×ˢ V, coincidenceCount V (mobiusGood V C) ab.1 ab.2) =
      (∑ ab ∈ offDiagonalParameterPairs V,
          coincidenceCount V (mobiusGood V C) ab.1 ab.2) +
        ∑ ab ∈ diagonalParameterPairs V,
          coincidenceCount V (mobiusGood V C) ab.1 ab.2 by simpa [f] using hsplit]
  have hoff := offDiagonalCoincidenceSum_le_matrixSetIncidence C hV
  have hdiag := diagonalCoincidenceSum_le_card_sq V C
  exact (Nat.add_le_add hoff hdiag).trans_eq (Nat.add_comm _ _)

/-- The complete internal Cauchy--Schwarz/incidence reduction for the Möbius
branch:

`transitionCount² ≤ |V| * (|V|² + incidence(V, 𝒮_V))`.
-/
theorem mobiusTransitionCount_sq_le_card_mul_card_sq_add_incidence
    (C : MobiusCoefficients F) {V : Finset F}
    (hV : ∀ z ∈ V, z ≠ 0) :
    internalTransitionCount V V (mobiusGood V C) ^ 2 ≤
      V.card * (V.card ^ 2 + matrixSetIncidence V (HSet V C)) := by
  exact (internalTransitionCount_sq_le_card_mul_sum_coincidence
    V V (mobiusGood V C)).trans
      (Nat.mul_le_mul_left V.card
        (sum_mobiusCoincidence_le_card_sq_add_incidence C hV))

end MerelyTrue.FiniteFieldValueSets
