import MerelyTrue.FiniteFieldValueSets.MobiusAlgebra
import MerelyTrue.FiniteFieldValueSets.ProjectiveEvaluation
import MerelyTrue.FiniteFieldValueSets.SubgroupEscape
import MerelyTrue.FiniteFieldValueSets.MobiusCounting

/-!
# Subgroup escape for the concrete Möbius quotient family

This module connects the internally proved quadratic evaluation bound for
`H_{a,b}` to the generic Borel/torus/exceptional counting theorem in
`SubgroupEscape`.

The only representation-level interface left explicit is
`QuotientActionCompatibility`: it says that a faithful realization of our
determinant-one matrices in the ambient group acts as the standard projective
matrix.  The identity of that standard action with the quotient
`T_b ∘ T_a⁻¹`, the quadratic fiber count, and all subgroup-coset counting
are proved internally; the remaining interface is a precise theorem
hypothesis, not a project axiom.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {F : Type*} [Field F] [DecidableEq F]

/-- Standard action of a `2 × 2` matrix on affine-plus-infinity coordinates.
Poles are sent to `infinity`, and the image of `infinity` distinguishes the
upper-triangular case `m21 = 0` explicitly. -/
def matrixProjectiveAction (M : MobiusMatrix F) :
    ProjectivePoint F → ProjectivePoint F
  | .finite x =>
      if M.m21 * x + M.m22 = 0 then .infinity
      else .finite (M.act x)
  | .infinity =>
      if M.m21 = 0 then .infinity
      else .finite (M.m11 / M.m21)

/-- A nonzero scalar multiple represents the same projective map. -/
theorem matrixProjectiveAction_scale
    (M : MobiusMatrix F) {c : F} (hc : c ≠ 0) :
    matrixProjectiveAction (MobiusMatrix.scale c M) =
      matrixProjectiveAction M := by
  funext xi
  cases xi with
  | finite x =>
      have hden :
          (MobiusMatrix.scale c M).m21 * x +
              (MobiusMatrix.scale c M).m22 =
            c * (M.m21 * x + M.m22) := by
        simp only [MobiusMatrix.scale]
        ring
      by_cases hzero : M.m21 * x + M.m22 = 0
      · have hscaled :
            (MobiusMatrix.scale c M).m21 * x +
                (MobiusMatrix.scale c M).m22 = 0 := by
          rw [hden, hzero, mul_zero]
        simp [matrixProjectiveAction, hzero, hscaled]
      · have hscaled :
            (MobiusMatrix.scale c M).m21 * x +
                (MobiusMatrix.scale c M).m22 ≠ 0 := by
          rw [hden]
          exact mul_ne_zero hc hzero
        simp only [matrixProjectiveAction, hzero, hscaled, if_false,
          ProjectivePoint.finite.injEq, MobiusMatrix.act]
        rw [hden]
        simp only [MobiusMatrix.scale]
        field_simp [hc, hzero]
  | infinity =>
      by_cases hzero : M.m21 = 0
      · simp [matrixProjectiveAction, MobiusMatrix.scale, hzero]
      · have hscaled : c * M.m21 ≠ 0 := mul_ne_zero hc hzero
        simp only [matrixProjectiveAction, MobiusMatrix.scale, hzero, hscaled,
          if_false, ProjectivePoint.finite.injEq]
        field_simp [hc, hzero]

/-- The adjugate-over-determinant formula has reciprocal determinant.  This
also holds when the determinant is zero because field division is total. -/
theorem det_inverse (M : MobiusMatrix F) :
    (MobiusMatrix.inverse M).det = 1 / M.det := by
  by_cases hdet : M.det = 0
  · have hentries :
        M.m11 * M.m22 - M.m12 * M.m21 = 0 := by
      simpa [MobiusMatrix.det] using hdet
    simp only [MobiusMatrix.det, MobiusMatrix.inverse]
    rw [hentries]
    simp
  · have hentries :
        M.m11 * M.m22 - M.m12 * M.m21 ≠ 0 := by
      simpa [MobiusMatrix.det] using hdet
    simp only [MobiusMatrix.det, MobiusMatrix.inverse]
    field_simp [hentries]

theorem det_inverse_ne_zero (M : MobiusMatrix F) (hdet : M.det ≠ 0) :
    (MobiusMatrix.inverse M).det ≠ 0 := by
  rw [det_inverse]
  exact div_ne_zero one_ne_zero hdet

omit [DecidableEq F] in
/-- An invertible matrix cannot send the affine homogeneous vector `(x,1)`
to the zero vector. -/
theorem matrix_numerator_ne_zero_of_denominator_eq_zero
    (N : MobiusMatrix F) (hdet : N.det ≠ 0) (x : F)
    (hden : N.m21 * x + N.m22 = 0) :
    N.m11 * x + N.m12 ≠ 0 := by
  intro hnum
  apply hdet
  calc
    N.det =
        N.m11 * (N.m21 * x + N.m22) -
          N.m21 * (N.m11 * x + N.m12) := by
      simp only [MobiusMatrix.det]
      ring
    _ = 0 := by rw [hden, hnum]; ring

omit [DecidableEq F] in
/-- If an invertible matrix has lower-left entry zero, its upper-left entry
is nonzero.  This is the infinity-coordinate counterpart of the preceding
lemma. -/
theorem matrix_m11_ne_zero_of_m21_eq_zero
    (N : MobiusMatrix F) (hdet : N.det ≠ 0) (h21 : N.m21 = 0) :
    N.m11 ≠ 0 := by
  intro h11
  apply hdet
  simp [MobiusMatrix.det, h21, h11]

/-- Projective matrix action respects multiplication when the right matrix is
invertible.  Invertibility is needed exactly to rule out a zero homogeneous
vector in the pole and infinity branches. -/
theorem matrixProjectiveAction_mul_apply
    (M N : MobiusMatrix F) (hN : N.det ≠ 0)
    (xi : ProjectivePoint F) :
    matrixProjectiveAction (MobiusMatrix.mul M N) xi =
      matrixProjectiveAction M (matrixProjectiveAction N xi) := by
  cases xi with
  | finite x =>
      have hnum :
          (MobiusMatrix.mul M N).m11 * x +
              (MobiusMatrix.mul M N).m12 =
            M.m11 * (N.m11 * x + N.m12) +
              M.m12 * (N.m21 * x + N.m22) := by
        simp only [MobiusMatrix.mul]
        ring
      have hden :
          (MobiusMatrix.mul M N).m21 * x +
              (MobiusMatrix.mul M N).m22 =
            M.m21 * (N.m11 * x + N.m12) +
              M.m22 * (N.m21 * x + N.m22) := by
        simp only [MobiusMatrix.mul]
        ring
      by_cases hNden : N.m21 * x + N.m22 = 0
      · have hNnum : N.m11 * x + N.m12 ≠ 0 :=
          matrix_numerator_ne_zero_of_denominator_eq_zero N hN x hNden
        by_cases hM21 : M.m21 = 0
        · have hprodDen :
              (MobiusMatrix.mul M N).m21 * x +
                  (MobiusMatrix.mul M N).m22 = 0 := by
            rw [hden, hNden, hM21]
            ring
          simp [matrixProjectiveAction, hNden, hM21, hprodDen]
        · have hprodDen :
              (MobiusMatrix.mul M N).m21 * x +
                  (MobiusMatrix.mul M N).m22 ≠ 0 := by
            rw [hden, hNden]
            simp only [mul_zero, add_zero]
            exact mul_ne_zero hM21 hNnum
          simp only [matrixProjectiveAction, hNden, hM21, hprodDen,
            if_pos, if_false, ProjectivePoint.finite.injEq,
            MobiusMatrix.act]
          rw [hnum, hden, hNden]
          simp only [mul_zero, add_zero]
          field_simp [hM21, hNnum]
      · have hMden_formula :
            M.m21 * N.act x + M.m22 =
              (M.m21 * (N.m11 * x + N.m12) +
                  M.m22 * (N.m21 * x + N.m22)) /
                (N.m21 * x + N.m22) := by
          simp only [MobiusMatrix.act]
          apply (eq_div_iff hNden).2
          calc
            (M.m21 *
                    ((N.m11 * x + N.m12) / (N.m21 * x + N.m22)) +
                  M.m22) *
                (N.m21 * x + N.m22) =
                M.m21 *
                    (((N.m11 * x + N.m12) / (N.m21 * x + N.m22)) *
                      (N.m21 * x + N.m22)) +
                  M.m22 * (N.m21 * x + N.m22) := by ring
            _ = M.m21 * (N.m11 * x + N.m12) +
                  M.m22 * (N.m21 * x + N.m22) := by
              rw [div_mul_cancel₀ _ hNden]
        have hMnum_formula :
            M.m11 * N.act x + M.m12 =
              (M.m11 * (N.m11 * x + N.m12) +
                  M.m12 * (N.m21 * x + N.m22)) /
                (N.m21 * x + N.m22) := by
          simp only [MobiusMatrix.act]
          apply (eq_div_iff hNden).2
          calc
            (M.m11 *
                    ((N.m11 * x + N.m12) / (N.m21 * x + N.m22)) +
                  M.m12) *
                (N.m21 * x + N.m22) =
                M.m11 *
                    (((N.m11 * x + N.m12) / (N.m21 * x + N.m22)) *
                      (N.m21 * x + N.m22)) +
                  M.m12 * (N.m21 * x + N.m22) := by ring
            _ = M.m11 * (N.m11 * x + N.m12) +
                  M.m12 * (N.m21 * x + N.m22) := by
              rw [div_mul_cancel₀ _ hNden]
        by_cases hcombined :
            M.m21 * (N.m11 * x + N.m12) +
                M.m22 * (N.m21 * x + N.m22) = 0
        · have hprodDen :
              (MobiusMatrix.mul M N).m21 * x +
                  (MobiusMatrix.mul M N).m22 = 0 := by
            rw [hden]
            exact hcombined
          have hMden : M.m21 * N.act x + M.m22 = 0 := by
            rw [hMden_formula, hcombined]
            simp
          simp [matrixProjectiveAction, hNden, hprodDen, hMden]
        · have hprodDen :
              (MobiusMatrix.mul M N).m21 * x +
                  (MobiusMatrix.mul M N).m22 ≠ 0 := by
            rw [hden]
            exact hcombined
          have hMden : M.m21 * N.act x + M.m22 ≠ 0 := by
            rw [hMden_formula]
            exact div_ne_zero hcombined hNden
          simp only [matrixProjectiveAction, hNden, hprodDen, hMden,
            if_false, ProjectivePoint.finite.injEq]
          have hprodAct :
              (MobiusMatrix.mul M N).act x =
                (M.m11 * (N.m11 * x + N.m12) +
                    M.m12 * (N.m21 * x + N.m22)) /
                  (M.m21 * (N.m11 * x + N.m12) +
                    M.m22 * (N.m21 * x + N.m22)) := by
            change
              ((MobiusMatrix.mul M N).m11 * x +
                  (MobiusMatrix.mul M N).m12) /
                ((MobiusMatrix.mul M N).m21 * x +
                  (MobiusMatrix.mul M N).m22) = _
            rw [hnum, hden]
          have hMact :
              M.act (N.act x) =
                ((M.m11 * (N.m11 * x + N.m12) +
                    M.m12 * (N.m21 * x + N.m22)) /
                  (N.m21 * x + N.m22)) /
                ((M.m21 * (N.m11 * x + N.m12) +
                    M.m22 * (N.m21 * x + N.m22)) /
                  (N.m21 * x + N.m22)) := by
            change
              (M.m11 * N.act x + M.m12) /
                (M.m21 * N.act x + M.m22) = _
            rw [hMnum_formula, hMden_formula]
          rw [hprodAct, hMact]
          rw [div_div_div_cancel_right₀ hNden]
  | infinity =>
      by_cases hN21 : N.m21 = 0
      · have hN11 : N.m11 ≠ 0 :=
          matrix_m11_ne_zero_of_m21_eq_zero N hN hN21
        by_cases hM21 : M.m21 = 0
        · have hprod21 : (MobiusMatrix.mul M N).m21 = 0 := by
            simp [MobiusMatrix.mul, hN21, hM21]
          simp [matrixProjectiveAction, hN21, hM21, hprod21]
        · have hprod21 : (MobiusMatrix.mul M N).m21 ≠ 0 := by
            simp only [MobiusMatrix.mul, hN21, mul_zero, add_zero]
            exact mul_ne_zero hM21 hN11
          simp only [matrixProjectiveAction, hN21, hM21, hprod21,
            if_pos, if_false, ProjectivePoint.finite.injEq]
          simp only [MobiusMatrix.mul]
          rw [hN21]
          simp only [mul_zero, add_zero]
          field_simp [hM21, hN11]
      · have hMden_formula :
            M.m21 * (N.m11 / N.m21) + M.m22 =
              (M.m21 * N.m11 + M.m22 * N.m21) / N.m21 := by
          field_simp [hN21]
        by_cases hcombined :
            M.m21 * N.m11 + M.m22 * N.m21 = 0
        · have hprod21 : (MobiusMatrix.mul M N).m21 = 0 := by
            simpa only [MobiusMatrix.mul] using hcombined
          have hMden : M.m21 * (N.m11 / N.m21) + M.m22 = 0 := by
            rw [hMden_formula, hcombined]
            simp
          simp [matrixProjectiveAction, hN21, hprod21, hMden]
        · have hprod21 : (MobiusMatrix.mul M N).m21 ≠ 0 := by
            simpa only [MobiusMatrix.mul] using hcombined
          have hMden : M.m21 * (N.m11 / N.m21) + M.m22 ≠ 0 := by
            rw [hMden_formula]
            exact div_ne_zero hcombined hN21
          simp only [matrixProjectiveAction, hN21, hprod21, hMden,
            if_false, ProjectivePoint.finite.injEq, MobiusMatrix.act]
          simp only [MobiusMatrix.mul]
          field_simp [hN21, hcombined, hMden]

/-- The matrix `G_a` acts exactly as the previously defined transition
`projectiveTransition C a`, including its pole and infinity branches. -/
theorem matrixProjectiveAction_G
    (C : MobiusCoefficients F) (a : F) :
    matrixProjectiveAction (G C a) = projectiveTransition C a := by
  funext xi
  cases xi with
  | finite x =>
      have hden :
          C.delta * x + C.gamma * a = C.gamma * a + C.delta * x := by ring
      by_cases hzero : C.gamma * a + C.delta * x = 0
      · simp [matrixProjectiveAction, projectiveTransition, G, hden, hzero]
      · simp only [matrixProjectiveAction, projectiveTransition, G, hden, hzero,
          if_false, ProjectivePoint.finite.injEq]
        exact G_act C a x
  | infinity =>
      simp [matrixProjectiveAction, projectiveTransition, G, C.delta_ne_zero]

/-- Explicit projective inverse used in the quotient-action bridge.  The
adjugate-over-determinant matrix inverse and `matrixProjectiveAction` together
give complete pole/infinity semantics even though field division is total. -/
def projectiveTransitionInverse
    (C : MobiusCoefficients F) (a : F) :
    ProjectivePoint F → ProjectivePoint F :=
  matrixProjectiveAction (MobiusMatrix.inverse (G C a))

/-- The quotient matrix acts as `T_b ∘ T_a⁻¹` on the whole projective
line.  This is internal matrix algebra: scalar normalization does not change
projective action, matrix action respects multiplication, and `G_a` represents
`T_a`.  All pole and infinity branches are covered by
`matrixProjectiveAction_mul_apply`. -/
theorem matrixProjectiveAction_H
    (C : MobiusCoefficients F) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (xi : ProjectivePoint F) :
    matrixProjectiveAction (H C a b) xi =
      projectiveTransition C b (projectiveTransitionInverse C a xi) := by
  calc
    matrixProjectiveAction (H C a b) xi =
        matrixProjectiveAction (normalizedRelative C a b) xi := by
      rw [normalizedRelative_eq_H C ha hb]
    _ = matrixProjectiveAction
          (MobiusMatrix.mul (G C b) (MobiusMatrix.inverse (G C a))) xi := by
      simpa only [normalizedRelative] using congrFun
        (matrixProjectiveAction_scale
          (MobiusMatrix.mul (G C b) (MobiusMatrix.inverse (G C a)))
          (div_ne_zero ha hb)) xi
    _ = matrixProjectiveAction (G C b)
          (matrixProjectiveAction (MobiusMatrix.inverse (G C a)) xi) :=
      matrixProjectiveAction_mul_apply _ _
        (det_inverse_ne_zero _ (det_G_ne_zero C ha)) xi
    _ = projectiveTransition C b
          (projectiveTransitionInverse C a xi) := by
      rw [matrixProjectiveAction_G]
      rfl

variable {G₀ : Type*} [DecidableEq G₀]

/-- Exact interface between the explicit quotient matrices used by this
finite family and the ambient `SL₂`-type group used by Dickson's
classification.

Only the matrices in `HSet V C` must be represented faithfully.  This
restriction is essential when `F` is an extension field used to see the fixed
points of a nonsplit torus: the selected matrices still come from the base
field, but there cannot in general be a faithful map from *all* extension-field
matrices back to the base-field group.  The second clause records only
compatibility of the ambient action with the standard extension-field matrix
action for parameters lying in `V`; the quotient identity
`H_{a,b} = T_b T_a⁻¹` is proved internally in `matrixProjectiveAction_H`. -/
def QuotientActionCompatibility
    (C : MobiusCoefficients F) (V : Finset F)
    (realize : MobiusMatrix F → G₀)
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F) : Prop :=
  (∀ {M N : MobiusMatrix F},
      M ∈ HSet V C → N ∈ HSet V C → realize M = realize N → M = N) ∧
    ∀ (a b : F), a ∈ V → b ∈ V → a ≠ 0 → b ≠ 0 →
      ∀ xi : ProjectivePoint F,
      groupAction (realize (H C a b)) xi =
        matrixProjectiveAction (H C a b) xi

omit [DecidableEq G₀] in
/-- The action consequence of `QuotientActionCompatibility`, with the
intermediate standard matrix action eliminated. -/
theorem realized_H_action_eq_quotient
    (C : MobiusCoefficients F)
    (V : Finset F)
    (realize : MobiusMatrix F → G₀)
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F)
    (hcompat : QuotientActionCompatibility C V realize groupAction)
    {a b : F} (haV : a ∈ V) (hbV : b ∈ V)
    (ha : a ≠ 0) (hb : b ≠ 0) (xi : ProjectivePoint F) :
    groupAction (realize (H C a b)) xi =
      projectiveTransition C b (projectiveTransitionInverse C a xi) := by
  exact (hcompat.2 a b haV hbV ha hb xi).trans
    (matrixProjectiveAction_H C ha hb xi)

/-- The concrete `HSet`, faithfully realized in the ambient group.  Defining
it directly from parameter pairs makes the later evaluation-fiber injection
transparent. -/
def realizedHSet
    (C : MobiusCoefficients F) (V : Finset F)
    (realize : MobiusMatrix F → G₀) : Finset G₀ :=
  (offDiagonalParameterPairs V).image fun ab ↦
    realize (H C ab.1 ab.2)

/-- `realizedHSet` is precisely the image of the concrete matrix `HSet` from
`MobiusCounting`. -/
theorem realizedHSet_eq_image_HSet
    (C : MobiusCoefficients F) (V : Finset F)
    (realize : MobiusMatrix F → G₀) :
    realizedHSet C V realize = (HSet V C).image realize := by
  ext g
  simp [realizedHSet, HSet]

/-- Faithfulness on the selected quotient matrices preserves their exact
cardinality after realization in the ambient group. -/
theorem realizedHSet_card_eq_HSet_card
    (C : MobiusCoefficients F) (V : Finset F)
    (realize : MobiusMatrix F → G₀)
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F)
    (hcompat : QuotientActionCompatibility C V realize groupAction) :
    (realizedHSet C V realize).card = (HSet V C).card := by
  rw [realizedHSet_eq_image_HSet]
  exact Finset.card_image_iff.mpr fun M hM N hN hEq ↦
    hcompat.1 hM hN hEq

/-- Prescribed-point evaluation fibers in the concrete realized `HSet` have
cardinality at most `2|V|`.

The proof reduces the filtered image to ordered parameter pairs, applies the
quotient-action compatibility only to rewrite the action, and then invokes
`projectiveTransition_pair_fiber_card_le`. -/
theorem realizedHSet_evaluation_fiber_card_le
    (C : MobiusCoefficients F) (V : Finset F)
    (hV : ∀ x ∈ V, x ≠ 0)
    (realize : MobiusMatrix F → G₀)
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F)
    (hcompat : QuotientActionCompatibility C V realize groupAction)
    (xi eta : ProjectivePoint F) :
    ((realizedHSet C V realize).filter fun g ↦
        groupAction g xi = eta).card ≤ 2 * V.card := by
  let pairMap : F × F → G₀ := fun ab ↦ realize (H C ab.1 ab.2)
  let goodPairs : Finset (F × F) :=
    (offDiagonalParameterPairs V).filter fun ab ↦
      groupAction (pairMap ab) xi = eta
  have hfilterImage :
      (realizedHSet C V realize).filter (fun g ↦ groupAction g xi = eta) =
        goodPairs.image pairMap := by
    ext g
    constructor
    · intro hg
      have hgdata := Finset.mem_filter.mp hg
      obtain ⟨ab, hab, habg⟩ := Finset.mem_image.mp hgdata.1
      apply Finset.mem_image.mpr
      refine ⟨ab, ?_, habg⟩
      apply Finset.mem_filter.mpr
      constructor
      · exact hab
      · simpa [pairMap, habg] using hgdata.2
    · intro hg
      obtain ⟨ab, hab, habg⟩ := Finset.mem_image.mp hg
      have habdata := Finset.mem_filter.mp hab
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        exact ⟨ab, habdata.1, habg⟩
      · simpa [pairMap, habg] using habdata.2
  rw [hfilterImage]
  calc
    (goodPairs.image pairMap).card ≤ goodPairs.card := Finset.card_image_le
    _ ≤ ((V ×ˢ V).filter fun ab ↦
        projectiveTransition C ab.2
          (projectiveTransitionInverse C ab.1 xi) = eta).card := by
      apply Finset.card_le_card
      intro ab hab
      have habdata := Finset.mem_filter.mp hab
      have hoff := Finset.mem_filter.mp habdata.1
      have hmem := Finset.mem_product.mp hoff.1
      apply Finset.mem_filter.mpr
      constructor
      · exact hoff.1
      · have hrewrite := realized_H_action_eq_quotient C V realize groupAction
          hcompat hmem.1 hmem.2 (hV ab.1 hmem.1) (hV ab.2 hmem.2) xi
        exact hrewrite ▸ habdata.2
    _ ≤ 2 * V.card :=
      projectiveTransition_pair_fiber_card_le C V
        (fun a ↦ projectiveTransitionInverse C a xi) eta

/-- Relation form of the ambient group action, suitable for
`DicksonCosetClassificationInput`. -/
def realizedActs
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F)
    (g : G₀) (xi eta : ProjectivePoint F) : Prop :=
  groupAction g xi = eta

variable [Group G₀]

/-- Every proper-subgroup coset meets the realized concrete `HSet` in at most
`4|V| + 120` elements, conditional exactly on the external Dickson/perfectness
classification interface and the representation compatibility above.

The Borel, torus-normalizer and exceptional contributions are assembled by
the already verified theorem `subgroup_coset_intersection_card_le`. -/
theorem realizedHSet_proper_coset_card_le
    (C : MobiusCoefficients F) (V : Finset F)
    (hV : ∀ x ∈ V, x ≠ 0)
    (realize : MobiusMatrix F → G₀)
    (groupAction : G₀ → ProjectivePoint F → ProjectivePoint F)
    (hcompat : QuotientActionCompatibility C V realize groupAction)
    (hDickson : DicksonCosetClassificationInput
      (realizedActs groupAction) (realizedHSet C V realize))
    (K : Subgroup G₀) (hK : K ≠ ⊤) (g : G₀) :
    (subgroupCosetSlice (realizedHSet C V realize) g K).card ≤
      4 * V.card + 120 := by
  apply subgroup_coset_intersection_card_le
      (realizedActs groupAction) (realizedHSet C V realize) V.card
  · intro xi eta
    have hfiber :
        actionFiber (realizedActs groupAction) (realizedHSet C V realize) xi eta =
          (realizedHSet C V realize).filter (fun h ↦ groupAction h xi = eta) := by
      classical
      ext h
      simp [actionFiber, realizedActs]
    rw [hfiber]
    exact realizedHSet_evaluation_fiber_card_le
      C V hV realize groupAction hcompat xi eta
  · exact hDickson
  · exact hK

end MerelyTrue.FiniteFieldValueSets
