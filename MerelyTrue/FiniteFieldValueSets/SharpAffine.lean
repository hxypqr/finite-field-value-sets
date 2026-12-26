import MerelyTrue.FiniteFieldValueSets.SharpLayers

/-! # Sharp reciprocal-affine transition bound (Proposition 3.5) -/

namespace MerelyTrue.FiniteFieldValueSets
open MerelyTrue.FactorialResidues Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {P : Type*} [DecidableEq P]
    {A : Finset (ZMod p)} {params : Finset P}
    {family : P → ReciprocalAffineParam (ZMod p)}

omit [DecidableEq P] in
private lemma sharp_total_weight (hparams : params.card ≤ A.card) :
    (∑ l ∈ affineNonidentityQuotientLines params family,
      (affineRepresentationFiber params family l).card) ≤ A.card^2 := by
  let q : P × P → AffineLineData (ZMod p) := fun z =>
    reciprocalAffineQuotientLine (family z.1) (family z.2)
  calc
    _ ≤ ∑ l ∈ affineQuotientLines params family,
          (affineRepresentationFiber params family l).card :=
      sum_le_sum_of_subset (erase_subset _ _)
    _ = (params ×ˢ params).card := by
      have h := sum_fiberwise_of_maps_to (s := params ×ˢ params)
        (t := affineQuotientLines params family) (g := q)
        (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) (fun _ => (1:ℕ))
      simpa only [sum_const, smul_eq_mul, mul_one, affineRepresentationFiber, q] using h
    _ ≤ _ := by
      rw [card_product, pow_two]
      exact Nat.mul_le_mul hparams hparams

/-- All weights are genuine quotient multiplicities. The explicit bound is
the cleared-power form of m ≥ 343^(-1/11) L^(6/11) μ^(-1/11). -/
theorem affine_cleared_six_elevenths (hST : SharpIncidence p)
    {μ : ℕ} (hfamily : Set.InjOn family (params : Set P))
    (hparams : params.card ≤ A.card) (hμ : 1 ≤ μ)
    (hfiber : ∀ l : AffineLineData (ZMod p), l ≠ identityLine →
      (affineRepresentationFiber params family l).card ≤ μ) :
    (min (affineTransitionCount A params family) p)^6 ≤ 343 * μ * A.card^11 := by
  by_cases hm : μ ≤ A.card
  case neg =>
    have hT : affineTransitionCount A params family ≤ A.card^2 := by
      refine (card_filter_le (A ×ˢ params) _).trans ?_
      rw [card_product, pow_two]
      exact Nat.mul_le_mul_left _ hparams
    calc
      _ ≤ (A.card^2)^6 := Nat.pow_le_pow_left ((min_le_left _ _).trans hT) _
      _ = A.card * A.card^11 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  by_cases he : params = ∅
  · subst params
    simp [affineTransitionCount, internalTransitionCount, internalTransitionPairs]
  let D := affineNonidentityQuotientLines params family
  let r := fun l => (affineRepresentationFiber params family l).card
  obtain ⟨S,hS,hw⟩ := Sharp.weighted hST A D r μ hμ
    (fun l hl => hfiber l (mem_erase.mp hl).1)
    (sharp_total_weight (family := family) hparams)
  let L := min (affineTransitionCount A params family) p
  let m := (A.card : ℝ)
  have hsq : (L:ℝ)^2 ≤ m*(affineWeightedLineIncidence A params family : ℝ) := by
    unfold m
    exact_mod_cast (Nat.pow_le_pow_left (min_le_left _ p) 2).trans
      (affineTransitionCount_sq_le_card_mul_weightedLineIncidence A params family)
  have hW : (affineWeightedLineIncidence A params family : ℝ) ≤
      3*S + (μ:ℝ)*m^2 + m^2 + m^4/p + m^2 := by
    have hmem := identityLine_mem_affineQuotientLines (family := family)
      (nonempty_iff_ne_empty.mpr he)
    rw [affineWeightedLineIncidence_eq_sum_representationFibers, ← sum_erase_add _ _ hmem,
      affineIdentityRepresentationFiber_card hfamily, affineLineIncidence_identity,
      Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_mul]
    refine add_le_add hw ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by unfold m; exact_mod_cast hparams) (by positivity)
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := Sharp.power_estimate (m := m) (L := (L:ℝ)) (p := (p:ℝ)) (u := (μ:ℝ))
    (by unfold m; exact_mod_cast hμ.trans hm) hp (by exact_mod_cast hμ)
    (by unfold m; exact_mod_cast hm) (by positivity)
    (by exact_mod_cast min_le_right _ _) hS (hsq.trans
      (mul_le_mul_of_nonneg_left hW (by unfold m; positivity)))
  unfold m L at h
  exact_mod_cast h

end MerelyTrue.FiniteFieldValueSets
