import MerelyTrue.FiniteFieldValueSets.WeightedMoment

/-!
The energy-sensitive form of Theorem 3.1. Two Cauchy–Schwarz steps and
the fourth moment avoid any loss from dyadic decomposition.
-/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets
open MerelyTrue.FactorialResidues Finset
open scoped Classical

private lemma weighted_holder {X : Type*} (D : Finset X) (r i : X → ℕ)
    (t m : ℕ) (ht : ∑ x ∈ D, r x ≤ t^2)
    (hm : ∑ x ∈ D, (i x)^4 ≤ 864 * m^5) :
    (∑ x ∈ D, (r x:ℝ)*(i x:ℝ)) ≤ 6*(m:ℝ)^((5:ℝ)/4)*t*
      ((∑ x ∈ D, (r x)^2:ℕ):ℝ)^((1:ℝ)/4) := by
  let E := ((∑ x ∈ D, (r x)^2:ℕ):ℝ)
  let Q := ∑ x ∈ D, (r x:ℝ)*(i x:ℝ)^2
  have hQ : 0 ≤ Q := sum_nonneg fun x _ => by positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have h₁ := sum_mul_sq_le_sq_mul_sq D (fun x => Real.sqrt (r x:ℝ))
    (fun x => Real.sqrt (r x:ℝ)*(i x:ℝ))
  simp only [← mul_assoc,← sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h₁
  have h₂ := sum_mul_sq_le_sq_mul_sq D (fun x => (r x:ℝ)) (fun x => (i x:ℝ)^2)
  simp only [← pow_mul,show 2*2=4 by rfl] at h₂
  have ht' : ∑ x ∈ D, (r x:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast ht
  have hm' : ∑ x ∈ D, (i x:ℝ)^4 ≤ 864 * (m:ℝ)^5 := by exact_mod_cast hm
  have he : (∑ x ∈ D, (r x:ℝ)^2) = E := by unfold E; push_cast; rfl
  rw [he] at h₂
  have h₃ : Q^2 ≤ E * (864*(m:ℝ)^5) :=
    h₂.trans (mul_le_mul_of_nonneg_left hm' hE)
  have h₄ : (∑ x ∈ D, (r x:ℝ)*(i x:ℝ))^2 ≤ (t:ℝ)^2 * Q :=
    h₁.trans (mul_le_mul_of_nonneg_right ht' hQ)
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  rw [show (∑ x ∈ D, (r x:ℝ)*(i x:ℝ))^4 =
    ((∑ x ∈ D, (r x:ℝ)*(i x:ℝ))^2)^2 by ring]
  apply (pow_le_pow_left₀ (by positivity) h₄ 2).trans
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  change _ ≤ (6*(m:ℝ)^((5:ℝ)/4)*t*E^((1:ℝ)/4))^4
  rw [mul_pow,mul_pow (6*_ : ℝ),mul_pow (6:ℝ),
    ← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast hE]
  norm_num
  linarith [show 0 ≤ (t:ℝ)^4 * E * (m:ℝ)^5 by positivity]

variable {p : ℕ} [Fact p.Prime] {P : Type*} [DecidableEq P]
    {A : Finset (ZMod p)} {params : Finset P}
    {family : P → ReciprocalAffineParam (ZMod p)}

/-- Sum of squares of the genuine nonidentity quotient multiplicities. -/
def affineEnergy (params : Finset P) (family : P → ReciprocalAffineParam (ZMod p)) : ℕ :=
  ∑ l ∈ affineNonidentityQuotientLines params family,
    (affineRepresentationFiber params family l).card^2

omit [DecidableEq P] in
private lemma pair_weight (params : Finset P) (family : P → ReciprocalAffineParam (ZMod p)) :
    (∑ l ∈ affineNonidentityQuotientLines params family,
      (affineRepresentationFiber params family l).card) ≤ params.card^2 := by
  let q : P × P → AffineLineData (ZMod p) := fun z =>
    reciprocalAffineQuotientLine (family z.1) (family z.2)
  apply le_trans (sum_le_sum_of_subset (erase_subset _ _))
  have h := sum_fiberwise_of_maps_to (s := params ×ˢ params)
    (t := affineQuotientLines params family) (g := q)
    (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,affineRepresentationFiber,q,card_product,← sq]
    using h.le

omit [DecidableEq P] in
theorem affineEnergy_le {μ : ℕ} (hfiber : ∀ l : AffineLineData (ZMod p), l ≠ identityLine →
    (affineRepresentationFiber params family l).card ≤ μ) :
    affineEnergy params family ≤ μ * params.card^2 := by
  apply le_trans _ (Nat.mul_le_mul_left μ (pair_weight params family))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  rw [sq]
  exact Nat.mul_le_mul_right _ (hfiber l (mem_erase.mp hl).1)

/-- A strengthened version of (weighted-affine), using all internal transitions
and the full range m⁴ ≤ p³. -/
theorem affine_weighted_full (hfamily : Set.InjOn family (params : Set P))
    (hparams : params.card ≤ A.card) (hcap : A.card^4 ≤ p^3) :
    (affineTransitionCount A params family : ℝ)^2 ≤
      (params.card:ℝ)*A.card^2 + 6*(A.card:ℝ)^((9:ℝ)/4)*params.card*
      (affineEnergy params family:ℝ)^((1:ℝ)/4) := by
  by_cases he : params = ∅
  · subst params
    simp [affineTransitionCount,internalTransitionCount,internalTransitionPairs]
  let D := affineNonidentityQuotientLines params family
  let r := fun l => (affineRepresentationFiber params family l).card
  have hD : D.card ≤ A.card^2 := by
    apply le_trans (card_le_card (erase_subset _ _))
    apply card_image_le.trans
    rw [card_product,← sq]
    exact Nat.pow_le_pow_left hparams _
  have hw := weighted_holder D r (affineLineIncidence A) params.card A.card
    (pair_weight params family) (Weighted.fourth_moment A D hcap hD)
  have hsq : (affineTransitionCount A params family : ℝ)^2 ≤
      (A.card:ℝ)*(affineWeightedLineIncidence A params family : ℝ) := by
    exact_mod_cast affineTransitionCount_sq_le_card_mul_weightedLineIncidence A params family
  have hmem := identityLine_mem_affineQuotientLines (family := family)
    (nonempty_iff_ne_empty.mpr he)
  rw [affineWeightedLineIncidence_eq_sum_representationFibers, ← sum_erase_add _ _ hmem,
    affineIdentityRepresentationFiber_card hfamily, affineLineIncidence_identity,
    Nat.cast_add,Nat.cast_sum] at hsq
  simp only [Nat.cast_mul] at hsq
  apply hsq.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hw _) (by positivity))
  rw [show (9:ℝ)/4 = 1+5/4 by norm_num,Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num),Real.rpow_one]
  unfold affineEnergy
  dsimp [D,r]
  exact le_of_eq (by ring)

theorem affine_weighted {M : ℕ} (hfamily : Set.InjOn family (params : Set P))
    (hparams : params.card ≤ A.card) (hM : M ≤ affineTransitionCount A params family)
    (hcap : A.card^3 ≤ p^2) :
    (min M p : ℕ)^2 ≤ (params.card:ℝ)*A.card^2 +
      6*(A.card:ℝ)^((9:ℝ)/4)*params.card*(affineEnergy params family:ℝ)^((1:ℝ)/4) := by
  have hA : A.card ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
  have hcap' : A.card^4 ≤ p^3 := by
    rw [pow_succ _ 3,pow_succ p 2]
    exact Nat.mul_le_mul hcap hA
  apply le_trans _ (affine_weighted_full hfamily hparams hcap')
  exact_mod_cast Nat.pow_le_pow_left ((min_le_left M p).trans hM) 2

end MerelyTrue.FiniteFieldValueSets
