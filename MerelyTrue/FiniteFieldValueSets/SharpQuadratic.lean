import MerelyTrue.FiniteFieldValueSets.SharpAffine
import MerelyTrue.FiniteFieldValueSets.AffineApplications

/-! # Quadratic reciprocal families with distinct input-parameter pairs -/

namespace MerelyTrue.FiniteFieldValueSets
open MerelyTrue.FactorialResidues Finset

variable {p : ℕ} [Fact p.Prime]

private def qFamily (a b c t : ZMod p) : ReciprocalAffineParam (ZMod p) where
  intercept := t
  coeff := if quadraticCoeff a b c t = 0 then 1 else quadraticCoeff a b c t
  coeff_ne_zero := by split <;> simp_all

/-- Use the intercept t itself as parameter. No injectivity in t alone is needed
for the sample, only the injectivity of the ordered pairs (x,t). -/
theorem sharp_quadratic_transitions (hST : SharpIncidence p)
    {ι : Type*} (I : Finset ι) (A : Finset (ZMod p)) (x t : ι → ZMod p)
    (a b c : ZMod p) (ha : a ≠ 0)
    (ht : (I.image t).card ≤ A.card)
    (hinj : Set.InjOn (fun i => (x i, t i)) (I : Set ι))
    (hstep : ∀ i ∈ I, x i ∈ A ∧ x i ≠ 0 ∧ quadraticCoeff a b c (t i) ≠ 0 ∧
      t i + quadraticCoeff a b c (t i) / x i ∈ A) :
    (min I.card p)^6 ≤ 686 * A.card^11 := by
  by_cases he : I = ∅
  · simp [he]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hA : 1 ≤ A.card := card_pos.mpr ⟨_, (hstep i hi).1⟩
  have hp := (Fact.out : p.Prime).two_le
  by_cases hsmall : p ≤ 2
  · have hs : (min I.card p)^6 ≤ 2^6 := Nat.pow_le_pow_left
      ((min_le_right _ p).trans hsmall) 6
    have hh := Nat.pow_le_pow_left hA 11
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h : ((2:ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using h
  let B := I.image t
  let F := qFamily a b c
  have hQ : ∀ z ∈ B, quadraticCoeff a b c z ≠ 0 := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (hstep j hj).2.2.1
  have hF : Set.InjOn F (B : Set (ZMod p)) := fun _ _ _ _ h =>
    congrArg ReciprocalAffineParam.intercept h
  have hb : ∀ l : AffineLineData (ZMod p), l ≠ identityLine →
      (affineRepresentationFiber B F l).card ≤ 2 := by
    intro l hl
    refine le_trans (card_le_card ?_) (quadraticRepresentationFiber_card_le_two ha htwo hQ hl)
    intro z hz
    obtain ⟨hzB,hzl⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hzB
    refine mem_filter.mpr ⟨hzB, ?_⟩
    simpa only [F, qFamily, reciprocalAffineQuotientLine, if_neg (hQ _ hx), if_neg (hQ _ hy),
      quadraticQuotientLine] using hzl
  have hn : I.card ≤ affineTransitionCount A B F := by
    unfold affineTransitionCount internalTransitionCount internalTransitionPairs
    refine card_le_card_of_injOn (fun j => (x j, t j)) ?_ hinj
    intro j hj
    obtain ⟨hx, hne, hq, hy⟩ := hstep j hj
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image_of_mem t hj⟩, hne, ?_⟩
    simpa only [F, qFamily, reciprocalAffine, if_neg hq] using hy
  exact (Nat.pow_le_pow_left (min_le_min_right p hn) 6).trans
    (affine_cleared_six_elevenths hST hF ht (by decide : 1 ≤ 2) hb)

/-- Cleared-power form of the quadratic corollary, for all valid transitions. -/
theorem sharp_quadratic (hST : SharpIncidence p) (A B : Finset (ZMod p))
    (hB : B ⊆ A) (F : ZMod p → ZMod p) (hF : Set.InjOn F (B : Set _))
    (a b c : ZMod p) (ha : a ≠ 0)
    (hQ : ∀ z ∈ B, quadraticCoeff a b c (F z) ≠ 0) :
    (min (((A ×ˢ B).filter (fun z => z.1 ≠ 0 ∧
      F z.2 + quadraticCoeff a b c (F z.2) / z.1 ∈ A)).card) p)^6 ≤ 686 * A.card^11 := by
  refine sharp_quadratic_transitions hST _ A Prod.fst (fun z => F z.2) a b c ha ?_ ?_ ?_
  · refine le_trans (card_le_card (t := B.image F) ?_) (card_image_le.trans (card_le_card hB))
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).2
  · intro x hx y hy h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (hF (mem_product.mp (mem_filter.mp hx).1).2
      (mem_product.mp (mem_filter.mp hy).1).2 h₂)
  · intro z hz
    obtain ⟨hzB,hn,hs⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hzB
    exact ⟨hx,hn,hQ _ hy,hs⟩

end MerelyTrue.FiniteFieldValueSets
