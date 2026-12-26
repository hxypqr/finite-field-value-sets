import MerelyTrue.FiniteFieldValueSets.Lewko
import MerelyTrue.FiniteFieldValueSets.SharpApplications

/-! # Theorems 1.2 and 3.1 with the incidence input discharged -/
namespace MerelyTrue.FiniteFieldValueSets
open MerelyTrue.FactorialResidues Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {P : Type*} [DecidableEq P]
    {A : Finset (ZMod p)} {params : Finset P}
    {family : P → ReciprocalAffineParam (ZMod p)}

theorem reciprocal_affine
    {μ : ℕ} (hfamily : Set.InjOn family (params : Set P))
    (hparams : params.card ≤ A.card) (hμ : 1 ≤ μ)
    (hfiber : ∀ l : AffineLineData (ZMod p), l ≠ identityLine →
      (affineRepresentationFiber params family l).card ≤ μ) :
    (min (affineTransitionCount A params family) p)^6 ≤ 343 * μ * A.card^11 ∧
    (min (affineTransitionCount A params family) p)^8 ≤ 343 * μ * A.card^15 := by
  have h := affine_cleared_six_elevenths (lewko p) hfamily hparams hμ hfiber
  refine ⟨h, ?_⟩
  have hT : affineTransitionCount A params family ≤ A.card^2 := by
    refine (card_filter_le (A ×ˢ params) _).trans ?_
    rw [card_product, pow_two]
    exact Nat.mul_le_mul_left _ hparams
  let L := min (affineTransitionCount A params family) p
  calc
    L^8 = L^6 * L^2 := by ring
    _ ≤ 343 * μ * A.card^11 * (A.card^2)^2 :=
      Nat.mul_le_mul h (Nat.pow_le_pow_left ((min_le_left _ _).trans hT) _)
    _ = _ := by ring

theorem theorem_1_2_i (r d : ℕ)
    (hr : 0 < r) (hd : 0 < d) (hp : 2*r + 2*d ≤ p) :
    p^6 ≤ (8*d)^6 * 686 * (pochValues p r d).card^11 :=
  sharp_pochhammer (lewko p) r d hr hd hp

theorem theorem_1_2_ii (g : ZMod p)
    (hg : g ≠ 0) (hL : 2 ≤ orderOf g) :
    (orderOf g)^6 ≤ 4^6 * 686 *
      ((range (orderOf g)).image (gaussianFactorial g)).card^11 :=
  sharp_gaussian_factorial (lewko p) g hg hL

theorem theorem_1_2_iii (p : ℕ) [Fact p.Prime] :
    p^6 ≤ 16^6 * 686 * ((range p).image (fun n => (numDerangements n : ZMod p))).card^11 :=
  sharp_derangements (lewko p)

theorem theorem_1_2_iv (p : ℕ) [Fact p.Prime] :
    p^6 ≤ 16^6 * 686 *
      ((range p).image (fun n => (orderedSubsetNumber n : ZMod p))).card^11 :=
  sharp_ordered_subsets (lewko p)

theorem factorial_lower_bound (p : ℕ) [Fact p.Prime] :
    (p : ℝ)^((6:ℝ)/11) ≤ (99:ℝ)^((3:ℝ)/11) *
      (((Ico 1 p).image (fun n => (n.factorial : ZMod p))).card : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast factorialResidues_six_elevenths p

end MerelyTrue.FiniteFieldValueSets
