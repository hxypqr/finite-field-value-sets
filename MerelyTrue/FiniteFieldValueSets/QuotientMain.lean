import MerelyTrue.FiniteFieldValueSets.QuotientApplications
import MerelyTrue.FiniteFieldValueSets.QuotientEdge

/-! The statements of Theorems 4.1 and 1.3 of arXiv:2609.05652v2.
The explicit estimate alone yields the existential saving η = 1/84,
so the alternative Bourgain argument is not needed for either statement. -/
noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset

/-- The complete transition theorem, with the explicit saving even for
the qualitative conclusion. The two constants can be made equal by
taking their minimum. -/
theorem theorem41 (ww : ∃ K : ℕ, WarrenWheeler K) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
      ∀ (p : ℕ) [Fact p.Prime] (V : Finset (ZMod p)) (C : MobiusCoefficients (ZMod p)),
        (∀ a ∈ V, a ≠ 0) →
        let L : ℝ := (min (count V C) p : ℕ)
        c * L^(1/2+η) ≤ (V.card : ℝ) ∧
        c * L^((43:ℝ)/84) ≤ (V.card : ℝ) ∧
        (V.card^2 ≤ p → c * L^((20:ℝ)/39) ≤ (V.card : ℝ)) := by
  obtain ⟨K,hK⟩ := ww
  have hp := powerLoss_pos K
  have hs := loss_pos K
  refine ⟨min (powerLoss K : ℝ)⁻¹ (loss K : ℝ)⁻¹,1/84,by positivity,by norm_num,?_⟩
  intro p inst V C hv
  dsimp only
  rw [show (1:ℝ)/2+1/84 = 43/84 by norm_num]
  have h := mobius_explicit hK V C hv
  have h' := (mul_le_mul_of_nonneg_right
    (min_le_left (powerLoss K : ℝ)⁻¹ (loss K : ℝ)⁻¹)
    (Real.rpow_nonneg (Nat.cast_nonneg (min (count V C) p)) ((43:ℝ)/84))).trans h
  refine ⟨h',h', fun hv' => ?_⟩
  refine le_trans ?_ (mobius_small hK V C hv hv')
  exact mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast min_le_left (count V C) p) (by norm_num)) (by positivity) (by positivity)

/-- Binomial, Catalan and central binomial value sets, with both exceptional rows.
The constant is independent of the prime and of the row index. -/
theorem theorem13 (ww : ∃ K : ℕ, WarrenWheeler K) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
      let ν := max (1/2+η) ((43:ℝ)/84)
      (∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 1 ≤ N → N ≤ p-3 →
        c * ((N:ℝ)+1)^ν ≤ ((binomialRowResidues p N).card : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p →
        (binomialRowResidues p (p-2)).card = (p-1)/2 ∧
        (binomialRowResidues p (p-1)).card = 2) ∧
      (binomialRowResidues 2 0 = {1} ∧ binomialRowResidues 2 1 = {1}) ∧
      (∀ (p : ℕ) [Fact p.Prime], Odd p →
        c * (p:ℝ)^ν ≤ ((sequenceValueSet (catalan p) ((p-1)/2)).card : ℝ) ∧
        c * (p:ℝ)^ν ≤ ((sequenceValueSet (central p) ((p-1)/2)).card : ℝ)) := by
  obtain ⟨K,hK⟩ := ww
  have hp := appLoss_pos K
  refine ⟨(appLoss K : ℝ)⁻¹,1/84,by positivity,by norm_num,?_⟩
  dsimp only
  rw [show max ((1:ℝ)/2+1/84) (43/84) = 43/84 by norm_num]
  refine ⟨?_,?_,⟨characteristicTwo_row_p_minus_two_eq,characteristicTwo_row_p_minus_one_eq⟩,?_⟩
  · intro p inst N h1 h2
    simpa using lower_bound hp (by decide : 0 < 84) (binomial_bound hK N h1 h2)
  · intro p inst ho
    have h3 := (Fact.out : Nat.Prime p).odd_iff.mp ho
    exact ⟨penultimate_row h3,last_row h3⟩
  · intro p inst _
    constructor
    · simpa using lower_bound hp (by decide : 0 < 84) (catalan_bound (p := p) hK)
    · simpa using lower_bound hp (by decide : 0 < 84) (central_bound (p := p) hK)

end MerelyTrue.FiniteFieldValueSets.Quotient
