import MerelyTrue.FactorialResidues.IncidenceAggregation
import MerelyTrue.FiniteFieldValueSets.SharpGraph

/-! Factorial transition graphs. No multiplicity or incidence assumptions. -/
namespace MerelyTrue.FactorialResidues
open MerelyTrue.FiniteFieldValueSets Finset
open Classical
noncomputable section

variable {F : Type} [Field F] [DecidableEq F]

lemma card_nonidentity_le (A : Finset F) :
    (nonidentityTransitionLines A).card ≤ A.card ^ 2 := by
  refine (card_le_card (erase_subset _ _)).trans ?_
  unfold transitionLines
  exact card_image_le.trans (by rw [card_product, sq])

theorem factorial_graph_count (A : Finset F) :
    distinctLineIncidence A =
      (((A ×ˢ A) ×ˢ (nonidentityTransitionLines A).image sharpGraph).filter
        (fun z => z.1 ∈ z.2)).card := by
  rw [sharpGraph_count]
  rfl

lemma aggregate_cubed {m d i : ℕ} (hm : 1 ≤ m) (hd : d ≤ m^2)
    (hi : (i : ℝ) ≤ 3 * (((m : ℝ)^2 * (d : ℝ)) ^ ((2 : ℝ) / 3)) + (m : ℝ)^2 + d) :
    (m^2 + 2*i)^3 ≤ 11^3*m^8 := by
  have hd' : (d : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast hd
  let R := ((m : ℝ)^2 * (d : ℝ)) ^ ((2 : ℝ) / 3)
  have hR : R^3 ≤ (m : ℝ)^8 := by
    unfold R
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    calc
      _ ≤ ((m : ℝ)^2 * (m : ℝ)^2)^2 := by gcongr
      _ = _ := by ring
  let H := max R ((m : ℝ)^2)
  have hH : H^3 ≤ (m : ℝ)^8 := by
    rcases max_choice R ((m : ℝ)^2) with e | e <;> unfold H <;> rw [e]
    · exact hR
    · rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hm) (by decide)
  have hi' : (i : ℝ) ≤ 3 * R + (m : ℝ)^2 + d := hi
  have hx : ((m : ℝ)^2 + 2*i)^3 ≤ 11^3*(m : ℝ)^8 := calc
    _ ≤ (11 * H)^3 := by
      apply pow_le_pow_left₀ (by positivity)
      have h₁ : R ≤ H := le_max_left _ _
      have h₂ : (m : ℝ)^2 ≤ H := le_max_right _ _
      linarith
    _ ≤ _ := by rw [mul_pow]; gcongr
  exact_mod_cast hx

end
end MerelyTrue.FactorialResidues
