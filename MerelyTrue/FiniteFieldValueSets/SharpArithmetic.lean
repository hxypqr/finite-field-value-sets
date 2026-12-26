import Mathlib

/-! # Exponent arithmetic for the sharp transition estimate

Use one layer at each integer multiplicity and apply Jensen's inequality.
This keeps the loss in multiplicity to exactly one power after cubing.
-/

namespace MerelyTrue.FiniteFieldValueSets.Sharp
open Finset

lemma layer_concavity (u : ℕ) (hu : 0 < u) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ range u, (w i)^((2:ℝ)/3))^3 ≤ (u : ℝ) * (∑ i ∈ range u, w i)^2 := by
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hj := (Real.concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).le_map_sum
    (t := range u) (w := fun _ => (u : ℝ)⁻¹) (p := w) (fun _ _ => by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul, mul_inv_cancel₀ hu'.ne'])
    (fun i _ => hw i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  have hnn : 0 ≤ (u : ℝ)⁻¹ * ∑ i ∈ range u, w i :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => hw i)
  have h := pow_le_pow_left₀
    (mul_nonneg (inv_nonneg.mpr hu'.le) (sum_nonneg fun i _ =>
      Real.rpow_nonneg (hw i) ((2:ℝ)/3))) hj 3
  rw [← Real.rpow_mul_natCast hnn, show (2:ℝ)/3 * ((3:ℕ):ℝ) = 2 by norm_num,
    Real.rpow_two] at h
  field_simp at h
  linarith only [h]

lemma power_estimate {m p u L S : ℝ} (hm : 1 ≤ m) (hp : 0 < p)
    (hu : 1 ≤ u) (hu' : u ≤ m) (hL : 0 ≤ L) (hLp : L ≤ p)
    (hS : S^3 ≤ u*m^8)
    (hbound : L^2 ≤ m * (3*S + u*m^2 + m^2 + m^4/p + m^2)) :
    L^6 ≤ 343 * u * m^11 := by
  have hm0 : 0 < m := by linarith
  have hu0 : 0 < u := by linarith
  by_cases hmp : m^4 ≤ p^3
  · let H := max S (max (u*m^2) (m^4/p))
    have hH : H^3 ≤ u*m^8 := by
      have hU : (u*m^2)^3 ≤ u*m^8 := by
        calc
          _ = u * m^6 * u^2 := by ring
          _ ≤ u * m^6 * m^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hu0.le hu' 2) (by positivity)
          _ = _ := by ring
      have hP : (m^4/p)^3 ≤ u*m^8 := by
        rw [div_pow, div_le_iff₀ (by positivity : 0 < p^3)]
        calc
          _ = m^8 * m^4 := by ring
          _ ≤ m^8 * p^3 := mul_le_mul_of_nonneg_left hmp (by positivity)
          _ ≤ _ := by
            simpa only [mul_assoc] using le_mul_of_one_le_left (by positivity : 0 ≤ m^8 * p^3) hu
      unfold H
      rcases max_choice S (max (u*m^2) (m^4/p)) with hh|hh
      · rw [hh]; exact hS
      rw [hh]
      rcases max_choice (u*m^2) (m^4/p) with ht|ht
      · rw [ht]; exact hU
      · rw [ht]; exact hP
    have h₁ : S ≤ H := le_max_left _ _
    have h₂ : u*m^2 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
    have h₃ : m^4/p ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
    have h₄ : m^2 ≤ H := (le_mul_of_one_le_left (sq_nonneg m) hu).trans h₂
    have h : L^2 ≤ m * (7*H) := hbound.trans (mul_le_mul_of_nonneg_left
      (by linarith only [h₁,h₂,h₃,h₄]) hm0.le)
    calc
      _ = (L^2)^3 := by ring
      _ ≤ (m*(7*H))^3 := pow_le_pow_left₀ (sq_nonneg _) h _
      _ = 343 * m^3 * H^3 := by ring
      _ ≤ 343 * m^3 * (u*m^8) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ p^6 := pow_le_pow_left₀ hL hLp _
      _ = (p^3)^2 := by ring
      _ ≤ (m^4)^2 := pow_le_pow_left₀ (by positivity) (le_of_not_ge hmp) _
      _ = m^8 := by ring
      _ ≤ m^11 := pow_le_pow_right₀ hm (by decide : 8 ≤ 11)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)

end MerelyTrue.FiniteFieldValueSets.Sharp
