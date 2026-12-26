import MerelyTrue.FiniteFieldValueSets.SharpGraph
import MerelyTrue.FiniteFieldValueSets.SharpArithmetic

/-! # Multiplicity layers for the nonidentity quotient lines -/

namespace MerelyTrue.FiniteFieldValueSets.Sharp
open MerelyTrue.FactorialResidues Finset
open scoped Classical

lemma split_layers {X : Type*} (D : Finset X) (r : X → ℕ) (u : ℕ)
    (hr : ∀ x ∈ D, r x ≤ u) (f : X → ℝ) :
    (∑ x ∈ D, (r x : ℝ)*f x) =
      ∑ i ∈ range u, ∑ x ∈ D.filter (fun x => i < r x), f x := by
  simp only [sum_filter]
  rw [sum_comm (s := range u)]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : (range u).filter (fun i => i < r x) = range (r x) := by
    ext i
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le (hr x hx)
  rw [h, card_range]

theorem weighted {p : ℕ} [Fact p.Prime] (hST : SharpIncidence p)
    (A : Finset (ZMod p)) (D : Finset (AffineLineData (ZMod p)))
    (r : AffineLineData (ZMod p) → ℕ) (u : ℕ) (hu : 1 ≤ u)
    (hr : ∀ x ∈ D, r x ≤ u) (ht : ∑ x ∈ D, r x ≤ A.card^2) :
    ∃ S : ℝ, S^3 ≤ (u:ℝ) * (A.card:ℝ)^8 ∧
      (∑ x ∈ D, (r x:ℝ) * (affineLineIncidence A x:ℝ)) ≤
      3*S + (u:ℝ)*(A.card:ℝ)^2 + (A.card:ℝ)^2 + (A.card:ℝ)^4 / p := by
  let L := fun i => D.filter (fun x => i < r x)
  let m := (A.card : ℝ)
  let N := fun i => ((L i).card : ℝ)
  have hN : ∑ i ∈ range u, N i ≤ m^2 := by
    have h := split_layers D r u hr (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    change ∑ i ∈ range u, ((D.filter (fun x => i < r x)).card : ℝ) ≤ m^2
    rw [← h]
    unfold m
    exact_mod_cast ht
  let w := fun i => m^2 * N i
  have hw : ∀ i, 0 ≤ w i := by intro i; unfold w N; positivity
  refine ⟨∑ i ∈ range u, (w i)^((2:ℝ)/3), ?_, ?_⟩
  · have h₁ : ∑ i ∈ range u, w i ≤ m^4 := by
      unfold w
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hN (sq_nonneg m)).trans_eq (by ring)
    refine (layer_concavity u hu w hw).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) h₁ 2).trans_eq
      (by unfold m; ring)
  · rw [split_layers D r u hr]
    refine le_trans (sum_le_sum (s := range u) (fun i _ => sharpGraph_bound hST A (L i))) ?_
    change (∑ i ∈ range u, (3 * (w i)^((2:ℝ)/3) + m^2 + N i + m^2 * N i / p)) ≤
      3 * (∑ i ∈ range u, (w i)^((2:ℝ)/3)) + u*m^2 + m^2 + m^4 / p
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, ← sum_div]
    refine add_le_add (add_le_add le_rfl hN) (div_le_div_of_nonneg_right ?_ (by positivity))
    try rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hN (sq_nonneg m)).trans_eq (by ring)

end MerelyTrue.FiniteFieldValueSets.Sharp
