import MerelyTrue.FiniteFieldValueSets.SharpGraph
import MerelyTrue.FiniteFieldValueSets.Lewko

/-!
Fourth moment of incidences on at most m² lines. Lewko's subcritical
theorem gives a cubic tail for rich lines, whose sum controls this moment.
-/

namespace MerelyTrue.FiniteFieldValueSets.Weighted
open MerelyTrue.FactorialResidues Finset
open scoped Classical

private lemma cubic {k n m : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n) (_hm : 0 ≤ m)
    (hkm : k ≤ m) (hnm : n ≤ m^2)
    (hi : k*n ≤ 3*(m^2*n)^((2:ℝ)/3)+m^2+n) :
    k^3 * n ≤ 216 * m^4 := by
  by_cases hsmall : k*n ≤ 4*m^2
  · calc
      _ = k^2 * (k*n) := by ring
      _ ≤ m^2 * (4*m^2) := mul_le_mul (pow_le_pow_left₀ hk hkm 2) hsmall
        (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ m^4 by positivity]
  have hn' : 0 < n := hn.lt_of_ne (by rintro rfl; simp at hsmall; nlinarith)
  have h₁ : k*n ≤ 6*(m^2*n)^((2:ℝ)/3) := by linarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
  rw [mul_pow (6:ℝ),← Real.rpow_mul_natCast (by positivity)] at h₂
  norm_num at h₂
  apply le_of_mul_le_mul_right _ (by positivity : 0 < n^2)
  linarith

variable {p : ℕ} [Fact p.Prime]

private lemma rich (A : Finset (ZMod p)) (L : Finset (AffineLineData (ZMod p)))
    (hcap : A.card^4 ≤ p^3) (hL : L.card ≤ A.card^2) (k : ℕ)
    (hk : k ≤ A.card) (hr : ∀ l ∈ L, k ≤ affineLineIncidence A l) :
    k^3 * L.card ≤ 216 * A.card^4 := by
  have hsize : (A ×ˢ A).card * (L.image sharpGraph).card ≤ p^3 := by
    rw [card_product,card_image_of_injective _ sharpGraph_injective,← sq]
    exact (Nat.mul_le_mul_left _ hL).trans (by rw [← pow_add]; exact hcap)
  have hi := IncidenceBounds.subcritical p (Fact.out : p.Prime).ne_zero
    (A ×ˢ A) (L.image sharpGraph) (fun l hl => by
      obtain ⟨g,_,rfl⟩ := mem_image.mp hl
      exact sharpGraph_dim g) hsize
  rw [sharpGraph_count,card_image_of_injective _ sharpGraph_injective,
    card_product,← sq,Nat.cast_pow] at hi
  have h : k*L.card ≤ ∑ l ∈ L, affineLineIncidence A l := by
    simpa only [sum_const,smul_eq_mul,Nat.mul_comm k] using
      sum_le_sum (s:=L) (f:=fun _ => k) hr
  have hu : (k:ℝ)*L.card ≤ ((∑ l ∈ L, affineLineIncidence A l : ℕ):ℝ) := by exact_mod_cast h
  exact_mod_cast cubic (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hk) (by exact_mod_cast hL) (hu.trans hi)

private lemma discrete_fourth (m i : ℕ) (hi : i ≤ m) :
    i^4 ≤ ∑ k ∈ range m, if k < i then 4*(k+1)^3 else 0 := by
  rw [← sum_filter,show (range m).filter (fun k => k < i) = range i by
    ext k; simp only [mem_filter,mem_range]; omega]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have h : (i+1)^4 ≤ i^4 + 4*(i+1)^3 := by
      ring_nf
      omega
    exact h.trans (Nat.add_le_add_right (ih (by omega)) _)

theorem fourth_moment (A : Finset (ZMod p)) (D : Finset (AffineLineData (ZMod p)))
    (hcap : A.card^4 ≤ p^3) (hD : D.card ≤ A.card^2) :
    (∑ l ∈ D, (affineLineIncidence A l)^4) ≤ 864 * A.card^5 := by
  apply le_trans (sum_le_sum (s:=D) (fun l _ =>
    discrete_fourth A.card (affineLineIncidence A l) (card_filter_le _ _)))
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ range A.card, 864 * A.card^4)
  · apply sum_le_sum
    intro k hk
    let L := D.filter (fun l => k < affineLineIncidence A l)
    have hL : L.card ≤ A.card^2 := (card_filter_le _ _).trans hD
    have h := rich A L hcap hL (k+1) (mem_range.mp hk)
      (fun l hl => (mem_filter.mp hl).2)
    rw [← sum_filter,sum_const,smul_eq_mul]
    change L.card * (4*(k+1)^3) ≤ _
    linarith
  rw [sum_const,card_range,smul_eq_mul]
  exact le_of_eq (by ring)

end MerelyTrue.FiniteFieldValueSets.Weighted
