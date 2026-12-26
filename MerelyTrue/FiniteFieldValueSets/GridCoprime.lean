import Mathlib

/-! An elementary lower bound on the number of visible directions in an
integer square. The union bound uses a telescoping rational majorant. -/

namespace MerelyTrue.FiniteFieldValueSets.Grid
open Finset

def directions (q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 q) ×ˢ (Icc 1 q)).filter (fun z => z.1.Coprime z.2)

private lemma bad_bound (q : ℕ) :
    (((Icc 1 q) ×ˢ (Icc 1 q)).filter (fun z => ¬ z.1.Coprime z.2)).card ≤
      ∑ j ∈ range q, (q/(j+2))^2 := by
  let S : ℕ → Finset (ℕ × ℕ) := fun j =>
    ((Icc 1 (q/(j+2))) ×ˢ (Icc 1 (q/(j+2)))).image fun z =>
      ((j+2)*z.1,(j+2)*z.2)
  have hs : (((Icc 1 q) ×ˢ (Icc 1 q)).filter (fun z => ¬ z.1.Coprime z.2)) ⊆
      (range q).biUnion S := by
    rintro ⟨a,b⟩ hab
    obtain ⟨h,hc⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    let d := a.gcd b
    have hd₀ : 0 < d := Nat.gcd_pos_of_pos_left b ha₁
    have hd₁ : d ≠ 1 := hc
    have hda : d ∣ a := Nat.gcd_dvd_left _ _
    have hdb : d ∣ b := Nat.gcd_dvd_right _ _
    have hd₂ := Nat.le_of_dvd ha₁ hda
    have hd₃ := Nat.le_of_dvd hb₁ hdb
    refine mem_biUnion.mpr ⟨d-2,mem_range.mpr (by omega),?_⟩
    unfold S
    rw [show d-2+2 = d by omega]
    refine mem_image.mpr ⟨(a/d,b/d),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hd₂ hd₀,Nat.div_le_div_right ha₂⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hd₃ hd₀,Nat.div_le_div_right hb₂⟩
    exact Prod.ext (Nat.mul_div_cancel' hda) (Nat.mul_div_cancel' hdb)
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  apply card_image_le.trans
  simp [card_product,sq]

private lemma reciprocal_step (j : ℕ) :
    1 / ((j:ℝ)+2)^2 ≤ 2/(2*(j:ℝ)+3) - 2/(2*(j:ℝ)+5) := by
  field_simp
  nlinarith

private lemma reciprocal_sum (q : ℕ) :
    (∑ j ∈ range q, ((q/(j+2):ℕ):ℝ)^2) ≤ (q:ℝ)^2 * (2/3) := by
  let f (j : ℕ) := 2/(2*(j:ℝ)+3)
  calc
    _ ≤ ∑ j ∈ range q, (q:ℝ)^2 * (f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      have hd : ((q/(j+2):ℕ):ℝ) ≤ (q:ℝ)/((j:ℝ)+2) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self q (j+2)
      apply (pow_le_pow_left₀ (by positivity) hd 2).trans
      rw [div_pow,div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold f
      rw [Nat.cast_add,Nat.cast_one,show 2*((j:ℝ)+1)+3 = 2*j+5 by ring]
      exact reciprocal_step j
    _ ≤ _ := by
      rw [← mul_sum,sum_range_sub']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold f
      norm_num
      positivity

theorem directions_lower (q : ℕ) : (q:ℝ)^2 / 3 ≤ (directions q).card := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (bad_bound q)
  rw [Nat.cast_sum] at h
  simp only [Nat.cast_pow] at h
  have he := card_filter_add_card_filter_not (s:= (Icc 1 q) ×ˢ (Icc 1 q))
    (fun z => z.1.Coprime z.2)
  rw [card_product,Nat.card_Icc] at he
  simp only [Nat.add_sub_cancel] at he
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add,Nat.cast_mul] at he'
  unfold directions
  linarith [reciprocal_sum q]

end MerelyTrue.FiniteFieldValueSets.Grid
