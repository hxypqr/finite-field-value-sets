import MerelyTrue.FiniteFieldValueSets.SelfOrder

/-! # The starting interval and its length -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open MerelyTrue.SelfPower Finset

def start (p b D : ℕ) [Fact p.Prime] : ℕ :=
  min ((p-1)/(8*b^D)) ((orderOf (unit p b)-2)/2)

def interval (p b D : ℕ) [Fact p.Prime] := Icc (start p b D) (2*start p b D)

def lengthExponent (D : ℕ) (γ : ℝ) : ℝ := 1-((D:ℝ)+1)*γ

lemma length_pos {D : ℕ} {γ : ℝ} (h : γ < 1/((D:ℝ)+1)) :
    0 < lengthExponent D γ := by
  unfold lengthExponent
  exact sub_pos.mpr ((lt_div_iff₀' (by positivity)).mp h)

variable {p : ℕ} [Fact p.Prime] {D b : ℕ} {γ : ℝ}

lemma start_size (hb : 0 < b) : 8*b^D*start p b D ≤ p-1 := by
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 8*b^D)).mp (min_le_left ..)

lemma start_order (p b D : ℕ) [Fact p.Prime] :
    2*start p b D < orderOf (unit p b) := by
  have hd := orderOf_pos (unit p b)
  have h : start p b D ≤ (orderOf (unit p b)-2)/2 := min_le_right ..
  omega

lemma start_lower (hγ : 0 < γ) (hb : 0 < b) (hbp : (b:ℝ) ≤ (p:ℝ)^γ)
    (hd : (p:ℝ)^(1-γ) ≤ orderOf (unit p b)) (D : ℕ) :
    (p:ℝ)^(lengthExponent D γ) ≤ 8*((start p b D:ℝ)+1) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (0:ℝ) < p := by linarith
  unfold lengthExponent
  rcases min_choice ((p-1)/(8*b^D)) ((orderOf (unit p b)-2)/2) with h|h
  · have he : start p b D = (p-1)/(8*b^D) := h
    have hnat : p ≤ (start p b D+1)*(8*b^D) := by
      have hlt : (p-1)/(8*b^D) < start p b D+1 := by omega
      have h₁ := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 8*b^D)).mp hlt
      omega
    have hreal : (p:ℝ) ≤ ((start p b D:ℝ)+1)*(8*(b:ℝ)^D) := by exact_mod_cast hnat
    have hs : (b:ℝ)^D ≤ (p:ℝ)^(((D:ℝ)+1)*γ) := by
      apply (pow_le_pow_left₀ (by positivity) hbp D).trans
      rw [← Real.rpow_mul_natCast (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
    rw [Real.rpow_sub hp',Real.rpow_one,div_le_iff₀ (by positivity)]
    refine hreal.trans ?_
    rw [show ((start p b D:ℝ)+1)*(8*(b:ℝ)^D) = 8*((start p b D:ℝ)+1)*(b:ℝ)^D by ring]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  · have he : start p b D = (orderOf (unit p b)-2)/2 := h
    refine (Real.rpow_le_rpow_of_exponent_le hp
      (show 1-((D:ℝ)+1)*γ ≤ 1-γ by nlinarith [Nat.cast_nonneg (α := ℝ) D])).trans
        (hd.trans ?_)
    exact_mod_cast (show orderOf (unit p b) ≤ 8*(start p b D+1) by omega)

end MerelyTrue.FiniteFieldValueSets.Model
