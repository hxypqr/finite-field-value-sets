import MerelyTrue.FiniteFieldValueSets.GridLines

/-! The integer-grid obstruction, with the explicit constant 1/12. -/

namespace MerelyTrue.FiniteFieldValueSets
open MerelyTrue.FactorialResidues Finset
open scoped Classical

theorem grid_obstruction {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hp : 2*(m:ℝ)^((4:ℝ)/3) < p) :
    ∃ (A : Finset (ZMod p)) (L : Finset (AffineLineData (ZMod p))),
      A.card = m ∧ L.card ≤ 2*m^2 ∧ (∀ l ∈ L, l.slope ≠ 0) ∧
        (m:ℝ)^((8:ℝ)/3) / 12 ≤ (∑ l ∈ L, affineLineIncidence A l : ℕ) := by
  let q := ⌊(m:ℝ)^((1:ℝ)/3)⌋₊
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : m < p := by
    have h := Real.rpow_le_rpow_of_exponent_le hm' (show (1:ℝ) ≤ 4/3 by norm_num)
    rw [Real.rpow_one] at h
    exact_mod_cast (show (m:ℝ) < p by linarith)
  have hq : 1 ≤ q := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hm' (by norm_num))
  have hq3 : q^3 ≤ m := by
    have h := pow_le_pow_left₀ (by positivity) (Nat.floor_le
      (show 0 ≤ (m:ℝ)^((1:ℝ)/3) by positivity)) 3
    rw [← Real.rpow_mul_natCast (by positivity)] at h
    norm_num at h
    exact_mod_cast h
  have hq2 : q^2 < p := (Nat.pow_le_pow_right hq (by decide : 2 ≤ 3)).trans_lt
    (hq3.trans_lt hmp)
  have hqp : q < p := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans_lt hq2
  refine ⟨Grid.grid p m,Grid.lines p m q,Grid.grid_size hmp,Grid.lines_size hq3,
    Grid.slopes_ne hqp,?_⟩
  have hi := Grid.grid_incidences (m:=m) hqp hq2
  rw [Grid.grid_size hmp] at hi
  apply le_trans _ (Nat.cast_le.mpr hi)
  rw [Nat.cast_mul,Nat.cast_pow]
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hf : (m:ℝ)^((1:ℝ)/3) ≤ 2*(q:ℝ) := by
    have hh : (m:ℝ)^((1:ℝ)/3) < (q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have he : (m:ℝ)^((8:ℝ)/3) = ((m:ℝ)^((1:ℝ)/3))^2*(m:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast (m:ℝ) 2,
      ← Real.rpow_add (by positivity)]
    norm_num
  rw [he,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [Grid.directions_lower q,pow_le_pow_left₀ (by positivity) hf 2]

end MerelyTrue.FiniteFieldValueSets
