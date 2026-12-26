import MerelyTrue.FiniteFieldValueSets.QuotientIncidence

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset MobiusMatrix
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]


variable {p K : ℕ} [Fact p.Prime] (ww : WarrenWheeler K)
    (V : Finset (ZMod p)) (C : MobiusCoefficients (ZMod p)) (hv : ∀ a ∈ V, a ≠ 0)

def powerLoss (K : ℕ) : ℕ := 64 * loss K ^ 2
lemma powerLoss_pos (K : ℕ) : 0 < powerLoss K := by
  unfold powerLoss
  have := loss_pos K
  positivity

include ww hv in
/-- The stronger small-set estimate, with the full transition count. -/
theorem small_bound (hs : V.card^2 ≤ p) :
    count V C ^ 20 ≤ loss K * V.card^39 := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp [count, internalTransitionCount, internalTransitionPairs]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (card_pos.mpr hV) 3)
  exact (interpolated ww V C hv V.card le_rfl hs).trans_eq (by ring)

include ww hv in
/-- The general 43/84 bound. No separate constants for small primes are needed. -/
theorem explicit_bound :
    (min (count V C) p)^43 ≤ powerLoss K * V.card^84 := by
  let n := min V.card p.sqrt
  let L := min (count V C) p
  have hL : L ≤ V.card^2 := by
    refine (min_le_left ..).trans ?_
    unfold count internalTransitionCount internalTransitionPairs
    exact (card_filter_le _ _).trans_eq (by rw [card_product,sq])
  have hs : L ≤ 4*n^2 := by
    have hp : 0 < p.sqrt := Nat.sqrt_pos.mpr (Fact.out : Nat.Prime p).pos
    unfold n
    rcases le_total V.card p.sqrt with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      refine (min_le_right ..).trans ?_
      have hl := Nat.lt_succ_sqrt p
      have h1 : p.sqrt.succ ≤ 2 * p.sqrt := by omega
      rw [show 4 * p.sqrt ^ 2 = (2*p.sqrt)*(2*p.sqrt) by ring]
      exact hl.le.trans (Nat.mul_le_mul h1 h1)
  have hn : n^2 ≤ p := (Nat.pow_le_pow_left (min_le_right _ _) 2).trans
    (by rw [sq]; exact Nat.sqrt_le p)
  have ht : L^20 * n^3 ≤ loss K * V.card^42 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (min_le_left _ _) 20)).trans
      (interpolated ww V C hv n (min_le_left _ _) hn)
  calc
    _ = (L^20)^2 * L^3 := by change L^43 = _; ring
    _ ≤ (L^20)^2 * (4*n^2)^3 := by gcongr
    _ = 64 * (L^20 * n^3)^2 := by ring
    _ ≤ 64 * (loss K * V.card^42)^2 := by gcongr
    _ = _ := by unfold powerLoss; ring

/-- Convert a cleared inequality into an absolute-constant power bound. -/
lemma lower_bound {L m J a b : ℕ} (hJ : 0 < J) (hb : 0 < b)
    (h : L^a ≤ J * m^b) :
    (J : ℝ)⁻¹ * (L : ℝ)^((a:ℝ)/b) ≤ m := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  rw [inv_mul_le_iff₀ hj]
  apply le_of_pow_le_pow_left₀ hb.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg L), div_mul_cancel₀ _ (by positivity : (b : ℝ) ≠ 0),
    Real.rpow_natCast, mul_pow]
  exact_mod_cast h.trans (Nat.mul_le_mul_right _
    (show J ≤ J^b from (pow_one J).symm.le.trans (Nat.pow_le_pow_right hJ hb)))

include ww hv in
theorem mobius_explicit :
    (powerLoss K : ℝ)⁻¹ * (min (count V C) p : ℕ) ^ ((43:ℝ)/84) ≤ (V.card : ℝ) := by
  simpa using lower_bound (powerLoss_pos K) (by decide : 0 < 84) (explicit_bound ww V C hv)

include ww hv in
theorem mobius_small (hs : V.card^2 ≤ p) :
    (loss K : ℝ)⁻¹ * (count V C : ℝ) ^ ((20:ℝ)/39) ≤ (V.card : ℝ) := by
  simpa using lower_bound (loss_pos K) (by decide : 0 < 39) (small_bound ww V C hv hs)

end MerelyTrue.FiniteFieldValueSets.Quotient
