import MerelyTrue.FiniteFieldValueSets.CosetPhase

/-! # Triple orthogonality and the error threshold -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

variable {d : ℕ} [NeZero d]

def hits (N : ℕ) (v : ℕ → ZMod d) (b : Triple d) : Finset ℕ :=
  (range N).filter fun n => v n = b.1 ∧ v (n+1) = b.2.1 ∧ v (n+2) = b.2.2

lemma charOrth (t : ZMod d) :
    (∑ a : ZMod d, ZMod.stdAddChar (a*t)) = if t = 0 then (d:ℂ) else 0 := by
  by_cases ht : t = 0
  · simp [ht,ZMod.card,AddChar.map_zero_eq_one]
  rw [if_neg ht]
  simpa only [AddChar.mulShift_apply, mul_comm t] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d ht)

lemma tripleOrth (v : ℕ → ZMod d) (b : Triple d) (n : ℕ) :
    (∑ a : Triple d, ZMod.stdAddChar (phase a b v n)) =
      if v n = b.1 ∧ v (n+1) = b.2.1 ∧ v (n+2) = b.2.2 then (d:ℂ)^3 else 0 := by
  simp only [Fintype.sum_prod_type,phase,AddChar.map_add_eq_mul,← mul_sum,← sum_mul,
    charOrth,sub_eq_zero]
  split_ifs <;> simp_all
  ring

lemma error_identity (N : ℕ) (v : ℕ → ZMod d) (b : Triple d) :
    (d:ℂ)^3 * (hits N v b).card - N =
    ∑ a ∈ univ.erase (0:Triple d), ∑ n ∈ range N, ZMod.stdAddChar (phase a b v n) := by
  have ht : (∑ a : Triple d, ∑ n ∈ range N, ZMod.stdAddChar (phase a b v n)) =
      (d:ℂ)^3 * (hits N v b).card := by
    rw [sum_comm]
    simp_rw [tripleOrth]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [← ht, ← add_sum_erase _ _ (mem_univ (0:Triple d))]
  have hz : (∑ n ∈ range N, ZMod.stdAddChar (phase (0 : Triple d) b v n)) = (N:ℂ) := by
    simp [phase,AddChar.map_zero_eq_one]
  rw [hz, add_sub_cancel_left]

lemma fourth_error (N : ℕ) (v : ℕ → ZMod d) (b : Triple d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a : Triple d, a ≠ 0 →
      ‖∑ n ∈ range N, ZMod.stdAddChar (phase a b v n)‖^4 ≤ B) :
    ((d:ℝ)^3 * (hits N v b).card - N)^4 ≤ (d:ℝ)^12 * B := by
  let T := Real.sqrt (Real.sqrt B)
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have ht4 : T^4 = B := by
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hB]
  have hc : (univ.erase (0:Triple d)).card ≤ d^3 := by
    refine (card_erase_le ..).trans ?_
    simp only [card_univ,Fintype.card_prod,ZMod.card]
    exact le_of_eq (by ring)
  have he : |(d:ℝ)^3 * (hits N v b).card - N| ≤ (d:ℝ)^3 * T := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rw [error_identity]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => T) ?_).trans ?_)
    · intro a ha
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by decide : 4 ≠ 0)).mp
        ((h a (mem_erase.mp ha).1).trans_eq ht4.symm)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht
  have hp := pow_le_pow_left₀ (abs_nonneg _) he 4
  rw [Even.pow_abs (by decide : Even 4), mul_pow, ht4, ← pow_mul] at hp
  exact hp

omit [NeZero d] in
lemma lower_of_fourth {N M : ℕ} {K : ℝ}
    (hN : 6400*(d:ℝ)^12*K ≤ N)
    (he : ((d:ℝ)^3 * M - N)^4 ≤ (d:ℝ)^12 * (400*N^3*K)) :
    N ≤ 2*d^3*M := by
  by_contra! h
  have hn : 2*(d:ℝ)^3*(M:ℝ) < N := by exact_mod_cast h
  have ht : (N:ℝ)/2 < |(d:ℝ)^3 * M - N| := by
    linarith only [hn, neg_le_abs ((d:ℝ)^3 * M - N)]
  have hp := pow_lt_pow_left₀ ht (by positivity) (by decide : 4 ≠ 0)
  rw [Even.pow_abs (by decide : Even 4)] at hp
  linarith only [mul_le_mul_of_nonneg_left hN (show 0 ≤ (N:ℝ)^3 by positivity),hp,he]

end MerelyTrue.FiniteFieldValueSets.Coset
