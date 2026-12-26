import Mathlib

/-! # Finite differencing for bounded complex sequences

Work with a common inner interval of length N − H. The cost of the discarded
endpoints is bounded explicitly, avoiding a zero extension outside the data.
-/

namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset
open scoped ComplexConjugate

def corr (z : ℕ → ℂ) (M r s : ℕ) : ℂ :=
  ∑ i ∈ range M, z (i+r) * conj (z (i+s))

lemma corr_swap (z : ℕ → ℂ) (M r s : ℕ) :
    ‖corr z M r s‖ = ‖corr z M s r‖ := by
  rw [← Complex.norm_conj (corr z M r s)]
  simp [corr, map_sum, mul_comm]

lemma norm_block (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (a b : ℕ) :
    ‖∑ n ∈ range b, z (a+n)‖ ≤ (b : ℝ) := by
  refine (norm_sum_le ..).trans ?_
  simpa using (sum_le_sum (s := range b) (fun n _ => hz (a+n)))

lemma endpoints (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) {N H r : ℕ}
    (hH : H ≤ N) (hr : r ≤ H) :
    ‖(∑ i ∈ range N, z i) - ∑ i ∈ range (N-H), z (i+r)‖ ≤ (H : ℝ) := by
  have e : (∑ i ∈ range N, z i) - (∑ i ∈ range (N-H), z (i+r)) =
      (∑ i ∈ range r, z (0+i)) + ∑ i ∈ range (H-r), z (r+(N-H)+i) := by
    conv_lhs => lhs; rw [show N = (r + (N-H)) + (H-r) by omega, sum_range_add, sum_range_add]
    simp only [zero_add, add_comm r (N-H), add_comm r]
    abel
  rw [e]
  refine (norm_add_le ..).trans ((add_le_add (norm_block z hz 0 r)
    (norm_block z hz (r+(N-H)) (H-r))).trans_eq ?_)
  rw [Nat.cast_sub hr]
  ring

lemma shifted_sum (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) {N H : ℕ}
    (hH : H ≤ N) :
    (H : ℝ) * ‖∑ i ∈ range N, z i‖ ≤
      (H:ℝ)^2 + ‖∑ i ∈ range (N-H), ∑ r ∈ range H, z (i+r)‖ := by
  let X := ∑ i ∈ range N, z i
  let Y := ∑ i ∈ range (N-H), ∑ r ∈ range H, z (i+r)
  have e : (H:ℂ)*X - Y = ∑ r ∈ range H, (X - ∑ i ∈ range (N-H), z (i+r)) := by
    unfold Y
    rw [sum_comm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have h : ‖(H:ℂ)*X - Y‖ ≤ (H:ℝ)^2 := by
    rw [e]
    refine (norm_sum_le ..).trans ?_
    refine (sum_le_sum (fun r hr => endpoints z hz hH (mem_range.mp hr).le)).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul, pow_two]
  have hh := (norm_add_le ((H:ℂ)*X - Y) Y).trans (add_le_add h le_rfl)
  simpa only [sub_add_cancel, norm_mul, Complex.norm_natCast] using hh

lemma block_sq (z : ℕ → ℂ) (M H : ℕ) :
    ‖∑ i ∈ range M, ∑ r ∈ range H, z (i+r)‖^2 ≤
      (M:ℝ) * (∑ r ∈ range H, ∑ s ∈ range H, ‖corr z M r s‖) := by
  let w := fun i => ∑ r ∈ range H, z (i+r)
  have he : ((∑ i ∈ range M, ‖w i‖^2 : ℝ) : ℂ) =
      ∑ r ∈ range H, ∑ s ∈ range H, corr z M r s := by
    simp only [corr, Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj,
      w, map_sum, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hnn : 0 ≤ ∑ i ∈ range M, ‖w i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (∑ i ∈ range M, ‖w i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ w) _
    _ ≤ (M:ℝ) * ∑ i ∈ range M, ‖w i‖^2 := by
      simpa only [card_range] using (sq_sum_le_card_mul_sum_sq
        (s := range M) (f := fun i => ‖w i‖))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, he]
      exact (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)

lemma sum_corr_bound (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) {M H : ℕ}
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ r < H, ∀ s < H, s < r → ‖corr z M r s‖ ≤ B) :
    (∑ r ∈ range H, ∑ s ∈ range H, ‖corr z M r s‖) ≤
      (H:ℝ)*M + H^2*B := by
  have hd (r : ℕ) : ‖corr z M r r‖ ≤ (M:ℝ) := by
    refine (norm_sum_le ..).trans ?_
    apply le_trans (b := ∑ _i ∈ range M, (1:ℝ))
    · refine sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (hz _) (norm_nonneg _) (hz _)
    · simp
  calc
    _ ≤ ∑ r ∈ range H, ∑ s ∈ range H, ((if s = r then (M:ℝ) else 0) + B) := by
      refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
      have hr' := mem_range.mp hr
      have hs' := mem_range.mp hs
      rcases lt_trichotomy s r with h|h|h
      · rw [if_neg h.ne, zero_add]; exact hc r hr' s hs' h
      · subst s; rw [if_pos rfl]; exact (hd r).trans (le_add_of_nonneg_right hB)
      · rw [if_neg h.ne', zero_add, corr_swap]; exact hc s hs' r hr' h
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', sum_const, card_range, nsmul_eq_mul]
      rw [sum_congr rfl (g := fun _ => (M:ℝ)) (fun r hr => if_pos hr), sum_const,
        card_range, nsmul_eq_mul]
      ring

end MerelyTrue.FiniteFieldValueSets.Coset
