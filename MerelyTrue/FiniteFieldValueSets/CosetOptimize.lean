import Mathlib

/-! # Optimization of the differencing length -/

namespace MerelyTrue.FiniteFieldValueSets.Coset

lemma length_choice {N : ℕ} {K : ℝ} (hK : 1 ≤ K) (hN : K ≤ N) :
    ∃ H : ℕ, 1 ≤ H ∧ H ≤ N ∧ (H:ℝ)^2*K ≤ N ∧ (N:ℝ) ≤ 4*H^2*K := by
  have hk : 0 < K := by linarith
  let H := ⌊Real.sqrt (N / K)⌋₊
  have hQ : 0 ≤ (N:ℝ) / K := by positivity
  have hH : 1 ≤ H := Nat.floor_pos.mpr ((Real.le_sqrt (by norm_num) hQ).mpr
    (by rw [one_pow, le_div_iff₀ hk, one_mul]; exact hN))
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have h2 : (H:ℝ)^2 * K ≤ N := by
    apply (le_div_iff₀ hk).mp
    exact (Real.le_sqrt (by positivity) hQ).mp (Nat.floor_le (Real.sqrt_nonneg _))
  have hHN : (H:ℝ) ≤ N := by
    exact (le_self_pow₀ h1 (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) hK).trans h2)
  refine ⟨H,hH,by exact_mod_cast hHN,h2,?_⟩
  have hf : Real.sqrt ((N:ℝ)/K) < H + (1:ℝ) := Nat.lt_floor_add_one _
  have ht : (N:ℝ) / K ≤ (2*H)^2 :=
    (Real.sqrt_le_iff.mp (show Real.sqrt ((N:ℝ)/K) ≤ 2*H by linarith)).2
  linarith only [(div_le_iff₀ hk).mp ht]

lemma optimize {N H K S T : ℝ} (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hHN : H ≤ N) (hlo : H^2*K ≤ N) (hhi : N ≤ 4*H^2*K)
    (hS : 0 ≤ S) (_hT : 0 ≤ T)
    (he : H*S ≤ H^2 + T) (ht : T^2 ≤ N*(H*N + H^2*((H+2)*K))) :
    S^4 ≤ 400*N^3*K := by
  have hk : 0 < K := by linarith
  have hh : 0 < H := by linarith
  have hn : 0 < N := by linarith
  have h2 : H^2 ≤ N := (le_mul_of_one_le_right (sq_nonneg _) hK).trans hlo
  have h3 : H^2*((H+2)*K) ≤ 3*H*N := by
    calc
      _ = (H+2)*(H^2*K) := by ring
      _ ≤ 3*H*N := mul_le_mul (by linarith) hlo (by positivity) (by positivity)
  have hu : T^2 ≤ 4*H*N^2 := by
    refine ht.trans ?_
    linarith only [mul_le_mul_of_nonneg_left h3 hn.le]
  have hv : H^4 ≤ H*N^2 := by
    rw [show H^4 = (H^2)^2 by ring]
    exact (pow_le_pow_left₀ (sq_nonneg _) h2 2).trans (le_mul_of_one_le_left (sq_nonneg _) hH)
  have hl : H*S^2 ≤ 10*N^2 := by
    apply le_of_mul_le_mul_left _ hh
    have h := pow_le_pow_left₀ (by positivity) he 2
    linarith only [h, sq_nonneg (H^2-T), hu, hv]
  apply le_of_mul_le_mul_left _ (show 0 < H^2 by positivity)
  have h := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [h, mul_le_mul_of_nonneg_left hhi (show 0 ≤ N^3 by positivity)]

end MerelyTrue.FiniteFieldValueSets.Coset
