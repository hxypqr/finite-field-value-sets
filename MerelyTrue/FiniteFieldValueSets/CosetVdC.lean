import MerelyTrue.FiniteFieldValueSets.CosetOptimize
import MerelyTrue.FiniteFieldValueSets.CosetDifference

/-! # Fourth-power form of the van der Corput estimate -/

namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

lemma differencing (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    (N : ℕ) (K : ℝ) (hK : 1 ≤ K)
    (hc : ∀ H ≤ N, ∀ r < H, ∀ s < H, s < r →
      ‖corr z (N-H) r s‖ ≤ (H+2:ℝ)*K) :
    ‖∑ i ∈ range N, z i‖^4 ≤ 400*(N:ℝ)^3*K := by
  have hk : 0 < K := by linarith
  by_cases hN : K ≤ N
  · obtain ⟨H,hH,hHN,hlo,hhi⟩ := length_choice hK hN
    refine optimize hK (by exact_mod_cast hH) (by exact_mod_cast hHN) hlo hhi
      (norm_nonneg _) (norm_nonneg _) (shifted_sum z hz hHN) ?_
    refine (block_sq z (N-H) H).trans ?_
    have hMN : ((N-H:ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
    refine mul_le_mul hMN ?_ (by positivity) (by positivity)
    refine (sum_corr_bound z hz (by positivity : 0 ≤ (H+2:ℝ)*K) (hc H hHN)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left hMN (by positivity)) le_rfl
  · have h : ‖∑ i ∈ range N, z i‖ ≤ (N:ℝ) := by simpa using norm_block z hz 0 N
    refine (pow_le_pow_left₀ (norm_nonneg _) h 4).trans ?_
    have h' := mul_le_mul_of_nonneg_left (le_of_not_ge hN) (show 0 ≤ (N:ℝ)^3 by positivity)
    linarith only [h', show 0 ≤ (N:ℝ)^3*K by positivity]

end MerelyTrue.FiniteFieldValueSets.Coset
