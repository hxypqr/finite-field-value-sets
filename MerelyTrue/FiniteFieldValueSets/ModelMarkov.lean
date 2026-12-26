import MerelyTrue.FiniteFieldValueSets.ModelProbability

/-! # A simultaneous Markov estimate -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

lemma joint_markov {q T a b : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hT : 0 < T)
    (F : Finset Ω → ℝ) (hF : ∀ B, 0 ≤ F B) (s : Finset Ω → Prop)
    (hs : ∀ B, (B.card:ℝ) ≤ T → F B < 1 → s B)
    (ha : (Fintype.card Ω:ℝ)*q ≤ T*a) (hb : avg q F ≤ b) (hab : a+b ≤ 3/4) :
    1/4 ≤ prob q s := by
  have h (B : Finset Ω) : 1 ≤ mark (s B) + (T⁻¹ * B.card + F B) := by
    have ht : 0 ≤ T⁻¹ * (B.card:ℝ) := by positivity
    have hf := hF B
    by_cases h' : s B
    · rw [mark_true h']
      linarith
    rw [mark_false h']
    rcases le_or_gt (B.card:ℝ) T with hB|hB
    · have h₁ := le_of_not_gt (fun he => h' (hs B hB he))
      linarith
    · have h₁ : 1 ≤ T⁻¹ * (B.card:ℝ) := (le_inv_mul_iff₀ hT).mpr (by simpa using hB.le)
      linarith
  have hh := avg_mono hq.le hu h
  rw [avg_one, avg_add, avg_add, avg_mul, avg_card] at hh
  have hp : T⁻¹ * ((Fintype.card Ω:ℝ)*q) ≤ a := (inv_mul_le_iff₀ hT).mpr ha
  unfold prob
  linarith

lemma failures_count {ι : Type} (I : Finset ι) (f : ι → Prop) [DecidablePred f] :
    (I.card:ℝ) = (I.filter f).card + ∑ i ∈ I, mark (¬ f i) := by
  have h (i) : mark (¬f i) = if ¬f i then 1 else 0 := by unfold mark; split_ifs <;> rfl
  simp_rw [h]
  rw [sum_boole]
  exact_mod_cast (card_filter_add_card_filter_not (s := I) f).symm

lemma normalize_half {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ M/4) :
    (2/M)*r ≤ 1/2 := by
  rcases hM.eq_or_lt with h|h
  · rw [← h,div_zero,zero_mul]; norm_num
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  linarith

lemma count_half {I J : ℕ} {M : ℝ} (h : (I:ℝ) = J+M) (h' : (2/(I:ℝ))*M < 1) :
    I ≤ 2*J := by
  by_cases hi : I = 0
  · omega
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at h'
  have he : (I:ℝ) ≤ 2*(J:ℝ) := by linarith
  exact_mod_cast he

end MerelyTrue.FiniteFieldValueSets.Model
