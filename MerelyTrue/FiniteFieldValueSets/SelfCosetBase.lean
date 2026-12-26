import MerelyTrue.FiniteFieldValueSets.SelfPower

/-! Adjusting the scaling base by a fixed power and absorbing the character-sum error. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

lemma coset_base {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (ha : α < 1)
    (D L : ℕ) (hL : 0 < L) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ X : ℕ, (p:ℝ)^θ ≤ X → X < p →
      ∃ b : ℕ, 0 < b ∧ b^L < p ∧ b.Coprime (p-1) ∧
      ⌊(X:ℝ)^α⌋₊ ≤ orderOf (unit p (b^L)) ∧ (b^L)^D * ⌊(X:ℝ)^α⌋₊ ≤ X := by
  obtain ⟨β,hβ,hβ'⟩ := exists_between ha
  filter_upwards [scale_base hθ (hα.trans hβ) hβ' (L*(D+1)),
    eventual_scale hθ (grow_floor (hα.trans hβ) hβ (L:ℝ))] with p hbase hg
  intro inst X hx hxp
  obtain ⟨b,hb,hbp,hc,hd,hs⟩ := hbase X hx hxp
  rw [pow_mul] at hs
  let M := ⌊(X:ℝ)^α⌋₊
  let N := ⌊(X:ℝ)^β⌋₊
  have hMN : L*M < N := by
    have h := (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^α))
      (Nat.cast_nonneg (α:=ℝ) L)).trans_lt (hg X hx)
    exact_mod_cast h
  have hM : M ≤ N := (Nat.le_mul_of_pos_left M hL).trans hMN.le
  have hcp : b^L < p := (Nat.le_self_pow (by omega : D+1 ≠ 0) _).trans_lt
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < N)).trans_lt (hs.trans_lt hxp))
  refine ⟨b,hb,hcp,hc,?_,(Nat.mul_le_mul (Nat.pow_le_pow_right (pow_pos hb L)
    (Nat.le_succ D)) hM).trans hs⟩
  have he : unit p (b^L) = unit p b ^ L := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,unit_val (pow_pos hb _) hcp,unit_val hb hbp,Nat.cast_pow]
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ hL
  apply hMN.le.trans (hd.trans (Nat.le_of_dvd (Nat.mul_pos hL (orderOf_pos _)) _))
  exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul,pow_orderOf_eq_one])

lemma pv_error {C a : ℝ} (hC : 0 < C) (ha : 1/2 < a) (K : ℝ) :
    ∀ᶠ p : ℕ in atTop, K*(C*(p:ℝ)^(1/2:ℝ)*Real.log p) ≤ (p:ℝ)^a := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hs : 0 < b-1/2 := by linarith
  filter_upwards [eventually_pow_gap hba (|K| * C/(b-1/2)),eventually_ge_atTop 1] with p hg hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0:ℝ)<p := by linarith
  have hl := Real.log_nonneg hp'
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.log_le_rpow_div hp₀.le hs) (by positivity : 0 ≤ C*(p:ℝ)^(1/2:ℝ))) (abs_nonneg K))
  apply le_trans _ hg
  have he : (p:ℝ)^(1/2:ℝ)*(p:ℝ)^(b-1/2) = (p:ℝ)^b := by
    rw [← Real.rpow_add hp₀,add_sub_cancel]
  conv_rhs => rw [← he]
  exact le_of_eq (by ring)

lemma coset_size {C θ α r : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    (ha : 1/2 < θ*α) (hr : r < α) (d : ℕ) (K : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ X L : ℕ, (p:ℝ)^θ ≤ X →
      (⌊(X:ℝ)^α⌋₊:ℝ) ≤ d*(d:ℝ)*L + d*(d:ℝ)*(C*(p:ℝ)^(1/2:ℝ)*Real.log p) + d →
      K*(X:ℝ)^r < L := by
  have hα : 0 < α := pos_of_mul_pos_right (by linarith : 0 < θ*α) hθ.le
  filter_upwards [pv_error hC ha (4*d*(d:ℝ)),
    eventual_scale hθ (eventually_pow_gap hr (4*d*(d:ℝ)*K)),
    eventual_scale hθ (eventually_pow_large hα (4*d+8))] with p hE hg hx
  intro X L hX hL
  have hE' := hE.trans (show (p:ℝ)^(θ*α) ≤ (X:ℝ)^α by
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hX hα.le)
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d*(d:ℝ)),
    hg X hX,hx X hX,Nat.lt_floor_add_one ((X:ℝ)^α)]

end MerelyTrue.SelfPower
