import MerelyTrue.FiniteFieldValueSets.SelfOrder
import MerelyTrue.FiniteFieldValueSets.SelfProjection

/-! Choice of parameters and exact power bookkeeping in the transfer. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

lemma projection_choice {κ₀ r : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀)
    (hr : r < 1/κ₀) :
    ∃ (D : ℕ) (κ C : ℝ), 0 < κ ∧ 0 < C ∧ r*κ < 1 ∧
      ∀ (G : Finset (ℚ × ℚ)) (N : ℕ), Set.InjOn Prod.snd (G : Set (ℚ × ℚ)) →
        (∀ t ∈ (range (D+1)).image (Nat.cast : ℕ → ℚ), (G.image (proj t)).card ≤ N) →
        (G.card:ℝ) ≤ C * (N:ℝ)^κ := by
  have ht : max 0 r < 1/κ₀ := max_lt (by positivity) hr
  obtain ⟨t,ht1,ht2⟩ := exists_between ht
  have ht0 := (le_max_left _ _).trans_lt ht1
  have htk : κ₀ < 1 / t := (lt_div_iff₀ ht0).mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hk).mp ht2)
  obtain ⟨T,_,hT⟩ := h _ htk
  obtain ⟨D,C,hC,hG⟩ := normalize_slopes hT
  refine ⟨D,1/t,C,hk.trans htk,hC,?_,hG⟩
  rw [one_div, ← div_eq_mul_inv, div_lt_one ht0]
  exact (le_max_right _ _).trans_lt ht1

lemma grow_floor {a b : ℝ} (ha : 0 < a) (hb : b < a) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b < (⌊(X:ℝ)^a⌋₊ : ℝ) := by
  filter_upwards [eventually_pow_gap hb (2*C),eventually_pow_large ha 3] with X hx hX
  linarith [Nat.lt_floor_add_one ((X:ℝ)^a)]

lemma eventual_scale {θ : ℝ} (hθ : 0 < θ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ p : ℕ in atTop, ∀ X : ℕ, (p:ℝ)^θ ≤ X → P X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_pow_large hθ N] with p hp
  exact fun X hx => hN X (by exact_mod_cast hp.trans hx)

/-- A size comparison suffices to recover the desired exponent without
taking roots of unknown implied constants. -/
lemma card_lower {X M L D : ℕ} {κ C r : ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hX : 0 < X)
    (hl : C * ((D:ℝ)+1)^κ * (X:ℝ)^(r*κ) < M)
    (hu : (M:ℝ) ≤ C * (((D+1)*L : ℕ):ℝ)^κ) :
    (X:ℝ)^r ≤ L := by
  by_contra! h
  push_cast at hu
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at hu
  rw [Real.rpow_mul (by positivity)] at hl
  have hh := Real.rpow_lt_rpow (by positivity) h hκ
  exact (not_lt.mpr hu) (lt_trans (mul_lt_mul_of_pos_left hh (by positivity)) hl)

lemma scale_parameters {θ α : ℝ} (hθ : 0 < θ) (hα : α < 1) (D : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1-α ∧ γ * (D:ℝ) ≤ θ*(1-α) := by
  let γ := min (1-α) (θ*(1-α)/((D:ℝ)+1))
  have h : 0 < 1-α := by linarith
  have hg : 0 < γ := lt_min h (by positivity)
  refine ⟨γ,hg,min_le_left _ _,?_⟩
  have h' := (le_div_iff₀ (by positivity : 0 < (D:ℝ)+1)).mp
    (show γ ≤ θ*(1-α)/((D:ℝ)+1) from min_le_right _ _)
  linarith

lemma scale_size {p X b D : ℕ} {θ γ α : ℝ} (hp : 1 ≤ p)
    (hx : (p:ℝ)^θ ≤ X) (hx0 : 0 < X)
    (hα : α < 1) (hγ : γ*(D:ℝ) ≤ θ*(1-α))
    (hb : (b:ℝ) ≤ (p:ℝ)^γ) :
    b^D * ⌊(X:ℝ)^α⌋₊ ≤ X := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hx' : (0:ℝ) < X := by exact_mod_cast hx0
  have hu : (b:ℝ)^D ≤ (X:ℝ)^(1-α) := by
    apply (pow_le_pow_left₀ (by positivity) hb D).trans
    rw [← Real.rpow_mul_natCast (by positivity)]
    apply (Real.rpow_le_rpow_of_exponent_le hp' hγ).trans
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hx (by linarith)
  have hh := mul_le_mul hu (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^α))
    (by positivity) (by positivity)
  rw [← Real.rpow_add hx', sub_add_cancel, Real.rpow_one] at hh
  exact_mod_cast hh

lemma scale_base {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (ha : α < 1) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ X : ℕ, (p:ℝ)^θ ≤ X → X < p →
      ∃ b : ℕ, 0 < b ∧ b < p ∧ b.Coprime (p-1) ∧
      ⌊(X:ℝ)^α⌋₊ ≤ orderOf (unit p b) ∧ b^D * ⌊(X:ℝ)^α⌋₊ ≤ X := by
  obtain ⟨γ,hγ,hγ₁,hγ₂⟩ := scale_parameters hθ ha D
  filter_upwards [small_prime_large_order hγ] with p hb
  intro inst X hx hxp
  have hp := (Fact.out : p.Prime).pos
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx : (0:ℝ)<X)
  obtain ⟨b,hprime,hbp,hbγ,hn,hd⟩ := hb
  refine ⟨b,hprime.pos,hbp,hprime.coprime_iff_not_dvd.mpr hn,?_,
    scale_size hp hx hx0 ha hγ₂ hbγ⟩
  have hu := (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^α)).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxp.le : (X:ℝ) ≤ p) hα.le)
  exact_mod_cast hu.trans ((Real.rpow_le_rpow_of_exponent_le hp'
    (show α ≤ 1-γ by linarith)).trans hd)

end MerelyTrue.SelfPower
