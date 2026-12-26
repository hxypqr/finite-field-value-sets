import MerelyTrue.FiniteFieldValueSets.ModelStart
import MerelyTrue.FiniteFieldValueSets.ModelFunction

/-! # The local self-power model in Section 6 -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset Filter MerelyTrue.SelfPower

/-- All prescribed values lie in B and come from one function on a large
union of pairwise disjoint scaled and reflected intervals. -/
def CounterSelf (p : ℕ) [Fact p.Prime] (b D : ℕ) (γ : ℝ) : Prop :=
  let I := interval p b D
  (∀ s : Slots D, sites p b I s ⊆ Icc 1 (p-1)) ∧
  (Set.univ : Set (Slots D)).PairwiseDisjoint (sites p b I) ∧
  Sidon p b I ∧ (p:ℝ)^(lengthExponent D γ) ≤ 8*(domain p b D I).card ∧
  ∃ (B : Finset (ZMod (p-1))) (U F : ℕ → ZMod (p-1)),
    (B.card:ℝ) ≤ modelBound p D ∧ RealizesSelf p b D I B U F ∧
    ∀ n ∈ I, ∀ k ≤ D, forward p b n k (U n) ∈ B ∧ reflected p b n k (U n) ∈ B

theorem counter_self_finite {p b D : ℕ} [Fact p.Prime] {γ : ℝ}
    (hp : 3 ≤ p) (hb : 3 ≤ b) (hc : b.Coprime (p-1))
    (hγ : 0 < γ) (hbp : (b:ℝ) ≤ (p:ℝ)^γ)
    (hd : (p:ℝ)^(1-γ) ≤ orderOf (unit p b))
    (hsize : 16 ≤ (p:ℝ)^(lengthExponent D γ)) : CounterSelf p b D γ := by
  let J := start p b D
  have hlow : (p:ℝ)^(lengthExponent D γ) ≤ 8*((J:ℝ)+1) :=
    start_lower hγ (by omega) hbp hd D
  have hj : 1 ≤ J := by
    have hh : 1 ≤ (J:ℝ) := by linarith
    exact_mod_cast hh
  have hu : 8*b^D*J ≤ p-1 := start_size (by omega)
  have ht : 2*J < p := by
    have hh : 0 < b^D := pow_pos (by omega) _
    have hm := Nat.mul_le_mul_right J (show 2 ≤ 8*b^D by omega)
    omega
  have ho : 2*(2*J-J) < orderOf (unit p b) := by
    have : 2*J < orderOf (unit p b) := start_order p b D
    omega
  obtain ⟨hs,hs'⟩ := sites_disjoint hb hj hu
  refine ⟨hs,hs',sidon hj ht ho,?_,?_⟩
  · change (p:ℝ)^(lengthExponent D γ) ≤ 8*((domain p b D (Icc J (2*J))).card:ℝ)
    rw [domain_size hb hj hu]
    exact hlow.trans (mul_le_mul_of_nonneg_left (by
      exact_mod_cast (Nat.le_mul_of_pos_left (J+1) (by positivity : 0 < 2*(D+1))))
      (by norm_num))
  · have hi : (Icc J (2*J)).card ≤ p-1 := by rw [Nat.card_Icc];omega
    obtain ⟨B,U,hB,hU⟩ := prescribed_cover hp hc D _ hi
    obtain ⟨F,hF⟩ := function_model hb hj hu B U hU
    refine ⟨B,U,F,hB,hF,?_⟩
    intro n hn k hk
    exact ⟨hU n hn (false,⟨k,by omega⟩),hU n hn (true,⟨k,by omega⟩)⟩

/-- The proposition for every admissible base b at every sufficiently
large prime. The explicit bound has the exponent 1 − 1/(2D+2). -/
theorem counter_self (D : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1/((D:ℝ)+1)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ b : ℕ, b.Prime → (b:ℝ) ≤ (p:ℝ)^γ →
      ¬ b ∣ p-1 → (p:ℝ)^(1-γ) ≤ orderOf (unit p b) → CounterSelf p b D γ := by
  filter_upwards [eventually_ge_atTop 3, eventually_pow_large (length_pos hγ') 16]
    with p hp hsize
  intro inst b hb hbp hn hd
  have hb' : 3 ≤ b := by
    have ht : b ≠ 2 := by
      rintro rfl
      exact hn (even_iff_two_dvd.mp ((Fact.out : p.Prime).even_sub_one (by omega)))
    have := hb.two_le
    omega
  exact counter_self_finite hp hb' (hb.coprime_iff_not_dvd.mpr hn) hγ hbp hd hsize

/-- Admissible bases are furnished by the small-prime large-order theorem. -/
theorem exists_counter_self (D : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1/((D:ℝ)+1)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ b : ℕ, b.Prime ∧ b < p ∧
      (b:ℝ) ≤ (p:ℝ)^γ ∧ ¬ b ∣ p-1 ∧ (p:ℝ)^(1-γ) ≤ orderOf (unit p b) ∧
      CounterSelf p b D γ := by
  filter_upwards [counter_self D hγ hγ',small_prime_large_order hγ] with p h h'
  intro inst
  obtain ⟨b,hb,hbp,hb',hn,hd⟩ := h'
  exact ⟨b,hb,hbp,hb',hn,hd,h b hb hb' hn hd⟩

end MerelyTrue.FiniteFieldValueSets.Model
