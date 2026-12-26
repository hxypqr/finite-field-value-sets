import MerelyTrue.FiniteFieldValueSets.CosetAffine
import MerelyTrue.FiniteFieldValueSets.CosetMobius
import MerelyTrue.FiniteFieldValueSets.CosetSubgroup
import MerelyTrue.FiniteFieldValueSets.Lewko

/-! # The ratio-sequence assertions of Theorem 1.4(ii) -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

variable {p d N : ℕ} [Fact p.Prime] [NeZero d] {W : ℝ}
  {f : Ratio p} {x : ZMod p} {u : ℕ → ZMod p}

lemma scaled {M a b J : ℕ} (hJ : 0 < J) (hb : 0 < b)
    (h : N^a ≤ (2*d^3)^a*(J*M^b)) :
    ((2^a * J : ℕ) : ℝ)⁻¹ * ((N:ℝ)/d^3)^((a:ℝ)/b) ≤ M := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have h₁ : N^a ≤ (2^a*J)*M^b*(d^3)^a := by
    exact h.trans_eq (by rw [mul_pow];ring)
  have h₂ : ((N:ℝ)/d^3)^a ≤ ((2^a*J:ℕ):ℝ)*(M:ℝ)^b := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hj : (0:ℝ) < ((2^a*J:ℕ):ℝ) := by positivity
  rw [inv_mul_le_iff₀ hj]
  apply le_of_pow_le_pow_left₀ hb.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0),
    Real.rpow_natCast, mul_pow]
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by exact_mod_cast (show 1 ≤ 2^a*J from Nat.succ_le_of_lt (by positivity))) hb.ne')
    (by positivity))

theorem mobius_coset {K : ℕ} (ww : Quotient.WarrenWheeler K)
    (hw : IncompleteWeil W) (hW : 1 ≤ W) (o : Orbit f x u N) (χ : Label p d)
    (b : ZMod d) (hN : Large N p d W) (hf : f.mobius) :
    N^43 ≤ (2*d^3)^43*(Quotient.powerLoss K*(values χ u N b).card^84) :=
  lift_triples (triple_lower hw hW o χ (b,b,b) hN) (mobius_count ww o χ b hf)

theorem mobius_coset_small {K : ℕ} (ww : Quotient.WarrenWheeler K)
    (hw : IncompleteWeil W) (hW : 1 ≤ W) (o : Orbit f x u N) (χ : Label p d)
    (b : ZMod d) (hN : Large N p d W) (hf : f.mobius) (hs : (values χ u N b).card^2 ≤ p) :
    N^20 ≤ (2*d^3)^20*(Quotient.loss K*(values χ u N b).card^39) :=
  lift_triples (triple_lower hw hW o χ (b,b,b) hN) (mobius_count_small ww o χ b hf hs)

/-- All constants are uniform in H, its coset, the orbit and the field.
The affine conclusion also includes the improved exponent 6/11. -/
theorem ratio_cosets (weil : ∃ W : ℝ, 1 ≤ W ∧ IncompleteWeil W)
    (ww : ∃ K : ℕ, Quotient.WarrenWheeler K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) (a : (ZMod p)ˣ)
        (f : Ratio p) (x : ZMod p) (u : ℕ → ZMod p) (N : ℕ), Orbit f x u N →
        C * (H.index:ℝ)^12 * Real.sqrt p * Real.log (2*(p:ℝ)) ≤ N →
        let L := (N:ℝ)/(H.index:ℝ)^3
        let m := ((cosetValues H a u N).card:ℝ)
        (f.C = 0 → c * L^((8:ℝ)/15) ≤ m ∧ c * L^((6:ℝ)/11) ≤ m) ∧
        (f.mobius → c * L^((43:ℝ)/84) ≤ m) := by
  obtain ⟨W,hW,hw⟩ := weil
  obtain ⟨K,hK⟩ := ww
  let c₁ := (((2^8*686^2:ℕ):ℝ))⁻¹
  let c₂ := (((2^6*686:ℕ):ℝ))⁻¹
  let c₃ := (((2^43*Quotient.powerLoss K:ℕ):ℝ))⁻¹
  have hp := Quotient.powerLoss_pos K
  have hw' : 0 < W := by linarith
  refine ⟨6400*W, min (min c₁ c₂) c₃,by positivity,by unfold c₁ c₂ c₃; positivity,?_⟩
  intro p inst H a f x u N o hn
  letI : NeZero H.index := ⟨Subgroup.index_ne_zero_of_finite⟩
  let χ := subgroupLabel H
  let b := χ.val a
  have hl : Large N p H.index W := by
    unfold Large weilScale
    exact le_trans (le_of_eq (by ring)) hn
  dsimp only
  rw [o.coset_values H a]
  refine ⟨fun hf => ⟨?_,?_⟩,fun hf => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (show min (min c₁ c₂) c₃ ≤ c₁ from
      (min_le_left ..).trans (min_le_left ..)) (by positivity)) ?_
    simpa only [Nat.cast_ofNat] using scaled (by decide : 0 < 686^2) (by decide : 0 < 15)
      (affine_coset_eight_fifteenths (lewko p) hw hW o χ b hl hf)
  · refine le_trans (mul_le_mul_of_nonneg_right (show min (min c₁ c₂) c₃ ≤ c₂ from
      (min_le_left ..).trans (min_le_right ..)) (by positivity)) ?_
    simpa only [Nat.cast_ofNat] using scaled (by decide : 0 < 686) (by decide : 0 < 11)
      (affine_coset (lewko p) hw hW o χ b hl hf)
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) ?_
    simpa only [Nat.cast_ofNat] using scaled hp (by decide : 0 < 84)
      (mobius_coset hK hw hW o χ b hl hf)

end MerelyTrue.FiniteFieldValueSets.Coset
