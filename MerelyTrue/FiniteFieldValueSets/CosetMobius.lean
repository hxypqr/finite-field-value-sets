import MerelyTrue.FiniteFieldValueSets.CosetJoint
import MerelyTrue.FiniteFieldValueSets.QuotientBounds
import MerelyTrue.FiniteFieldValueSets.RatioDynamics

/-! # Distinct internal transitions in the Möbius branch -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

variable {p d N : ℕ} [Fact p.Prime] {f : Ratio p} {x : ZMod p} {u : ℕ → ZMod p}

/-- The paper's condition that f(t+1) = φ(f(t)), with all four Möbius
coefficients and the discriminant nonzero. -/
def Ratio.mobius (f : Ratio p) : Prop :=
  ∃ M : MobiusCoefficients (ZMod p), ∀ y, f.regular y → f.regular (y+1) →
    f.eval (y+1) = (M.alpha*f.eval y + M.beta) / (M.gamma*f.eval y + M.delta)

/-- An explicit test for the Möbius condition using only the four
coefficients of f. -/
theorem Ratio.mobius_of_coeffs (f : Ratio p) (hA : f.A ≠ 0) (hC : f.C ≠ 0)
    (h₁ : f.A*f.D-f.B*f.C-f.A*f.C ≠ 0)
    (h₂ : f.A*f.D-f.B*f.C+f.A*f.C ≠ 0) : f.mobius := by
  let Δ := f.A*f.D-f.B*f.C
  have hd : Δ ≠ 0 := f.det
  let M : MobiusCoefficients (ZMod p) :=
    ⟨Δ-f.A*f.C, f.A^2, -(f.C^2), Δ+f.A*f.C, h₁, pow_ne_zero _ hA,
      neg_ne_zero.mpr (pow_ne_zero _ hC), h₂, by
        rw [show (Δ-f.A*f.C)*(Δ+f.A*f.C) - f.A^2*(-(f.C^2)) = Δ^2 by ring]
        exact pow_ne_zero _ hd⟩
  refine ⟨M,fun y hy _ => ?_⟩
  have hden := hy.2
  have hnum : M.alpha*f.eval y + M.beta = Δ*(f.A*(y+1)+f.B)/(f.C*y+f.D) := by
    dsimp only [M,eval,Δ]
    field_simp
    ring
  have hdem : M.gamma*f.eval y + M.delta = Δ*(f.C*(y+1)+f.D)/(f.C*y+f.D) := by
    dsimp only [M,eval,Δ]
    field_simp
    ring
  rw [hnum,hdem,div_div_div_cancel_right₀ hden,mul_div_mul_left _ _ hd]
  rfl

lemma Orbit.ratio (o : Orbit f x u N) (n : ℕ) (hn : n < N+1) :
    sequenceRatio u n = f.eval (x+n) := by
  rw [sequenceRatio,o.step n hn,mul_div_cancel_right₀ _ (o.nz _ (by omega))]

lemma mobius_triples (o : Orbit f x u N) (χ : Label p d) (b : ZMod d) (hf : f.mobius) :
    ∃ M : MobiusCoefficients (ZMod p), (triples χ u N b).card ≤
      min (Quotient.count (values χ u N b) M) p := by
  obtain ⟨M,hM⟩ := hf
  refine ⟨M, le_min ?_ (o.triples_le χ b)⟩
  apply card_le_card_of_injOn _ _ (o.pair_inj χ b)
  intro i hi
  obtain ⟨hn,h₀,h₁,h₂⟩ := triple_data hi
  have hv := o.valid (i+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,← add_assoc] at hv
  have hr : sequenceRatio u (i+1) = (M.alpha*sequenceRatio u i + M.beta) /
      (M.gamma*sequenceRatio u i + M.delta) := by
    rw [o.ratio (i+1) (by omega),o.ratio i (by omega),Nat.cast_add,Nat.cast_one,← add_assoc]
    exact hM _ (o.valid _ (by omega)) hv
  have hd : M.gamma*sequenceRatio u i + M.delta ≠ 0 := by
    intro he
    rw [he,div_zero,o.ratio (i+1) (by omega)] at hr
    exact f.nonzero (o.valid _ (by omega)) hr
  obtain ⟨hvalid,hstep⟩ := mobiusTransition_eq_of_ratio_recurrence M u
    (o.nz i (by omega)) (o.nz (i+1) (by omega)) hd hr
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h₀,h₁⟩, hvalid, hstep.symm ▸ h₂⟩

lemma mobius_count {K : ℕ} (ww : Quotient.WarrenWheeler K)
    (o : Orbit f x u N) (χ : Label p d) (b : ZMod d) (hf : f.mobius) :
    (triples χ u N b).card^43 ≤ Quotient.powerLoss K*(values χ u N b).card^84 := by
  obtain ⟨M,hM⟩ := mobius_triples o χ b hf
  exact (Nat.pow_le_pow_left hM 43).trans
    (Quotient.explicit_bound ww _ M (o.values_nz χ b))

lemma mobius_count_small {K : ℕ} (ww : Quotient.WarrenWheeler K)
    (o : Orbit f x u N) (χ : Label p d) (b : ZMod d) (hf : f.mobius)
    (hs : (values χ u N b).card^2 ≤ p) :
    (triples χ u N b).card^20 ≤ Quotient.loss K*(values χ u N b).card^39 := by
  obtain ⟨M,hM⟩ := mobius_triples o χ b hf
  exact (Nat.pow_le_pow_left (hM.trans (min_le_left _ _)) 20).trans
    (Quotient.small_bound ww _ M (o.values_nz χ b) hs)

end MerelyTrue.FiniteFieldValueSets.Coset
