import MerelyTrue.FiniteFieldValueSets.CosetJoint
import MerelyTrue.FiniteFieldValueSets.SharpQuadratic

/-! # Affine ratios inside one multiplicative coset -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

variable {p d N : ℕ} [Fact p.Prime] {W : ℝ}
  {f : Ratio p} {x : ZMod p} {u : ℕ → ZMod p}

lemma Ratio.affine (f : Ratio p) (hf : f.C = 0) :
    ∃ s : ZMod p, s ≠ 0 ∧ ∀ y, f.eval (y+1) = f.eval y + s := by
  have ha : f.A ≠ 0 := by intro he; exact f.det (by simp [he,hf])
  have hd : f.D ≠ 0 := by intro he; exact f.det (by simp [he,hf])
  refine ⟨f.A/f.D, div_ne_zero ha hd, ?_⟩
  intro y
  simp only [eval,hf,zero_mul,zero_add]
  ring

lemma affine_triples (hST : SharpIncidence p) (o : Orbit f x u N)
    (χ : Label p d) (b : ZMod d) (hf : f.C = 0) :
    (triples χ u N b).card^6 ≤ 686*(values χ u N b).card^11 := by
  obtain ⟨s,hs,he⟩ := f.affine hf
  let t := fun i => s * u (i+1)
  let I := triples χ u N b
  let V := values χ u N b
  have ht : (I.image t).card ≤ V.card := by
    refine (card_le_card (t := V.image (s * ·)) ?_).trans card_image_le
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (triple_data hi).2.2.1
  have hi : Set.InjOn (fun i => (u i,t i)) (I : Set ℕ) := by
    intro i hi j hj hij
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj hij
    exact o.pair_inj χ b hi hj (Prod.ext h₀ (mul_left_cancel₀ hs h₁))
  have hstep (i : ℕ) (hi : i ∈ I) :
      u i ∈ V ∧ u i ≠ 0 ∧ quadraticCoeff (1/s^2) 0 0 (t i) ≠ 0 ∧
      t i + quadraticCoeff (1/s^2) 0 0 (t i) / u i ∈ V := by
    obtain ⟨hn,h₀,h₁,h₂⟩ := triple_data hi
    have h0 := o.nz i (by omega)
    have h1 := o.nz (i+1) (by omega)
    have hq : quadraticCoeff (1/s^2) 0 0 (t i) = (u (i+1))^2 := by
      simp only [t, quadraticCoeff, zero_mul, add_zero]
      field_simp
    rw [hq]
    refine ⟨h₀,h0,pow_ne_zero _ h1,?_⟩
    have hc : u (i+2) = t i + (u (i+1))^2 / u i := by
      unfold t
      rw [o.step (i+1) (by omega), Nat.cast_add, Nat.cast_one, ← add_assoc, he,
        o.step i (by omega)]
      field_simp
      ring
    rw [← hc]
    exact h₂
  have h := sharp_quadratic_transitions hST I V u t (1/s^2) 0 0
    (div_ne_zero one_ne_zero (pow_ne_zero _ hs)) ht hi hstep
  rw [min_eq_left (o.triples_le χ b)] at h
  exact h

lemma lift_triples {M a B : ℕ} (hn : N ≤ 2*d^3*M) (h : M^a ≤ B) :
    N^a ≤ (2*d^3)^a*B := by
  refine (Nat.pow_le_pow_left hn a).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ h

variable [NeZero d]

/-- In fact the affine conclusion has exponent 6/11. -/
theorem affine_coset (hST : SharpIncidence p)
    (hw : IncompleteWeil W) (hW : 1 ≤ W) (o : Orbit f x u N) (χ : Label p d)
    (b : ZMod d) (hN : Large N p d W) (hf : f.C = 0) :
    N^6 ≤ (2*d^3)^6*(686*(values χ u N b).card^11) :=
  lift_triples (triple_lower hw hW o χ (b,b,b) hN) (affine_triples hST o χ b hf)

/-- The 8/15 exponent in the introduction, in cleared form. -/
theorem affine_coset_eight_fifteenths (hST : SharpIncidence p)
    (hw : IncompleteWeil W) (hW : 1 ≤ W) (o : Orbit f x u N) (χ : Label p d)
    (b : ZMod d) (hN : Large N p d W) (hf : f.C = 0) :
    N^8 ≤ (2*d^3)^8*(686^2*(values χ u N b).card^15) := by
  apply lift_triples (triple_lower hw hW o χ (b,b,b) hN)
  let m := (values χ u N b).card
  let M := (triples χ u N b).card
  have h : M^6 ≤ 686*m^11 := affine_triples hST o χ b hf
  change M^8 ≤ 686^2*m^15
  by_cases hm : m = 0
  · simp [hm] at h
    simp [h]
  have hs : M^2 ≤ 686*m^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← pow_mul, mul_pow, ← pow_mul]
    exact h.trans (Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) (by decide)))
  rw [show M^8 = M^6*M^2 by ring]
  exact (Nat.mul_le_mul h hs).trans_eq (by ring)

end MerelyTrue.FiniteFieldValueSets.Coset
