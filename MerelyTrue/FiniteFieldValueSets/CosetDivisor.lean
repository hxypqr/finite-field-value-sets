import Mathlib

/-! # Divisor test for shifted linear-fractional functions

A finite zero contributes its shift exponent and a finite pole subtracts
the corresponding exponent. We record the order modulo d directly, so the
test also covers integral orders when d = 0.
-/

namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

variable {p d : ℕ} [Fact p.Prime]

structure Ratio (p : ℕ) where
  A : ZMod p
  B : ZMod p
  C : ZMod p
  D : ZMod p
  det : A*D - B*C ≠ 0

namespace Ratio

def eval (f : Ratio p) (x : ZMod p) := (f.A*x + f.B) / (f.C*x + f.D)

def regular (f : Ratio p) (x : ZMod p) : Prop := f.A*x+f.B ≠ 0 ∧ f.C*x+f.D ≠ 0

theorem inj (f : Ratio p) {x y : ZMod p} (hx : f.regular x) (hy : f.regular y)
    (he : f.eval x = f.eval y) : x = y := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (f.A*f.D - f.B*f.C)*(x-y) = 0 from ?_)).resolve_left f.det
  linear_combination (div_eq_div_iff hx.2 hy.2).mp he

lemma nonzero (f : Ratio p) {x : ZMod p} (hx : f.regular x) : f.eval x ≠ 0 :=
  div_ne_zero hx.1 hx.2

/-- Extend the exponent vector by zero at every unused shift. -/
def extend (m : ℕ) (e : ℕ → ZMod d) (y : ZMod p) : ZMod d :=
  if y.val < m then e y.val else 0

/-- Finite-place orders of ∏ f(X+i)^eᵢ reduced modulo d. -/
def residue (f : Ratio p) (m : ℕ) (e : ℕ → ZMod d) (x : ZMod p) : ZMod d :=
  (if f.A = 0 then 0 else extend m e (-f.B/f.A - x)) -
  (if f.C = 0 then 0 else extend m e (-f.D/f.C - x))

lemma step_constant (c : ZMod p → ZMod d) (τ : ZMod p) (hτ : τ ≠ 0)
    (hs : ∀ y, c y = c (y+τ)) (y z : ZMod p) : c y = c z := by
  have h (n : ℕ) : c y = c (y+(n:ZMod p)*τ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hs (y+(n:ZMod p)*τ)]
      push_cast
      ring_nf
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hτ, add_sub_cancel]
    using h ((z-y)/τ).val

/-- A nontrivial coefficient on a proper interval forces a nonzero finite
order. In particular the product is not a constant times a d-th power. -/
theorem residue_witness (f : Ratio p) (m : ℕ) (hm : m < p) (e : ℕ → ZMod d)
    (he : ∃ i < m, e i ≠ 0) : ∃ x : ZMod p, f.residue m e x ≠ 0 := by
  obtain ⟨i,hi,hne⟩ := he
  have ha : extend m e (i : ZMod p) ≠ 0 := by
    simpa only [extend, ZMod.val_natCast_of_lt (hi.trans hm), if_pos hi] using hne
  have hz : extend m e (m : ZMod p) = 0 := by simp [extend, ZMod.val_natCast_of_lt hm]
  by_contra! hall
  simp only [residue, sub_eq_zero] at hall
  by_cases hA : f.A = 0
  · have hC : f.C ≠ 0 := by intro h; exact f.det (by simp [hA,h])
    have h := hall (-f.D/f.C - i)
    simp only [if_pos hA, if_neg hC, sub_sub_cancel] at h
    exact ha h.symm
  by_cases hC : f.C = 0
  · have h := hall (-f.B/f.A - i)
    simp only [if_neg hA, if_pos hC, sub_sub_cancel] at h
    exact ha h
  let τ := -f.D/f.C - (-f.B/f.A)
  have hτ : τ ≠ 0 := by
    intro h
    have hc := (div_eq_div_iff hC hA).mp (sub_eq_zero.mp h)
    apply f.det
    linear_combination -hc
  have hs (y : ZMod p) : extend m e y = extend m e (y+τ) := by
    have h := hall (-f.B/f.A - y)
    simp only [if_neg hA, if_neg hC, sub_sub_cancel] at h
    exact h.trans (congrArg (extend m e) (by unfold τ; ring))
  exact ha ((step_constant (extend m e) τ hτ hs i m).trans hz)

end Ratio
end MerelyTrue.FiniteFieldValueSets.Coset
