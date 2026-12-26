import Mathlib
import MerelyTrue.FiniteFieldValueSets.MobiusCounting

/-! The quotient surface from Section 4.2.  Slicing in the first coordinate
reduces the exceptional parameters to roots of two affine expressions. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset MobiusMatrix
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]


open Polynomial in
private lemma quad_bound (V : Finset F) (a b c : F) (h : a ≠ 0 ∨ c ≠ 0) :
    (V.filter fun x => a*x^2 + b*x + c = 0).card ≤ 2 := by
  let P : F[X] := C a * X^2 + C b * X + C c
  have hp : P ≠ 0 := by
    intro hz
    rcases h with ha | hc
    · apply ha
      simpa [P] using congrArg (fun q : F[X] => q.coeff 2) hz
    · apply hc
      simpa [P] using congrArg (fun q : F[X] => q.eval 0) hz
  have hs : (V.filter fun x => a*x^2+b*x+c = 0) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    simpa [P] using (mem_filter.mp hx).2
  exact (card_le_card hs).trans (P.roots.toFinset_card_le.trans
    ((Polynomial.card_roots' P).trans Polynomial.natDegree_quadratic_le))

private lemma lin_bound (V : Finset F) (a b : F) (h : a ≠ 0 ∨ b ≠ 0) :
    (V.filter fun x => a*x+b = 0).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at h1
    exact (h.resolve_left (not_not.mpr hz)) h1
  exact mul_left_cancel₀ ha (add_right_cancel (h1.trans h2.symm))

omit [Field F] in
private lemma grid_bound (V : Finset F) (E : Finset F) (p : F → F → Prop)
    [DecidableRel p] (he : E.card ≤ 2)
    (hgood : ∀ b ∈ V, b ∉ E → (V.filter fun a => p a b).card ≤ 2) :
    ((V ×ˢ V).filter fun z => p z.1 z.2).card ≤ 4 * V.card := by
  rw [card_filter, sum_product_right]
  simp only [← card_filter]
  calc
    _ ≤ ∑ b ∈ V, (2 + if b ∈ E then V.card else 0) := by
      refine sum_le_sum fun b hb => ?_
      by_cases h : b ∈ E
      · rw [if_pos h]
        exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · rw [if_neg h, add_zero]
        exact hgood b hb h
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      have h := (card_le_card (show V ∩ E ⊆ E from inter_subset_right)).trans he
      nlinarith

def base (F : Type) [Field F] : MobiusMatrix F := ⟨1,0,0,1⟩

private def eqn (k l c d : F) (g : MobiusMatrix F) (a b : F) : F :=
  (g.m11*k*b^2 + (g.m11-1)*l*a*b + g.m12*d*(b-a)) *
    (g.m21*c*(a-b)*b + g.m22*k*a + (g.m22-1)*l*b) - k^2*a*b^2

set_option maxHeartbeats 800000 in
private lemma eqn_count (V : Finset F) (hv : ∀ a ∈ V, a ≠ 0)
    (k l c d : F) (hk : k ≠ 0) (hl : l ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (g : MobiusMatrix F) (hdet : g.det = 1) (hg : g ≠ base F) :
    ((V ×ˢ V).filter fun z => eqn k l c d g z.1 z.2 = 0).card ≤ 4*V.card := by
  let A := (g.m11-1)*l
  let B := -(g.m12*d)
  let U := g.m21*c
  let W := g.m22*k
  let S := V.filter fun b => A*b+B=0
  let T := V.filter fun b => U*b+W=0
  let E := if g.m11 = 1 ∧ g.m12 = 0 then ∅ else S ∪ T
  have he : E.card ≤ 2 := by
    unfold E
    split
    · simp
    next ht =>
      have h1 : A ≠ 0 ∨ B ≠ 0 := by
        by_cases ha : g.m11 = 1
        · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero (fun h => ht ⟨ha,h⟩) hd))
        exact Or.inl (mul_ne_zero (sub_ne_zero.mpr ha) hl)
      have h2 : U ≠ 0 ∨ W ≠ 0 := by
        by_cases hu : g.m21 = 0
        · have hw : g.m22 ≠ 0 := by
            intro hw
            simp [det, hu, hw] at hdet
          exact Or.inr (mul_ne_zero hw hk)
        exact Or.inl (mul_ne_zero hu hc)
      exact (card_union_le S T).trans (Nat.add_le_add (lin_bound V A B h1) (lin_bound V U W h2))
  refine grid_bound V E (fun a b => eqn k l c d g a b = 0) he ?_
  intro b hb hbe
  let X := g.m11*k*b^2+g.m12*d*b
  let Y := -(g.m21*c*b^2)+(g.m22-1)*l*b
  let a₂ := (A*b+B)*(U*b+W)
  let a₁ := X*(U*b+W)+(A*b+B)*Y-k^2*b^2
  have hq : a₂ ≠ 0 ∨ X*Y ≠ 0 := by
    by_cases h : g.m11 = 1 ∧ g.m12 = 0
    · have hv' : g.m22 = 1 := by simpa [det, h.1, h.2] using hdet
      have hu : g.m21 ≠ 0 := by
        intro hu
        apply hg
        ext <;> simp [base, h.1, h.2, hv', hu]
      right
      simp [X, Y, h.1, h.2, hv', hu, hc, hk, hv b hb]
    · rw [show E = S ∪ T from if_neg h] at hbe
      exact Or.inl (mul_ne_zero
        (fun ha => hbe (mem_union_left _ (mem_filter.mpr ⟨hb,ha⟩)))
        (fun hu => hbe (mem_union_right _ (mem_filter.mpr ⟨hb,hu⟩))))
  have hi (a : F) : eqn k l c d g a b = a₂*a^2+a₁*a+X*Y := by
    unfold eqn a₂ a₁ X Y A B U W
    ring
  refine le_trans (card_le_card ?_) (quad_bound V a₂ a₁ (X*Y) hq)
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (hi a).symm.trans (mem_filter.mp ha).2⟩

def k (C : MobiusCoefficients F) := C.alpha*C.delta/C.discriminant
def l (C : MobiusCoefficients F) := -(C.beta*C.gamma)/C.discriminant
def c (C : MobiusCoefficients F) := C.alpha*C.beta/C.discriminant
def d (C : MobiusCoefficients F) := C.gamma*C.delta/C.discriminant

def surface (C : MobiusCoefficients F) (M : MobiusMatrix F) : Prop :=
  (M.m11 - l C)*(M.m22 - l C) = k C ^ 2

omit [DecidableEq F] in
lemma on_surface (C : MobiusCoefficients F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    surface C (H C a b) := by
  simp only [surface, k, l, H]
  field_simp [ha,hb,C.discriminant_ne]
  ring

omit [DecidableEq F] in
private lemma on_translated (C : MobiusCoefficients F) (g : MobiusMatrix F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hs : surface C (g.mul (H C a b))) :
    eqn (k C) (l C) (c C) (d C) g a b = 0 := by
  have step :
      eqn (k C) (l C) (c C) (d C) g a b =
      a*b^2*(((g.mul (H C a b)).m11-l C)*((g.mul (H C a b)).m22-l C)-k C^2) := by
    simp only [eqn, k,l,c,d,H,MobiusMatrix.mul]
    field_simp [ha,hb,C.discriminant_ne]
    ring
  rw [step, show ((g.mul (H C a b)).m11-l C)*((g.mul (H C a b)).m22-l C)=k C^2 from hs,
    sub_self, mul_zero]

lemma surface_overlap (V : Finset F) (C : MobiusCoefficients F) (hv : ∀ a ∈ V, a ≠ 0)
    (S : Finset (MobiusMatrix F)) (hs : S ⊆ HSet V C)
    (g : MobiusMatrix F) (hdet : g.det = 1) (hg : g ≠ base F) :
    (S.filter fun M => surface C (g.mul M)).card ≤ 4 * V.card := by
  refine le_trans ?_ (eqn_count V hv (k C) (l C) (c C) (d C)
    (div_ne_zero (mul_ne_zero C.alpha_ne_zero C.delta_ne_zero) C.discriminant_ne)
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero C.beta_ne_zero C.gamma_ne_zero)) C.discriminant_ne)
    (div_ne_zero (mul_ne_zero C.alpha_ne_zero C.beta_ne_zero) C.discriminant_ne)
    (div_ne_zero (mul_ne_zero C.gamma_ne_zero C.delta_ne_zero) C.discriminant_ne) g hdet hg)
  apply Finset.card_le_card_of_surjOn (fun z : F × F => H C z.1 z.2)
  intro M hM
  obtain ⟨hM1,hM2⟩ := mem_filter.mp hM
  obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp (hs hM1)
  have hab := (mem_filter.mp hz).1
  have hh := mem_product.mp hab
  exact ⟨(a,b),mem_filter.mpr ⟨hab,on_translated C g (hv a hh.1) (hv b hh.2) hM2⟩, rfl⟩

end MerelyTrue.FiniteFieldValueSets.Quotient
