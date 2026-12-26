import MerelyTrue.FiniteFieldValueSets.AffineCounting
import MerelyTrue.FiniteFieldValueSets.Incidence

/-! # Graph lines as affine subspaces

Convert the graph-incidence convention of the transition argument
to the point-line convention of SharpIncidence.
-/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets
open MerelyTrue.FactorialResidues Finset
open scoped Classical

variable {F : Type} [Field F]

def sharpGraph (l : AffineLineData F) : AffineSubspace F (F × F) :=
  AffineSubspace.mk' ((0 : F), l.intercept) (Submodule.span F {((1 : F), l.slope)})

lemma sharpGraph_dim (l : AffineLineData F) :
    Module.finrank F (sharpGraph l).direction = 1 := by
  rw [sharpGraph, AffineSubspace.direction_mk']
  exact finrank_span_singleton (by simp)

lemma sharpGraph_mem (l : AffineLineData F) (x y : F) :
    (x,y) ∈ sharpGraph l ↔ y = l.eval x := by
  rw [sharpGraph, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq,
    exists_eq_left, AffineLineData.eval]
  constructor <;> intro h <;> linear_combination -h

lemma sharpGraph_injective : Function.Injective (sharpGraph (F := F)) := by
  intro l g h
  have he (x : F) : l.eval x = g.eval x := by
    rw [← sharpGraph_mem, ← h, sharpGraph_mem]
  have hb : l.intercept = g.intercept := by simpa [AffineLineData.eval] using he 0
  exact AffineLineData.ext (by simpa [AffineLineData.eval, hb] using he 1) hb

variable [DecidableEq F]

lemma sharpGraph_count (A : Finset F) (L : Finset (AffineLineData F)) :
    (((A ×ˢ A) ×ˢ L.image sharpGraph).filter (fun z => z.1 ∈ z.2)).card =
      ∑ l ∈ L, affineLineIncidence A l := by
  rw [card_filter, sum_product_right, sum_image sharpGraph_injective.injOn]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_product, affineLineIncidence, card_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [sharpGraph_mem]
  simp

theorem sharpGraph_bound {p : ℕ} [Fact p.Prime] (hST : SharpIncidence p)
    (A : Finset (ZMod p)) (L : Finset (AffineLineData (ZMod p))) :
    (∑ l ∈ L, (affineLineIncidence A l : ℝ)) ≤
      3 * ((A.card : ℝ)^2 * (L.card : ℝ)) ^ ((2 : ℝ)/3) +
      (A.card : ℝ)^2 + L.card + (A.card : ℝ)^2 * L.card / p := by
  have h := hST (A ×ˢ A) (L.image sharpGraph) (by
    intro l hl
    obtain ⟨g, _, rfl⟩ := mem_image.mp hl
    exact sharpGraph_dim g)
  rw [sharpGraph_count, card_image_of_injective _ sharpGraph_injective, card_product,
    Nat.cast_mul, ← pow_two, Nat.cast_sum] at h
  exact h

end MerelyTrue.FiniteFieldValueSets
