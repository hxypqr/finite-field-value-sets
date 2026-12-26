import MerelyTrue.FiniteFieldValueSets.CosetJoint
import MerelyTrue.FiniteFieldValueSets.CosetLabel

/-! # Coset statements in the multiplicative group of the prime field -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset
open scoped Classical

variable {p N : ℕ} [Fact p.Prime] {W : ℝ}
  {f : Ratio p} {x : ZMod p} {u : ℕ → ZMod p}

def cosetValues (H : Subgroup (ZMod p)ˣ) (a : (ZMod p)ˣ) (u : ℕ → ZMod p) (N : ℕ) :=
  ((range (N+2)).image u).filter fun z => z ∈ cosetSet H a

def cosetTriples (H : Subgroup (ZMod p)ˣ) (a b c : (ZMod p)ˣ) (u : ℕ → ZMod p) (N : ℕ) :=
  (range N).filter fun n =>
    u n ∈ cosetSet H a ∧ u (n+1) ∈ cosetSet H b ∧ u (n+2) ∈ cosetSet H c

lemma Orbit.coset_values (o : Orbit f x u N) (H : Subgroup (ZMod p)ˣ) (a : (ZMod p)ˣ) :
    cosetValues H a u N = values (subgroupLabel H) u N ((subgroupLabel H).val a) := by
  apply filter_congr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact mem_cosetSet_iff H a (o.nz _ (mem_range.mp hi))

lemma Orbit.coset_triples (o : Orbit f x u N) (H : Subgroup (ZMod p)ˣ) (a b c : (ZMod p)ˣ) :
    cosetTriples H a b c u N = hits N ((subgroupLabel H).val ∘ u)
      ((subgroupLabel H).val a,(subgroupLabel H).val b,(subgroupLabel H).val c) := by
  apply filter_congr
  intro i hi
  have := mem_range.mp hi
  simp only [Function.comp_apply, mem_cosetSet_iff H a (o.nz i (by omega)),
    mem_cosetSet_iff H b (o.nz (i+1) (by omega)),
    mem_cosetSet_iff H c (o.nz (i+2) (by omega))]

/-- Joint equidistribution in three arbitrary cosets of H. The fourth
root of the right side is O(N^(3/4) p^(1/8) log(2p)^(1/4)). -/
theorem joint_subgroup (hw : IncompleteWeil W) (hW : 1 ≤ W)
    (o : Orbit f x u N) (H : Subgroup (ZMod p)ˣ) (a b c : (ZMod p)ˣ) :
    ((cosetTriples H a b c u N).card - (N:ℝ) / (H.index:ℝ)^3)^4 ≤
      400*(N:ℝ)^3 * weilScale W p := by
  letI : NeZero H.index := ⟨Subgroup.index_ne_zero_of_finite⟩
  rw [o.coset_triples H a b c]
  exact joint_cosets hw hW o _ _

end MerelyTrue.FiniteFieldValueSets.Coset
