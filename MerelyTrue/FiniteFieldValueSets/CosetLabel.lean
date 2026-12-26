import MerelyTrue.FiniteFieldValueSets.CosetWeil

/-! # A residue label for any subgroup of the multiplicative group -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset

variable {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)

def quotientEquiv : ((ZMod p)ˣ ⧸ H) ≃* Multiplicative (ZMod H.index) :=
  (zmodCyclicMulEquiv (G := (ZMod p)ˣ ⧸ H) inferInstance).symm

def subgroupLabel : Label p H.index where
  val x := if hx : x = 0 then 0 else
    (quotientEquiv H (QuotientGroup.mk (Units.mk0 x hx))).toAdd
  mul x y hx hy := by
    have hxy := mul_ne_zero hx hy
    have he : Units.mk0 (x*y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
    rw [dif_neg hxy, dif_neg hx, dif_neg hy, he, QuotientGroup.mk_mul, map_mul]
    rfl
  onto z := by
    obtain ⟨c,hc⟩ := (quotientEquiv H).surjective (Multiplicative.ofAdd z)
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨a,a.ne_zero,?_⟩
    rw [dif_neg a.ne_zero,show Units.mk0 (a:ZMod p) a.ne_zero = a from Units.ext rfl,hc]
    rfl

theorem subgroupLabel_units (a : (ZMod p)ˣ) :
    (subgroupLabel H).val a = (quotientEquiv H (QuotientGroup.mk a)).toAdd := by
  simp only [subgroupLabel,dif_neg a.ne_zero]
  rw [show Units.mk0 (a:ZMod p) a.ne_zero = a from Units.ext rfl]

/-- Equality of labels means membership in the same H-coset. -/
theorem subgroupLabel_eq (a b : (ZMod p)ˣ) :
    (subgroupLabel H).val b = (subgroupLabel H).val a ↔ a⁻¹ * b ∈ H := by
  rw [subgroupLabel_units,subgroupLabel_units, Multiplicative.toAdd.injective.eq_iff,
    (quotientEquiv H).injective.eq_iff, eq_comm, QuotientGroup.eq]

/-- All elements of the coset aH, viewed in the field itself. -/
def cosetSet (a : (ZMod p)ˣ) : Set (ZMod p) :=
  {z | ∃ t : (ZMod p)ˣ, t ∈ H ∧ z = ↑(a*t)}

theorem mem_cosetSet_iff (a : (ZMod p)ˣ) {z : ZMod p} (hz : z ≠ 0) :
    z ∈ cosetSet H a ↔ (subgroupLabel H).val z = (subgroupLabel H).val a := by
  let b := Units.mk0 z hz
  change (∃ t : (ZMod p)ˣ, t ∈ H ∧ (b : ZMod p) = ↑(a*t)) ↔
    (subgroupLabel H).val b = (subgroupLabel H).val a
  rw [subgroupLabel_eq]
  constructor
  · rintro ⟨t,ht,he⟩
    rw [show b = a*t from Units.ext he, inv_mul_cancel_left]
    exact ht
  · intro h
    exact ⟨_,h,by rw [mul_inv_cancel_left]⟩

end MerelyTrue.FiniteFieldValueSets.Coset
