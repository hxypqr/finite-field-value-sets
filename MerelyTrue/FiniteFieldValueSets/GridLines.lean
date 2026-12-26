import MerelyTrue.FiniteFieldValueSets.GridCoprime
import MerelyTrue.FiniteFieldValueSets.SharpGraph

/-! Embed the integer grid and its visible directions in the prime plane. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Grid
open MerelyTrue.FactorialResidues Finset
open scoped Classical

def grid (p m : ℕ) : Finset (ZMod p) :=
  (Icc 1 m).image (Nat.cast : ℕ → ZMod p)

def intercepts (m q : ℕ) := Ico (-((m*q:ℕ):ℤ)) (((m*q:ℕ):ℤ))

variable {p m q : ℕ} [Fact p.Prime]

def slope (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) : ZMod p := z.1 / (z.2:ZMod p)

def lines (p : ℕ) [Fact p.Prime] (m q : ℕ) : Finset (AffineLineData (ZMod p)) :=
  (directions q ×ˢ intercepts m q).image fun z =>
    ⟨slope p z.1,(z.2:ZMod p)/(z.1.2:ZMod p)⟩

omit [Fact p.Prime] in
lemma grid_size (h : m < p) : (grid p m).card = m := by
  unfold grid
  rw [card_image_of_injOn,Nat.card_Icc,Nat.add_sub_cancel]
  intro i hi j hj he
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
    ((mem_Icc.mp hi).2.trans_lt h) ((mem_Icc.mp hj).2.trans_lt h)

lemma lines_size (h : q^3 ≤ m) : (lines p m q).card ≤ 2*m^2 := by
  have hd : (directions q).card ≤ q^2 := by
    unfold directions
    apply (card_filter_le _ _).trans
    simp [sq]
  have hi : (intercepts m q).card = 2*(m*q) := by
    rw [intercepts,Int.card_Ico]
    omega
  apply card_image_le.trans
  rw [card_product,hi]
  apply (Nat.mul_le_mul_right _ hd).trans
  calc
    _ = 2*m*q^3 := by ring
    _ ≤ 2*m*m := Nat.mul_le_mul_left _ h
    _ = _ := by ring

private lemma nz {x : ℕ} (h : q < p) (hx : x ∈ Icc 1 q) : (x:ZMod p) ≠ 0 := by
  intro he
  exact ((mem_Icc.mp hx).2.trans_lt h).not_ge (Nat.le_of_dvd (mem_Icc.mp hx).1
    ((ZMod.natCast_eq_zero_iff _ _).mp he))

lemma slopes_ne (h : q < p) (l : AffineLineData (ZMod p)) (hl : l ∈ lines p m q) :
    l.slope ≠ 0 := by
  obtain ⟨⟨z,c⟩,hz,rfl⟩ := mem_image.mp hl
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_product.mp hz).1).1
  exact div_ne_zero (nz h ha) (nz h hb)

lemma slope_injective (h : q < p) (hs : q^2 < p) :
    Set.InjOn (slope p) (directions q : Set (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨hab,hcop⟩ := mem_filter.mp hab
  obtain ⟨hcd,hcop'⟩ := mem_filter.mp hcd
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  have he' : ((a*d:ℕ):ZMod p) = ((c*b:ℕ):ZMod p) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact (div_eq_div_iff (nz h hb) (nz h hd)).mp he
  rw [sq] at hs
  have hh := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he').eq_of_lt_of_lt
    ((Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hd).2).trans_lt hs)
    ((Nat.mul_le_mul (mem_Icc.mp hc).2 (mem_Icc.mp hb).2).trans_lt hs)
  have hac : a = c := Nat.dvd_antisymm
    (Nat.Coprime.dvd_of_dvd_mul_right hcop ⟨d,hh.symm⟩)
    (Nat.Coprime.dvd_of_dvd_mul_right hcop' ⟨b,hh⟩)
  change Nat.Coprime a b at hcop
  subst c
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_Icc.mp ha).1 hh.symm)

private def through (z : ℕ × ℕ) (u : ZMod p × ZMod p) : AffineLineData (ZMod p) :=
  ⟨slope p z,u.2 - slope p z * u.1⟩

private lemma through_mem (h : q < p) {z : ℕ × ℕ} (hz : z ∈ directions q)
    {u : ZMod p × ZMod p} (hu : u ∈ grid p m ×ˢ grid p m) :
    through z u ∈ lines p m q := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
  rcases u with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := mem_product.mp hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  let c := ((z.2*j:ℕ):ℤ) - ((z.1*i:ℕ):ℤ)
  have hb' := nz h hb
  refine mem_image.mpr ⟨(z,c),mem_product.mpr ⟨hz,?_⟩,?_⟩
  · have h1 := Nat.mul_le_mul (mem_Icc.mp hi).2 (mem_Icc.mp ha).2
    have h2 := Nat.mul_le_mul (mem_Icc.mp hj).2 (mem_Icc.mp hb).2
    rw [Nat.mul_comm i] at h1
    rw [Nat.mul_comm j] at h2
    have h3 := Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hi).1
    exact mem_Ico.mpr (by unfold c; constructor <;> omega)
  · refine AffineLineData.ext ?_ ?_
    · rfl
    simp only [through,slope,c,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    field_simp

theorem grid_incidences (h : q < p) (hs : q^2 < p) :
    (directions q).card * (grid p m).card^2 ≤
      ∑ l ∈ lines p m q, affineLineIncidence (grid p m) l := by
  let A := grid p m
  let S := directions q ×ˢ (A ×ˢ A)
  let F := fun z : (ℕ × ℕ) × (ZMod p × ZMod p) => (z.2,sharpGraph (through z.1 z.2))
  have hc : S.card = (directions q).card * (grid p m).card^2 := by simp [S,A,sq]
  rw [← sharpGraph_count,← hc]
  apply card_le_card_of_injOn F
  · rintro ⟨z,u⟩ hzu
    obtain ⟨hz,hu⟩ := mem_product.mp hzu
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_image_of_mem _
      (through_mem h hz hu)⟩,?_⟩
    rw [show (F (z,u)).1 = (u.1,u.2) from rfl,show (F (z,u)).2 = sharpGraph (through z u)
      from rfl,sharpGraph_mem]
    simp [through,AffineLineData.eval]
  · rintro ⟨z,u⟩ hzu ⟨z',u'⟩ hzu' he
    have he' := sharpGraph_injective (congrArg Prod.snd he)
    exact Prod.ext (slope_injective h hs (mem_product.mp hzu).1 (mem_product.mp hzu').1
      (congrArg AffineLineData.slope he')) (congrArg Prod.fst he)

end MerelyTrue.FiniteFieldValueSets.Grid
