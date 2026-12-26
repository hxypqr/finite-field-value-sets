import MerelyTrue.FiniteFieldValueSets.QuotientSurface

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset MobiusMatrix
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]


/-- The other determinant-one lift of the same projective map. -/
def opp (A : MobiusMatrix F) : MobiusMatrix F :=
  ⟨-A.m11,-A.m12,-A.m21,-A.m22⟩

omit [DecidableEq F] in
@[simp] lemma opp_opp (A : MobiusMatrix F) : opp (opp A) = A := by
  ext <;> simp [opp]

omit [DecidableEq F] in
@[simp] lemma opp_det (A : MobiusMatrix F) : (opp A).det = A.det := by
  simp [opp,det]

omit [DecidableEq F] in
lemma opp_mul (A B : MobiusMatrix F) : (opp A).mul B = opp (A.mul B) := by
  ext <;> simp [opp,MobiusMatrix.mul] <;> ring

def separated (Q : Finset (MobiusMatrix F)) : Prop :=
  ∀ A ∈ Q, ∀ B ∈ Q, opp A = B → A = B

omit [DecidableEq F] in
lemma opp_injective : Function.Injective (opp : MobiusMatrix F → MobiusMatrix F) :=
  Function.LeftInverse.injective (g := opp) opp_opp

lemma transversal (S : Finset (MobiusMatrix F)) :
    ∃ Q ⊆ S, separated Q ∧ S ⊆ Q ∪ Q.image opp := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp [separated],empty_subset _⟩
  | @insert a S _ ih =>
    obtain ⟨Q,hq,hsep,hcov⟩ := ih
    by_cases h : opp a ∈ Q
    · exact ⟨Q, hq.trans (subset_insert ..), hsep, insert_subset
        (mem_union_right _ (mem_image.mpr ⟨opp a,h,opp_opp a⟩)) hcov⟩
    refine ⟨insert a Q, insert_subset_insert a hq, ?_, ?_⟩
    · intro A hA B hB hAB
      rcases mem_insert.mp hA with rfl | ha <;> rcases mem_insert.mp hB with rfl | hb
      · rfl
      · exact False.elim (h (hAB.symm ▸ hb))
      · exact False.elim (h (by rw [← hAB, opp_opp]; exact ha))
      · exact hsep A ha B hb hAB
    · apply insert_subset (mem_union_left _ (mem_insert_self ..))
      exact hcov.trans (union_subset_union (subset_insert ..)
        (image_subset_image (subset_insert ..)))

lemma incidence_opp (V : Finset F) (A : MobiusMatrix F) :
    matrixIncidence V (opp A) = matrixIncidence V A := by
  unfold matrixIncidence matrixCurvePoints
  congr 1
  apply filter_congr
  intro z _
  simp only [bourgainCurve,opp]
  constructor <;> intro h <;> linear_combination -h

lemma incidence_cover (V : Finset F) {S Q : Finset (MobiusMatrix F)}
    (hc : S ⊆ Q ∪ Q.image opp) :
    matrixSetIncidence V S ≤ 2 * matrixSetIncidence V Q := by
  unfold matrixSetIncidence
  refine (sum_le_sum_of_subset hc).trans ?_
  have h := sum_union_inter (s₁ := Q) (s₂ := Q.image opp) (f := matrixIncidence V)
  rw [sum_image opp_injective.injOn] at h
  simp only [incidence_opp] at h
  omega

/-- For determinant-one lifts this matrix represents M N⁻¹. -/
def rel (M N : MobiusMatrix F) : MobiusMatrix F :=
  M.mul ⟨N.m22,-N.m12,-N.m21,N.m11⟩

omit [DecidableEq F] in
lemma rel_det {M N : MobiusMatrix F} (hm : M.det = 1) (hn : N.det = 1) :
    (rel M N).det = 1 := by
  rw [show (rel M N).det = M.det * N.det by
    simp only [det,rel,MobiusMatrix.mul];ring, hm, hn, one_mul]

omit [DecidableEq F] in
lemma rel_right (M N : MobiusMatrix F) (hn : N.det = 1) : (rel M N).mul N = M := by
  unfold det at hn
  ext <;> simp only [rel,MobiusMatrix.mul]
  · linear_combination M.m11 * hn
  · linear_combination M.m12 * hn
  · linear_combination M.m21 * hn
  · linear_combination M.m22 * hn

/-- Number of ordered pairs of projective maps in Q with quotient represented by g,
when Q has exactly one determinant-one representative per map. -/
def overlap (Q : Finset (MobiusMatrix F)) (g : MobiusMatrix F) : ℕ :=
  (Q.filter fun A => g.mul A ∈ Q ∨ (opp g).mul A ∈ Q).card

/-- The projective quotient energy. The outer pair fixes a quotient and
the inner overlap counts every second pair with that quotient exactly once. -/
def energy (Q : Finset (MobiusMatrix F)) : ℕ :=
  ∑ M ∈ Q, ∑ N ∈ Q, overlap Q (rel M N)

variable (V : Finset F) (C : MobiusCoefficients F)

lemma hset_props (hv : ∀ a ∈ V, a ≠ 0) {A : MobiusMatrix F} (ha : A ∈ HSet V C) :
    A.det = 1 ∧ surface C A ∧ A.m21 ≠ 0 := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ha
  obtain ⟨hprod,hne⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hprod
  have h1 := hv a ha
  have h2 := hv b hb
  refine ⟨det_H C h1 h2,on_surface C h1 h2,?_⟩
  exact div_ne_zero (mul_ne_zero (mul_ne_zero C.gamma_ne_zero C.delta_ne_zero)
    (div_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (mul_ne_zero h1 h2))) C.discriminant_ne

lemma card_hset_le : (HSet V C).card ≤ V.card^2 := by
  refine (Finset.card_image_le.trans (card_filter_le _ _)).trans_eq ?_
  rw [card_product, sq]

lemma overlap_bound (hv : ∀ a ∈ V, a ≠ 0) (Q : Finset (MobiusMatrix F))
    (hq : Q ⊆ HSet V C) (hsep : separated Q)
    {M N : MobiusMatrix F} (hm : M ∈ Q) (hn : N ∈ Q) (hne : M ≠ N) :
    overlap Q (rel M N) ≤ 8 * V.card := by
  have dm := (hset_props V C hv (hq hm)).1
  have dn := (hset_props V C hv (hq hn)).1
  have hd := rel_det dm dn
  have h1 : rel M N ≠ base F := by
    intro h
    have hs := rel_right M N dn
    rw [h] at hs
    apply hne
    simpa [base,MobiusMatrix.mul] using hs.symm
  have h2 : opp (rel M N) ≠ base F := by
    intro h
    have hs : (opp (rel M N)).mul N = opp M := by rw [opp_mul,rel_right M N dn]
    rw [h] at hs
    exact hne (hsep M hm N hn (by simpa [base,MobiusMatrix.mul] using hs.symm))
  have hA := surface_overlap V C hv Q hq (rel M N) hd h1
  have hB := surface_overlap V C hv Q hq (opp (rel M N)) (by rw [opp_det,hd]) h2
  rw [show 8 * V.card = 4 * V.card + 4 * V.card by omega]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add hA hB))
  intro A ha
  obtain ⟨ha,h | h⟩ := mem_filter.mp ha
  · exact mem_union_left _ (mem_filter.mpr ⟨ha, (hset_props V C hv (hq h)).2.1⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨ha, (hset_props V C hv (hq h)).2.1⟩)

lemma energy_bound (hv : ∀ a ∈ V, a ≠ 0) (Q : Finset (MobiusMatrix F))
    (hq : Q ⊆ HSet V C) (hsep : separated Q) :
    energy Q ≤ 9 * V.card^5 := by
  have hc := (card_le_card hq).trans (card_hset_le V C)
  calc
    _ ≤ ∑ _ ∈ Q, (Q.card + Q.card * (8 * V.card)) := by
      refine sum_le_sum fun M hm => ?_
      calc
        _ ≤ ∑ N ∈ Q, ((if M = N then Q.card else 0) + 8 * V.card) := by
          refine sum_le_sum fun N hn => ?_
          split
          next => exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
          next h => simpa using overlap_bound V C hv Q hq hsep hm hn h
        _ = _ := by rw [sum_add_distrib,sum_ite_eq,if_pos hm,sum_const,smul_eq_mul]
    _ ≤ V.card^2 * (V.card^2 + V.card^2 * (8 * V.card)) := by
      rw [sum_const,smul_eq_mul]
      gcongr
    _ ≤ _ := by
      by_cases h : V.card = 0
      · simp [h]
      have h4 : V.card^4 ≤ V.card^5 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith

end MerelyTrue.FiniteFieldValueSets.Quotient
