import MerelyTrue.FiniteFieldValueSets.SelfPower

/-! Counting admissible parameters for the coset estimate, §5.1. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter
open scoped Classical

/-- The classical Pólya–Vinogradov input, restricted to intervals
which avoid zero. Additive notation on units makes the characters multiplicative. -/
def PolyaVinogradov : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime]
    (χ : AddChar (Additive (ZMod p)ˣ) ℂ), χ ≠ 0 → ∀ (a : ZMod p)
    (J : ℕ), J ≤ p → ∀ F : ℕ → (ZMod p)ˣ, (∀ j < J, (F j : ZMod p) = a+j) →
    ‖∑ j ∈ range J, χ (Additive.ofMul (F j))‖ ≤ C*(p:ℝ)^(1/2:ℝ)*Real.log p

lemma count_zero {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (J : ℕ)
    (f : ℕ → G) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ χ : AddChar G ℂ, χ ≠ 0 → ‖∑ j ∈ range J, χ (f j)‖ ≤ E) :
    (J:ℝ) ≤ Fintype.card G * (((range J).filter fun j => f j = 0).card : ℝ) +
      Fintype.card G * E := by
  let S := (range J).filter fun j => f j = 0
  let F := fun χ : AddChar G ℂ => ∑ j ∈ range J, χ (f j)
  have hsum : ∑ χ, F χ = Fintype.card G * (S.card:ℂ) := by
    unfold F S
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have hzero : F 0 = J := by simp [F]
  have hnorm : ‖∑ χ ∈ univ.erase (0 : AddChar G ℂ), F χ‖ ≤ Fintype.card G * E := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_card_nsmul _ _ E (fun χ hχ => h χ (mem_erase.mp hχ).1)).trans
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hE
    exact_mod_cast (card_le_univ _).trans_eq AddChar.card_eq
  have he := sum_erase_add univ F (mem_univ (0 : AddChar G ℂ))
  rw [hzero,hsum] at he
  have hh := norm_sub_le (Fintype.card G * (S.card:ℂ)) (∑ χ ∈ univ.erase 0, F χ)
  rw [← he,add_sub_cancel_left,Complex.norm_natCast,he,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast] at hh
  exact hh.trans (add_le_add le_rfl hnorm)

variable {p : ℕ} [Fact p.Prime]

def quotientLabel (H : Subgroup (ZMod p)ˣ) :
    Additive (ZMod p)ˣ →+ Additive ((ZMod p)ˣ ⧸ H) :=
  MonoidHom.toAdditive (QuotientGroup.mk' H)

lemma label_surj (H : Subgroup (ZMod p)ˣ) : Function.Surjective (quotientLabel H) := by
  intro y
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective H y.toMul
  exact ⟨Additive.ofMul u,congrArg Additive.ofMul hu⟩

def position (H : Subgroup (ZMod p)ˣ) (y : (ZMod p)ˣ ⧸ H) (d j : ℕ) :=
  quotientLabel H (Additive.ofMul (unit p (1+d*j))) - Additive.ofMul y

lemma position_zero (H : Subgroup (ZMod p)ˣ) (y : (ZMod p)ˣ ⧸ H) (d j : ℕ) :
    position H y d j = 0 ↔ QuotientGroup.mk' H (unit p (1+d*j)) = y := by
  unfold position
  rw [sub_eq_zero]
  exact Additive.ofMul.injective.eq_iff

lemma position_fourier (H : Subgroup (ZMod p)ˣ) (y : (ZMod p)ˣ ⧸ H)
    {d J : ℕ} (hd : 0 < d) (hdp : d < p) (hJ : d*J < p) {E : ℝ}
    (hv : ∀ χ : AddChar (Additive (ZMod p)ˣ) ℂ, χ ≠ 0 → ∀ a : ZMod p,
      ∀ F : ℕ → (ZMod p)ˣ, (∀ j < J, (F j : ZMod p) = a+j) →
      ‖∑ j ∈ range J, χ (Additive.ofMul (F j))‖ ≤ E)
    (χ : AddChar (Additive ((ZMod p)ˣ ⧸ H)) ℂ) (hχ : χ ≠ 0) :
    ‖∑ j ∈ range J, χ (position H y d j)‖ ≤ E := by
  let u := unit p d
  let F := fun j => u⁻¹ * unit p (1+d*j)
  let ψ := χ.compAddMonoidHom (quotientLabel H)
  have hψ : ψ ≠ 0 := fun he => hχ
    (AddChar.compAddMonoidHom_injective_left _ (label_surj H) he)
  have hf : ∀ j < J, (F j : ZMod p) = (u⁻¹ : (ZMod p)ˣ).val + j := by
    intro j hj
    have hj' : 1+d*j ≤ d*J := by have := Nat.mul_lt_mul_of_pos_left hj hd; omega
    unfold F
    rw [Units.val_mul,unit_val (by omega) (hj'.trans_lt hJ),Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,mul_add,mul_one,← mul_assoc,← unit_val hd hdp]
    rw [← Units.val_mul,show u⁻¹ * unit p d = 1 from inv_mul_cancel u,Units.val_one,one_mul]
  let c := quotientLabel H (Additive.ofMul u) - Additive.ofMul y
  have hh : ∀ j : ℕ, χ (position H y d j) = χ c * ψ (Additive.ofMul (F j)) := by
    intro j
    have he : Additive.ofMul (unit p (1+d*j)) =
        Additive.ofMul u + Additive.ofMul (F j) := by
      change _ = Additive.ofMul (u*(u⁻¹ * _))
      rw [mul_inv_cancel_left]
    unfold position
    rw [he,map_add]
    change _ = χ c * χ (quotientLabel H (Additive.ofMul (F j)))
    rw [← AddChar.map_add_eq_mul]
    apply congrArg χ
    unfold c
    abel
  simp_rw [hh]
  rw [← mul_sum,norm_mul,AddChar.norm_apply,one_mul]
  exact hv ψ hψ _ F hf

lemma select_parameters (H : Subgroup (ZMod p)ˣ) (y : (ZMod p)ˣ ⧸ H)
    {d M : ℕ} (hd : 0 < d) (hi : H.index = d) (hM : M < p)
    {E : ℝ} (hE : 0 ≤ E)
    (hv : ∀ χ : AddChar (Additive (ZMod p)ˣ) ℂ, χ ≠ 0 → ∀ a : ZMod p,
      ∀ J : ℕ, J ≤ p → ∀ F : ℕ → (ZMod p)ˣ, (∀ j < J, (F j : ZMod p) = a+j) →
      ‖∑ j ∈ range J, χ (Additive.ofMul (F j))‖ ≤ E) :
    ∃ S ⊆ Icc 1 M, (M:ℝ) ≤ d*(d:ℝ)*S.card + d*(d:ℝ)*E + d ∧
      ∀ n ∈ S, n ≡ 1 [MOD d] ∧ QuotientGroup.mk' H (unit p n) = y := by
  let J := M/d
  have hdp : d < p := by
    have hu := H.index_dvd_card
    rw [hi,Nat.card_eq_fintype_card,ZMod.card_units] at hu
    have := (Fact.out : p.Prime).one_lt
    exact (Nat.le_of_dvd (by omega) hu).trans_lt (by omega)
  have hJ : d*J ≤ M := Nat.mul_div_le M d
  have hJp : J ≤ p := (Nat.le_mul_of_pos_left J hd).trans (hJ.trans hM.le)
  let S := (range J).filter fun j => position H y d j = 0
  let f : ℕ → ℕ := fun i => 1+d*i
  have hcard : (S.image f).card = S.card := by
    apply card_image_of_injective
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  refine ⟨S.image f,?_,?_,?_⟩
  · apply image_subset_iff.mpr
    intro j hj
    have hh := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hj).1) hd
    exact mem_Icc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  · have hu := count_zero J (position H y d) hE
      (position_fourier H y hd hdp (hJ.trans_lt hM) (fun χ hχ a => hv χ hχ a J hJp))
    have he : Fintype.card (Additive ((ZMod p)ˣ ⧸ H)) = d := by
      rw [← Nat.card_eq_fintype_card]
      exact hi
    rw [he] at hu
    rw [hcard]
    have hl : (M:ℝ) ≤ d*((J:ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ M hd).le
    change (J:ℝ) ≤ d*(S.card:ℝ)+d*E at hu
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) d)]
  intro n hn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  refine ⟨?_,(position_zero _ _ _ _).mp (mem_filter.mp hj).2⟩
  simp [Nat.ModEq,f]

end MerelyTrue.SelfPower
