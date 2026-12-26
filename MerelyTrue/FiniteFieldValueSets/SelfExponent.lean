import MerelyTrue.FiniteFieldValueSets.SelfParameters

/-! The sum–difference exponent and the algebraic constant of Theorem 1.1. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

lemma projection_two {T : Finset ℚ} (hT : 2 ≤ T.card) : ProjectionBound T 2 := by
  obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp hT
  refine ⟨1,zero_lt_one,fun G N _ hg => ?_⟩
  have hi : Set.InjOn (fun z => (proj s z,proj t z)) (G : Set (ℚ × ℚ)) := by
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    simp only [Prod.mk.injEq,proj] at h
    have he : y = v := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (s-t)*(y-v) = 0 by linarith [h.1,h.2])).resolve_left (sub_ne_zero.mpr hst))
    exact Prod.ext (by dsimp; rw [he] at h; linarith [h.1]) he
  have hc : G.card ≤ N*N := by
    have h := card_le_card_of_injOn (fun z => (proj s z,proj t z))
      (show Set.MapsTo _ (G : Set (ℚ × ℚ))
        (↑((G.image (proj s)) ×ˢ (G.image (proj t))) : Set (ℚ × ℚ)) from
        fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩) hi
    rw [card_product] at h
    exact h.trans (Nat.mul_le_mul (hg s hs) (hg t ht))
  rw [one_mul,Real.rpow_two,sq]
  exact_mod_cast hc

lemma ProjectionBound.one_le {T : Finset ℚ} {κ : ℝ} (h : ProjectionBound T κ) :
    1 ≤ κ := by
  by_contra! hlt
  obtain ⟨C,_,h⟩ := h
  obtain ⟨N,hN⟩ := (eventually_pow_le hlt C).exists
  rw [Real.rpow_one] at hN
  let f : ℕ → ℚ × ℚ := fun i => (0,i)
  have hi : Function.Injective f := fun x y he => Nat.cast_injective (congrArg Prod.snd he)
  have hg := h ((range N).image f) N
  have hc : ((range N).image f).card = N := by rw [card_image_of_injective _ hi,card_range]
  refine (not_le.mpr hN) ?_
  conv_lhs => rw [← hc]
  apply hg
  · intro x hx y hy he
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact Prod.ext rfl he
  · exact fun _ _ => card_image_le.trans hc.le

lemma ProjectionBound.mono {T : Finset ℚ} {κ κ' : ℝ} (h : ProjectionBound T κ)
    (hk : κ ≤ κ') : ProjectionBound T κ' := by
  have h₀ := h.one_le
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun G N hg hn => (h G N hg hn).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  rcases N.eq_zero_or_pos with rfl|hN
  · rw [Nat.cast_zero,Real.zero_rpow (by linarith : κ ≠ 0),
      Real.zero_rpow (by linarith : κ' ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hk

/-- Definition 2.1. -/
def exponent (T : Finset ℚ) := sInf {κ : ℝ | ProjectionBound T κ}

lemma one_le_exponent {T : Finset ℚ} (hT : 2 ≤ T.card) : 1 ≤ exponent T :=
  le_csInf ⟨2,projection_two hT⟩ fun _ h => ProjectionBound.one_le h

lemma exponent_le {T : Finset ℚ} {κ : ℝ} (h : ProjectionBound T κ) : exponent T ≤ κ :=
  csInf_le ⟨1,fun _ h' => ProjectionBound.one_le h'⟩ h

lemma exponent_affine (T : Finset ℚ) (a c : ℚ) (ha : a ≠ 0) :
    exponent (T.image fun t => c+a*t) = exponent T := by
  unfold exponent
  congr 1
  ext κ
  refine ⟨fun h => ?_,fun h => projection_affine h a c ha⟩
  have hh := projection_affine h a⁻¹ (-a⁻¹*c) (inv_ne_zero ha)
  rw [image_image] at hh
  rw [show (fun t : ℚ => -a⁻¹*c + a⁻¹*t) ∘ (fun t : ℚ => c+a*t) = id by
    ext x; dsimp; field_simp; ring, image_id] at hh
  exact hh

lemma projection_gt {T : Finset ℚ} (hT : 2 ≤ T.card) {κ : ℝ}
    (hk : exponent T < κ) : ProjectionBound T κ := by
  obtain ⟨k,hk',hlt⟩ := exists_lt_of_csInf_lt
    (show {k : ℝ | ProjectionBound T k}.Nonempty from ⟨2,projection_two hT⟩) hk
  exact ProjectionBound.mono hk' hlt.le

lemma exponent_input {T : Finset ℚ} (hT : 2 ≤ T.card) : KatzTao (exponent T) :=
  fun _ hk => ⟨T,hT,projection_gt hT hk⟩

lemma exists_root : ∃ x : ℝ, 1 < x ∧ x < 2 ∧ x^3-4*x+2 = 0 := by
  obtain ⟨x,⟨hl,hr⟩,he⟩ := intermediate_value_Icc (f := fun x : ℝ => x^3-4*x+2)
    (show (1:ℝ) ≤ 2 by norm_num) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc ((1:ℝ)^3-4*1+2) ((2:ℝ)^3-4*2+2) by norm_num)
  exact ⟨x,hl.lt_of_ne (by rintro rfl; norm_num at he),
    hr.lt_of_ne (by rintro rfl; norm_num at he),he⟩

/-- The root in (1,2) of x³ − 4x + 2. -/
def kappaStar : ℝ := exists_root.choose
lemma kappaStar_spec : 1 < kappaStar ∧ kappaStar < 2 ∧ kappaStar^3-4*kappaStar+2 = 0 :=
  exists_root.choose_spec

lemma root_unique {x : ℝ} (hx : 1 < x) (he : x^3-4*x+2 = 0) : x = kappaStar := by
  have lower : ∀ y : ℝ, 1 < y → y^3-4*y+2 = 0 → 3/2 < y := by
    intro y hy hq
    by_contra! hle
    nlinarith [mul_nonneg (by linarith : 0 ≤ y-1)
      (show 0 ≤ 9/4-y^2 by nlinarith)]
  have h := lower x hx he
  have k := lower _ kappaStar_spec.1 kappaStar_spec.2.2
  have hz : (x-kappaStar)*(x^2+x*kappaStar+kappaStar^2-4) = 0 := by
    linarith [kappaStar_spec.2.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by nlinarith))

end MerelyTrue.SelfPower
