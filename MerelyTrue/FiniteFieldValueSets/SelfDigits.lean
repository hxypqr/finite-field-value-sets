import MerelyTrue.FiniteFieldValueSets.SelfExponent

/-! The finite-slope obstruction of §2. We take K digits in base m. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

variable {m K : ℕ} (t : Fin K → ℚ)

private def digitPoint (f : Fin K → Fin m) : ℚ × ℚ :=
  (-(∑ i, t i * (f i).val * (m:ℚ) ^ i.val), ((finFunctionFinEquiv f).val : ℚ))

private def remaining (j : Fin K) (f : {i : Fin K // i ≠ j} → Fin m) : ℚ :=
  ∑ i, (t j - t i.val) * (f i).val * (m:ℚ)^i.val.val

private lemma digit_proj (j : Fin K) (f : Fin K → Fin m) :
    proj (t j) (digitPoint t f) = remaining t j (fun i => f i.val) := by
  have h := sum_subtype (F := inferInstance) (univ.erase j) (p := fun i => i ≠ j) (by simp)
    (fun i => (t j - t i) * (f i).val * (m:ℚ)^i.val)
  unfold remaining
  have h' := add_sum_erase univ (fun i => (t j - t i) * (f i).val * (m:ℚ)^i.val) (mem_univ j)
  simp only [sub_self,zero_mul,zero_add] at h'
  rw [← h,h']
  simp only [proj,digitPoint,finFunctionFinEquiv_apply,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    mul_sum,← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

private lemma digit_card (j : Fin K) (m : ℕ) :
    ((univ.image (digitPoint (m:=m) t)).image (proj (t j))).card ≤ m^(K-1) := by
  have hs : ((univ.image (digitPoint (m:=m) t)).image (proj (t j))) ⊆
      univ.image (remaining (m:=m) t j) := by
    rw [image_image]
    apply image_subset_iff.mpr
    intro f _
    exact mem_image.mpr ⟨fun i => f i.val,mem_univ _,(digit_proj t j f).symm⟩
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  have hj := Fintype.card_subtype_compl (fun i => i = j)
  rw [Fintype.card_subtype_eq,Fintype.card_fin] at hj
  rw [show Fintype.card {i : Fin K // i ≠ j} = K-1 from hj]

theorem digit_splitting (m : ℕ) :
    ∃ u : Fin (m^K) → ℚ, ∀ j : Fin K,
      (univ.image fun n => u n + t j * n.val).card ≤ m^(K-1) := by
  refine ⟨fun n => (digitPoint t (finFunctionFinEquiv.symm n)).1,fun j => ?_⟩
  apply le_trans _ (digit_card t j m)
  apply card_le_card
  apply image_subset_iff.mpr
  intro n _
  exact mem_image.mpr ⟨digitPoint t (finFunctionFinEquiv.symm n),
    mem_image_of_mem _ (mem_univ _),by simp [proj,digitPoint]⟩

theorem digit_obstruction {κ : ℝ} (hK : 2 ≤ K)
    (h : ProjectionBound (univ.image t) κ) : (K:ℝ)/(K-1) ≤ κ := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  rw [div_le_iff₀ (by linarith : 0 < (K:ℝ)-1),mul_comm]
  by_contra! hlt
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨m,hm⟩ := (eventually_pow_le hlt C).exists
  rw [Real.rpow_natCast] at hm
  let G := univ.image (digitPoint (m:=m) t)
  have hi : Function.Injective (Prod.snd ∘ (digitPoint (m:=m) t)) := by
    intro f g he
    exact finFunctionFinEquiv.injective (Fin.ext (Nat.cast_injective he))
  have hg : Set.InjOn Prod.snd (G : Set (ℚ × ℚ)) := by
    intro x hx y hy he
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    exact congrArg _ (hi he)
  have hc : G.card = m^K := by
    dsimp [G]
    rw [card_image_of_injective _ (Function.Injective.of_comp hi),card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin]
  have hu := h G (m^(K-1)) hg (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact digit_card t j m)
  rw [hc,Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one] at hu
  exact (not_le.mpr hm) hu

theorem exponent_obstruction {T : Finset ℚ} (hT : 2 ≤ T.card) :
    (T.card : ℝ)/(T.card-1) ≤ exponent T := by
  let e : Fin T.card ≃ T := Fintype.equivFinOfCardEq (Fintype.card_coe T) |>.symm
  let u : Fin T.card → ℚ := fun i => e i
  have he : univ.image u = T := by
    ext x
    exact ⟨fun hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (e i).property,
      fun hx => mem_image.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _,by simp [u]⟩⟩
  apply le_csInf ⟨2,projection_two hT⟩
  intro κ hκ
  apply digit_obstruction u hT
  rw [he]
  exact hκ

end MerelyTrue.SelfPower
