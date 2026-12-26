import Mathlib

/-! The rational sum–difference inequality, affine changes of slopes, and finite lifts. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset
open scoped BigOperators

def proj (t : ℚ) (z : ℚ × ℚ) : ℚ := z.1 + t*z.2

/-- Sum–difference inequality (2.1) in its uniform majorant formulation. -/
def ProjectionBound (T : Finset ℚ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (G : Finset (ℚ × ℚ)) (N : ℕ),
    Set.InjOn Prod.snd (G : Set (ℚ × ℚ)) →
    (∀ t ∈ T, (G.image (proj t)).card ≤ N) → (G.card : ℝ) ≤ C * (N : ℝ)^κ

/-- The external projection estimate of Katz–Tao (Theorem 2.2(ii)).
No prime fields or self-powers occur in this input. -/
def KatzTao (κ₀ : ℝ) : Prop :=
  ∀ κ : ℝ, κ₀ < κ → ∃ T : Finset ℚ, 2 ≤ T.card ∧ ProjectionBound T κ

theorem projection_affine {T : Finset ℚ} {κ : ℝ} (h : ProjectionBound T κ)
    (a c : ℚ) (ha : a ≠ 0) :
    ProjectionBound (T.image fun t => c+a*t) κ := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun G N hg hn => ?_⟩
  let φ : ℚ × ℚ → ℚ × ℚ := fun z => (z.1 + c*z.2, a*z.2)
  have hi : Set.InjOn φ (G : Set (ℚ × ℚ)) := by
    intro z hz w hw he
    exact hg hz hw (mul_left_cancel₀ ha (congrArg Prod.snd he))
  rw [← card_image_of_injOn hi]
  apply h
  · intro x hx y hy he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact congrArg φ (hg hz hw (mul_left_cancel₀ ha he))
  · intro t ht
    rw [image_image, show proj t ∘ φ = proj (c+a*t) from by
      ext z
      simp only [Function.comp_apply, φ, proj]
      ring]
    exact hn _ (mem_image_of_mem _ ht)

/-- Clear all denominators simultaneously and move the slopes to nonnegative integers. -/
theorem normalize_slopes {T : Finset ℚ} {κ : ℝ} (h : ProjectionBound T κ) :
    ∃ D : ℕ, ProjectionBound ((Finset.range (D+1)).image (Nat.cast : ℕ → ℚ)) κ := by
  let a := ∏ t ∈ T, t.den
  have ha : 0 < a := Finset.prod_pos fun t _ => t.den_pos
  have hz : ∀ t ∈ T, ∃ z : ℤ, (a : ℚ)*t = z := by
    intro t ht
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem Rat.den ht
    refine ⟨(d : ℤ)*t.num, ?_⟩
    change a = _ at hd
    rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    ring
  let c := ∑ t ∈ T, ⌈|(a:ℚ)*t|⌉₊
  have hs : ∀ t ∈ T, (c:ℚ) + (a:ℚ)*t ∈
      (Finset.range (2*c+1)).image (Nat.cast : ℕ → ℚ) := by
    intro t ht
    have hb : |(a:ℚ)*t| ≤ (c:ℚ) := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast Finset.single_le_sum (f := fun s : ℚ => ⌈|(a:ℚ)*s|⌉₊)
        (fun _ _ => Nat.zero_le _) ht
    obtain ⟨z,hzt⟩ := hz t ht
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    have hl' : 0 ≤ (c:ℤ)+z := by
      exact_mod_cast (show (0:ℚ) ≤ (c:ℚ)+z by linarith)
    have hu' : (c:ℤ)+z ≤ 2*(c:ℤ) := by
      exact_mod_cast (show (c:ℚ)+z ≤ 2*(c:ℚ) by linarith)
    refine mem_image.mpr ⟨((c:ℤ)+z).toNat, mem_range.mpr (by omega), ?_⟩
    rw [hzt]
    exact_mod_cast Int.toNat_of_nonneg hl'
  obtain ⟨C,hC,hG⟩ := projection_affine h (a:ℚ) (c:ℚ) (by positivity)
  refine ⟨2*c,C,hC,fun G N hg hn => hG G N hg ?_⟩
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  exact hn _ (hs t ht)

/-- A projection of a modular graph has at most D+1 lifts per residue. -/
lemma lifted_card {m : ℕ} [NeZero m] (S : Finset ℕ) (P Q : ℕ → ZMod m) (t : ℕ) :
    (S.image fun n => ((P n).val : ℚ) + (t:ℚ)*(Q n).val).card ≤
      (t+1) * (S.image fun n => P n + t*Q n).card := by
  let w (n : ℕ) := (P n).val + t*(Q n).val
  let B := S.image fun n => P n + t*Q n
  let L : ℕ × ZMod m → ℚ := fun z => ((z.1*m+z.2.val : ℕ) : ℚ)
  rw [← Finset.card_range (t+1), ← Finset.card_product]
  apply Finset.card_le_card_of_surjOn L
  intro b hb
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hb
  have hw : w n < (t+1)*m := by
    have h1 := (P n).val_lt
    have h2 := Nat.mul_le_mul_left t (Q n).val_lt.le
    rw [Nat.add_mul, one_mul]
    unfold w
    omega
  have hw' : (w n : ZMod m) = P n + t*Q n := by simp [w]
  refine ⟨(w n / m, (w n : ZMod m)), Finset.mem_product.mpr
    ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr hw), ?_⟩, ?_⟩
  · rw [hw']
    exact mem_image_of_mem _ hn
  · simp only [L, ZMod.val_natCast]
    rw [Nat.div_add_mod' (w n) m]
    simp [w]

theorem projection_transfer {D : ℕ} {κ C : ℝ}
    (hproj : ∀ (G : Finset (ℚ × ℚ)) (N : ℕ), Set.InjOn Prod.snd (G : Set (ℚ × ℚ)) →
      (∀ t ∈ (Finset.range (D+1)).image (Nat.cast : ℕ → ℚ), (G.image (proj t)).card ≤ N) →
      (G.card : ℝ) ≤ C * (N:ℝ)^κ)
    {m : ℕ} [NeZero m] (S : Finset ℕ) (P Q : ℕ → ZMod m) (L : ℕ)
    (hq : Set.InjOn Q (S : Set ℕ))
    (hp : ∀ t : ℕ, t ≤ D → (S.image fun n => P n + t*Q n).card ≤ L) :
    (S.card : ℝ) ≤ C * (((D+1)*L : ℕ) : ℝ)^κ := by
  let z : ℕ → ℚ × ℚ := fun n => ((P n).val, (Q n).val)
  have hi : ∀ n ∈ S, ∀ k ∈ S, (z n).2 = (z k).2 → n = k := by
    intro n hn k hk he
    apply hq hn hk
    apply ZMod.val_injective
    exact_mod_cast (show ((Q n).val : ℚ) = (Q k).val from he)
  have hz : Set.InjOn z (S : Set ℕ) :=
    fun n hn k hk he => hi n hn k hk (congrArg Prod.snd he)
  rw [← card_image_of_injOn hz]
  apply hproj
  · intro x hx y hy he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact congrArg z (hi n hn k hk he)
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have htd : t ≤ D := Nat.le_of_lt_succ (mem_range.mp ht)
    rw [image_image]
    exact (lifted_card S P Q t).trans (Nat.mul_le_mul (by omega) (hp t htd))

end MerelyTrue.SelfPower
