import MerelyTrue.FiniteFieldValueSets.CosetWeil
import MerelyTrue.FiniteFieldValueSets.CosetOrthogonality

/-! # Joint coset equidistribution for three consecutive values -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset

variable {p d N : ℕ} [Fact p.Prime] [NeZero d] {W : ℝ}
  {f : Ratio p} {x : ZMod p} {u : ℕ → ZMod p}

/-- Joint equidistribution in fourth-power form, with an absolute constant
and no dependence on the subgroup index in the normalized error. -/
theorem joint_cosets (hw : IncompleteWeil W) (hW : 1 ≤ W)
    (o : Orbit f x u N) (χ : Label p d) (b : Triple d) :
    ((hits N (χ.val ∘ u) b).card - (N:ℝ) / (d:ℝ)^3)^4 ≤
      400*(N:ℝ)^3 * weilScale W p := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hs : 0 ≤ weilScale W p := by linarith [scale_ge_one hW p]
  have hh := fourth_error N (χ.val ∘ u) b (B := 400*(N:ℝ)^3 * weilScale W p) (by positivity)
    (fun a ha => frequency_bound hw hW o χ a b ha)
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ)^12 by positivity)
  rw [show (d:ℝ)^12 = ((d:ℝ)^3)^4 by ring, ← mul_pow, mul_sub,
    mul_div_cancel₀ _ (by positivity : (d:ℝ)^3 ≠ 0), ← pow_mul]
  exact hh

def Large (N p d : ℕ) (W : ℝ) : Prop := 6400*(d:ℝ)^12*weilScale W p ≤ N

theorem triple_lower (hw : IncompleteWeil W) (hW : 1 ≤ W)
    (o : Orbit f x u N) (χ : Label p d) (b : Triple d) (hN : Large N p d W) :
    N ≤ 2*d^3*(hits N (χ.val ∘ u) b).card := by
  have hs : 0 ≤ weilScale W p := by linarith [scale_ge_one hW p]
  exact lower_of_fourth hN (fourth_error N (χ.val ∘ u) b (by positivity)
    (fun a ha => frequency_bound hw hW o χ a b ha))

def values (χ : Label p d) (u : ℕ → ZMod p) (N : ℕ) (b : ZMod d) :=
  ((range (N+2)).image u).filter fun z => χ.val z = b

def triples (χ : Label p d) (u : ℕ → ZMod p) (N : ℕ) (b : ZMod d) :=
  hits N (χ.val ∘ u) (b,b,b)

variable {χ : Label p d} {b : ZMod d}

omit [NeZero d]

omit [Fact p.Prime] in
lemma triple_data {i : ℕ} (hi : i ∈ triples χ u N b) :
    i < N ∧ u i ∈ values χ u N b ∧ u (i+1) ∈ values χ u N b ∧
      u (i+2) ∈ values χ u N b := by
  obtain ⟨hn,h₀,h₁,h₂⟩ := mem_filter.mp hi
  have hn' := mem_range.mp hn
  refine ⟨hn', mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr ?_), h₀⟩,
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr ?_), h₁⟩,
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr ?_), h₂⟩⟩ <;> omega

lemma Orbit.values_nz (o : Orbit f x u N) (χ : Label p d) (b : ZMod d) :
    ∀ z ∈ values χ u N b, z ≠ 0 := by
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  exact o.nz _ (mem_range.mp hn)

lemma Orbit.triples_le (o : Orbit f x u N) (χ : Label p d) (b : ZMod d) :
    (triples χ u N b).card ≤ p := by
  refine (card_filter_le _ _).trans ?_
  rw [card_range]
  have := o.size
  omega

lemma Orbit.pair_inj (o : Orbit f x u N) (χ : Label p d) (b : ZMod d) :
    Set.InjOn (fun i => (u i,u (i+1))) (triples χ u N b : Set ℕ) := by
  intro i hi j hj he
  have hi' := (triple_data hi).1
  have hj' := (triple_data hj).1
  have hs := o.size
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj he
  rw [o.step _ (by omega), o.step j (by omega), ← h₀] at h₁
  have h := add_left_cancel (f.inj (o.valid i (by omega)) (o.valid j (by omega))
    (mul_right_cancel₀ (o.nz _ (by omega)) h₁))
  simpa only [ZMod.val_natCast_of_lt (by omega : i < p),
    ZMod.val_natCast_of_lt (by omega : j < p)] using congrArg ZMod.val h

end MerelyTrue.FiniteFieldValueSets.Coset
