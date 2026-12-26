import MerelyTrue.FiniteFieldValueSets.AffineCounting

/-! The translation example testing the exponent of the multiplicity in §3. -/
namespace MerelyTrue.FiniteFieldValueSets.Obstruction
open MerelyTrue.FactorialResidues Finset

variable {p : ℕ} [Fact p.Prime]

def T (b : ZMod p) : ReciprocalAffineParam (ZMod p) := ⟨b, 1, one_ne_zero⟩

lemma translations (B : Finset (ZMod p)) (l : AffineLineData (ZMod p)) :
    (affineRepresentationFiber B T l).card ≤ B.card := by
  refine card_le_card_of_injOn Prod.fst (fun z hz =>
    (mem_product.mp (mem_filter.mp hz).1).1) ?_
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
  change a = c at e
  subst c
  have hh := congrArg AffineLineData.intercept
    ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  simpa [reciprocalAffineQuotientLine, T] using hh

def block (p k : ℕ) : Finset (ZMod p) := (Icc 1 k).image Nat.cast

omit [Fact p.Prime] in
lemma block_card {k : ℕ} (hk : k < p) : (block p k).card = k := by
  unfold block
  rw [card_image_of_injOn]
  · simp
  intro x hx y hy h
  have h' := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ((mem_Icc.mp hx).2.trans_lt hk),
    Nat.mod_eq_of_lt ((mem_Icc.mp hy).2.trans_lt hk)] using h'

lemma block_ne {k : ℕ} (hk : k < p) {x : ZMod p} (hx : x ∈ block p k) : x ≠ 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  intro h
  have := congrArg ZMod.val h
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt ((mem_Icc.mp hj).2.trans_lt hk)] at this
  have := (mem_Icc.mp hj).1
  omega

theorem example_family {k : ℕ} (hk : 2*k < p) (hs : k^2 ≤ p) :
    ∃ A B : Finset (ZMod p), Set.InjOn T (B : Set (ZMod p)) ∧ B.card = k ∧
      k ≤ A.card ∧ A.card ≤ 3*k ∧ k^2 ≤ min (affineTransitionCount A B T) p ∧
      ∀ l, (affineRepresentationFiber B T l).card ≤ k := by
  let B := block p k
  let U := B.image Inv.inv
  let A := U ∪ block p (2*k)
  have hb : B.card = k := block_card (by omega)
  have hu : U.card = k := (card_image_of_injective _ inv_injective).trans hb
  have hA : A.card ≤ 3*k := by
    refine (card_union_le U _).trans ?_
    rw [hu, block_card hk]
    omega
  refine ⟨A,B,fun _ _ _ _ e => congrArg ReciprocalAffineParam.intercept e, hb,
    hu.symm.le.trans (card_le_card subset_union_left), hA, le_min ?_ hs,
    fun l => (translations B l).trans_eq hb⟩
  have hcard : (U ×ˢ B).card = k^2 := by rw [card_product, hu, hb, sq]
  refine hcard.symm.le.trans (card_le_card ?_)
  rintro ⟨x,b⟩ h
  obtain ⟨hx,hb'⟩ := mem_product.mp h
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ hx,hb'⟩, ?_⟩
  obtain ⟨j,hj,hx⟩ := mem_image.mp hx
  change j⁻¹ = x at hx
  subst x
  refine ⟨inv_ne_zero (block_ne (by omega) hj), mem_union_right _ ?_⟩
  simp only [reciprocalAffine, T, one_div, inv_inv]
  obtain ⟨m,hm,hb'⟩ := mem_image.mp hb'
  obtain ⟨n,hn,hj⟩ := mem_image.mp hj
  refine mem_image.mpr ⟨m+n, mem_Icc.mpr ?_, ?_⟩
  · simp only [mem_Icc] at hm hn
    omega
  · change (↑m : ZMod p) = b at hb'
    change (↑n : ZMod p) = j at hj
    rw [Nat.cast_add, hb', hj]

/-- Test any claimed uniform estimate on admissible lower bounds L and
upper bounds μ for the two counts. -/
theorem exponent_constraint {s κ c : ℝ} (hc : 0 < c)
    (h : ∀ (q : ℕ) [Fact q.Prime] (A B : Finset (ZMod q))
      (f : ZMod q → ReciprocalAffineParam (ZMod q)) (L μ : ℕ),
      Set.InjOn f (B : Set (ZMod q)) → B.card ≤ A.card → 0 < μ →
      L ≤ min (affineTransitionCount A B f) q →
      (∀ l, l ≠ identityLine → (affineRepresentationFiber B f l).card ≤ μ) →
      c * (L : ℝ)^s * (μ : ℝ)^(-κ) ≤ A.card) :
    2*s-1 ≤ κ := by
  by_contra! hlt
  have lim := (tendsto_rpow_atTop (show 0 < 2*s-κ-1 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k,hk,h1⟩ := ((lim.eventually (Filter.eventually_gt_atTop (3/c))).and
    (Filter.eventually_ge_atTop 1)).exists
  change 3 / c < (k:ℝ)^(2*s-κ-1) at hk
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (2*k+k^2+1)
  letI : Fact q.Prime := ⟨hprime⟩
  obtain ⟨A,B,hi,hb,hl,hu,ht,hm⟩ := example_family (k := k) (p := q) (by omega) (by omega)
  have hle := (h q A B T (k^2) k hi (hb.le.trans hl) h1 ht (fun l _ => hm l)).trans
    (Nat.cast_le.mpr hu)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h1)
  push_cast at hle
  rw [← Real.rpow_natCast_mul hk'.le, mul_assoc, ← Real.rpow_add hk'] at hle
  norm_num at hle
  rw [Real.rpow_sub hk', Real.rpow_one, div_lt_div_iff₀ hc hk'] at hk
  rw [sub_eq_add_neg] at hk
  linarith

end MerelyTrue.FiniteFieldValueSets.Obstruction
