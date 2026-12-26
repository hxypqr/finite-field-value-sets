import MerelyTrue.FiniteFieldValueSets.SelfGrowth

/-! The elementary large-order base lemma from §2. -/

noncomputable section
namespace MerelyTrue.SelfPower

open Filter Finset

variable {p : ℕ} [Fact p.Prime]

/-- Extend the canonical map to units by a harmless value at multiples of p. -/
def unit (p : ℕ) [Fact p.Prime] (n : ℕ) : (ZMod p)ˣ :=
  if h : (n : ZMod p) ≠ 0 then Units.mk0 _ h else 1

theorem unit_val {n : ℕ} (hn : 0 < n) (hnp : n < p) :
    ((unit p n : (ZMod p)ˣ) : ZMod p) = n := by
  have h : (n : ZMod p) ≠ 0 :=
    fun he => hnp.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp he))
  simp [unit, h]

lemma order_dvd (u : (ZMod p)ˣ) : orderOf u ∣ p-1 := by
  simpa only [ZMod.card_units] using (orderOf_dvd_card (x := u))

private lemma subset_prod {s t : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    (ht : ∀ q ∈ t, Nat.Prime q)
    (he : ∏ q ∈ s, q = ∏ q ∈ t, q) : s ⊆ t := by
  intro q hq
  have h : q ∣ ∏ q ∈ t, q := he ▸ Finset.dvd_prod_of_mem (fun r => r) hq
  obtain ⟨r,hr,hd⟩ := ((Nat.prime_iff.mp (hs q hq)).dvd_finsetProd_iff id).mp h
  exact ((Nat.prime_dvd_prime_iff_eq (hs q hq) (ht r hr)).mp hd).symm ▸ hr

/-- Distinct k-element subsets have distinct products below p. The same
argument allows a common denominator for all ratios in the local variant. -/
theorem order_count {B : Finset ℕ} {k d : ℕ} (hd : 0 < d) (a : (ZMod p)ˣ)
    (hB : ∀ q ∈ B, Nat.Prime q ∧ q < p ∧ (unit p q / a)^d = 1)
    (hsize : ∀ s ∈ B.powersetCard k, ∏ q ∈ s, q < p) :
    B.card.choose k ≤ d := by
  classical
  let F := fun s : Finset ℕ => (∏ q ∈ s, unit p q / a)
  rw [← card_powersetCard]
  apply le_trans _ (IsCyclic.card_pow_eq_one_le (α := (ZMod p)ˣ) hd)
  apply card_le_card_of_injOn F
  · intro s hs
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp [F]
    rw [← Finset.prod_pow]
    exact prod_eq_one fun q hq => (hB q ((mem_powersetCard.mp hs).1 hq)).2.2
  · intro s hs t ht he
    have hval (U : Finset ℕ) (hU : U ∈ B.powersetCard k) :
        ((F U * a^k : (ZMod p)ˣ) : ZMod p) = (↑(∏ q ∈ U, q) : ZMod p) := by
      have hf : F U * a^k = ∏ q ∈ U, unit p q := by
        unfold F
        rw [Finset.prod_div_distrib, prod_const, (mem_powersetCard.mp hU).2, div_mul_cancel]
      rw [hf, ← Units.coeHom_apply, map_prod, Nat.cast_prod]
      refine prod_congr rfl fun q hq => ?_
      have hq' := hB q ((mem_powersetCard.mp hU).1 hq)
      exact unit_val hq'.1.pos hq'.2.1
    have heq := (hval s hs).symm.trans ((congrArg (fun v : (ZMod p)ˣ =>
      ((v * a^k : (ZMod p)ˣ) : ZMod p)) he).trans (hval t ht))
    have he' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt
      (hsize s hs) (hsize t ht)
    exact Finset.eq_of_subset_of_card_le
      (subset_prod (fun q hq => (hB q ((mem_powersetCard.mp hs).1 hq)).1)
        (fun q hq => (hB q ((mem_powersetCard.mp ht).1 hq)).1) he')
      ((mem_powersetCard.mp ht).2.trans (mem_powersetCard.mp hs).2.symm).le

lemma product_lt {k : ℕ} {a : ℝ} (ha : a * (k : ℝ) < 1)
    (s : Finset ℕ) (hs : s.card = k) (hb : ∀ q ∈ s, (q:ℝ) ≤ (p:ℝ)^a) :
    ∏ q ∈ s, q < p := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  suffices h : (∏ q ∈ s, (q:ℝ)) < p by
    rw [← Nat.cast_prod] at h
    exact_mod_cast h
  calc
    _ ≤ ∏ _ ∈ s, (p:ℝ)^a := prod_le_prod (by intros; positivity) hb
    _ = (p:ℝ)^(a * k) := by rw [prod_const, hs, Real.rpow_mul_natCast (by positivity)]
    _ < _ := by simpa using Real.rpow_lt_rpow_of_exponent_lt hp ha

lemma largest_fiber {s t : Finset ℕ} (ht : t.Nonempty) (f : ℕ → ℕ)
    (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, s.card ≤ (s.filter fun x => f x = y).card * t.card := by
  obtain ⟨y,hy,hmax⟩ := t.exists_max_image (fun b => (s.filter fun x => f x = b).card) ht
  exact ⟨y,hy,Finset.card_le_mul_card_image_of_maps_to hf _ hmax⟩

lemma abundant_good_primes {a v : ℝ} (ha : 0 < a) (hv : v < a) (hv0 : 0 < v) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^v ≤
      (((⌊(n:ℝ)^a⌋₊).primesLE \ (n-1).divisors).card : ℝ) := by
  obtain ⟨w,hw,hw'⟩ := exists_between hv
  filter_upwards [primes_large ha hw', divisor_small hv0,
    eventually_pow_gap hw 2, eventually_ge_atTop 2] with n hn hd hgap hn2
  have hd' := hd (n-1) (by omega) (by omega)
  have hh := card_sdiff_add_card_inter (⌊(n:ℝ)^a⌋₊).primesLE (n-1).divisors
  have hle := card_le_card (inter_subset_right (s₁ := (⌊(n:ℝ)^a⌋₊).primesLE)
    (s₂ := (n-1).divisors))
  have hs : ((⌊(n:ℝ)^a⌋₊).primesLE.card : ℝ) ≤
      (((⌊(n:ℝ)^a⌋₊).primesLE \ (n-1).divisors).card : ℝ) + (n-1).divisors.card := by
    exact_mod_cast (show _ ≤ _ + (n-1).divisors.card from hh.symm.le.trans (Nat.add_le_add_left hle _))
  linarith

end MerelyTrue.SelfPower
