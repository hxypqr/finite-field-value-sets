import MerelyTrue.FiniteFieldValueSets.SelfBase

/-! Selection of a small prime of large order. -/

noncomputable section
namespace MerelyTrue.SelfPower

open Filter Finset

lemma order_from_primes {p : ℕ} [Fact p.Prime] (B : Finset ℕ)
    (z : (ZMod p)ˣ) (k : ℕ) {a : ℝ} (ha : a < 1) (hak : a * (k:ℝ) < 1)
    (hb : ∀ q ∈ B, Nat.Prime q ∧ (q:ℝ) ≤ (p:ℝ)^a) :
    ∃ d ∈ (p-1).divisors, ∃ L : Finset ℕ, L ⊆ B ∧
      (∀ q ∈ L, orderOf (unit p q / z) = d) ∧ B.card ≤ L.card * (p-1).divisors.card ∧
      L.card.choose k ≤ d := by
  have hp := (Fact.out : p.Prime).one_lt
  have hd (q : ℕ) (_ : q ∈ B) : orderOf (unit p q / z) ∈ (p-1).divisors :=
    Nat.mem_divisors.mpr ⟨order_dvd _, by omega⟩
  have hne : (p-1).divisors.Nonempty :=
    ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  obtain ⟨d,hd',hl⟩ := largest_fiber hne (fun q => orderOf (unit p q / z)) hd
  let L := B.filter (fun q => orderOf (unit p q / z) = d)
  have hL : L ⊆ B := filter_subset _ _
  have he : ∀ q ∈ L, orderOf (unit p q / z) = d := fun q hq => (mem_filter.mp hq).2
  refine ⟨d,hd',L,hL,he,hl,order_count (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd').1
    (by omega)) z ?_ ?_⟩
  · intro q hq
    obtain ⟨hq₁,hq₂⟩ := hb q (hL hq)
    refine ⟨hq₁, ?_, ?_⟩
    · have hlt : (p:ℝ)^a < p := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<p by exact_mod_cast hp) ha
      exact_mod_cast hq₂.trans_lt hlt
    · rw [← he q hq, pow_orderOf_eq_one]
  · intro s hs
    apply product_lt hak s (mem_powersetCard.mp hs).2
    exact fun q hq => (hb q (hL ((mem_powersetCard.mp hs).1 hq))).2

lemma order_numerical {k : ℕ} {u v w : ℝ} (hu : 0 < u) (hv : u < v)
    (hw : w < u * k) :
    ∀ᶠ p : ℕ in atTop, ∀ L d : ℕ, (p:ℝ)^v ≤ (L:ℝ)*(p-1).divisors.card →
      L.choose k ≤ d → 0 < L ∧ (p:ℝ)^w ≤ d := by
  let δ := (v-u)/2
  have hδ : 0 < δ := by unfold δ; linarith
  filter_upwards [eventually_pow_gap (show u+δ < v by unfold δ; linarith) ((k:ℝ)+1),
    divisor_small hδ, eventually_pow_gap hw (k.factorial : ℝ), eventually_ge_atTop 2]
    with p hgap hd hgap' hp
  intro L d hL hd'
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hl : ((k:ℝ)+1) * (p:ℝ)^u ≤ L := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (p:ℝ)^δ)
    rw [mul_assoc, ← Real.rpow_add hp0]
    exact hgap.trans (hL.trans (mul_le_mul_of_nonneg_left (hd (p-1) (by omega) (by omega))
      (by positivity)))
  have hpow := Real.one_le_rpow hp1 hu.le
  have hlow : (p:ℝ)^u + k ≤ L := by nlinarith
  have hkl : k ≤ L := by exact_mod_cast (show (k:ℝ) ≤ L by linarith)
  refine ⟨by exact_mod_cast (show (0:ℝ) < L by linarith), ?_⟩
  have hpow' : (p:ℝ)^u ≤ ((L+1-k:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ L+1), Nat.cast_add, Nat.cast_one]
    linarith
  apply le_trans _ (show (L.choose k : ℝ) ≤ d by exact_mod_cast hd')
  apply le_trans _ (Nat.pow_le_choose k L)
  rw [le_div_iff₀ (by positivity : 0 < (k.factorial:ℝ)), mul_comm]
  rw [Real.rpow_mul_natCast hp0.le] at hgap'
  exact hgap'.trans (pow_le_pow_left₀ (by positivity) hpow' k)

/-- Lemma 2.3. No number-theoretic black boxes are required beyond mathlib. -/
theorem small_prime_large_order {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ b : ℕ, b.Prime ∧ b < p ∧
      (b:ℝ) ≤ (p:ℝ)^γ ∧ ¬ b ∣ p-1 ∧ (p:ℝ)^(1-γ) ≤ orderOf (unit p b) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hγ (by norm_num : (0:ℝ)<1))
  let k := n+1
  have hk : (0:ℝ)<k := by unfold k; positivity
  have h1 : 1 / (k:ℝ) < min γ 1 := by simpa [k] using hn
  have h2 : max 0 ((1-γ) / (k:ℝ)) < 1 / k :=
    max_lt (by positivity) ((div_lt_div_iff_of_pos_right hk).mpr (by linarith))
  obtain ⟨u,hu,hu'⟩ := exists_between h2
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  obtain ⟨a,ha,ha'⟩ := exists_between hv'
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu
  have ha0 := hu0.trans (hv.trans ha)
  have ha1 : a < 1 := ha'.trans (h1.trans_le (min_le_right _ _))
  have hag : a < γ := ha'.trans (h1.trans_le (min_le_left _ _))
  have hw : 1-γ < u * (k:ℝ) := (div_lt_iff₀ hk).mp ((le_max_right _ _).trans_lt hu)
  filter_upwards [abundant_good_primes ha0 ha (hu0.trans hv),
    order_numerical hu0 hv hw] with p hB hnum
  intro inst
  have hp := (Fact.out : p.Prime).one_lt
  let B := (⌊(p:ℝ)^a⌋₊).primesLE \ (p-1).divisors
  have hb : ∀ q ∈ B, Nat.Prime q ∧ (q:ℝ) ≤ (p:ℝ)^a := by
    intro q hq
    obtain ⟨h1',h2'⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
    exact ⟨h2', (Nat.cast_le.mpr h1').trans (Nat.floor_le (by positivity))⟩
  obtain ⟨d,_,L,hl,he,hs,hd⟩ :=
    order_from_primes B 1 k ha1 ((lt_div_iff₀ hk).mp ha') hb
  obtain ⟨hl',hd'⟩ := hnum L.card d (hB.trans (by exact_mod_cast hs)) hd
  obtain ⟨b,hb'⟩ := Finset.card_pos.mp hl'
  obtain ⟨hpb,hbb⟩ := hb b (hl hb')
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hlt : (p:ℝ)^a < p := by simpa using Real.rpow_lt_rpow_of_exponent_lt hp' ha1
  refine ⟨b,hpb,by exact_mod_cast hbb.trans_lt hlt,
    hbb.trans (Real.rpow_le_rpow_of_exponent_le hp'.le hag.le),?_,?_⟩
  · intro h
    exact (mem_sdiff.mp (hl hb')).2 (Nat.mem_divisors.mpr ⟨h,by omega⟩)
  · simpa only [← he b hb',div_one] using hd'

end MerelyTrue.SelfPower
