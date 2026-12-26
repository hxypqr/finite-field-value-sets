import MerelyTrue.FiniteFieldValueSets.SelfPower
import MerelyTrue.FiniteFieldValueSets.SelfRoots

/-! Higher self-powers in initial intervals. Restricting to prime parameters
costs less than any fixed power of X and avoids a sieve remainder. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

lemma extract_inj {β : Type} [DecidableEq β] (s : Finset ℕ) (f : ℕ → β) :
    ∃ S ⊆ s, Set.InjOn f (S : Set ℕ) ∧ (s.image f).card ≤ S.card := by
  let S := s.filter fun x => ∀ y ∈ s, f y = f x → x ≤ y
  refine ⟨S,filter_subset _ _,?_,?_⟩
  · intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact le_antisymm (hx' _ hy he.symm) (hy' _ hx he)
  · apply card_le_card_of_surjOn f
    intro b hb
    obtain ⟨x,hx,hb⟩ := mem_image.mp hb
    let U := s.filter fun y => f y = b
    have hu : U.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩
    have hz := mem_filter.mp (U.min'_mem hu)
    refine ⟨U.min' hu,mem_filter.mpr ⟨hz.1,?_⟩,hz.2⟩
    exact fun y hy he => U.min'_le _ (mem_filter.mpr ⟨hy,he.trans hz.2⟩)

lemma power_subset {M d j : ℕ} (hj : 0 < j) (hd : M ≤ d) [NeZero d] :
    ∃ S ⊆ Icc 1 M, Set.InjOn (fun n : ℕ => (n:ZMod d)^j) (S : Set ℕ) ∧
      M.primesLE.card ≤ d.divisors.card^(2*j)*S.card + d.divisors.card := by
  let B := M.primesLE \ d.divisors
  let f : ℕ → ZMod d := fun n => (n:ZMod d)^j
  have hm (n : ℕ) (hn : n ∈ B) : n ∈ Icc 1 M ∧ n.Coprime d := by
    obtain ⟨hn,hnd⟩ := mem_sdiff.mp hn
    obtain ⟨hl,hq⟩ := Nat.mem_primesLE.mp hn
    exact ⟨mem_Icc.mpr ⟨hq.pos,hl⟩,hq.coprime_iff_not_dvd.mpr fun h =>
      hnd (Nat.mem_divisors.mpr ⟨h,NeZero.ne _⟩)⟩
  obtain ⟨S,hS,hi,hc⟩ := extract_inj B f
  refine ⟨S,fun n hn => (hm n (hS hn)).1,hi,?_⟩
  have hf : B.card ≤ d.divisors.card^(2*j)*(B.image f).card := by
    apply card_le_mul_card_image
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    let u : ℕ → (ZMod d)ˣ := fun n =>
      if h : n.Coprime d then ZMod.unitOfCoprime n h else 1
    have hu (n : ℕ) (hn : n ∈ B) : (u n : ZMod d) = n := by
      dsimp [u]
      rw [dif_pos (hm n hn).2]
      rfl
    apply le_trans _ (roots_bound hj d)
    apply card_le_card_of_injOn (fun n => u n / u x)
    · intro n hn
      obtain ⟨hn,hfn⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [div_pow,div_eq_one]
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val,hu n hn,hu x hx] using hfn
    · intro n hn m hm' he
      have hn := (mem_filter.mp hn).1
      have hm' := (mem_filter.mp hm').1
      have hu' : u n = u m := mul_right_cancel
        (show u n*(u x)⁻¹ = u m*(u x)⁻¹ by simpa only [div_eq_mul_inv] using he)
      have he' : n ≡ m [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((hu n hn).symm.trans ((congrArg Units.val hu').trans (hu m hm')))
      obtain ⟨hn1,hn2⟩ := mem_Icc.mp (hm n hn).1
      obtain ⟨hm1,hm2⟩ := mem_Icc.mp (hm m hm').1
      exact he'.eq_of_abs_lt (abs_lt.mpr (by constructor <;> omega))
  exact (card_sdiff_add_card_inter M.primesLE d.divisors).symm.le.trans
    (Nat.add_le_add (hf.trans (Nat.mul_le_mul_left _ hc)) (card_le_card inter_subset_right))

lemma higher_size {u v θ a : ℝ} (hu : 0 < u) (hv : u < v) (ha : v < a) (hθ : 0 < θ)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ p : ℕ in atTop, ∀ X d L : ℕ, (p:ℝ)^θ ≤ X → 0 < d → d ≤ p →
      (⌊(X:ℝ)^a⌋₊).primesLE.card ≤ d.divisors.card^k * L + d.divisors.card →
      (X:ℝ)^u ≤ (L:ℝ)+1 := by
  let δ := (v-u)/(k:ℝ)
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hd₀ : 0 < δ := div_pos (by linarith) hk'
  filter_upwards [divisor_small (mul_pos hθ hd₀),
    eventual_scale hθ (primes_large (hu.trans (hv.trans ha)) ha),eventually_ge_atTop 2]
    with p hd hg hp
  intro X d L hx hd' hdp hL
  have hxp : (0:ℝ)<X := lt_of_lt_of_le (by positivity) hx
  have hdiv : (d.divisors.card:ℝ) ≤ (X:ℝ)^δ := by
    apply (hd d hd' hdp).trans
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hx hd₀.le
  have hpow := pow_le_pow_left₀ (by positivity) hdiv k
  rw [← Real.rpow_mul_natCast hxp.le,show δ*k = v-u from div_mul_cancel₀ _ hk'.ne'] at hpow
  have hdiv' := hdiv.trans (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ X from by exact_mod_cast (show 0 < X by exact_mod_cast hxp))
    (show δ ≤ v-u from div_le_self (by linarith) (by exact_mod_cast hk)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X:ℝ)^(v-u))
  rw [← Real.rpow_add hxp,sub_add_cancel,mul_add,mul_one]
  apply (hg X hx).trans
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg L)) hdiv')
  exact_mod_cast hL

theorem higher_eventual {κ₀ θ r : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀)
    (hθ : 0 < θ) (hr : r < 1/κ₀) {j : ℕ} (hj : 0 < j) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ X : ℕ, (p:ℝ)^θ ≤ X → X < p →
      (X:ℝ)^r ≤ (values p j (Icc 1 X)).card := by
  obtain ⟨D,κ,C,hκ,hC,hrκ,hproj⟩ := projection_choice h hk hr
  obtain ⟨u,hu,hu₁⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) hrκ)
  obtain ⟨v,hv,hv₁⟩ := exists_between hu₁
  obtain ⟨a,ha,ha₁⟩ := exists_between hv₁
  have hu₀ := (le_max_left _ _).trans_lt hu
  have hr' := (le_max_right _ _).trans_lt hu
  filter_upwards [scale_base hθ (hu₀.trans (hv.trans ha)) ha₁ D,
    higher_size hu₀ hv ha hθ (2*j) (by omega),
    eventual_scale hθ (eventually_pow_gap hr' (2*(C*((D:ℝ)+1)^κ))),
    eventual_scale hθ (eventually_pow_large hu₀ 3)] with p hbase hnum hg hX
  intro inst X hx hxp
  have hp := (Fact.out:p.Prime).pos
  have hx0 : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx : (0:ℝ)<X)
  obtain ⟨b,hb,hbp,hc,hd,hs⟩ := hbase X hx hxp
  let d := orderOf (unit p b)
  let M := ⌊(X:ℝ)^a⌋₊
  have hd0 : 0 < d := orderOf_pos _
  letI : NeZero d := ⟨hd0.ne'⟩
  have hdp : d ≤ p := (Nat.le_of_dvd (by omega : 0 < p-1)
    (order_dvd (unit p b))).trans (by omega)
  obtain ⟨S,hS,hi,hc'⟩ := power_subset hj hd
  have hh := hnum X d S.card hx hd0 hdp hc'
  apply card_lower (D:=D) (M:=S.card) hκ hC hx0 (by linarith [hg X hx,hX X hx])
  apply scaled_bound hproj hb hbp S j
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hn)
    have hmx := (Nat.le_mul_of_pos_left M (pow_pos hb D)).trans hs
    exact ⟨h1,lt_of_le_of_lt (h2.trans hmx) hxp⟩
  · intro n hn m hm he
    rw [pow_eq_pow_iff_modEq,mul_pow,mul_pow] at he
    have hcop := ((hc.pow_left D).pow_left j).of_dvd_right (order_dvd (unit p b))
    have he' := Nat.ModEq.cancel_left_of_coprime hcop.symm he
    apply hi hn hm
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ d).mpr he'
  · intro t ht n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hn)
    refine mem_image.mpr ⟨b^t*n,mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hb _) h1,?_⟩,rfl⟩
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right hb ht) h2).trans hs

theorem higher_powers (hKT : KatzTao kappaStar) {j : ℕ} (hj : 0 < j)
    {θ ε : ℝ} (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (X : ℕ), (p:ℝ)^θ ≤ X → X < p →
      c*(X:ℝ)^(1/kappaStar-ε) ≤ (values p j (Icc 1 X)).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (higher_eventual hKT
    (zero_lt_one.trans kappaStar_spec.1) hθ (sub_lt_self _ hε) hj)
  obtain ⟨c,hc,hc'⟩ := absorb_small (1/kappaStar-ε) N
  refine ⟨c,hc,fun p inst X hx hxp => ?_⟩
  have hp := (Fact.out:p.Prime).pos
  have hx0 : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx : (0:ℝ)<X)
  exact hc' p X _ hx0 hxp.le (values_pos _ hx0) (fun hp' => hN p hp' X hx hxp)

end MerelyTrue.SelfPower
