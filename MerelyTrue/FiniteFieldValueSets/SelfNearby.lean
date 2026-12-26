import MerelyTrue.FiniteFieldValueSets.SelfPower

/-! A pair of small bases with close D-th powers and large relative order.
We pigeonhole the D-th powers directly, so no exponential approximation is needed. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

lemma close_cell {p D : ℕ} (hp : 1 ≤ p) {a z η : ℝ} (hza : z < a) (hη : 0 < η)
    (B : Finset ℕ) (hB : ∀ q ∈ B, (q:ℝ) ≤ (p:ℝ)^a) :
    ∃ S ⊆ B, (B.card:ℝ) ≤ (S.card:ℝ) * (2*(p:ℝ)^((a-z)*D+η)) ∧
      ∀ q ∈ S, ∀ r ∈ S, (q:ℝ)^D-(r:ℝ)^D ≤ (p:ℝ)^(z*D-η) := by
  let U := (p:ℝ)^((a-z)*D+η)
  let V := (p:ℝ)^(z*D-η)
  let f := fun q : ℕ => ⌊(q:ℝ)^D/V⌋₊
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0:ℝ)<p := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hp' (by have := sub_pos.mpr hza; positivity)
  have hV : 0 < V := by unfold V; positivity
  have hf : ∀ q ∈ B, f q ∈ range (⌊U⌋₊+1) := by
    intro q hq
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.floor_mono
    rw [div_le_iff₀ hV]
    apply (pow_le_pow_left₀ (by positivity) (hB q hq) D).trans
    unfold U V
    rw [← Real.rpow_add hp₀,← Real.rpow_mul_natCast hp₀.le]
    exact le_of_eq (by congr 1; ring)
  obtain ⟨m,_,hm⟩ := largest_fiber (nonempty_range_iff.mpr (by omega)) f hf
  rw [card_range] at hm
  refine ⟨B.filter (fun q => f q = m),filter_subset _ _,?_,?_⟩
  · apply (Nat.cast_le.mpr hm).trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (⌊U⌋₊:ℝ)+1 ≤ 2*U
    linarith [Nat.floor_le (by linarith : 0 ≤ U)]
  intro q hq r hr
  have he := (mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm
  have hl := Nat.lt_floor_add_one ((q:ℝ)^D/V)
  change (q:ℝ)^D/V < (f q:ℝ) + 1 at hl
  rw [he] at hl
  have hu := Nat.floor_le (by positivity : 0 ≤ (r:ℝ)^D/V)
  have hg : (q:ℝ)^D/V - (r:ℝ)^D/V ≤ 1 := by unfold f at hl; linarith
  rw [← sub_div,div_le_iff₀ hV,one_mul] at hg
  exact hg

lemma prime_cell {v a z η : ℝ} (D : ℕ) (hv : 0 < v) (hz : v < z)
    (ha : z < a) (hη : 0 < η) (hgap : v+((a-z)*D+η) < z) :
    ∀ᶠ p : ℕ in atTop, ∃ S : Finset ℕ, (p:ℝ)^v ≤ S.card ∧
      (∀ q ∈ S, Nat.Prime q ∧ (q:ℝ) ≤ (p:ℝ)^a ∧ q.Coprime (p-1) ∧ (p:ℝ)^z ≤ q) ∧
      ∀ q ∈ S, ∀ r ∈ S, (q:ℝ)^D-(r:ℝ)^D ≤ (p:ℝ)^(z*D-η) := by
  obtain ⟨w,hw,hw'⟩ := exists_between ha
  have hz₀ := hv.trans hz
  filter_upwards [abundant_good_primes (hz₀.trans ha) hw' (hz₀.trans hw),
      eventually_pow_gap hw 4,eventually_ge_atTop 2] with p hb hg hp
  let A := (⌊(p:ℝ)^a⌋₊).primesLE \ (p-1).divisors
  let B := A \ range (⌊(p:ℝ)^z⌋₊+1)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : (0:ℝ)<p := by linarith
  have hB : ∀ q ∈ B, Nat.Prime q ∧ (q:ℝ) ≤ (p:ℝ)^a ∧ q.Coprime (p-1) ∧ (p:ℝ)^z ≤ q := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    obtain ⟨h3,h4⟩ := mem_sdiff.mp h1
    obtain ⟨hl,hq⟩ := Nat.mem_primesLE.mp h3
    refine ⟨hq,(Nat.cast_le.mpr hl).trans (Nat.floor_le (by positivity)),
      hq.coprime_iff_not_dvd.mpr fun h => h4 (Nat.mem_divisors.mpr ⟨h,by omega⟩),?_⟩
    simp only [mem_range,not_lt] at h2
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast h2)
  obtain ⟨S,hS,hsc,hcell⟩ := close_cell (D:=D) (by omega : 1 ≤ p) ha hη B
    (fun q hq => (hB q hq).2.1)
  refine ⟨S,?_,fun q hq => hB q (hS hq),hcell⟩
  have hcard : A.card ≤ B.card + (⌊(p:ℝ)^z⌋₊+1) := by
    have hh := (card_sdiff_add_card_inter A (range (⌊(p:ℝ)^z⌋₊+1))).symm.le.trans
      (Nat.add_le_add_left (card_le_card inter_subset_right) _)
    rwa [card_range] at hh
  have hcard' := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hcard'
  have hcount : 2*(p:ℝ)^z ≤ B.card := by
    change (p:ℝ)^w ≤ A.card at hb
    linarith [Real.one_le_rpow hp' hz₀.le,Nat.floor_le (by positivity : 0 ≤ (p:ℝ)^z)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*(p:ℝ)^((a-z)*D+η))
  apply le_trans _ (hcount.trans hsc)
  rw [mul_left_comm,← Real.rpow_add hp₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp' hgap.le) (by norm_num)

theorem nearby_bases {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ H : ℕ, (p:ℝ)^(1-δ) ≤ H →
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b < p ∧ (a*b).Coprime (p-1) ∧
      ⌊(p:ℝ)^α⌋₊ ≤ orderOf (unit p b / unit p a) ∧
      2*b^D*⌊(p:ℝ)^α⌋₊ ≤ H ∧ 2*(b^D-a^D)*p ≤ a^D*H := by
  have hD : 0 < (D:ℝ)+1 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < (1-α)/((D:ℝ)+1) by
    exact div_pos (by linarith) hD)
  let k := n+1
  have hk : (0:ℝ)<k := by unfold k; positivity
  have hk' : 1/(k:ℝ)*((D:ℝ)+1) < 1-α :=
    (lt_div_iff₀ hD).mp (by simpa only [k,Nat.cast_add,Nat.cast_one] using hn)
  have hk₁ : 1/(k:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast (by omega : 1 ≤ k))
  obtain ⟨u,hu,hu'⟩ := exists_between ((div_lt_div_iff_of_pos_right hk).mpr hα₁)
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  obtain ⟨z,hz,hz'⟩ := exists_between hv'
  have hu₀ := lt_trans (by positivity) hu
  have hzv : 0 < z-v := sub_pos.mpr hz
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hz'
    (show z < z+(z-v)/((D:ℝ)+1) from lt_add_of_pos_right _ (by positivity)))
  have ha₁ := ha'.trans_le (min_le_left _ _)
  have hstep := (lt_div_iff₀ hD).mp (show a-z < (z-v)/((D:ℝ)+1) by
    linarith [ha'.trans_le (min_le_right _ _)])
  let η := a-z
  have hη : 0 < η := sub_pos.mpr ha
  have hgap : v+((a-z)*(D:ℝ)+η) < z := by unfold η; linarith
  have hsize : a*(D:ℝ)+α < 1 := by
    linarith [mul_lt_mul_of_pos_right ha₁ hD,hu₀.trans (hv.trans (hz.trans ha))]
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hη (sub_pos.mpr hsize))
  have hδ₁ := hδ'.trans_le (min_le_left _ _)
  have hδ₂ : a*(D:ℝ)+α < 1-δ := by linarith [hδ'.trans_le (min_le_right _ _)]
  refine ⟨δ,hδ,by linarith [mul_nonneg (hu₀.trans (hv.trans (hz.trans ha))).le (Nat.cast_nonneg (α:=ℝ) D)],?_⟩
  filter_upwards [prime_cell D (hu₀.trans hv) hz ha hη hgap,
    order_numerical hu₀ hv ((div_lt_iff₀ hk).mp hu),
    eventually_pow_gap hδ₂ 2,eventually_pow_gap (show 1-η < 1-δ by linarith) 2]
    with p hcell hnum hsize' hsmall
  intro inst H hH
  obtain ⟨S,hS,hgood,hclose⟩ := hcell
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : (1:ℝ)<p := by exact_mod_cast hp
  have hp₀ : (0:ℝ)<p := by linarith
  have hs : S.Nonempty := card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hS : (0:ℝ) < S.card))
  let x := S.min' hs
  have hx : x ∈ S := S.min'_mem hs
  obtain ⟨d,_,L,hL,he,hl,hd⟩ := order_from_primes S (unit p x) k
    (ha₁.trans_le hk₁) ((lt_div_iff₀ hk).mp ha₁)
    (fun q hq => ⟨(hgood q hq).1,(hgood q hq).2.1⟩)
  obtain ⟨hl',hd'⟩ := hnum L.card d (hS.trans (by exact_mod_cast hl)) hd
  obtain ⟨y,hy⟩ := card_pos.mp hl'
  obtain ⟨hx₀,_,hxc,hxz⟩ := hgood x hx
  obtain ⟨_,hya,hyc,_⟩ := hgood y (hL hy)
  have hxy : x ≤ y := S.min'_le y (hL hy)
  have hyp : (p:ℝ)^a < p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hp' (ha₁.trans_le hk₁)
  refine ⟨x,y,hx₀.pos,hxy,by exact_mod_cast hya.trans_lt hyp,hxc.mul_left hyc,?_,?_,?_⟩
  · rw [he _ hy]
    exact_mod_cast (Nat.floor_le (by positivity)).trans hd'
  · rw [Real.rpow_add hp₀,Real.rpow_mul_natCast hp₀.le,← mul_assoc] at hsize'
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hya D)
      (by norm_num : (0:ℝ) ≤ 2)) (Nat.floor_le (by positivity : 0 ≤ (p:ℝ)^α))
      (by positivity) (by positivity)
    exact_mod_cast h.trans (hsize'.trans hH)
  · have hbound : 2*((y:ℝ)^D-(x:ℝ)^D)*p ≤ (x:ℝ)^D*H := by
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hclose y (hL hy) x hx) (by norm_num : (0:ℝ) ≤ 2))
        hp₀.le)
      apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) hxz D)
        (hsmall.trans hH) (by positivity) (by positivity))
      rw [← Real.rpow_mul_natCast hp₀.le,mul_left_comm ((p:ℝ)^_),← Real.rpow_add hp₀,
        mul_assoc,← Real.rpow_add_one hp₀.ne']
      exact le_of_eq (by congr 2; ring)
    exact_mod_cast (show (2:ℝ) * ((↑(y^D-x^D:ℕ)):ℝ) * p ≤ (x:ℝ)^D*H by
      rw [Nat.cast_sub (Nat.pow_le_pow_left hxy D),Nat.cast_pow,Nat.cast_pow]; exact hbound)

end MerelyTrue.SelfPower
