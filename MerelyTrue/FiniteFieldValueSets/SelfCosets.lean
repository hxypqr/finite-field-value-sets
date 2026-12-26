import MerelyTrue.FiniteFieldValueSets.SelfCharacters
import MerelyTrue.FiniteFieldValueSets.SelfCosetBase

/-! §5.1. The coset self-power bound is uniform in the subgroup and its coset. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter
open scoped Classical

def cosetValues {p : ℕ} [Fact p.Prime] (X : ℕ) (H : Subgroup (ZMod p)ˣ)
    (y : (ZMod p)ˣ ⧸ H) : Finset (ZMod p) :=
  (initial p X).filter fun z => ∃ u : (ZMod p)ˣ, (u:ZMod p) = z ∧ QuotientGroup.mk' H u = y

lemma coset_stable {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (y : (ZMod p)ˣ ⧸ H) {d b n : ℕ} (hi : H.index = d)
    (hb : 0 < b) (hbp : b < p) (hc : b.Coprime (p-1))
    (hn : 0 < n) (hnp : n < p) (hnd : n ≡ 1 [MOD d])
    (hy : QuotientGroup.mk' H (unit p n) = y) (t : ℕ) :
    let c := b^(d*d.totient)
    ∃ u : (ZMod p)ˣ, (u:ZMod p) = ((c^t*n:ℕ) : ZMod p)^(c^t*n) ∧
      QuotientGroup.mk' H u = y := by
  let c := b^(d*d.totient)
  let v := (unit p b)^(d*d.totient)
  have hdiv := H.index_dvd_card
  rw [hi,Nat.card_eq_fintype_card,ZMod.card_units] at hdiv
  have hm : c ≡ 1 [MOD d] := by
    unfold c
    rw [Nat.mul_comm,pow_mul]
    simpa using (Nat.ModEq.pow_totient (hc.of_dvd_right hdiv)).pow d
  have hm' : c^t*n ≡ 1 [MOD d] := by simpa using (hm.pow t).mul hnd
  have hd : Nat.card ((ZMod p)ˣ ⧸ H) = d := hi
  have hv : QuotientGroup.mk' H v = 1 := by
    unfold v
    rw [map_pow,pow_mul,← hd,pow_card_eq_one',one_pow]
  refine ⟨(v^t * unit p n)^(c^t*n),?_,?_⟩
  · simp only [c,v,Nat.cast_mul,Nat.cast_pow,Units.val_mul,Units.val_pow_eq_pow_val,
      unit_val hb hbp,unit_val hn hnp]
  · rw [map_pow,map_mul,map_pow,hv,hy,one_pow,one_mul]
    conv_rhs => rw [← pow_one y]
    rw [pow_eq_pow_iff_modEq]
    exact hm'.of_dvd (hd ▸ orderOf_dvd_natCard y)

theorem self_cosets (hKT : KatzTao kappaStar) (hPV : PolyaVinogradov)
    {d : ℕ} (hd : 0 < d) {θ ε : ℝ} (hθ : 1/2 < θ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ X : ℕ, (p:ℝ)^θ ≤ X → X < p →
      ∀ H : Subgroup (ZMod p)ˣ, H.index = d → ∀ y : (ZMod p)ˣ ⧸ H,
        (X:ℝ)^(1/kappaStar-ε) ≤ (cosetValues X H y).card := by
  obtain ⟨K,hK,hpv⟩ := hPV
  have ht : 0 < θ := by linarith
  obtain ⟨D,κ,C,hκ,hC,hrκ,hproj⟩ := projection_choice hKT (zero_lt_one.trans kappaStar_spec.1)
    (sub_lt_self _ hε)
  obtain ⟨α,hα,hα₁⟩ := exists_between
    (max_lt ((div_lt_one ht).mpr hθ) hrκ)
  have ha := (le_max_left _ _).trans_lt hα
  have ha₀ := lt_trans (by positivity) ha
  have hr' := (le_max_right _ _).trans_lt hα
  have hta : 1/2 < θ*α := by rw [mul_comm]; exact (div_lt_iff₀ ht).mp ha
  let L := d*d.totient
  have hL : 0 < L := Nat.mul_pos hd (Nat.totient_pos.mpr hd)
  filter_upwards [coset_base ht ha₀ hα₁ D L hL,
    coset_size hK ht hta hr' d (C*((D:ℝ)+1)^κ)] with p hbase hsize
  intro inst X hx hxp H hi y
  have hp := (Fact.out:p.Prime).pos
  have hx0 : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx : (0:ℝ)<X)
  obtain ⟨b,hb,hbp,hc,ho,hs⟩ := hbase X hx hxp
  have hbp' : b < p := (Nat.le_self_pow hL.ne' _).trans_lt hbp
  have hc' := pow_pos hb L
  have hmx := (Nat.le_mul_of_pos_left _ (pow_pos hc' D)).trans hs
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp)
  obtain ⟨S,hS,hcard,hgood⟩ := select_parameters H y hd hi (hmx.trans_lt hxp)
    (by positivity) (hpv p)
  apply card_lower hκ hC hx0 (hsize X S.card hx hcard)
  apply scaled_bound (D:=D) hproj hc' hbp S 1
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hn)
    exact ⟨h1,h2.trans_lt (hmx.trans_lt hxp)⟩
  · exact (inj_initial ho (hc.pow_left L)).mono (coe_subset.mpr hS)
  intro t ht' n hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hn)
  obtain ⟨hnd,hy⟩ := hgood n hn
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(b^L)^t*n,
    mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hc' _) h1,?_⟩,rfl⟩,?_⟩
  · exact (Nat.mul_le_mul (Nat.pow_le_pow_right hc' ht') h2).trans hs
  · rw [pow_one]
    exact coset_stable H y hi hb hbp' hc h1 (h2.trans_lt (hmx.trans_lt hxp)) hnd hy t

end MerelyTrue.SelfPower
