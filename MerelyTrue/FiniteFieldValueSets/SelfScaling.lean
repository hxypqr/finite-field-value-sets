import MerelyTrue.FiniteFieldValueSets.SelfProjection
import MerelyTrue.FiniteFieldValueSets.SelfBase

/-! Multiplicative scaling transferred to torsion-free projections. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset

variable {p : ℕ} [Fact p.Prime]

private def coord (p : ℕ) [Fact p.Prime] :
    Additive (ZMod p)ˣ ≃+ ZMod (p-1) :=
  (zmodAddCyclicAddEquiv (G := Additive (ZMod p)ˣ) inferInstance).symm.trans
    (ZMod.ringEquivCongr (by
      change Nat.card (ZMod p)ˣ = p - 1
      rw [Nat.card_eq_fintype_card,ZMod.card_units])).toAddEquiv

private def label (u : (ZMod p)ˣ) : ZMod (p-1) :=
  coord p (Additive.ofMul u)

private theorem label_mul_pow (u v : (ZMod p)ˣ) (t : ℕ) :
    label (u * v^t) = label u + t * label v := by
  change coord p (Additive.ofMul u + t • Additive.ofMul v) = _
  rw [map_add, map_nsmul, nsmul_eq_mul]
  rfl

/-- The constant in a projection inequality, with a full interval of slopes. -/
def UniformProjection (D : ℕ) (κ C : ℝ) : Prop :=
  ∀ (G : Finset (ℚ × ℚ)) (N : ℕ), Set.InjOn Prod.snd (G : Set (ℚ × ℚ)) →
    (∀ t ∈ (Finset.range (D+1)).image (Nat.cast : ℕ → ℚ), (G.image (proj t)).card ≤ N) →
    (G.card : ℝ) ≤ C * (N:ℝ)^κ

theorem group_transfer {D : ℕ} {κ C : ℝ} (hproj : UniformProjection D κ C)
    (S : Finset ℕ) (P Q : ℕ → (ZMod p)ˣ) (V : Finset (ZMod p))
    (hq : Set.InjOn Q (S : Set ℕ))
    (hp : ∀ t : ℕ, t ≤ D → ∃ e : ℕ, ∀ n ∈ S, ∃ v ∈ V,
      v^e = ((P n * Q n ^ t : (ZMod p)ˣ) : ZMod p)) :
    (S.card : ℝ) ≤ C * (((D+1)*V.card : ℕ) : ℝ)^κ := by
  haveI : NeZero (p-1) := ⟨by have := (Fact.out : p.Prime).one_lt; omega⟩
  apply projection_transfer hproj S (label ∘ P) (label ∘ Q) V.card
  · intro n hn k hk he
    exact hq hn hk (Additive.ofMul.injective ((coord p).injective he))
  · intro t ht
    obtain ⟨e,he⟩ := hp t ht
    let H (v : ZMod p) := if h : v^e ≠ 0 then label (Units.mk0 _ h) else 0
    apply Finset.card_le_card_of_surjOn H
    intro r hr
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨v,hv,hvalue⟩ := he n hn
    refine ⟨v,hv,?_⟩
    have hv' : v^e ≠ 0 := hvalue.symm ▸ (P n * Q n ^ t).ne_zero
    unfold H
    rw [dif_pos hv', show Units.mk0 (v^e) hv' = P n * Q n ^ t from Units.ext hvalue,
      label_mul_pow]
    rfl

def values (p j : ℕ) (I : Finset ℕ) : Finset (ZMod p) :=
  I.image (fun n : ℕ => (n : ZMod p)^(n^j))

def initial (p X : ℕ) : Finset (ZMod p) :=
  values p 1 (Icc 1 X)

/-- The identity clearing all powers of the common multiplier. -/
theorem scaling_identity (b n D t j : ℕ) (ht : t ≤ D) :
    (((b^t*n : ℕ) : ZMod p)^((b^t*n)^j))^((b^(D-t))^j) =
      (n:ZMod p)^((b^D*n)^j) * ((b:ZMod p)^((b^D*n)^j))^t := by
  rw [← pow_mul, ← mul_pow (b^t*n) (b^(D-t)), Nat.mul_right_comm, ← pow_add,
    Nat.add_sub_of_le ht, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm t, mul_comm]

theorem scaled_bound {D : ℕ} {κ C : ℝ} (hproj : UniformProjection D κ C)
    {b : ℕ} (hb : 0 < b) (hbp : b < p)
    (S : Finset ℕ) (j : ℕ) (V : Finset (ZMod p))
    (hs : ∀ n ∈ S, 0 < n ∧ n < p)
    (hinj : Set.InjOn (fun n : ℕ => unit p b ^ ((b^D*n)^j)) (S : Set ℕ))
    (hval : ∀ t : ℕ, t ≤ D → ∀ n ∈ S, ((b^t*n : ℕ) : ZMod p)^((b^t*n)^j) ∈ V) :
    (S.card : ℝ) ≤ C * (((D+1)*V.card : ℕ) : ℝ)^κ := by
  apply group_transfer hproj S (fun n => unit p n ^ ((b^D*n)^j))
    (fun n => unit p b ^ ((b^D*n)^j)) V hinj
  intro t ht
  refine ⟨(b^(D-t))^j, fun n hn => ⟨_,hval t ht n hn,?_⟩⟩
  obtain ⟨hn1,hn2⟩ := hs n hn
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, unit_val hb hbp, unit_val hn1 hn2]
    using scaling_identity (p := p) b n D t j ht

lemma inj_initial {b D M : ℕ} (hd : M ≤ orderOf (unit p b))
    (hcop : b.Coprime (p-1)) :
    Set.InjOn (fun n : ℕ => unit p b ^ ((b^D*n)^1)) (↑(Icc 1 M) : Set ℕ) := by
  intro x hx y hy he
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
  simp only [pow_one, pow_eq_pow_iff_modEq] at he
  have hc := (hcop.pow_left D).of_dvd_right (order_dvd (unit p b))
  have h := Nat.ModEq.cancel_left_of_coprime hc.symm he
  exact h.eq_of_abs_lt (abs_lt.mpr (by constructor <;> omega))

theorem initial_bound {D : ℕ} {κ C : ℝ} (hproj : UniformProjection D κ C)
    {b M X : ℕ} (hb : 0 < b) (hbp : b < p) (hcop : b.Coprime (p-1))
    (hd : M ≤ orderOf (unit p b)) (hsize : b^D*M ≤ X) (hx : X < p) :
    (M : ℝ) ≤ C * (((D+1)*(initial p X).card : ℕ) : ℝ)^κ := by
  have hmx := (Nat.le_mul_of_pos_left M (pow_pos hb D)).trans hsize
  have hS : (Finset.Icc 1 M).card = M := by rw [Nat.card_Icc]; omega
  rw [← hS]
  apply scaled_bound hproj hb hbp (Icc 1 M) 1 _ _ (inj_initial hd hcop)
  · intro t ht n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    refine mem_image.mpr ⟨b^t*n, mem_Icc.mpr ⟨Nat.mul_pos (pow_pos hb _) hn1,?_⟩, rfl⟩
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right hb ht) hn2).trans hsize
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    exact ⟨hn1, by omega⟩

end MerelyTrue.SelfPower
