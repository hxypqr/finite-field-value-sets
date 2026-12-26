import MerelyTrue.FiniteFieldValueSets.SelfBase

/-! # Sidon pairs from discrete indices on short intervals -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset MerelyTrue.SelfPower

variable {p : ℕ} [Fact p.Prime]

def coord (p : ℕ) [Fact p.Prime] : Additive (ZMod p)ˣ ≃+ ZMod (p-1) :=
  (zmodAddCyclicAddEquiv (G := Additive (ZMod p)ˣ) inferInstance).symm.trans
    (ZMod.ringEquivCongr (by
      change Nat.card (ZMod p)ˣ = p - 1
      rw [Nat.card_eq_fintype_card,ZMod.card_units])).toAddEquiv

def ind (p : ℕ) [Fact p.Prime] (n : ℕ) := coord p (Additive.ofMul (unit p n))

def vw (p : ℕ) [Fact p.Prime] (b n : ℕ) : ZMod (p-1) × ZMod (p-1) :=
  (n*ind p b, ind p n)

lemma ind_pow (p : ℕ) [Fact p.Prime] (b n : ℕ) :
    coord p (Additive.ofMul (unit p b ^ n)) = n*ind p b := by
  change coord p (n • Additive.ofMul (unit p b)) = _
  rw [map_nsmul,nsmul_eq_mul]
  rfl

lemma vw_eq {b i j k l : ℕ} (he : vw p b i + vw p b j = vw p b k + vw p b l) :
    i+j ≡ k+l [MOD orderOf (unit p b)] ∧ unit p i * unit p j = unit p k * unit p l := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [vw,Prod.fst_add,← add_mul,← Nat.cast_add] at h₁
  rw [← ind_pow,← ind_pow] at h₁
  refine ⟨pow_eq_pow_iff_modEq.mp (Additive.ofMul.injective ((coord p).injective h₁)),?_⟩
  apply Additive.ofMul.injective
  apply (coord p).injective
  change coord p (Additive.ofMul (unit p i) + Additive.ofMul (unit p j)) =
    coord p (Additive.ofMul (unit p k) + Additive.ofMul (unit p l))
  rw [map_add, map_add]
  exact h₂

def Sidon (p : ℕ) [Fact p.Prime] (b : ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, ∀ l ∈ I,
    vw p b i + vw p b j = vw p b k + vw p b l →
      (i = k ∧ j = l) ∨ (i = l ∧ j = k)

private lemma casts_inj {x y : ℕ} (hx : x < p) (hy : y < p) (he : (x:ZMod p) = y) :
    x = y := by
  simpa only [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using
    congrArg ZMod.val he

theorem sidon {b a z : ℕ} (ha : 1 ≤ a) (hz : z < p)
    (hd : 2*(z-a) < orderOf (unit p b)) : Sidon p b (Icc a z) := by
  intro i hi j hj k hk l hl he
  obtain ⟨hs,hp⟩ := vw_eq he
  simp only [mem_Icc] at hi hj hk hl
  have hsum := hs.eq_of_abs_lt (abs_lt.mpr (by constructor <;> omega))
  have hsum' : (i:ZMod p) + j = k + l := by rw [← Nat.cast_add,← Nat.cast_add,hsum]
  have hprod : (i:ZMod p)*j = k*l := by
    have h := congrArg (fun x : (ZMod p)ˣ => (x:ZMod p)) hp
    simpa only [Units.val_mul,unit_val (by omega : 0 < i) (by omega : i < p),
      unit_val (by omega : 0 < j) (by omega : j < p),
      unit_val (by omega : 0 < k) (by omega : k < p),
      unit_val (by omega : 0 < l) (by omega : l < p)] using h
  have h : ((i:ZMod p)-k)*(i-l) = 0 := by linear_combination i*hsum' - hprod
  rcases mul_eq_zero.mp h with h|h
  · have := casts_inj (by omega) (by omega) (sub_eq_zero.mp h)
    left
    omega
  · have := casts_inj (by omega) (by omega) (sub_eq_zero.mp h)
    right
    omega

end MerelyTrue.FiniteFieldValueSets.Model
