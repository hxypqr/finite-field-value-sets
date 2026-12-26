import Mathlib

/-! # Disjoint scaled and reflected short windows -/

namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset

variable {p b D J : ℕ}

abbrev Slots (D : ℕ) := Bool × Fin (D+1)

def site (p b : ℕ) (s : Slots D) (n : ℕ) : ℕ :=
  if s.1 then p-b^s.2.val*n else b^s.2.val*n

def sites (p b : ℕ) (I : Finset ℕ) (s : Slots D) : Finset ℕ := I.image (site p b s)

lemma slots_card (D : ℕ) : Fintype.card (Slots D) = 2*(D+1) := by
  simp [Slots]

lemma scale_lt {k l n m : ℕ} (hb : 3 ≤ b) (hJ : 1 ≤ J) (h : k < l)
    (hn : n ≤ 2*J) (hm : J ≤ m) : b^k*n < b^l*m := by
  have hb' : 0 < b := by omega
  have h1 : n < b*m := by have := Nat.mul_le_mul hb hm; omega
  calc
    _ < b^k*(b*m) := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
    _ = b^(k+1)*m := by rw [pow_succ,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb' h)

lemma scale_unique {k l n m : ℕ} (hb : 3 ≤ b) (hJ : 1 ≤ J)
    (hn : n ∈ Icc J (2*J)) (hm : m ∈ Icc J (2*J)) (he : b^k*n = b^l*m) :
    k = l ∧ n = m := by
  simp only [mem_Icc] at hn hm
  rcases lt_trichotomy k l with h|rfl|h
  · exact False.elim ((scale_lt hb hJ h hn.2 hm.1).ne he)
  · exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < b) k) he⟩
  · exact False.elim ((scale_lt hb hJ h hm.2 hn.1).ne he.symm)

lemma small_site (hb : 3 ≤ b) (hJ : 1 ≤ J) (hp : 8*b^D*J ≤ p-1)
    (k : Fin (D+1)) {n : ℕ} (hn : n ∈ Icc J (2*J)) :
    0 < b^k.val*n ∧ 2*(b^k.val*n) < p := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hx : 0 < b^k.val*n := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hle := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < b)
    (show k.val ≤ D by omega)) h₂
  rw [show b^D*(2*J) = 2*(b^D*J) by ring] at hle
  rw [mul_assoc] at hp
  omega

lemma site_mem (hb : 3 ≤ b) (hJ : 1 ≤ J) (hp : 8*b^D*J ≤ p-1)
    (s : Slots D) {n : ℕ} (hn : n ∈ Icc J (2*J)) :
    site p b s n ∈ Icc 1 (p-1) := by
  have := small_site hb hJ hp s.2 hn
  rw [site,mem_Icc]
  split <;> omega

theorem site_unique (hb : 3 ≤ b) (hJ : 1 ≤ J) (hp : 8*b^D*J ≤ p-1)
    {s t : Slots D} {n m : ℕ} (hn : n ∈ Icc J (2*J)) (hm : m ∈ Icc J (2*J))
    (he : site p b s n = site p b t m) : s = t ∧ n = m := by
  have h₁ := small_site hb hJ hp s.2 hn
  have h₂ := small_site hb hJ hp t.2 hm
  have h : s.1 = t.1 ∧ b^s.2.val*n = b^t.2.val*m := by
    unfold site at he
    cases hs : s.1 <;> cases ht : t.1 <;> simp [hs,ht] at he ⊢ <;> omega
  obtain ⟨hk,heq⟩ := scale_unique hb hJ hn hm h.2
  exact ⟨Prod.ext h.1 (Fin.ext hk),heq⟩

theorem sites_disjoint (hb : 3 ≤ b) (hJ : 1 ≤ J) (hp : 8*b^D*J ≤ p-1) :
    (∀ s : Slots D, sites p b (Icc J (2*J)) s ⊆ Icc 1 (p-1)) ∧
    (Set.univ : Set (Slots D)).PairwiseDisjoint (sites p b (Icc J (2*J))) := by
  constructor
  · intro s z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact site_mem hb hJ hp s hi
  · intro s _ t _ hst
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,he⟩ := mem_image.mp hz'
    exact hst (site_unique hb hJ hp hi hj he.symm).1

end MerelyTrue.FiniteFieldValueSets.Model
