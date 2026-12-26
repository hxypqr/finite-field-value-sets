import MerelyTrue.FiniteFieldValueSets.SharpProducts

/-! # A signed inhomogeneous recurrence

The two cases of the recurrence are treated together. Taking a majority
sign at the first step turns the constant term at the next step into a
fixed shift. The quadratic then factors explicitly.
-/

namespace MerelyTrue.FiniteFieldValueSets
open Finset

variable {p : ℕ} [Fact p.Prime]

private lemma separate_signs (S : Finset ℕ) (δ : ℕ → ZMod p)
    (hδ : ∀ n, δ n = 1 ∨ δ n = -1) :
    ∃ (I : Finset ℕ) (e : ZMod p), I ⊆ S ∧ S.card ≤ 2*I.card ∧ ∀ n ∈ I, δ n = e := by
  let I := S.filter (fun n => δ n = 1)
  let J := S.filter (fun n => ¬ δ n = 1)
  have he : I.card + J.card = S.card := card_filter_add_card_filter_not _
  by_cases h : J.card ≤ I.card
  · exact ⟨I,1,filter_subset _ _,by omega,fun _ hn => (mem_filter.mp hn).2⟩
  · exact ⟨J,-1,filter_subset _ _,by omega,fun n hn => (hδ n).resolve_left (mem_filter.mp hn).2⟩

private lemma signed_gap (w δ : ℕ → ZMod p) (t : ZMod p) (ht : t = 1 ∨ t = -1)
    (hδ : ∀ n, δ n = 1 ∨ δ n = -1) (hs : ∀ n, δ (n+1) = t*δ n)
    (hw : ∀ n, w (n+1) = (n+1 : ZMod p)*w n + δ n)
    {i j : ℕ} (_hi : i ≤ p-2) (hj : j ≤ p-2) (hi0 : w i = 0) (hj0 : w j = 0)
    (hij : i < j) : i + 3 ≤ j := by
  have hd : δ i ≠ 0 := by rcases hδ i with h|h <;> simp [h]
  have h1 : w (i+1) = δ i := by rw [hw i, hi0, mul_zero, zero_add]
  have hne : j ≠ i+1 := fun h => hd (h1.symm.trans (h ▸ hj0))
  by_contra h
  have hji : j = i+2 := by omega
  have hp := (Fact.out : p.Prime).two_le
  have hh : ((i:ZMod p)+2+t) ≠ 0 := by
    rcases ht with rfl|rfl
    · convert sharp_nat_nonzero (p := p) (n := i+3) (by omega) (by omega) using 1
      push_cast
      ring
    · convert sharp_nat_nonzero (p := p) (n := i+1) (by omega) (by omega) using 1
      push_cast
      ring
  apply mul_ne_zero hh hd
  rw [hji, hw (i+1), h1, hs] at hj0
  push_cast at hj0
  linear_combination hj0

theorem sharp_signed_recurrence (hST : SharpIncidence p)
    (w δ : ℕ → ZMod p) (t : ZMod p) (ht : t = 1 ∨ t = -1)
    (hδ : ∀ n, δ n = 1 ∨ δ n = -1) (hs : ∀ n, δ (n+1) = t*δ n)
    (hw : ∀ n, w (n+1) = (n+1 : ZMod p)*w n + δ n) :
    p^6 ≤ 16^6 * 686 * ((range p).image w).card^11 := by
  have hp := (Fact.out : p.Prime).two_le
  have hg := zeroSpacing_goodAdjacent w (p-2) (signed_gap w δ t ht hδ hs hw)
  obtain ⟨I,e,hI,hcard,hconst⟩ := separate_signs (goodAdjacentIndices w (p-2)) δ hδ
  let A := (range p).image w
  let b := t*e
  let z := fun n => w (n+1) + b
  have hm (i : ℕ) (hi : i < p) : w i ∈ A := mem_image_of_mem _ (mem_range.mpr hi)
  have hgood (n : ℕ) (hn : n ∈ I) : n+2 < p ∧ w n ≠ 0 ∧ w (n+1) ≠ 0 := by
    obtain ⟨hn',h⟩ := mem_filter.mp (hI hn)
    exact ⟨by have := mem_range.mp hn'; omega, h⟩
  have hstep (n : ℕ) (hn : n ∈ I) : w (n+1) - e = (n+1:ZMod p)*w n := by
    rw [hw, hconst n hn, add_sub_cancel_right]
  have hzi : (I.image z).card ≤ A.card := by
    refine (card_le_card (t := A.image (· + b)) ?_).trans card_image_le
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := (hgood i hi).1
    exact mem_image_of_mem _ (hm (i+1) (by omega))
  have hi : Set.InjOn (fun n => (w n, z n)) (I : Set ℕ) := by
    intro i hi j hj h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have he : w (i+1) = w (j+1) := add_right_cancel h₂
    have h₃ := hstep j hj
    rw [← h₁, ← he, hstep i hi] at h₃
    have he' := add_right_cancel (mul_right_cancel₀ (hgood i hi).2.1 h₃)
    have hi' := (hgood i hi).1
    have hj' := (hgood j hj).1
    exact sharp_nat_inj (by omega) (by omega) he'
  let q1 := -(2*b+e)
  let q0 := b*(b+e)
  have hquad (n : ℕ) (hn : n ∈ I) :
      w n ∈ A ∧ w n ≠ 0 ∧ quadraticCoeff 1 q1 q0 (z n) ≠ 0 ∧
      z n + quadraticCoeff 1 q1 q0 (z n) / w n ∈ A := by
    obtain ⟨hn',h₀,h₁⟩ := hgood n hn
    have hq : quadraticCoeff 1 q1 q0 (z n) = w (n+1)*((n+1:ZMod p)*w n) := by
      rw [← hstep n hn]
      unfold quadraticCoeff z q1 q0
      ring
    have hnp : (n+1:ZMod p) ≠ 0 := by
      simpa using sharp_nat_nonzero (p := p) (n := n+1) (by omega) (by omega)
    rw [hq]
    refine ⟨hm n (by omega), h₀, mul_ne_zero h₁ (mul_ne_zero hnp h₀), ?_⟩
    have he : w (n+2) = z n + w (n+1)*((n+1:ZMod p)*w n)/w n := by
      rw [hw (n+1), hs, hconst n hn]
      unfold z b
      push_cast
      field_simp
      ring
    rw [← he]
    exact hm _ hn'
  have h := sharp_quadratic_transitions hST I A w z 1 q1 q0 one_ne_zero hzi hi hquad
  have hc : I.card ≤ p := by
    have hI' : I ⊆ range (p-2) := hI.trans (filter_subset _ _)
    have hh := card_le_card hI'
    rw [card_range] at hh
    omega
  rw [min_eq_left hc] at h
  exact sharp_absorb (card_pos.mpr ⟨_,hm 0 (by omega)⟩) (by omega) h

end MerelyTrue.FiniteFieldValueSets
