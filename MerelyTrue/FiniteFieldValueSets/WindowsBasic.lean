import MerelyTrue.FiniteFieldValueSets.CosetDivisor

/-! Legal windows and the lower bound for the number of distinct entries.
The index set uses zero-based time, so a window of length m needs
exactly the first m−1 regular ratios. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Windows
open Finset
open Coset
variable {p : ℕ} [Fact p.Prime]

open scoped Classical

def starts (f : Ratio p) (m : ℕ) : Finset (ZMod p) :=
  univ.filter fun n => ∀ i < m-1, f.regular (n+i)

theorem starts_lt (f : Ratio p) (m : ℕ) (hm : 2 ≤ m) :
    (starts f m).card ≤ Fintype.card (ZMod p)ˣ := by
  have hx : ∃ x, ¬ f.regular x := by
    by_cases h : f.A = 0
    · have hc : f.C ≠ 0 := fun e => f.det (by simp [h,e])
      exact ⟨-f.D/f.C,fun hx => hx.2 (by field_simp; ring)⟩
    · exact ⟨-f.B/f.A,fun hx => hx.1 (by field_simp; ring)⟩
  obtain ⟨x,hx⟩ := hx
  have hn : x ∉ starts f m := fun h => hx (by simpa using (mem_filter.mp h).2 0 (by omega))
  have hs : starts f m ⊆ univ.erase x := fun i hi =>
    mem_erase.mpr ⟨fun h => hn (h ▸ hi), mem_univ i⟩
  rw [ZMod.card_units]
  simpa [card_erase_of_mem,ZMod.card] using card_le_card hs

def coeff (f : Ratio p) (n : ZMod p) (j : ℕ) := ∏ i ∈ range j, f.eval (n+i)

def factor (f : Ratio p) (n : ZMod p) (j : ℕ) : (ZMod p)ˣ :=
  if h : coeff f n j ≠ 0 then Units.mk0 _ h else 1

def step (f : Ratio p) (n : ZMod p) (t : (ZMod p)ˣ) (j : ℕ) := t * factor f n j

def entries (f : Ratio p) (m : ℕ) (n : ZMod p) (t : (ZMod p)ˣ) := (range m).image (step f n t)

def hasWindow (f : Ratio p) (m : ℕ) (B : Finset (ZMod p)ˣ) (n : ZMod p) :=
  n ∈ starts f m ∧ ∃ t, entries f m n t ⊆ B

theorem step_zero (f : Ratio p) (n : ZMod p) (t : (ZMod p)ˣ) : step f n t 0 = t := by
  simp [step,factor,coeff]

theorem coeff_ne (f : Ratio p) {m : ℕ} {n : ZMod p} (hn : n ∈ starts f m)
    (j : ℕ) (hj : j < m) : coeff f n j ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun i hi =>
    f.nonzero ((mem_filter.mp hn).2 i (by have := mem_range.mp hi;omega))

theorem step_val (f : Ratio p) {m : ℕ} {n : ZMod p} (hn : n ∈ starts f m)
    (t : (ZMod p)ˣ) (j : ℕ) (hj : j < m) :
    (step f n t j : ZMod p) = t * coeff f n j := by
  simp [step,factor,coeff_ne f hn j hj]

theorem step_succ (f : Ratio p) {m : ℕ} {n : ZMod p} (hn : n ∈ starts f m)
    (t : (ZMod p)ˣ) (j : ℕ) (hj : j < m-1) :
    (step f n t (j+1) : ZMod p) = f.eval (n+j) * (step f n t j : ZMod p) := by
  rw [step_val f hn _ _ (by omega),step_val f hn _ _ (by omega)]
  unfold coeff
  rw [prod_range_succ]
  ring

theorem window_iff (f : Ratio p) (m : ℕ) (B : Finset (ZMod p)ˣ) (n : ZMod p) :
    hasWindow f m B n ↔ n ∈ starts f m ∧ ∃ u : ℕ → (ZMod p)ˣ,
      (∀ j < m, u j ∈ B) ∧ ∀ j < m-1, (u (j+1) : ZMod p) = f.eval (n+j) * (u j : ZMod p) := by
  constructor
  · rintro ⟨hn,t,ht⟩
    exact ⟨hn,step f n t,fun j hj => ht (mem_image_of_mem _ (mem_range.mpr hj)),step_succ f hn t⟩
  · rintro ⟨hn,u,hu,hrec⟩
    have he (j : ℕ) (hj : j < m) : step f n (u 0) j = u j := by
      induction j with
      | zero => exact step_zero ..
      | succ j ih =>
        apply Units.ext
        rw [step_succ f hn _ _ (by omega), ih (by omega), hrec j (by omega)]
    refine ⟨hn,u 0,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [he j (mem_range.mp hj)]
    exact hu _ (mem_range.mp hj)

def long (K : ℕ) := K*(K-1)+3

theorem ratio_count (f : Ratio p) {m : ℕ} {n : ZMod p} (hn : n ∈ starts f m)
    (t : (ZMod p)ˣ) (hp : m < p) :
    let s := (entries f m n t).card
    m-1 ≤ s*(s-1)+1 := by
  let U := entries f m n t
  let rr := fun j : ℕ => f.eval (n+j)
  let divs : (ZMod p)ˣ × (ZMod p)ˣ → ZMod p := fun z => (z.1 : ZMod p) / z.2
  have hr : Set.InjOn rr (↑(range (m-1)) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he : (i : ZMod p) = j := add_left_cancel
      (f.inj ((mem_filter.mp hn).2 i hi') ((mem_filter.mp hn).2 j hj') hij)
    have hv := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega : i < p),ZMod.val_natCast_of_lt (by omega : j < p)] at hv
  have hs : (range (m-1)).image rr ⊆ insert 1 (U.offDiag.image divs) := by
    intro r h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hj' := mem_range.mp hj
    have hr' : rr j = divs (step f n t (j+1),step f n t j) := by
      dsimp [divs,rr]
      rw [step_succ f hn t j hj',mul_div_cancel_right₀ _ (Units.ne_zero _)]
    rw [hr']
    by_cases hh : step f n t (j+1) = step f n t j
    · exact mem_insert.mpr (Or.inl (by simp [divs,hh,Units.ne_zero]))
    · exact mem_insert.mpr (Or.inr (mem_image_of_mem _ (mem_offDiag.mpr
        ⟨mem_image_of_mem _ (mem_range.mpr (by omega)),mem_image_of_mem _
          (mem_range.mpr (by omega)),hh⟩)))
  have ht := (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
  rw [card_image_iff.mpr hr,card_range,offDiag_card] at ht
  simpa [U,Nat.mul_sub] using ht

theorem long_size (f : Ratio p) (K : ℕ) {n : ZMod p} (hn : n ∈ starts f (long K))
    (t : (ZMod p)ˣ) (hp : long K < p) : K+1 ≤ (entries f (long K) n t).card := by
  by_contra! hs
  have hl := ratio_count f hn t hp
  have hb : (entries f (long K) n t).card ≤ K := by omega
  have hh := Nat.mul_le_mul hb (Nat.sub_le_sub_right hb 1)
  unfold long at *
  omega

end MerelyTrue.FiniteFieldValueSets.Windows
