import MerelyTrue.FiniteFieldValueSets.Windows

/-! For K=3 the half-start construction supplies many distinct internal
transition pairs but rules out every legal nine-term orbit. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Windows
open Finset
open Coset
variable {p : ℕ} [Fact p.Prime]

open scoped Classical

private theorem forbidden_input (A B : ZMod p) (hAB : A = 0 → B ≠ 0)
    (n : ZMod p) (i : ℕ) (h : A*(n+i)+B = 0) : n = -B/A - i := by
  have ha : A ≠ 0 := by
    intro he
    exact hAB he (by simpa [he] using h)
  rw [eq_sub_iff_add_eq,eq_div_iff ha]
  linear_combination h

theorem starts_many (f : Ratio p) (m : ℕ) :
    p ≤ (starts f m).card + 2*(m-1) := by
  let U : Finset (ZMod p) := (range (m-1)).image (fun i : ℕ => -f.B/f.A - i)
  let V : Finset (ZMod p) := (range (m-1)).image (fun i : ℕ => -f.D/f.C - i)
  have he : (univ : Finset (ZMod p)) ⊆ starts f m ∪ (U ∪ V) := by
    intro n _
    by_cases hn : n ∈ starts f m
    · exact mem_union_left _ hn
    apply mem_union_right
    simp only [starts,mem_filter,mem_univ,true_and,Ratio.regular] at hn
    push Not at hn
    obtain ⟨i,hi,h⟩ := hn
    by_cases ha : f.A*(n+i)+f.B = 0
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,
        (forbidden_input _ _ (fun e e' => f.det (by simp [e,e'])) _ _ ha).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,
        (forbidden_input _ _ (fun e e' => f.det (by simp [e,e'])) _ _ (h ha)).symm⟩)
  have hu : U.card ≤ m-1 := card_image_le.trans_eq (card_range _)
  have hv : V.card ≤ m-1 := card_image_le.trans_eq (card_range _)
  have h := (card_le_card he).trans (card_union_le ..)
  rw [card_univ,ZMod.card] at h
  have := card_union_le U V
  omega

def transitions (f : Ratio p) (B : Finset (ZMod p)ˣ) : Finset ((ZMod p)ˣ × (ZMod p)ˣ) :=
  (B ×ˢ B).filter fun z => ∃ n ∈ starts f 3, ∃ w ∈ B,
    (z.2 : ZMod p) = f.eval n * (z.1 : ZMod p) ∧
    (w : ZMod p) = f.eval (n+1) * (z.2 : ZMod p)

theorem three_count (f : Ratio p) (B : Finset (ZMod p)ˣ) (J : Finset (ZMod p))
    (hJ : ∀ n ∈ J, hasWindow f 3 B n) : J.card ≤ (transitions f B).card := by
  have hex : ∀ n ∈ J, ∃ t, entries f 3 n t ⊆ B := fun n hn => (hJ n hn).2
  choose! t ht using hex
  let F := fun n => (t n,step f n (t n) 1)
  have h1 (n) (hn : n ∈ J) : (step f n (t n) 1 : ZMod p) = f.eval n * (t n : ZMod p) := by
    simpa [step_zero] using step_succ f (hJ n hn).1 (t n) 0 (by decide)
  have hi : Set.InjOn F ↑J := by
    intro n hn m hm h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    have he := congrArg (fun z : (ZMod p)ˣ => (z:ZMod p)) hb
    rw [h1 n hn,h1 m hm,ha] at he
    apply f.inj _ _ (mul_right_cancel₀ (Units.ne_zero _) he)
    · simpa using (mem_filter.mp (hJ n hn).1).2 0 (by decide)
    · simpa using (mem_filter.mp (hJ m hm).1).2 0 (by decide)
  rw [← card_image_iff.mpr hi]
  apply card_le_card
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  have h (i : ℕ) (hi : i < 3) : step f n (t n) i ∈ B :=
    ht n hn (mem_image_of_mem _ (mem_range.mpr hi))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,h 1 (by decide)⟩,
    n,(hJ n hn).1,_,h 2 (by decide),h1 n hn,?_⟩
  · simpa [F,step_zero] using h 0 (by decide)
  · simpa [F] using step_succ f (hJ n hn).1 (t n) 1 (by decide)

theorem three_windows : ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime] (f : Ratio p),
    ∃ B : Finset (ZMod p)ˣ, (B.card:ℝ) ≤ boundHalf 3 p ∧
      p ≤ 2*(transitions f B).card + 4 ∧ ∀ n, ¬hasWindow f 9 B n := by
  filter_upwards [local_windows 3 (by decide)] with p hp inst f
  obtain ⟨B,hB,⟨J,_,hJ,h⟩,he⟩ := (hp f).2
  refine ⟨B,hB,?_,he⟩
  have := starts_many f 3
  have := three_count f B J h
  omega

end MerelyTrue.FiniteFieldValueSets.Windows
