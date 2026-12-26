import Mathlib

/-! # Bernoulli subsets and disjoint containment events

The expectation is an explicit finite sum. Its generating product gives
the containment probability exactly for every fixed subset.
-/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def mark (s : Prop) : ℝ := if s then 1 else 0

lemma mark_true {s : Prop} (h : s) : mark s = 1 := if_pos h
lemma mark_false {s : Prop} (h : ¬s) : mark s = 0 := if_neg h
lemma mark_nonneg (s : Prop) : 0 ≤ mark s := by unfold mark; split <;> norm_num
lemma mark_le (s : Prop) : mark s ≤ 1 := by unfold mark; split <;> norm_num

def weight (q : ℝ) (B : Finset Ω) : ℝ :=
  q^B.card * (1-q)^((univ \ B).card)

def avg (q : ℝ) (F : Finset Ω → ℝ) : ℝ :=
  ∑ B ∈ (univ : Finset Ω).powerset, weight q B * F B

abbrev prob (q : ℝ) (s : Finset Ω → Prop) := avg q (fun B => mark (s B))

variable {q : ℝ}

lemma weight_nonneg (hq : 0 ≤ q) (hu : q ≤ 1) (B : Finset Ω) : 0 ≤ weight q B :=
  mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hu) _)

lemma avg_mono (hq : 0 ≤ q) (hu : q ≤ 1) {F G : Finset Ω → ℝ} (h : ∀ B, F B ≤ G B) :
    avg q F ≤ avg q G :=
  sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (h B) (weight_nonneg hq hu B)

lemma avg_sum {ι : Type} (I : Finset ι) (f : ι → Finset Ω → ℝ) :
    avg q (fun B => ∑ i ∈ I, f i B) = ∑ i ∈ I, avg q (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma avg_add (F G : Finset Ω → ℝ) :
    avg q (fun B => F B + G B) = avg q F + avg q G := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (F G : Finset Ω → ℝ) :
    avg q (fun B => F B - G B) = avg q F - avg q G := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_mul (c : ℝ) (F : Finset Ω → ℝ) :
    avg q (fun B => c * F B) = c * avg q F := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun B _ => mul_left_comm _ _ _

lemma prob_subset (q : ℝ) (T : Finset Ω) : prob q (fun B => T ⊆ B) = q^T.card := by
  let g := fun x => if x ∈ T then (0:ℝ) else 1-q
  calc
    _ = ∑ B ∈ (univ : Finset Ω).powerset, (∏ _x ∈ B, q) * ∏ x ∈ univ \ B, g x := by
      refine sum_congr rfl fun B _ => ?_
      dsimp only
      by_cases h : T ⊆ B
      · have he : (∏ x ∈ univ \ B, g x) = ∏ _x ∈ univ \ B, (1-q) := by
          refine prod_congr rfl fun x hx => ?_
          exact if_neg (fun h' => (mem_sdiff.mp hx).2 (h h'))
        rw [mark_true h,mul_one,he,prod_const,prod_const]
        rfl
      · obtain ⟨x,hx,hb⟩ := not_subset.mp h
        have he : (∏ x ∈ univ \ B, g x) = 0 :=
          prod_eq_zero (i := x) (mem_sdiff.mpr ⟨mem_univ _,hb⟩) (if_pos hx)
        rw [mark_false h,he,mul_zero,mul_zero]
    _ = ∏ x : Ω, (q+g x) := (prod_add (fun _ => q) g univ).symm
    _ = ∏ x : Ω, if x ∈ T then q else 1 := by
      refine prod_congr rfl fun x _ => ?_
      by_cases h : x ∈ T <;> simp [g,h]
    _ = _ := by rw [Fintype.prod_ite_mem,prod_const]

lemma avg_one (q : ℝ) : avg q (fun _B : Finset Ω => 1) = 1 := by
  simpa [prob,mark] using prob_subset q (∅ : Finset Ω)

lemma avg_card (q : ℝ) :
    avg q (fun B : Finset Ω => (B.card:ℝ)) = (Fintype.card Ω:ℝ)*q := by
  have h (B : Finset Ω) : (B.card:ℝ) = ∑ x : Ω, mark ({x} ⊆ B) := by
    simp [mark]
  simp_rw [h]
  rw [avg_sum univ (fun x B => mark ({x} ⊆ B))]
  have hh (x : Ω) : avg q (fun B => mark ({x} ⊆ B)) = q := by
    simpa using prob_subset q ({x} : Finset Ω)
  simp only [hh,sum_const,nsmul_eq_mul,card_univ]

lemma prob_avoid (hq : 0 ≤ q) (hu : q ≤ 1) (s : Finset Ω → Prop)
    (hs : 1/4 ≤ prob q s) (bad : Finset (Finset Ω))
    (hb : (∑ T ∈ bad, q^T.card) < 1/4) :
    ∃ B, s B ∧ ∀ T ∈ bad, ¬T ⊆ B := by
  by_contra! hn
  have h (B : Finset Ω) : mark (s B) ≤ ∑ T ∈ bad, mark (T ⊆ B) := by
    by_cases hB : s B
    · obtain ⟨T,ht,hsub⟩ := hn B hB
      exact (mark_le _).trans ((mark_true hsub).symm.le.trans
        (single_le_sum (f := fun T => mark (T ⊆ B)) (fun _ _ => mark_nonneg _) ht))
    · rw [mark_false hB]
      exact sum_nonneg fun _ _ => mark_nonneg _
  have ha := (hs.trans (avg_mono hq hu h))
  rw [avg_sum bad (fun T B => mark (T ⊆ B))] at ha
  have hh (T : Finset Ω) : avg q (fun B => mark (T ⊆ B)) = q^T.card := prob_subset q T
  simp only [hh] at ha
  exact (not_le.mpr hb) ha

end MerelyTrue.FiniteFieldValueSets.Model
