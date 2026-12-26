import MerelyTrue.FiniteFieldValueSets.CosetDivisor

/-! The product of consecutive ratios can equal one at very few points.
A finite nonzero order detects a point at which exactly one of the
two product polynomials vanishes. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Windows
open Finset
open Coset
variable {p : ℕ} [Fact p.Prime]

open Polynomial

def linProd (A B : ZMod p) (h : ℕ) : (ZMod p)[X] :=
  ∏ i ∈ range h, (C A * (X+C (i : ZMod p)) + C B)

theorem linProd_eval (A B x : ZMod p) (h : ℕ) :
    (linProd A B h).eval x = ∏ i ∈ range h, (A*(x+i)+B) := by
  simp [linProd,eval_prod]

theorem order_zero (A B x : ZMod p) (h : ℕ) (hp : h < p) (hAB : A = 0 → B ≠ 0) :
    (if A = 0 then 0 else Ratio.extend h (fun _ => (1:ZMod 2)) (-B/A - x)) =
      (if (linProd A B h).eval x = 0 then 1 else 0) := by
  rw [linProd_eval]
  by_cases ha : A = 0
  · simp [ha,hAB ha]
  rw [if_neg ha]
  unfold Ratio.extend
  have he (i : ℕ) : A*(x+i)+B = 0 ↔ -B/A - x = (i : ZMod p) := by
    rw [sub_eq_iff_eq_add,div_eq_iff ha]
    constructor <;> intro h <;> linear_combination -h
  have hh : (∏ i ∈ range h, (A*(x+i)+B)) = 0 ↔ (-B/A - x).val < h := by
    rw [prod_eq_zero_iff]
    constructor
    · rintro ⟨i,hi,he'⟩
      have hi' := mem_range.mp hi
      rwa [(he i).mp he',ZMod.val_natCast_of_lt (hi'.trans hp)]
    · intro hx
      exact ⟨_,mem_range.mpr hx,(he _).mpr (ZMod.natCast_zmod_val _).symm⟩
  simp only [hh]

theorem linProd_degree (A B : ZMod p) (h : ℕ) : (linProd A B h).natDegree ≤ h := by
  unfold linProd
  apply le_trans (natDegree_prod_le ..)
  apply le_trans (b := ∑ _i ∈ range h, (1:ℕ)) _ (by simp)
  refine sum_le_sum fun i _ => (natDegree_add_le ..).trans (max_le ?_ (by simp))
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact (natDegree_add_le ..).trans (by simp)

theorem diff_ne (f : Ratio p) (h : ℕ) (hp : h < p) (hh : 0 < h) :
    linProd f.A f.B h - linProd f.C f.D h ≠ 0 := by
  obtain ⟨x,hx⟩ := f.residue_witness h hp (fun _ => (1:ZMod 2)) ⟨0,hh,one_ne_zero⟩
  have ha : f.A = 0 → f.B ≠ 0 := fun e e' => f.det (by simp [e,e'])
  have hc : f.C = 0 → f.D ≠ 0 := fun e e' => f.det (by simp [e,e'])
  intro he
  apply hx
  unfold Ratio.residue
  rw [order_zero _ _ x h hp ha,order_zero _ _ x h hp hc,sub_eq_zero.mp he,sub_self]

def hits (f : Ratio p) (a h : ℕ) : Finset (ZMod p) :=
  univ.filter fun n => (∏ i ∈ range h, f.eval (n + a + i)) = 1

theorem hits_card (f : Ratio p) (a h : ℕ) (hp : h < p) (hh : 0 < h) :
    (hits f a h).card ≤ h := by
  let D := linProd f.A f.B h - linProd f.C f.D h
  have hs : (hits f a h).image (fun n => n + (a:ZMod p)) ⊆ D.roots.toFinset := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have he := (mem_filter.mp hn).2
    simp only [Ratio.eval,prod_div_distrib] at he
    rw [Multiset.mem_toFinset,mem_roots (diff_ne f h hp hh)]
    unfold IsRoot
    rw [eval_sub,linProd_eval,linProd_eval]
    exact sub_eq_zero.mpr (eq_of_div_eq_one he)
  have hi : Set.InjOn (fun n => n + (a:ZMod p)) (↑(hits f a h) : Set (ZMod p)) :=
    fun _ _ _ _ e => add_right_cancel e
  rw [← card_image_iff.mpr hi]
  exact (card_le_card hs).trans (D.roots.toFinset_card_le.trans ((card_roots' D).trans
    ((natDegree_sub_le ..).trans (max_le (linProd_degree ..) (linProd_degree ..)))))

end MerelyTrue.FiniteFieldValueSets.Windows
