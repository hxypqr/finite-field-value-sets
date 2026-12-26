import MerelyTrue.FiniteFieldValueSets.WindowsBasic
import MerelyTrue.FiniteFieldValueSets.WindowsRoots

/-! Exceptional starting positions and the total avoidance budget. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Windows
open Finset
open Coset
variable {p : ℕ} [Fact p.Prime]


def exceptional (f : Ratio p) (m : ℕ) :=
  (range m).biUnion fun a => (Ico 1 m).biUnion fun h => hits f a h

theorem exceptional_card (f : Ratio p) (m : ℕ) (hp : m < p) :
    (exceptional f m).card ≤ m^3 := by
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _a ∈ range m, (m*m))
  · refine sum_le_sum fun a ha => card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _h ∈ Ico 1 m, m)
    · exact sum_le_sum fun h hh => (hits_card f a h ((mem_Ico.mp hh).2.trans hp)
        (mem_Ico.mp hh).1).trans (mem_Ico.mp hh).2.le
    · simp only [sum_const,Nat.card_Ico,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  · simp [pow_succ,mul_assoc]

theorem collision (f : Ratio p) {m : ℕ} {n : ZMod p} (hn : n ∈ starts f m) (t : (ZMod p)ˣ)
    {a b : ℕ} (ha : a < b) (hb : b < m) (he : step f n t a = step f n t b) :
    n ∈ exceptional f m := by
  have he' := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he
  rw [step_val f hn t a (by omega),step_val f hn t b hb] at he'
  have hh := mul_left_cancel₀ (Units.ne_zero _) he'
  have hb' : coeff f n b = coeff f n a * ∏ i ∈ range (b-a), f.eval (n+a+i) := by
    unfold coeff
    conv_lhs => rw [← Nat.add_sub_of_le ha.le,prod_range_add]
    simp [add_assoc]
  rw [hb'] at hh
  refine mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨b-a,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  apply mul_left_cancel₀ (coeff_ne f hn a (by omega))
  rw [mul_one]
  exact hh.symm

theorem entries_card (f : Ratio p) {m : ℕ} {n : ZMod p} (hn : n ∈ starts f m)
    (h : n ∉ exceptional f m) (t : (ZMod p)ˣ) :
    (entries f m n t).card = m := by
  have hh : Set.InjOn (step f n t) (↑(range m) : Set ℕ) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with h'|h'|h'
    · exact (h (collision f hn t h' (mem_range.mp hb) he)).elim
    · exact h'
    · exact (h (collision f hn t h' (mem_range.mp ha) he.symm)).elim
  unfold entries
  rw [card_image_iff.mpr hh,card_range]

def forbidden (f : Ratio p) (K : ℕ) : Finset (Finset (ZMod p)ˣ) :=
  ((starts f (long K)) ×ˢ (univ : Finset (ZMod p)ˣ)).image
    (fun z => entries f (long K) z.1 z.2)

theorem avoids (f : Ratio p) (K : ℕ) (B : Finset (ZMod p)ˣ)
    (h : ∀ T ∈ forbidden f K, ¬T ⊆ B) (n : ZMod p) : ¬hasWindow f (long K) B n := by
  rintro ⟨hn,t,ht⟩
  exact h _ (mem_image.mpr ⟨(n,t),mem_product.mpr ⟨hn,mem_univ _⟩,rfl⟩) ht

theorem forbidden_sum (f : Ratio p) (K : ℕ) (hp : long K < p)
    (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    (∑ T ∈ forbidden f K, q^T.card) ≤
      (p:ℝ)^2*q^(long K) + ((long K:ℝ)^3)*p*q^(K+1) := by
  let U := starts f (long K)
  let V := exceptional f (long K)
  have hU : (U.card:ℝ) ≤ p := by exact_mod_cast ((card_le_univ U).trans_eq (ZMod.card p))
  have hV : ((U.filter (· ∈ V)).card:ℝ) ≤ (long K:ℝ)^3 := by
    have hs : U.filter (· ∈ V) ⊆ V := fun _ h => (mem_filter.mp h).2
    exact_mod_cast (card_le_card hs).trans (exceptional_card f _ hp)
  have hu' : (Fintype.card (ZMod p)ˣ:ℝ) ≤ p := by
    exact_mod_cast (show Fintype.card (ZMod p)ˣ ≤ p by rw [ZMod.card_units]; omega)
  unfold forbidden
  apply le_trans (sum_image_le_of_nonneg fun T _ => by positivity)
  rw [sum_product]
  apply le_trans (b := ∑ n ∈ U, ∑ _t : (ZMod p)ˣ,
    (q^(long K) + if n ∈ V then q^(K+1) else 0))
  · refine sum_le_sum fun n hn => sum_le_sum fun t ht => ?_
    by_cases h : n ∈ V
    · rw [if_pos h]
      exact le_add_of_nonneg_of_le (by positivity)
        (pow_le_pow_of_le_one hq hu (long_size f K hn t hp))
    · rw [if_neg h,add_zero]
      exact le_of_eq (congrArg (q ^ ·) (entries_card f hn h t))
  · simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,
      ← sum_filter]
    calc
      _ ≤ (p:ℝ) * (p*q^(long K) + ((long K:ℝ)^3)*q^(K+1)) := by gcongr
      _ = _ := by ring

end MerelyTrue.FiniteFieldValueSets.Windows
