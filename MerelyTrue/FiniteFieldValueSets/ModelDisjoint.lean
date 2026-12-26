import MerelyTrue.FiniteFieldValueSets.ModelProbability
import MerelyTrue.FiniteFieldValueSets.ModelPacking

/-! # The failure probability for one permutation pattern -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}

lemma prob_disjoint (q : ℝ) (f : Ω → Finset Ω) (S T : Finset Ω)
    (hs : (S : Set Ω).PairwiseDisjoint f) (ht : ∀ i ∈ S, Disjoint T (f i)) :
    prob q (fun B => T ⊆ B ∧ ∀ i ∈ S, ¬ f i ⊆ B) =
      q^T.card * ∏ i ∈ S, (1-q^(f i).card) := by
  induction S using Finset.induction_on generalizing T with
  | empty => simpa using prob_subset q T
  | @insert a S ha ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert] at hs
    have ht' (i) (hi : i ∈ S) := ht i (mem_insert_of_mem hi)
    have hu (i) (hi : i ∈ S) : Disjoint (T ∪ f a) (f i) :=
      disjoint_union_left.mpr ⟨ht' i hi,hs.2 i hi (by rintro rfl; contradiction)⟩
    let U : Finset Ω → Prop := fun B => ∀ i ∈ S, ¬ f i ⊆ B
    have he (B : Finset Ω) :
        mark (T ⊆ B ∧ ∀ i ∈ insert a S, ¬ f i ⊆ B) =
        mark (T ⊆ B ∧ U B) - mark (T ∪ f a ⊆ B ∧ U B) := by
      by_cases h : f a ⊆ B <;> simp [mark,U,h,union_subset_iff]
      split_ifs <;> norm_num
    unfold prob
    simp_rw [he]
    rw [avg_sub]
    change prob q (fun B => T ⊆ B ∧ U B) - prob q (fun B => T ∪ f a ⊆ B ∧ U B) = _
    unfold U
    rw [ih T hs.1 ht',ih _ hs.1 hu,card_union_of_disjoint (ht a (mem_insert_self ..)),
      pow_add,prod_insert ha]
    ring

def realizes (ψ : Fin K → Equiv.Perm Ω) (B : Finset Ω) : Prop :=
  ∃ t : Ω, ∀ j : Fin K, ψ j t ∈ B

lemma prob_fails (hP : 2 ≤ Fintype.card Ω) (ψ : Fin K → Equiv.Perm Ω) (hK : 1 ≤ K)
    (q : ℝ) (hq : 0 < q) (hu : q ≤ 1) :
    prob q (fun B => ¬ realizes ψ B) ≤
      if q = 1 then 0 else Real.exp (-(Fintype.card Ω:ℝ)*q^K/(K:ℝ)^2) := by
  obtain ⟨S,hs,hc⟩ := packing ψ hK
  have hm : prob q (fun B => ¬ realizes ψ B) ≤
      prob q (fun B => (∅ : Finset Ω) ⊆ B ∧ ∀ i ∈ S, ¬ block ψ i ⊆ B) := by
    apply avg_mono hq.le hu
    intro B
    dsimp only
    by_cases h : realizes ψ B
    · rw [mark_false (not_not.mpr h)]
      exact mark_nonneg _
    · rw [mark_true h,mark_true (And.intro (empty_subset B)
        (show ∀ i ∈ S, ¬ block ψ i ⊆ B from fun i _ h' => h ⟨i,(block_subset ψ i B).mp h'⟩))]
  rw [prob_disjoint q _ _ _ hs (by simp),card_empty,pow_zero,one_mul] at hm
  refine hm.trans ?_
  have hp : (∏ i ∈ S, (1-q^(block ψ i).card)) ≤ (1-q^K)^S.card := by
    rw [← prod_const]
    refine prod_le_prod (fun i _ => sub_nonneg.mpr (pow_le_one₀ hq.le hu)) (fun i _ => ?_)
    exact sub_le_sub_left (pow_le_pow_of_le_one hq.le hu (block_card ψ i)) _
  refine hp.trans ?_
  split_ifs with he
  · have hs' : S.card ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hc
      omega
    simp [he,hs']
  calc
    _ ≤ (Real.exp (-q^K))^S.card := pow_le_pow_left₀ (sub_nonneg.mpr
      (pow_le_one₀ hq.le hu)) (by linarith [Real.add_one_le_exp (-q^K)]) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp,le_div_iff₀ (by positivity)]
      have hh : (Fintype.card Ω:ℝ) ≤ S.card*(K:ℝ)^2 := by exact_mod_cast hc
      linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hq.le K)]

end MerelyTrue.FiniteFieldValueSets.Model
