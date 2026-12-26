import MerelyTrue.FiniteFieldValueSets.ModelDisjoint
import MerelyTrue.FiniteFieldValueSets.ModelMarkov

/-! # Expected number of uncovered patterns -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}

def missed (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω) (B : Finset Ω) :=
  ∑ i ∈ I, mark (¬ realizes (ψ i) B)

omit [Fintype Ω] [DecidableEq Ω] in
lemma missed_nonneg (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω) (B : Finset Ω) :
    0 ≤ missed I ψ B := sum_nonneg fun _ _ => mark_nonneg _

omit [Fintype Ω] [DecidableEq Ω] in
lemma missed_lt (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω) (B : Finset Ω)
    (h : missed I ψ B < 1) : ∀ i ∈ I, realizes (ψ i) B := by
  intro i hi
  by_contra hn
  exact (not_le.mpr h) ((mark_true hn).symm.le.trans (single_le_sum
    (f := fun i => mark (¬ realizes (ψ i) B)) (fun _ _ => mark_nonneg _) hi))

omit [Fintype Ω] [DecidableEq Ω] in
lemma missed_half (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω) (B : Finset Ω)
    (h : 2/(I.card:ℝ) * missed I ψ B < 1) :
    ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ i ∈ J, realizes (ψ i) B := by
  let f := fun i => realizes (ψ i) B
  exact ⟨I.filter f,filter_subset ..,count_half (failures_count I f) h,
    fun i hi => (mem_filter.mp hi).2⟩

lemma failures_estimate (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (hK : 1 ≤ K) (q : ℝ) (hq : 0 < q) (hu : q ≤ 1)
    {x : ℝ} (hl : q = 1 ∨ (K:ℝ)^2*x ≤ (Fintype.card Ω:ℝ)*q^K) :
    avg q (missed I ψ) ≤ (I.card:ℝ)*Real.exp (-x) := by
  unfold missed
  rw [avg_sum I (fun i B => mark (¬ realizes (ψ i) B))]
  refine (sum_le_card_nsmul _ _ (Real.exp (-x)) ?_).trans_eq (nsmul_eq_mul ..)
  intro i _
  refine (prob_fails hP (ψ i) hK q hq hu).trans ?_
  split_ifs with he
  · exact (Real.exp_pos _).le
  · rw [Real.exp_le_exp,div_le_iff₀ (by positivity)]
    linarith only [hl.resolve_left he]

lemma failure_all_arith {P I : ℝ} (hp : 2 ≤ P) (hi : I ≤ P) :
    I * Real.exp (-(2*Real.log (2*P))) ≤ 1/4 := by
  have h : 0 < P := by linarith
  rw [Real.exp_neg,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (by positivity), ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  norm_num
  nlinarith

lemma failure_half_arith (I : ℝ) : I*Real.exp (-Real.log 4) ≤ I/4 := by
  rw [Real.exp_neg,Real.exp_log (by norm_num),div_eq_mul_inv]

end MerelyTrue.FiniteFieldValueSets.Model
