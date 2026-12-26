import MerelyTrue.FiniteFieldValueSets.ModelFailure

/-! # The probabilistic covering lemma and forbidden sets

The two quarter-probability conclusions are stated separately. Their
existence corollaries permit a finite family of extra forbidden patterns.
-/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset
open scoped Classical

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}

theorem probability_all (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (hI : I.card ≤ Fintype.card Ω) (hK : 1 ≤ K)
    (q : ℝ) (hq : 0 < q) (hu : q ≤ 1)
    (hl : q = 1 ∨ 2*(K:ℝ)^2 * Real.log (2*(Fintype.card Ω:ℝ)) ≤
      (Fintype.card Ω:ℝ)*q^K) :
    1/4 ≤ prob q (fun B : Finset Ω => (B.card:ℝ) ≤ 2*(Fintype.card Ω:ℝ)*q ∧
      ∀ n ∈ I, realizes (ψ n) B) := by
  have hp : 2 ≤ (Fintype.card Ω:ℝ) := by exact_mod_cast hP
  have hx := failures_estimate I ψ hP hK q hq hu
    (x := 2*Real.log (2*(Fintype.card Ω:ℝ))) (by
      exact hl.imp_right (fun h => le_trans (le_of_eq (by ring)) h))
  have he := hx.trans (failure_all_arith hp (by exact_mod_cast hI))
  exact joint_markov (T := 2*(Fintype.card Ω:ℝ)*q) (a := 1/2) hq hu (by positivity) (missed I ψ) (missed_nonneg I ψ) _
    (fun B hB h => ⟨hB,missed_lt I ψ B h⟩) (le_of_eq (by ring)) he (by norm_num)

theorem probability_half (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (hK : 1 ≤ K)
    (q : ℝ) (hq : 0 < q) (hu : q ≤ 1)
    (hl : q = 1 ∨ (K:ℝ)^2 * Real.log 4 ≤ (Fintype.card Ω:ℝ)*q^K) :
    1/4 ≤ prob q (fun B : Finset Ω => (B.card:ℝ) ≤ 4*(Fintype.card Ω:ℝ)*q ∧
      ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ n ∈ J, realizes (ψ n) B) := by
  have hp : 2 ≤ (Fintype.card Ω:ℝ) := by exact_mod_cast hP
  have hx := failures_estimate I ψ hP hK q hq hu hl
  have he := normalize_half (Nat.cast_nonneg _) (hx.trans (failure_half_arith _))
  refine joint_markov (T := 4*(Fintype.card Ω:ℝ)*q) (a := 1/4) (b := 1/2) hq hu (by positivity)
    (fun B => 2/(I.card:ℝ)*missed I ψ B)
    (fun B => mul_nonneg (by positivity) (missed_nonneg I ψ B)) _
    (fun B hB h => ⟨hB,missed_half I ψ B h⟩) (le_of_eq (by ring)) ?_ (by norm_num)
  rw [avg_mul]
  exact he

theorem cover_all (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (hI : I.card ≤ Fintype.card Ω) (hK : 1 ≤ K)
    (q : ℝ) (hq : 0 < q) (hu : q ≤ 1)
    (hl : q = 1 ∨ 2*(K:ℝ)^2 * Real.log (2*(Fintype.card Ω:ℝ)) ≤
      (Fintype.card Ω:ℝ)*q^K)
    (bad : Finset (Finset Ω)) (hb : (∑ T ∈ bad, q^T.card) < 1/4) :
    ∃ B : Finset Ω, (B.card:ℝ) ≤ 2*(Fintype.card Ω:ℝ)*q ∧
      (∀ n ∈ I, ∃ t : Ω, ∀ j : Fin K, ψ n j t ∈ B) ∧ ∀ T ∈ bad, ¬T ⊆ B := by
  obtain ⟨B,⟨h₁,h₂⟩,h₃⟩ := prob_avoid hq.le hu _
    (probability_all I ψ hP hI hK q hq hu hl) bad hb
  exact ⟨B,h₁,h₂,h₃⟩

theorem cover_half (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (_hI : I.card ≤ Fintype.card Ω) (hK : 1 ≤ K)
    (q : ℝ) (hq : 0 < q) (hu : q ≤ 1)
    (hl : q = 1 ∨ (K:ℝ)^2 * Real.log 4 ≤ (Fintype.card Ω:ℝ)*q^K)
    (bad : Finset (Finset Ω)) (hb : (∑ T ∈ bad, q^T.card) < 1/4) :
    ∃ B : Finset Ω, (B.card:ℝ) ≤ 4*(Fintype.card Ω:ℝ)*q ∧
      (∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ n ∈ J, ∃ t : Ω, ∀ j : Fin K, ψ n j t ∈ B) ∧
      ∀ T ∈ bad, ¬T ⊆ B := by
  obtain ⟨B,⟨h₁,h₂⟩,h₃⟩ := prob_avoid hq.le hu _
    (probability_half I ψ hP hK q hq hu hl) bad hb
  exact ⟨B,h₁,h₂,h₃⟩

end MerelyTrue.FiniteFieldValueSets.Model
