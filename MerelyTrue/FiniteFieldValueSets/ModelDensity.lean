import MerelyTrue.FiniteFieldValueSets.ModelCover

/-! # The two sampling densities and the size of a full cover -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Real Finset

def density (P K : ℝ) (L : ℝ) := min 1 ((K^2 * L / P)^(1/K))

lemma density_spec {P L : ℝ} {K : ℕ} (hp : 0 < P) (hk : 1 ≤ K) (hl : 0 < L) :
    let q := density P K L
    0 < q ∧ q ≤ 1 ∧ (q = 1 ∨ (K:ℝ)^2 * L ≤ P*q^K) := by
  unfold density
  refine ⟨by positivity,min_le_left ..,?_⟩
  rcases min_choice (1:ℝ) (((K:ℝ)^2*L/P)^(1/(K:ℝ))) with h|h
  · exact Or.inl h
  · right
    rw [h,← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),
      Real.rpow_one,mul_div_cancel₀ _ hp.ne']

lemma full_density {P : ℝ} {K : ℕ} (hp : 2 ≤ P) (hk : 1 ≤ K) :
    let q := density P K (2*log (2*P))
    0 < q ∧ q ≤ 1 ∧ (q = 1 ∨ 2*(K:ℝ)^2*log (2*P) ≤ P*q^K) := by
  have hl : 0 < log (2*P) := log_pos (by linarith)
  obtain ⟨hq,hu,he⟩ := density_spec (by linarith : 0 < P) hk (by positivity : 0 < 2*log (2*P))
  exact ⟨hq,hu,he.imp_right (fun h => le_trans (le_of_eq (by ring)) h)⟩

lemma size_density {P p : ℝ} {K : ℕ} (hp : 2 ≤ P) (h : P ≤ p) (hk : 1 ≤ K) :
    2*P*density P K (2*log (2*P)) ≤
      2*(4*(K:ℝ)^2)^(1/(K:ℝ))*p^(1-1/(K:ℝ))*(log p)^(1/(K:ℝ)) := by
  have hP : 0 < P := by linarith
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hl : 0 < log (2*P) := log_pos (by linarith)
  have hp' : 0 < p := by linarith
  have h₁ : (K:ℝ)^2*(2*log (2*P)) ≤ 4*(K:ℝ)^2*log p := by
    have h₂ : log (2*P) ≤ 2*log p := by
      rw [log_mul (by norm_num) hP.ne']
      linarith [log_le_log (by norm_num : (0:ℝ)<2) (hp.trans h),log_le_log hP h]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (K:ℝ))]
  have h₂ : 0 ≤ 1-1/(K:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hK)
  have h₃ : 0 ≤ log p := log_nonneg (by linarith)
  unfold density
  calc
    _ ≤ 2*P*(((K:ℝ)^2*(2*log (2*P))/P)^(1/(K:ℝ))) :=
      mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
    _ = 2*(((K:ℝ)^2*(2*log (2*P)))^(1/(K:ℝ)))*P^(1-1/(K:ℝ)) := by
      rw [div_rpow (by positivity) hP.le,rpow_sub hP,rpow_one]
      ring
    _ ≤ 2*((4*(K:ℝ)^2*log p)^(1/(K:ℝ)))*p^(1-1/(K:ℝ)) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity) h₃]; ring

theorem small_cover {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (hI : I.card ≤ Fintype.card Ω) (hK : 1 ≤ K)
    (p : ℕ) (hp : Fintype.card Ω ≤ p) :
    ∃ B : Finset Ω, (B.card:ℝ) ≤
      2*(4*(K:ℝ)^2)^(1/(K:ℝ))*(p:ℝ)^(1-1/(K:ℝ))*(log p)^(1/(K:ℝ)) ∧
      ∀ n ∈ I, ∃ t : Ω, ∀ j : Fin K, ψ n j t ∈ B := by
  have hP' : 2 ≤ (Fintype.card Ω:ℝ) := by exact_mod_cast hP
  obtain ⟨hq,hu,he⟩ := full_density hP' hK
  obtain ⟨B,hb,hs,_⟩ := cover_all I ψ hP hI hK _ hq hu he ∅ (by simp)
  exact ⟨B,hb.trans (size_density hP' (by exact_mod_cast hp) hK),hs⟩

/-- Both probabilities in the covering lemma, with the indicated sampling
rates. The Bernoulli law is the finite product encoded by weight. -/
theorem cover_probabilities {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {K : ℕ}
    (I : Finset ι) (ψ : ι → Fin K → Equiv.Perm Ω)
    (hP : 2 ≤ Fintype.card Ω) (hI : I.card ≤ Fintype.card Ω) (hK : 1 ≤ K) :
    let P := (Fintype.card Ω:ℝ)
    let q := density P K (2*log (2*P))
    let r := density P K (log 4)
    1/4 ≤ prob q (fun B : Finset Ω => (B.card:ℝ) ≤ 2*P*q ∧
      ∀ n ∈ I, realizes (ψ n) B) ∧
    1/4 ≤ prob r (fun B : Finset Ω => (B.card:ℝ) ≤ 4*P*r ∧
      ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ n ∈ J, realizes (ψ n) B) := by
  have hp : 2 ≤ (Fintype.card Ω:ℝ) := by exact_mod_cast hP
  obtain ⟨hq,hu,he⟩ := full_density hp hK
  obtain ⟨hr,hv,hf⟩ := density_spec (by linarith : 0 < (Fintype.card Ω:ℝ))
    hK (log_pos (by norm_num : (1:ℝ) < 4))
  exact ⟨probability_all I ψ hP hI hK _ hq hu he, probability_half I ψ hP hK _ hr hv hf⟩

end MerelyTrue.FiniteFieldValueSets.Model
