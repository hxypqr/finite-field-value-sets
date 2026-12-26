import MerelyTrue.FiniteFieldValueSets.WindowsBasic

/-! Small densities for the all-start and half-start constructions.
We use natural powers to clear the rational exponent in the size estimates. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Windows
open Finset
open Coset
variable {p : ℕ} [Fact p.Prime]

open Filter Real

def coef (K : ℕ) := 8*(K:ℝ)^2

def base (K p : ℕ) := coef K * log p / p

def probAll (K p : ℕ) := base K p ^ (K:ℝ)⁻¹

def probHalf (K p : ℕ) := (coef K / (p:ℝ)) ^ (K:ℝ)⁻¹

private theorem prob_small (K : ℕ) (hK : 2 ≤ K) (j n : ℕ) (hj : n*K < j)
    (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q^K ≤ base K p →
      c*(p:ℝ)^n*q^j < 1/8 := by
  have ht : Tendsto (fun p : ℕ => log p ^ j / p) atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := ht.const_mul (c^K * coef K ^ j)
  have hh := ht'.eventually (gt_mem_nhds (by simp : c^K * coef K ^ j * 0 < (1/8:ℝ)^K))
  filter_upwards [hh,eventually_ge_atTop 2] with p he hp q hq h
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp'' : (0:ℝ) < p := by linarith
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : K ≠ 0)).mp
  apply lt_of_le_of_lt _ he
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul q,mul_comm j K,pow_mul q]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hq K) h j)
    (by positivity))
  unfold base
  rw [div_pow,mul_pow (coef K),← mul_div_assoc,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) hp'']
  have hc' : 0 ≤ log p := log_nonneg hp'
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp' hj)
    (show 0 ≤ c^K * (coef K)^j * (log p)^j by unfold coef; positivity)
  rw [pow_succ] at hb
  convert hb using 1
  ring

theorem small (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q^K ≤ base K p →
      q ≤ 1 ∧ (p:ℝ)^2*q^(long K) + ((long K:ℝ)^3)*p*q^(K+1) < 1/4 := by
  have hj : 2*K < long K := by
    unfold long
    have h : K*(K-1) + K = K*K := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by nlinarith)]
    nlinarith [show (2:ℕ) ≤ K by omega]
  have h₁ := prob_small K hK (long K) 2 hj 1 zero_le_one
  have h₂ := prob_small K hK (K+1) 1 (by omega) ((long K:ℝ)^3) (by positivity)
  have h₃ := prob_small K hK 1 0 (by omega) 1 zero_le_one
  filter_upwards [h₁,h₂,h₃] with p ha hb hc q hq h
  have ha' := ha q hq h
  have hb' := hb q hq h
  have hc' := hc q hq h
  simp only [pow_one,pow_zero,one_mul] at ha' hb' hc'
  constructor <;> linarith

private theorem coef_pos (K : ℕ) (hK : 2 ≤ K) : 0 < coef K := by unfold coef; positivity

theorem parameters (K p : ℕ) (hK : 2 ≤ K) (hp : 3 ≤ p) :
    0 < probAll K p ∧ 0 < probHalf K p ∧
    probAll K p ^ K = base K p ∧ probHalf K p ^ K = coef K / (p:ℝ) ∧
    coef K / (p:ℝ) ≤ base K p := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity : (0:ℝ) < p)]
    linarith [Real.exp_one_lt_d9]
  have hh := coef_pos K hK
  have hb : 0 < base K p := by
    have : 0 < log p := by linarith
    unfold base
    positivity
  refine ⟨rpow_pos_of_pos hb _,rpow_pos_of_pos (by positivity) _,
    rpow_inv_natCast_pow hb.le (by omega), rpow_inv_natCast_pow (by positivity) (by omega),?_⟩
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hh.le hl) (by positivity)

theorem threshold (K p : ℕ) (hK : 2 ≤ K) (hp : 3 ≤ p) :
    2*(K:ℝ)^2 * log (2*((p-1:ℕ):ℝ)) ≤ ((p-1:ℕ):ℝ)*probAll K p ^ K ∧
    (K:ℝ)^2 * log 4 ≤ ((p-1:ℕ):ℝ)*probHalf K p ^ K := by
  obtain ⟨_,_,ha,hb,_⟩ := parameters K p hK hp
  rw [ha,hb,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hc : (0:ℝ) < p := by linarith
  have hl : log (2 * ((p:ℝ)-1)) ≤ 2 * log p := by
    have h := log_le_log (by linarith : 0 < 2 * ((p:ℝ)-1)) (show 2 * ((p:ℝ)-1) ≤ (p:ℝ)^2 by nlinarith)
    simpa [log_pow] using h
  have hl' := log_nonneg (show (1:ℝ) ≤ p by linarith)
  unfold base coef
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ hc]
    nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (mul_nonneg (sq_nonneg (K:ℝ)) hl')]
  · rw [← mul_div_assoc,le_div_iff₀ hc]
    have hh : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    have h' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (K:ℝ)^2 * p)
    nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (sq_nonneg (K:ℝ))]

theorem size_est (K p : ℕ) (hK : 2 ≤ K) (hp : 3 ≤ p) (a L : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    a*((p-1:ℕ):ℝ)*((coef K * L / (p:ℝ)) ^ (K:ℝ)⁻¹) ≤
    (a * (coef K) ^ (K:ℝ)⁻¹) * (p:ℝ)^(1-(K:ℝ)⁻¹) * L^(K:ℝ)⁻¹ := by
  have hco := coef_pos K hK
  have hpp : (0:ℝ) < p := by positivity
  have hpp' : ((p-1:ℕ):ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp' ha) (by positivity))
  rw [div_rpow (by positivity) hpp.le,mul_rpow hco.le hL,rpow_sub hpp,rpow_one]
  exact le_of_eq (by ring)

end MerelyTrue.FiniteFieldValueSets.Windows
