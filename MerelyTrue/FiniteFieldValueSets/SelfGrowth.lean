import Mathlib

/-! Power losses and the elementary divisor bound used in §2. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Filter Finset
open scoped Topology

lemma eventually_pow_large {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

lemma eventually_pow_gap {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^a ≤ (n : ℝ)^b := by
  filter_upwards [eventually_pow_large (sub_pos.mpr h) C, eventually_ge_atTop 1] with n hn hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
  rwa [Real.rpow_sub hn', le_div_iff₀ (by positivity)] at hn

lemma eventually_pow_le {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^a < (n : ℝ)^b := by
  filter_upwards [eventually_pow_gap h (C+1), eventually_ge_atTop 1] with n hn hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by positivity)) hn


private lemma factor_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q e : ℕ, 2 ≤ q →
      (e:ℝ)+1 ≤ C * ((q:ℝ)^a)^e := by
  let d := (2:ℝ)^a-1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  refine ⟨1+d⁻¹, le_add_of_nonneg_right (by positivity), fun q e hq => ?_⟩
  have hh : (1+d)^e ≤ ((q:ℝ)^a)^e := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [d]
    rw [add_sub_cancel]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hq) ha.le
  have h := (one_add_mul_le_pow (by linarith : -2 ≤ d) e).trans hh
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg d) (Nat.cast_nonneg (α := ℝ) e)]

private lemma power_prod (s : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
    ∏ q ∈ s, ((q:ℝ)^a)^(f q) = ((↑(∏ q ∈ s, q^(f q)) : ℝ))^a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ih, Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      mul_comm (f i : ℝ), Real.rpow_mul_natCast (by positivity)]

theorem divisor_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n:ℝ)^a := by
  obtain ⟨C,hC,hfactor⟩ := factor_bound ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_pow_large ha 2)
  refine ⟨C^N, one_le_pow₀ hC, fun n hn => ?_⟩
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  let w (q : ℕ) := if q < N then C else 1
  have hW : ∏ q ∈ n.primeFactors, w q ≤ C^N := by
    unfold w
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hC ((card_le_card
      (show n.primeFactors.filter (· < N) ⊆ Finset.range N from
        fun q hq => mem_range.mpr (mem_filter.mp hq).2)).trans_eq (card_range N))
  calc
    _ ≤ ∏ q ∈ n.primeFactors, w q * ((q:ℝ)^a)^(n.factorization q) := by
      apply prod_le_prod (by intros; positivity)
      intro q hq
      rw [Nat.cast_add, Nat.cast_one]
      by_cases h : q < N
      · rw [show w q = C by simp [w,h]]
        exact hfactor q _ (Nat.prime_of_mem_primeFactors hq).two_le
      · rw [show w q = 1 by simp [w,h], one_mul]
        refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (hN q (by omega)) _)
        exact_mod_cast (show n.factorization q + 1 ≤ 2^(n.factorization q) from Nat.lt_two_pow_self)
    _ ≤ _ := by
      rw [prod_mul_distrib, power_prod, ← Nat.prod_primeFactors_pow_factorization hn.ne']
      exact mul_le_mul_of_nonneg_right hW (by positivity)

lemma divisor_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ p → (n.divisors.card : ℝ) ≤ (p:ℝ)^a := by
  obtain ⟨C,hC,h⟩ := divisor_bound (half_pos ha)
  filter_upwards [eventually_pow_gap (half_lt_self ha) C] with p hp
  intro n hn hnp
  exact (h n hn).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnp) (half_pos ha).le)
      (by linarith : 0 ≤ C)).trans hp)

lemma log_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop 1] with x hx hx1
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) a)] using hx

/-- A power-form consequence of Chebyshev's lower bound. -/
lemma primes_large {a b : ℝ} (ha : 0 < a) (hb : b < a) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ ((⌊(n:ℝ)^a⌋₊).primesLE.card : ℝ) := by
  let d := (a - b)/2
  have hd : 0 < d := by unfold d; linarith
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n:ℝ)^d :=
    tendsto_natCast_atTop_atTop.eventually (log_small hd)
  have hx : ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ)^a) ≤ ((n:ℝ)^a)^(1/2:ℝ) :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (log_small (by norm_num : (0 : ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop 2, hlog, hx,
    eventually_pow_large ha 100, eventually_pow_gap (show b+d < a by unfold d; linarith) (4*a)]
    with n hn hl hs h100 hgap
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let x := (n:ℝ)^a
  change 100 ≤ x at h100
  have hx1 : 1 < x := by linarith
  have hsqrt : Real.log x ≤ x/8 := by
    apply hs.trans
    apply le_of_sq_le_sq _ (by linarith)
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ x)]
    norm_num
    nlinarith
  have hplus : Real.log (x+2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [Nat.primesLE_card_eq_primeCounting]
  refine le_trans ?_ (Chebyshev.pi_ge' hx1)
  rw [le_div_iff₀ (Real.log_pos hx1)]
  have hu : (n:ℝ)^b * Real.log x ≤ x/4 := by
    unfold x
    rw [Real.log_rpow hn']
    rw [Real.rpow_add hn'] at hgap
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hl ha.le) (by positivity : 0 ≤ (n:ℝ)^b))
    linarith
  nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end MerelyTrue.SelfPower
