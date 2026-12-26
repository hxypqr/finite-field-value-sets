import MerelyTrue.FiniteFieldValueSets.QuotientBounds
import MerelyTrue.FiniteFieldValueSets.QuotientRatios

/-! Explicit constants for the three families in Theorem 1.3. -/
noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset
open scoped Classical
variable {p K : ℕ} [Fact p.Prime]

def appLoss (K : ℕ) : ℕ := 7^43 * powerLoss K

lemma appLoss_pos (K : ℕ) : 0 < appLoss K := by
  have := powerLoss_pos K
  unfold appLoss
  positivity

omit [Fact p.Prime] in
private lemma trivial_seq (u : ℕ → ZMod p) (N x : ℕ) (hx : x ≤ 7) :
    x^43 ≤ appLoss K * (sequenceValueSet u N).card^84 := by
  have hc : 0 < (sequenceValueSet u N).card := card_pos.mpr ⟨u 0,mem_sequenceValueSet (Nat.zero_le _)⟩
  calc
    _ ≤ 7^43 := Nat.pow_le_pow_left hx 43
    _ ≤ appLoss K := Nat.le_mul_of_pos_right _ (powerLoss_pos K)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hc 84)

lemma sequence_bound (ww : WarrenWheeler K) (u : ℕ → ZMod p) (N x : ℕ)
    (hn : N < p) (hx : x ≤ 7*(N-1)) (A B C D : ZMod p)
    (ha : A ≠ 0) (hc : C ≠ 0) (hd : A*D-B*C ≠ 0)
    (ha' : A*D-A*C-B*C ≠ 0) (hd' : A*C+A*D-B*C ≠ 0)
    (hu : ∀ n ≤ N, u n ≠ 0) (hden : ∀ n : ℕ, n < N → C*n+D ≠ 0)
    (hrec : ∀ n : ℕ, n < N → u (n+1)*(C*n+D) = u n*(A*n+B)) :
    x^43 ≤ appLoss K * (sequenceValueSet u N).card^84 := by
  obtain ⟨M,hm⟩ := ratio_count u N hn A B C D ha hc hd ha' hd' hu hden hrec
  have hv : ∀ a ∈ sequenceValueSet u N, a ≠ 0 := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    exact hu n (Nat.lt_succ_iff.mp (mem_range.mp hn))
  have hL : N - 1 ≤ min (count (sequenceValueSet u N) M) p :=
    le_min hm (by omega)
  calc
    _ ≤ (7 * min (count (sequenceValueSet u N) M) p)^43 :=
      Nat.pow_le_pow_left (hx.trans (Nat.mul_le_mul_left 7 hL)) _
    _ ≤ _ := by
      rw [mul_pow,appLoss,mul_assoc]
      exact Nat.mul_le_mul_left _ (explicit_bound ww _ M hv)

theorem binomial_bound (ww : WarrenWheeler K) (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ p-3) :
    (N+1)^43 ≤ appLoss K * (binomialRowResidues p N).card^84 := by
  let u := fun n => (N.choose n : ZMod p)
  change (N+1)^43 ≤ appLoss K * (sequenceValueSet u N).card^84
  by_cases hsmall : N+1 ≤ 7
  · exact trivial_seq u N (N+1) hsmall
  have hN : (N : ZMod p) ≠ 0 := cast_ne h1 (by omega)
  have hN1 : (N : ZMod p)+1 ≠ 0 := by
    simpa using cast_ne (p := p) (show 0 < N+1 by omega) (by omega)
  have hN2 : (N : ZMod p)+2 ≠ 0 := by
    simpa using cast_ne (p := p) (show 0 < N+2 by omega) (by omega)
  refine sequence_bound ww u N (N+1) (by omega) (by omega) (-1) N 1 1
    (neg_ne_zero.mpr one_ne_zero) one_ne_zero ?_ ?_ ?_ ?_ ?_ ?_
  · convert neg_ne_zero.mpr hN1 using 1
    ring
  · convert neg_ne_zero.mpr hN using 1
    ring
  · convert neg_ne_zero.mpr hN2 using 1
    ring
  · exact fun _ h => choose_ne (by omega) h
  · intro n hn
    simpa using cast_ne (p := p) (show 0 < n+1 by omega) (by omega)
  · intro n hn
    have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq N n)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn.le] at h
    unfold u
    convert h using 1 <;> ring

def central (p n : ℕ) : ZMod p := (Nat.centralBinom n : ZMod p)
def catalan (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p := central p n / ((n : ZMod p)+1)

lemma central_ne {n : ℕ} (h : 2*n < p) : central p n ≠ 0 := by
  unfold central
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact choose_ne h (by omega)

lemma central_step (p n : ℕ) :
    central p (n+1) * ((n : ZMod p)+1) = central p n * (4*n+2) := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold central
  linear_combination h

private lemma elementary (hp : 7 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (4 : ZMod p) ≠ 0 ∧ (6 : ZMod p) ≠ 0 ∧ (10 : ZMod p) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using cast_ne (p := p) (n := 2) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by
    simpa using cast_ne (p := p) (n := 5) (by decide) (by omega)
  refine ⟨h2,?_,?_,?_⟩
  · simpa using cast_ne (p := p) (n := 4) (by decide) (by omega)
  · simpa using cast_ne (p := p) (n := 6) (by decide) (by omega)
  · rw [show (10:ZMod p) = 2*5 by norm_num]
    exact mul_ne_zero h2 h5

theorem central_bound (ww : WarrenWheeler K) :
    p^43 ≤ appLoss K * (sequenceValueSet (central p) ((p-1)/2)).card^84 := by
  by_cases hp : p ≤ 7
  · exact trivial_seq (central p) _ p hp
  obtain ⟨h2,h4,h6,_⟩ := elementary (p := p) (by omega)
  refine sequence_bound ww (central p) _ p (by omega) (by omega) 4 2 1 1
    h4 one_ne_zero ?_ ?_ ?_ ?_ ?_ ?_
  · convert h2 using 1
    ring
  · convert neg_ne_zero.mpr h2 using 1
    ring
  · convert h6 using 1
    ring
  · intro n hn
    exact central_ne (by omega)
  · intro n hn
    simpa using cast_ne (p := p) (show 0 < n+1 by omega) (by omega)
  · intro n _
    simpa using central_step p n

set_option maxHeartbeats 600000 in
theorem catalan_bound (ww : WarrenWheeler K) :
    p^43 ≤ appLoss K * (sequenceValueSet (catalan p) ((p-1)/2)).card^84 := by
  by_cases hp : p ≤ 7
  · exact trivial_seq (p := p) (K := K) (catalan p) ((p-1)/2) p hp
  obtain ⟨h2,h4,h6,h10⟩ := elementary (p := p) (by omega)
  refine sequence_bound ww (catalan p) ((p-1)/2) p (by omega) (by omega) 4 2 1 2
    h4 one_ne_zero ?_ ?_ ?_ ?_ ?_ ?_
  · convert h6 using 1
    ring
  · convert h2 using 1
    ring
  · convert h10 using 1
    ring
  · intro n hn
    refine div_ne_zero (central_ne (by omega)) ?_
    simpa using cast_ne (p := p) (show 0 < n+1 by omega) (by omega)
  · intro n hn
    simpa using cast_ne (p := p) (show 0 < n+2 by omega) (by omega)
  · intro n hn
    have hn1 : (n:ZMod p)+1 ≠ 0 := by
      simpa using cast_ne (p := p) (show 0 < n+1 by omega) (by omega)
    have hn2 : (n:ZMod p)+2 ≠ 0 := by
      simpa using cast_ne (p := p) (show 0 < n+2 by omega) (by omega)
    simp only [catalan, Nat.cast_add,Nat.cast_one,one_mul]
    rw [show (n:ZMod p)+1+1 = n+2 by ring, div_mul_cancel₀ _ hn2, div_mul_eq_mul_div]
    exact (eq_div_iff hn1).mpr (central_step p n)

end MerelyTrue.FiniteFieldValueSets.Quotient
