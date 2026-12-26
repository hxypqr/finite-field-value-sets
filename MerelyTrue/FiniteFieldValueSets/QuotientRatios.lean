import Mathlib
import MerelyTrue.FiniteFieldValueSets.RatioDynamics
import MerelyTrue.FiniteFieldValueSets.BoundaryCorrections

/-! Linear fractional ratios, including the natural number indices and
all denominator checks for the three sequences of Theorem 1.3. -/
noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset
open scoped Classical
variable {F : Type} [Field F]

private def lin (A B C D t : F) := (A*t+B)/(C*t+D)

private lemma lin_inj {A B C D x y : F} (hd : A*D-B*C ≠ 0)
    (hx : C*x+D ≠ 0) (hy : C*y+D ≠ 0) (h : lin A B C D x = lin A B C D y) :
    x = y := by
  have hc := (div_eq_div_iff hx hy).mp h
  have he : (A*D-B*C)*(x-y) = 0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)

private lemma lin_step {A B C D t : F} (hd : A*D-B*C ≠ 0)
    (hx : C*t+D ≠ 0) (hy : C*(t+1)+D ≠ 0) :
    -(C^2)*lin A B C D t + (A*C+A*D-B*C) ≠ 0 ∧
    lin A B C D (t+1) =
      ((A*D-A*C-B*C)*lin A B C D t + A^2) /
      (-(C^2)*lin A B C D t + (A*C+A*D-B*C)) := by
  have he : -(C^2)*lin A B C D t + (A*C+A*D-B*C) =
      (A*D-B*C)*(C*(t+1)+D)/(C*t+D) := by
    unfold lin
    field_simp
    ring
  rw [he]
  refine ⟨div_ne_zero (mul_ne_zero hd hy) hx,?_⟩
  have hnum : (A*D-A*C-B*C)*lin A B C D t + A^2 =
      (A*D-B*C)*(A*(t+1)+B)/(C*t+D) := by
    unfold lin
    field_simp
    ring
  rw [hnum, div_div_div_cancel_right₀ hx, mul_div_mul_left _ _ hd]
  rfl

variable {p : ℕ} [Fact p.Prime]

lemma cast_ne {n : ℕ} (hn : 0 < n) (hl : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn hl

lemma choose_ne {N : ℕ} (hn : N < p) {n : ℕ} (h : n ≤ N) : (N.choose n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro he
  have hdiv : p ∣ N.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial h]
    exact (he.mul_right _).mul_right _
  exact (not_le.mpr hn) ((Fact.out : Nat.Prime p).dvd_factorial.mp hdiv)

lemma ratio_count (u : ℕ → ZMod p) (N : ℕ) (hn : N < p)
    (A B C D : ZMod p)
    (ha : A ≠ 0) (hc : C ≠ 0) (hd : A*D-B*C ≠ 0)
    (ha' : A*D-A*C-B*C ≠ 0) (hd' : A*C+A*D-B*C ≠ 0)
    (hu : ∀ n ≤ N, u n ≠ 0) (hden : ∀ n : ℕ, n < N → C*n+D ≠ 0)
    (hrec : ∀ n : ℕ, n < N → u (n+1)*(C*n+D) = u n*(A*n+B)) :
    ∃ M : MobiusCoefficients (ZMod p),
      N-1 ≤ internalTransitionCount (sequenceValueSet u N) (sequenceValueSet u N)
        (mobiusGood (sequenceValueSet u N) M) := by
  let M : MobiusCoefficients (ZMod p) :=
    ⟨A*D-A*C-B*C,A^2,-(C^2),A*C+A*D-B*C,ha',pow_ne_zero _ ha,
      neg_ne_zero.mpr (pow_ne_zero _ hc),hd',by
        rw [show (A*D-A*C-B*C)*(A*C+A*D-B*C) - A^2*(-(C^2)) = (A*D-B*C)^2 by ring]
        exact pow_ne_zero _ hd⟩
  have hr (n : ℕ) (hs : n < N) : sequenceRatio u n = lin A B C D n := by
    apply (div_eq_div_iff (hu n hs.le) (hden n hs)).mpr
    exact (hrec n hs).trans (mul_comm _ _)
  have hpairs : (adjacentPairSet u N).card = N-1 := by
    rw [adjacentPairSet,card_image_iff.mpr,card_range]
    intro i hi j hj hij
    have hi' : i < N := by have := mem_range.mp hi;omega
    have hj' : j < N := by have := mem_range.mp hj;omega
    have he : sequenceRatio u i = sequenceRatio u j := congrArg
      (fun z : ZMod p × ZMod p => z.2 / z.1) hij
    rw [hr i hi',hr j hj'] at he
    have h := congrArg ZMod.val (lin_inj hd (hden i hi') (hden j hj') he)
    rwa [ZMod.val_natCast_of_lt (hi'.trans hn), ZMod.val_natCast_of_lt (hj'.trans hn)] at h
  have ht (n : ℕ) (hs : n < N-1) :
      M.gamma*sequenceRatio u n+M.delta ≠ 0 ∧
      sequenceRatio u (n+1) =
        (M.alpha*sequenceRatio u n+M.beta)/(M.gamma*sequenceRatio u n+M.delta) := by
    rw [hr n (by omega),hr (n+1) (by omega), Nat.cast_add, Nat.cast_one]
    exact lin_step hd (hden n (by omega))
      (by simpa using hden (n+1) (by omega))
  refine ⟨M, hpairs.symm.le.trans ?_⟩
  exact mobiusTransitionCount_ge_adjacentPairSet_card M u N hu
    (fun n h => (ht n h).1) (fun n h => (ht n h).2)

end MerelyTrue.FiniteFieldValueSets.Quotient
