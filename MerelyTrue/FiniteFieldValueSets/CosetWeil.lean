import MerelyTrue.FiniteFieldValueSets.CosetDivisor
import MerelyTrue.FiniteFieldValueSets.CosetPhase
import MerelyTrue.FiniteFieldValueSets.CosetVdC

/-! # Incomplete Weil input and triple-frequency cancellation

A surjective multiplicative logarithm to Z/dZ gives a character of exact
order d. The external incomplete Weil estimate below is stated only for a
single rational product on an interval with a nonzero divisor residue.
No orbit, differencing or coset estimate occurs in that input.
-/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Coset
open Finset
open scoped ComplexConjugate

structure Label (p d : ℕ) where
  val : ZMod p → ZMod d
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y
  onto : ∀ z, ∃ x, x ≠ 0 ∧ val x = z

def weilScale (W : ℝ) (p : ℕ) := W * Real.sqrt p * Real.log (2*(p:ℝ))

/-- Standard incomplete multiplicative Weil bound, specialized to products
of shifted fractional-linear functions, each with at most two finite
divisor points. W absorbs the completion constant. -/
def IncompleteWeil (W : ℝ) : Prop :=
  ∀ {p d : ℕ} [Fact p.Prime] [NeZero d] (χ : Label p d)
    (f : Ratio p) (m : ℕ) (e : ℕ → ZMod d) (x : ZMod p) (L : ℕ),
    m < p → L ≤ p → (∃ y, f.residue m e y ≠ 0) →
    (∀ n < L, ∀ i < m, f.regular (x+n+i)) →
    ‖∑ n ∈ range L, ZMod.stdAddChar
      (∑ i ∈ range m, e i * χ.val (f.eval (x+n+i)))‖ ≤ m * weilScale W p

variable {p d N : ℕ} [Fact p.Prime] [NeZero d] {W : ℝ}

/-- A block starts at x and terminates at the index x + N + 1. -/
structure Orbit (f : Ratio p) (x : ZMod p) (u : ℕ → ZMod p) (N : ℕ) : Prop where
  size : N+2 ≤ p
  nz : ∀ n < N+2, u n ≠ 0
  valid : ∀ n < N+1, f.regular (x+n)
  step : ∀ n < N+1, u (n+1) = f.eval (x+n)*u n

lemma scale_ge_one (hW : 1 ≤ W) (p : ℕ) [Fact p.Prime] : 1 ≤ weilScale W p := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hs : 1 ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hl : 1 ≤ Real.log (2*(p:ℝ)) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hp]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hW hs) hl

lemma char_difference (x y : ZMod d) :
    ZMod.stdAddChar x * conj (ZMod.stdAddChar y) = ZMod.stdAddChar (x-y) := by
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv]
  congr 1
  rw [ZMod.stdAddChar_apply]
  exact Circle.coe_inv_eq_conj _ |>.symm

variable {f : Ratio p} {x : ZMod p} {u : ℕ → ZMod p}

omit [NeZero d] in
lemma Orbit.log_step (o : Orbit f x u N) (χ : Label p d) (n : ℕ) (hn : n < N+1) :
    χ.val (u (n+1)) - χ.val (u n) = χ.val (f.eval (x+n)) := by
  rw [o.step n hn, χ.mul _ _ (f.nonzero (o.valid n hn)) (o.nz n (by omega)),
    add_sub_cancel_right]

theorem frequency_bound (hw : IncompleteWeil W) (hW : 1 ≤ W)
    (o : Orbit f x u N) (χ : Label p d) (a b : Triple d) (ha : a ≠ 0) :
    ‖∑ n ∈ range N, ZMod.stdAddChar (phase a b (χ.val ∘ u) n)‖^4 ≤
      400*(N:ℝ)^3 * weilScale W p := by
  refine differencing _ (fun n => by simp [ZMod.stdAddChar_apply]) N _ (scale_ge_one hW p) ?_
  intro H hH r hr s hs hsr
  let h := r-s
  have hpos : 0 < h := by unfold h; omega
  have he : s+h = r := by unfold h; omega
  have hmp : h+2 < p := by have := o.size; omega
  have hv (n : ℕ) (hn : n < N-H) (i : ℕ) (hi : i < h+2) :
      f.regular (x+s+n+i) := by
    rw [show x+s+n+i = x+((n+s+i:ℕ):ZMod p) by push_cast; ring]
    exact o.valid _ (by omega)
  have hb := hw χ f (h+2) (exponent a h) (x+s) (N-H) hmp
    (by have := o.size; omega)
    (f.residue_witness _ hmp _ (exponent_nonzero a ha hpos)) hv
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_right ?_ (by
    linarith [scale_ge_one hW p])))
  · apply le_of_eq
    unfold corr
    congr 1
    refine sum_congr rfl fun n hn => ?_
    rw [char_difference, show n+r = n+s+h by omega]
    congr 1
    apply difference_expansion
    intro i hi
    have hn' := mem_range.mp hn
    rw [show x+s+n+i = x+((n+s+i:ℕ):ZMod p) by push_cast; ring]
    exact o.log_step χ _ (by omega)
  · exact_mod_cast (by omega : h+2 ≤ H+2)

end MerelyTrue.FiniteFieldValueSets.Coset
