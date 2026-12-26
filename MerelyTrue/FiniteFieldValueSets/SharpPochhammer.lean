import MerelyTrue.FiniteFieldValueSets.SharpProducts

/-! # Theorem 1.2 (i) and (ii) with exponent 6/11 -/

namespace MerelyTrue.FiniteFieldValueSets
open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Number of strictly positive factors r + i d below p (for 0 < r < p, d > 0). -/
def pochLength (p r d : ℕ) : ℕ := 1 + (p-1-r)/d

/-- The full Pochhammer block, including the empty product. -/
def pochValues (p r d : ℕ) : Finset (ZMod p) :=
  (range (pochLength p r d + 1)).image
    (fun n => ∏ i ∈ range n, ((r + i*d : ℕ) : ZMod p))

theorem sharp_pochhammer_block (hST : SharpIncidence p) (r d : ℕ)
    (hr : 0 < r) (hrp : r < p) (hd : 0 < d) :
    (pochLength p r d + 1)^6 ≤ 4^6 * 686 * (pochValues p r d).card^11 := by
  let N := pochLength p r d + 1
  have hNp : N ≤ p := by
    have h := Nat.div_le_self (p-1-r) d
    unfold N pochLength
    omega
  have hfact (i : ℕ) (hi : i+1 < N) : r + i*d < p := by
    unfold N pochLength at hi
    have h : i ≤ (p-1-r)/d := by omega
    have := (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self _ _)
    omega
  by_cases hsmall : N ≤ 2
  · have hA : 0 < (pochValues p r d).card := by
      exact card_pos.mpr ⟨_, mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos _))⟩
    have h₁ := Nat.pow_le_pow_left hsmall 6
    have h₂ : 0 < (pochValues p r d).card^11 := by positivity
    change N^6 ≤ _
    omega
  have hd' : d < p := by
    have := hfact 1 (by omega)
    rw [one_mul] at this
    omega
  refine sharp_affine_products hST N (by omega) hNp
    (fun i => ((r + i*d : ℕ) : ZMod p)) 1 d one_ne_zero (sharp_nat_nonzero hd hd') ?_ ?_ ?_
  · intro i hi
    exact sharp_nat_nonzero (by omega) (hfact i hi)
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he := sharp_nat_inj (hfact i (by omega)) (hfact j (by omega)) h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  · intro i _
    simp [Nat.add_mul, add_assoc]

/-- Uniform in the starting point once p ≥ 2r + 2d. -/
theorem sharp_pochhammer (hST : SharpIncidence p) (r d : ℕ)
    (hr : 0 < r) (hd : 0 < d) (hp : 2*r + 2*d ≤ p) :
    p^6 ≤ (8*d)^6 * 686 * (pochValues p r d).card^11 := by
  have h := sharp_pochhammer_block hST r d hr (by omega) hd
  have hn : p ≤ 2*d*(pochLength p r d + 1) := by
    have he := Nat.lt_div_mul_add (a := p-1-r) hd
    unfold pochLength
    have hq : p ≤ 2*((p-1-r)/d*d + d + d) := by omega
    exact hq.trans_eq (by ring)
  calc
    _ ≤ (2*d*(pochLength p r d + 1))^6 := Nat.pow_le_pow_left hn _
    _ = (2*d)^6 * (pochLength p r d + 1)^6 := mul_pow _ _ _
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (by ring)

/-- Gaussian factorials are sampled up to the first zero factor. -/
def gaussianFactorial (g : ZMod p) (n : ℕ) : ZMod p :=
  ∏ i ∈ range n, qInteger g (i+1)

theorem sharp_gaussian_factorial (hST : SharpIncidence p) (g : ZMod p)
    (hg : g ≠ 0) (hL : 2 ≤ orderOf g) :
    (orderOf g)^6 ≤ 4^6 * 686 *
      ((range (orderOf g)).image (gaussianFactorial g)).card^11 := by
  have hg1 : g ≠ 1 := by
    intro h
    simp [h] at hL
  have hd := sub_ne_zero.mpr (Ne.symm hg1)
  have hLp : orderOf g ≤ p := by
    simpa only [ZMod.card] using (orderOf_le_card_univ (x := g))
  refine sharp_affine_products hST (orderOf g) (by omega) hLp
    (fun i => qInteger g (i+1)) g 1 hg one_ne_zero ?_ ?_ ?_
  · intro i hi
    exact div_ne_zero (sub_ne_zero.mpr (Ne.symm
      (pow_ne_one_of_lt_orderOf (Nat.succ_ne_zero i) hi))) hd
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he : 1 - g^(i+1) = 1 - g^(j+1) := (div_left_inj' hd).mp h
    exact Nat.succ.inj (pow_injOn_Iio_orderOf (x := g) (show i+1 < orderOf g by omega)
      (show j+1 < orderOf g by omega) (sub_right_injective he))
  · intro i _
    exact (qInteger_succ_succ g i hg1).trans (add_comm _ _)

end MerelyTrue.FiniteFieldValueSets
