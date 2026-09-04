import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Internal algebra for the reciprocal-affine applications

This file contains only the elementary algebra and finite counting used in
the reciprocal-affine applications of the finite-field value-set manuscript.
It deliberately does not import or invoke an incidence theorem.

The algebraic statements hold over an arbitrary field and list every required
nonzero denominator explicitly.  The zero-spacing lemma is stated for an
arbitrary type with decidable equality and a zero element.
-/

namespace MerelyTrue.FiniteFieldValueSets

/-! ## Affine evolution of adjacent ratios -/

variable {F : Type*} [Field F]

/-- If the adjacent ratios satisfy
`u₂/u₁ = α (u₁/u₀) + β`, then eliminating the ratios gives the
reciprocal-quadratic transition from the manuscript. -/
theorem affineRatio_eliminate
    {u0 u1 u2 alpha beta : F}
    (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0)
    (hratio : u2 / u1 = alpha * (u1 / u0) + beta) :
    u2 = beta * u1 + alpha * u1 ^ 2 / u0 := by
  apply (div_eq_iff hu1).mp at hratio
  field_simp [hu0] at hratio ⊢
  linear_combination hratio

/-! ## A finite zero-spacing estimate -/

section ZeroSpacing

variable {R : Type*} [Zero R] [DecidableEq R]

/-- Zero indices in the finite block `w 0, ..., w M`. -/
def zeroIndices (w : ℕ → R) (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter fun i ↦ w i = 0

/-- Indices of adjacent pairs `(w n, w (n+1))` with both entries nonzero. -/
def goodAdjacentIndices (w : ℕ → R) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun n ↦ w n ≠ 0 ∧ w (n + 1) ≠ 0

/-- Indices of adjacent pairs spoiled by at least one zero entry. -/
def badAdjacentIndices (w : ℕ → R) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun n ↦ ¬ (w n ≠ 0 ∧ w (n + 1) ≠ 0)

/-- If distinct zero indices in `0, ..., M` are at distance at least three,
then there are at most `M / 3 + 1` zero terms. -/
theorem zeroIndices_card_le
    (w : ℕ → R) (M : ℕ)
    (hsep : ∀ {i j : ℕ}, i ≤ M → j ≤ M → w i = 0 → w j = 0 →
      i < j → i + 3 ≤ j) :
    (zeroIndices w M).card ≤ M / 3 + 1 := by
  have hle : (zeroIndices w M).card ≤ (Finset.range (M / 3 + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ ↦ i / 3)
    · intro i hi
      change i ∈ zeroIndices w M at hi
      change i / 3 ∈ Finset.range (M / 3 + 1)
      simp only [zeroIndices, Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_range]
      omega
    · intro i hi j hj hij
      change i ∈ zeroIndices w M at hi
      change j ∈ zeroIndices w M at hj
      change i / 3 = j / 3 at hij
      simp only [zeroIndices, Finset.mem_filter, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap := hsep (Nat.le_of_lt_succ hi.1) (Nat.le_of_lt_succ hj.1)
            hi.2 hj.2 hlt
        have hilower := Nat.div_mul_le_self i 3
        have hjupper := Nat.lt_div_mul_add (a := j) (b := 3) (by omega)
        rw [← hij] at hjupper
        omega
      · have hgap := hsep (Nat.le_of_lt_succ hj.1) (Nat.le_of_lt_succ hi.1)
            hj.2 hi.2 hgt
        have hjlower := Nat.div_mul_le_self j 3
        have hiupper := Nat.lt_div_mul_add (a := i) (b := 3) (by omega)
        rw [hij] at hiupper
        omega
  simpa using hle

/-- Each zero term spoils at most the adjacent pair on its left and the one
on its right. -/
theorem badAdjacentIndices_card_le_twice_zeroIndices
    (w : ℕ → R) (M : ℕ) :
    (badAdjacentIndices w M).card ≤ 2 * (zeroIndices w M).card := by
  let target : Finset (ℕ × ℕ) := zeroIndices w M ×ˢ Finset.range 2
  let endpoint : ℕ → ℕ × ℕ := fun n ↦
    if w n = 0 then (n, 0) else (n + 1, 1)
  have hcard : target.card = 2 * (zeroIndices w M).card := by
    simp [target, Nat.mul_comm]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn endpoint
  · intro n hn
    change n ∈ badAdjacentIndices w M at hn
    simp only [badAdjacentIndices, Finset.mem_filter, Finset.mem_range] at hn
    have hzero : w n = 0 ∨ w (n + 1) = 0 := by
      simpa only [not_and_or, not_ne_iff] using hn.2
    by_cases hnow : w n = 0
    · change endpoint n ∈ target
      simp only [endpoint, hnow, if_pos, target, Finset.mem_product]
      constructor
      · simp only [zeroIndices, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hnow⟩
      · simp
    · have hnext : w (n + 1) = 0 := hzero.resolve_left hnow
      change endpoint n ∈ target
      simp only [endpoint, hnow, if_false, target, Finset.mem_product,
        zeroIndices, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact ⟨by omega, hnext⟩
      · simp
  · intro i hi j hj heq
    by_cases hi0 : w i = 0 <;> by_cases hj0 : w j = 0
    · simpa [endpoint, hi0, hj0] using congrArg Prod.fst heq
    · have : False := by
        have hsecond := congrArg Prod.snd heq
        simp [endpoint, hi0, hj0] at hsecond
      contradiction
    · have : False := by
        have hsecond := congrArg Prod.snd heq
        simp [endpoint, hi0, hj0] at hsecond
      contradiction
    · have hsucc : i + 1 = j + 1 := by
        simpa [endpoint, hi0, hj0] using congrArg Prod.fst heq
      omega

/-- The good and spoiled adjacent pairs partition the `M` adjacent pairs in
the block `w 0, ..., w M`. -/
theorem goodAdjacent_card_add_badAdjacent_card
    (w : ℕ → R) (M : ℕ) :
    (goodAdjacentIndices w M).card + (badAdjacentIndices w M).card = M := by
  simpa [goodAdjacentIndices, badAdjacentIndices] using
    (Finset.card_filter_add_card_filter_not
      (s := Finset.range M) (fun n ↦ w n ≠ 0 ∧ w (n + 1) ≠ 0))

/-- Zero-spacing in the integer form needed by the applications.  If zeros
are separated by at least three positions and `G` is the number of good
adjacent pairs, then `M ≤ 3G + 6`.

This is an integral, truncation-free version of the paper's estimate
`G ≥ (M-6)/3`. -/
theorem zeroSpacing_goodAdjacent
    (w : ℕ → R) (M : ℕ)
    (hsep : ∀ {i j : ℕ}, i ≤ M → j ≤ M → w i = 0 → w j = 0 →
      i < j → i + 3 ≤ j) :
    M ≤ 3 * (goodAdjacentIndices w M).card + 6 := by
  have hz := zeroIndices_card_le w M hsep
  have hb := badAdjacentIndices_card_le_twice_zeroIndices w M
  have hpartition := goodAdjacent_card_add_badAdjacent_card w M
  omega

end ZeroSpacing

/-! ## Derangements -/

/-- The affine part `F_ε(a) = a - ε` used for derangements. -/
def derangementAffinePart (epsilon a : F) : F :=
  a - epsilon

/-- The quadratic reciprocal coefficient `Q_ε(t) = t(t+ε)`. -/
def derangementQuadratic (epsilon t : F) : F :=
  t * (t + epsilon)

/-- The adjacent pair recovers the index parameter in the derangement
recurrence. -/
theorem derangement_recover_index
    {n x a epsilon : F} (hx : x ≠ 0)
    (hstep : a - epsilon = (n + 1) * x) :
    (a - epsilon) / x = n + 1 := by
  exact (div_eq_iff hx).2 hstep

/-- Eliminating the index from
`a-ε=(n+1)x` and `y=(n+2)a-ε` gives exactly the paper's
reciprocal-quadratic transition. -/
theorem derangement_eliminate_index
    {n x a y epsilon : F} (hx : x ≠ 0)
    (hstep : a - epsilon = (n + 1) * x)
    (hnext : y = (n + 2) * a - epsilon) :
    y = derangementAffinePart epsilon a +
      derangementQuadratic epsilon (derangementAffinePart epsilon a) / x := by
  have hrecover := derangement_recover_index hx hstep
  simp only [derangementAffinePart, derangementQuadratic]
  rw [show (a - epsilon) * (a - epsilon + epsilon) / x =
      a * ((a - epsilon) / x) by
        field_simp [hx]
        ring]
  rw [hrecover, hnext]
  ring

/-- The derangement reciprocal coefficient is nonzero under exactly the two
nonzero conditions used in the application. -/
theorem derangementQuadratic_ne_zero
    {a epsilon : F} (ha : a ≠ 0) (hshift : a - epsilon ≠ 0) :
    derangementQuadratic epsilon (derangementAffinePart epsilon a) ≠ 0 := by
  simp only [derangementQuadratic, derangementAffinePart]
  have hsum : a - epsilon + epsilon = a := by ring
  rw [hsum]
  exact mul_ne_zero hshift ha

/-! ## Ordered subsets -/

/-- The affine part `F(a) = a + 1` used for ordered-subset numbers. -/
def orderedSubsetAffinePart (a : F) : F :=
  a + 1

/-- The quadratic reciprocal coefficient `Q(t) = (t-1)(t-2)`. -/
def orderedSubsetQuadratic (t : F) : F :=
  (t - 1) * (t - 2)

/-- The adjacent pair recovers the index parameter in the ordered-subset
recurrence. -/
theorem orderedSubset_recover_index
    {n x a : F} (hx : x ≠ 0)
    (hstep : a - 1 = (n + 1) * x) :
    (a - 1) / x = n + 1 := by
  exact (div_eq_iff hx).2 hstep

/-- Eliminating the index from
`a-1=(n+1)x` and `y=(n+2)a+1` gives the reciprocal-quadratic transition in
the manuscript. -/
theorem orderedSubset_eliminate_index
    {n x a y : F} (hx : x ≠ 0)
    (hstep : a - 1 = (n + 1) * x)
    (hnext : y = (n + 2) * a + 1) :
    y = orderedSubsetAffinePart a +
      orderedSubsetQuadratic (orderedSubsetAffinePart a) / x := by
  have hrecover := orderedSubset_recover_index hx hstep
  simp only [orderedSubsetAffinePart, orderedSubsetQuadratic]
  rw [show (a + 1 - 1) * (a + 1 - 2) / x =
      a * ((a - 1) / x) by
        field_simp [hx]
        ring]
  rw [hrecover, hnext]
  ring

/-- The ordered-subset reciprocal coefficient is nonzero under the two
conditions used in the paper. -/
theorem orderedSubsetQuadratic_ne_zero
    {a : F} (ha : a ≠ 0) (hshift : a - 1 ≠ 0) :
    orderedSubsetQuadratic (orderedSubsetAffinePart a) ≠ 0 := by
  simp only [orderedSubsetQuadratic, orderedSubsetAffinePart]
  have hone : a + 1 - 1 = a := by ring
  have htwo : a + 1 - 2 = a - 1 := by ring
  rw [hone, htwo]
  exact mul_ne_zero ha hshift

/-! ## Gaussian `q`-integers -/

/-- The Gaussian integer `[n]_g = (1-gⁿ)/(1-g)` over a field. -/
def qInteger (g : F) (n : ℕ) : F :=
  (1 - g ^ n) / (1 - g)

/-- Abstract finite-field form of `[n+2]_g = 1 + g[n+1]_g`. -/
theorem qInteger_succ_succ (g : F) (n : ℕ) (hg : g ≠ 1) :
    qInteger g (n + 2) = 1 + g * qInteger g (n + 1) := by
  have hden : 1 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  simp only [qInteger]
  field_simp [hden]
  simp only [pow_succ]
  ring

end MerelyTrue.FiniteFieldValueSets
