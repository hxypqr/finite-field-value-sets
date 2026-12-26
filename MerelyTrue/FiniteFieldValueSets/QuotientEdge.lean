import MerelyTrue.FiniteFieldValueSets.QuotientRatios

/-! Exact value sets in the two exceptional rows of Pascal's triangle. -/
noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset
variable {p : ℕ} [Fact p.Prime]

private lemma pascal_step (N n : ℕ) (hn : n ≤ N) :
    (N.choose (n+1) : ZMod p) * (n+1) =
      (N.choose n : ZMod p) * ((N : ZMod p)-n) := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq N n)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn] using h

lemma row_one_formula (hp : 3 ≤ p) (n : ℕ) (hn : n ≤ p-1) :
    ((p-1).choose n : ZMod p) = (-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := pascal_step (p := p) (p-1) n (by omega)
    have hc : (n:ZMod p)+1 ≠ 0 := by
      simpa using cast_ne (p := p) (show 0 < n+1 by omega) (by omega)
    rw [ih (by omega), Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self, Nat.cast_one] at h
    apply mul_right_cancel₀ hc
    rw [h, pow_succ]
    ring

lemma row_two_formula (hp : 3 ≤ p) (n : ℕ) (hn : n ≤ p-2) :
    ((p-2).choose n : ZMod p) = (-1)^n * (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := pascal_step (p := p) (p-2) n (by omega)
    have hc : (n:ZMod p)+1 ≠ 0 := by
      simpa using cast_ne (p := p) (show 0 < n+1 by omega) (by omega)
    rw [ih (by omega), Nat.cast_sub (show 2 ≤ p by omega), ZMod.natCast_self, Nat.cast_ofNat] at h
    apply mul_right_cancel₀ hc
    rw [h, pow_succ,Nat.cast_succ]
    ring

lemma last_row (hp : 3 ≤ p) : (binomialRowResidues p (p-1)).card = 2 := by
  have he : binomialRowResidues p (p-1) = {1,-1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      rw [row_one_formula hp n (Nat.lt_succ_iff.mp (mem_range.mp hn))]
      rcases Nat.even_or_odd n with h | h
      · simp [h.neg_one_pow]
      · simp [h.neg_one_pow]
    · intro hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
      · exact mem_image.mpr ⟨1,mem_range.mpr (by omega), by
          rw [row_one_formula hp _ (by omega), pow_one]⟩
  have hn : (1:ZMod p) ≠ -1 := by
    intro h
    have h2 : (2:ZMod p) ≠ 0 := by
      simpa using cast_ne (p := p) (n := 2) (by decide) (by omega)
    exact h2 (by linear_combination h)
  rw [he,card_insert_of_notMem (by simpa using hn),card_singleton]

lemma penultimate_values (hp : 3 ≤ p) :
    binomialRowResidues p (p-2) =
      (range ((p-1)/2)).image (fun i : ℕ => ((2*i+1 : ℕ) : ZMod p)) := by
  have ho : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := ho
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    have hn' := Nat.lt_succ_iff.mp (mem_range.mp hn)
    rw [row_two_formula hp _ hn']
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_mul]
      obtain ⟨i,hi⟩ := h
      refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
      rw [show 2*i+1 = n+1 by omega,Nat.cast_succ]
    · rw [h.neg_one_pow,neg_one_mul]
      obtain ⟨i,hi⟩ := h
      refine mem_image.mpr ⟨j-i-1,mem_range.mpr (by omega),?_⟩
      rw [show 2*(j-i-1)+1 = p-(n+1) by omega,Nat.cast_sub (by omega),ZMod.natCast_self,
        Nat.cast_succ,zero_sub]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    refine mem_image.mpr ⟨2*i,mem_range.mpr (by omega),?_⟩
    rw [row_two_formula hp _ (by omega), (even_two_mul i).neg_one_pow, one_mul, Nat.cast_succ]

lemma penultimate_row (hp : 3 ≤ p) :
    (binomialRowResidues p (p-2)).card = (p-1)/2 := by
  rw [penultimate_values hp, card_image_iff.mpr, card_range]
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have ha := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (show 2*i+1 < p by omega),
    ZMod.val_natCast_of_lt (show 2*j+1 < p by omega)] at ha
  omega

end MerelyTrue.FiniteFieldValueSets.Quotient
