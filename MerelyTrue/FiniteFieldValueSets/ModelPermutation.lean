import MerelyTrue.FiniteFieldValueSets.ModelIntervals
import MerelyTrue.FiniteFieldValueSets.ModelSidon
import MerelyTrue.FiniteFieldValueSets.ModelDensity

/-! # The two permutation families for the finite-scale self-power model -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset Real

variable {p b D : ℕ} [Fact p.Prime]

def correction (p m : ℕ) : ZMod (p-1) :=
  ((m+1:ℕ):ZMod (p-1)) * (((p-1)/2:ℕ):ZMod (p-1))

def forward (p : ℕ) [Fact p.Prime] (b n k : ℕ) (t : ZMod (p-1)) :=
  (b:ZMod (p-1))^k * (t + k * (vw p b n).1)

def reflected (p : ℕ) [Fact p.Prime] (b n k : ℕ) (t : ZMod (p-1)) :=
  (vw p b n).2 + k*ind p b - forward p b n k t + correction p (b^k*n)

def prescribed (p : ℕ) [Fact p.Prime] (b n : ℕ) (s : Slots D) (t : ZMod (p-1)) :=
  if s.1 then reflected p b n s.2.val t else forward p b n s.2.val t

def permutations (hc : b.Coprime (p-1)) (n : ℕ) (s : Slots D) :
    Equiv.Perm (ZMod (p-1)) :=
  let k := s.2.val
  let σ := (Equiv.addRight (k * (vw p b n).1)).trans
    ((ZMod.unitOfCoprime b hc)^k).mulLeft
  if s.1 then
    (σ.trans (Equiv.subLeft ((vw p b n).2 + k*ind p b))).trans
      (Equiv.addRight (correction p (b^k*n)))
  else σ

lemma permutations_apply (hc : b.Coprime (p-1)) (n : ℕ) (s : Slots D) (t : ZMod (p-1)) :
    permutations hc n s t = prescribed p b n s t := by
  simp only [permutations,prescribed,reflected,forward]
  split_ifs <;> simp [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime]

def modelBound (p D : ℕ) : ℝ :=
  let K := 2*(D+1)
  2*(4*(K:ℝ)^2)^(1/(K:ℝ))*(p:ℝ)^(1-1/(K:ℝ))*(log p)^(1/(K:ℝ))

/-- All scales and reflections are simultaneously present on every n in I. -/
theorem prescribed_cover (hp : 3 ≤ p) (hc : b.Coprime (p-1))
    (D : ℕ) (I : Finset ℕ) (hi : I.card ≤ p-1) :
    ∃ (B : Finset (ZMod (p-1))) (U : ℕ → ZMod (p-1)),
      (B.card:ℝ) ≤ modelBound p D ∧
      ∀ n ∈ I, ∀ s : Slots D, prescribed p b n s (U n) ∈ B := by
  classical
  haveI : NeZero (p-1) := ⟨by omega⟩
  let e := Fintype.equivFinOfCardEq (slots_card D)
  let ψ := fun n j => permutations hc n (e.symm j)
  obtain ⟨B,hb,ht⟩ := small_cover I ψ
    (by rw [ZMod.card];omega) (by rw [ZMod.card];omega) (by omega) p
    (by rw [ZMod.card];omega)
  choose! U hU using ht
  refine ⟨B,U,hb,?_⟩
  intro n hn s
  simpa only [ψ,Equiv.symm_apply_apply,permutations_apply] using hU n hn (e s)

end MerelyTrue.FiniteFieldValueSets.Model
