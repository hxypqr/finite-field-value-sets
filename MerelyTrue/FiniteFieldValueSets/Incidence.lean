import Mathlib

/-! Exact type of the prime-field theorem from Lewko's incidence project. -/
namespace MerelyTrue.FiniteFieldValueSets
open Classical
noncomputable section

def SharpIncidence (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (P : Finset (ZMod p × ZMod p))
    (L : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p))),
    (∀ l ∈ L, Module.finrank (ZMod p) l.direction = 1) →
    (((P ×ˢ L).filter (fun z => z.1 ∈ z.2)).card : ℝ) ≤
      3 * ((P.card : ℝ) * (L.card : ℝ)) ^ ((2 : ℝ) / 3) +
        (P.card : ℝ) + (L.card : ℝ) + (P.card : ℝ) * (L.card : ℝ) / (p : ℝ)

end
end MerelyTrue.FiniteFieldValueSets
