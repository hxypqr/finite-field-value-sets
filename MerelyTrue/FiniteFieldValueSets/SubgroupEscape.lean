import MerelyTrue.FiniteFieldValueSets.ExternalInputs

/-!
# The internal counting step in subgroup escape

Dickson's classification and perfectness of `SL₂(F_p)` are external group
theory.  Once those inputs say that a proper-subgroup coset fixes one point,
preserves a two-point set, or has bounded order, the numerical escape estimate
is elementary.  This file formalizes that elementary implication exactly.
-/

namespace MerelyTrue.FiniteFieldValueSets

variable {G P : Type*} [Group G] [DecidableEq G]

/-- The three alternatives supplied by the required Dickson-classification
corollary for the part of a coset that lies in `S`.

`acts g xi eta` means that `g` sends the projective point `xi` to `eta`.
The exceptional constant is written as `120`, the order bound after lifting an
exceptional projective subgroup (`≤60`) back to `SL₂`. -/
inductive CosetControl
    (acts : G → P → P → Prop) (C : Finset G) : Prop
  | point (xi eta : P)
      (controlled : ∀ g ∈ C, acts g xi eta) : CosetControl acts C
  | pair (xi eta₁ eta₂ : P)
      (controlled : ∀ g ∈ C, acts g xi eta₁ ∨ acts g xi eta₂) :
      CosetControl acts C
  | exceptional (small : C.card ≤ 120) : CosetControl acts C

/-- Elements of `S` carrying one prescribed projective point to another.
The definition is noncomputable only because `acts` is an arbitrary
proposition; the concrete action used later has decidable equality. -/
noncomputable def actionFiber
    (acts : G → P → P → Prop) (S : Finset G) (xi eta : P) : Finset G := by
  classical
  exact S.filter fun g ↦ acts g xi eta

omit [Group G] [DecidableEq G] in
@[simp]
theorem mem_actionFiber
    (acts : G → P → P → Prop) (S : Finset G) (xi eta : P) (g : G) :
    g ∈ actionFiber acts S xi eta ↔ g ∈ S ∧ acts g xi eta := by
  classical
  simp [actionFiber]

/-- The part of `S` lying in the left coset `gK`. -/
noncomputable def subgroupCosetSlice
    (S : Finset G) (g : G) (K : Subgroup G) : Finset G := by
  classical
  exact S.filter fun s ↦ g⁻¹ * s ∈ K

omit [DecidableEq G] in
@[simp]
theorem mem_subgroupCosetSlice
    (S : Finset G) (g s : G) (K : Subgroup G) :
    s ∈ subgroupCosetSlice S g K ↔ s ∈ S ∧ g⁻¹ * s ∈ K := by
  classical
  simp [subgroupCosetSlice]

omit [Group G] in
/-- Borel/torus/exceptional counting from the paper.

If every prescribed-point evaluation fiber in `S` has size at most `2m`, then
a point-stabilizer coset contributes at most `2m`, a torus-normalizer coset at
most `4m`, and an exceptional coset at most `120`. -/
theorem card_le_four_mul_add_of_cosetControl
    (acts : G → P → P → Prop) (S C : Finset G) (m : ℕ)
    (hCS : C ⊆ S)
    (heval : ∀ xi eta,
      (actionFiber acts S xi eta).card ≤ 2 * m)
    (hcontrol : CosetControl acts C) :
    C.card ≤ 4 * m + 120 := by
  classical
  cases hcontrol with
  | point xi eta controlled =>
      have hsubset : C ⊆ actionFiber acts S xi eta := by
        intro g hg
        exact mem_actionFiber acts S xi eta g |>.mpr ⟨hCS hg, controlled g hg⟩
      calc
        C.card ≤ (actionFiber acts S xi eta).card :=
          Finset.card_le_card hsubset
        _ ≤ 2 * m := heval xi eta
        _ ≤ 4 * m + 120 := by omega
  | pair xi eta₁ eta₂ controlled =>
      let S₁ : Finset G := actionFiber acts S xi eta₁
      let S₂ : Finset G := actionFiber acts S xi eta₂
      have hsubset : C ⊆ S₁ ∪ S₂ := by
        intro g hg
        rcases controlled g hg with hg₁ | hg₂
        · exact Finset.mem_union_left _
            (mem_actionFiber acts S xi eta₁ g |>.mpr ⟨hCS hg, hg₁⟩)
        · exact Finset.mem_union_right _
            (mem_actionFiber acts S xi eta₂ g |>.mpr ⟨hCS hg, hg₂⟩)
      have h₁ : S₁.card ≤ 2 * m := by
        simpa [S₁] using heval xi eta₁
      have h₂ : S₂.card ≤ 2 * m := by
        simpa [S₂] using heval xi eta₂
      calc
        C.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsubset
        _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
        _ ≤ 4 * m := by omega
        _ ≤ 4 * m + 120 := Nat.le_add_right _ _
  | exceptional small =>
      omega

/-- The exact external classification interface needed by the internal escape
count.  A proof of this proposition is supplied by Dickson's classification,
together with `SL₂` perfectness to ensure that a proper `SL₂` subgroup has
proper projective image.  It is a proposition, not an axiom. -/
def DicksonCosetClassificationInput
    (acts : G → P → P → Prop) (S : Finset G) : Prop :=
  ∀ (K : Subgroup G), K ≠ ⊤ → ∀ g : G,
    CosetControl acts (subgroupCosetSlice S g K)

/-- The subgroup-coset escape estimate, conditional only on the explicitly
stated external Dickson/perfectness interface and the internally proved
evaluation-fiber estimate. -/
theorem subgroup_coset_intersection_card_le
    (acts : G → P → P → Prop) (S : Finset G) (m : ℕ)
    (heval : ∀ xi eta,
      (actionFiber acts S xi eta).card ≤ 2 * m)
    (hDickson : DicksonCosetClassificationInput acts S)
    (K : Subgroup G) (hK : K ≠ ⊤) (g : G) :
    (subgroupCosetSlice S g K).card ≤ 4 * m + 120 := by
  apply card_le_four_mul_add_of_cosetControl acts S _ m
  · intro s hs
    exact (mem_subgroupCosetSlice S g s K |>.mp hs).1
  · exact heval
  · exact hDickson K hK g

end MerelyTrue.FiniteFieldValueSets
