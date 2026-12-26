import MerelyTrue.FiniteFieldValueSets.ModelPermutation

/-! # A single-valued model on the union of all the scaled intervals -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Model
open Finset

variable {p b D J : ℕ} [Fact p.Prime]

def domain (p b D : ℕ) (I : Finset ℕ) : Finset ℕ :=
  univ.biUnion (fun s : Slots D => sites p b I s)

omit [Fact p.Prime] in
lemma domain_size (hb : 3 ≤ b) (hJ : 1 ≤ J) (hp : 8*b^D*J ≤ p-1) :
    (domain p b D (Icc J (2*J))).card = 2*(D+1)*(J+1) := by
  unfold domain
  rw [card_biUnion (by simpa using (sites_disjoint hb hJ hp).2)]
  have h (s : Slots D) : (sites p b (Icc J (2*J)) s).card = J+1 := by
    rw [sites, card_image_iff.mpr, Nat.card_Icc]
    · omega
    · exact fun _ hn _ hm he => (site_unique hb hJ hp hn hm he).2
  simp_rw [h]
  rw [sum_const,card_univ,slots_card,smul_eq_mul]

/-- The two prescribed values for each n and k, now at their actual sites. -/
def RealizesSelf (p : ℕ) [Fact p.Prime] (b D : ℕ) (I : Finset ℕ)
    (B : Finset (ZMod (p-1))) (U F : ℕ → ZMod (p-1)) : Prop :=
  (∀ z ∈ domain p b D I, F z ∈ B) ∧
    ∀ n ∈ I, ∀ k ≤ D,
      F (b^k*n) = forward p b n k (U n) ∧
      F (p-b^k*n) = reflected p b n k (U n)

theorem function_model (hb : 3 ≤ b) (hJ : 1 ≤ J) (hp : 8*b^D*J ≤ p-1)
    (B : Finset (ZMod (p-1))) (U : ℕ → ZMod (p-1))
    (hu : ∀ n ∈ Icc J (2*J), ∀ s : Slots D, prescribed p b n s (U n) ∈ B) :
    ∃ F, RealizesSelf p b D (Icc J (2*J)) B U F := by
  let I := Icc J (2*J)
  let f : Slots D × I → ℕ := fun z => site p b z.1 z.2.val
  let g : Slots D × I → ZMod (p-1) :=
    fun z => prescribed p b z.2.val z.1 (U z.2.val)
  have hf : Function.Injective f := by
    intro a c h
    obtain ⟨hs,hn⟩ := site_unique hb hJ hp a.2.property c.2.property h
    exact Prod.ext hs (Subtype.ext hn)
  let F := Function.extend f g 0
  have he (s : Slots D) (n : ℕ) (hn : n ∈ I) :
      F (site p b s n) = prescribed p b n s (U n) :=
    hf.extend_apply g 0 (s,⟨n,hn⟩)
  refine ⟨F,?_,?_⟩
  · intro z hz
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    rw [he s n hn]
    exact hu n hn s
  · intro n hn k hk
    exact ⟨he (false,⟨k,by omega⟩) n hn, he (true,⟨k,by omega⟩) n hn⟩

end MerelyTrue.FiniteFieldValueSets.Model
