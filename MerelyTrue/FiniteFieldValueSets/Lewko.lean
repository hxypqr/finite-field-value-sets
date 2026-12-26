import Solution
import MerelyTrue.FiniteFieldValueSets.FactorialPlane

/-! # Unconditional factorial residue estimates via the prime-field incidence theorem -/

namespace MerelyTrue.FiniteFieldValueSets

theorem lewko (p : ℕ) [Fact p.Prime] : SharpIncidence p :=
  IncidenceBounds.prime_field p

end MerelyTrue.FiniteFieldValueSets

namespace MerelyTrue.FactorialResidues
open MerelyTrue.FiniteFieldValueSets Finset
open Classical

theorem factorialResidues_cleared_six_elevenths
    {p : ℕ} [hp : Fact p.Prime] :
    (p - 2) ^ 6 ≤ 11 ^ 3 * (factorialResidues p).card ^ 11 := by
  let A : Finset (ZMod p) := factorialResidues p
  let m : ℕ := A.card
  let N : ℕ := transitionCount A
  let W : ℕ := weightedLineIncidence A
  by_cases hpTwo : p = 2
  · subst p
    norm_num
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    exact hpTwo (Nat.le_antisymm hple hp.out.two_le)
  have hA : ∀ x ∈ A, x ≠ 0 := by
    intro x hx hx0
    apply factorialResidues_zero_not_mem hp.out
    simpa [A, hx0] using hx
  have hN : p - 2 ≤ N := by
    simpa [A, N] using (transitionCount_factorialResidues_ge (p := p))
  have hCS : N ^ 2 ≤ m * W := by
    simpa [A, m, N, W] using
      (transitionCount_sq_le_card_mul_weightedLineIncidence hA)
  have hAn : A.Nonempty := by
    refine ⟨((0 : ℕ).factorial : ZMod p), ?_⟩
    apply factorial_mem_factorialResidues
    exact hp.out.pos
  have hmpos : 0 < m := Finset.card_pos.mpr hAn
  by_cases hcap : m^4 ≤ p^3
  · let L := nonidentityTransitionLines A
    have hd : L.card ≤ m^2 := card_nonidentity_le A
    have hsize : (A ×ˢ A).card * (L.image sharpGraph).card ≤ p^3 := by
      rw [card_product, card_image_of_injective _ sharpGraph_injective, ← sq]
      exact (Nat.mul_le_mul_left _ hd).trans (by change m^2*m^2 ≤ p^3; rw [← pow_add]; exact hcap)
    have hi := IncidenceBounds.subcritical p hp.out.ne_zero (A ×ˢ A) (L.image sharpGraph)
      (fun l hl => by
        obtain ⟨g, _, rfl⟩ := mem_image.mp hl
        exact sharpGraph_dim g) hsize
    rw [← factorial_graph_count, card_image_of_injective _ sharpGraph_injective,
      card_product, ← sq, Nat.cast_pow] at hi
    have hc := aggregate_cubed hmpos hd hi
    have hw : W ≤ m^2 + 2 * distinctLineIncidence A :=
      weightedLineIncidence_le_diagonal_add_distinct hA hAn htwo
    calc
      _ ≤ N^6 := Nat.pow_le_pow_left hN _
      _ = (N^2)^3 := by ring
      _ ≤ (m*W)^3 := Nat.pow_le_pow_left hCS _
      _ = m^3 * W^3 := mul_pow _ _ _
      _ ≤ m^3 * (11^3 * m^8) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hw _).trans hc)
      _ = 11^3 * m^11 := by ring
  · calc
      _ ≤ p^6 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (p^3)^2 := by ring
      _ ≤ (m^4)^2 := Nat.pow_le_pow_left (le_of_not_ge hcap) _
      _ = m^8 := by ring
      _ ≤ m^11 := Nat.pow_le_pow_right hmpos (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

lemma factorialResidues_ico {p : ℕ} [hp : Fact p.Prime] :
    factorialResidues p = (Ico 1 p).image (fun n => (n.factorial : ZMod p)) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    by_cases h : n = 0
    · subst n
      exact mem_image.mpr ⟨1, mem_Ico.mpr ⟨le_rfl, hp.out.one_lt⟩, by simp⟩
    · exact mem_image.mpr ⟨n, mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, mem_range.mp hn⟩, rfl⟩
  · intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact factorial_mem_factorialResidues (mem_Ico.mp hn).2

theorem factorialResidues_six_elevenths (p : ℕ) [hp : Fact p.Prime] :
    p^6 ≤ 99^3 * ((Ico 1 p).image (fun n => (n.factorial : ZMod p))).card^11 := by
  rw [← factorialResidues_ico]
  by_cases h : p = 2
  · subst p
    have hh := card_pos.mpr (show (factorialResidues 2).Nonempty from
      ⟨_, factorial_mem_factorialResidues (n := 0) (by decide)⟩)
    exact le_trans (by decide : 2^6 ≤ 99^3) (Nat.le_mul_of_pos_right _ (by positivity))
  have h2 := hp.out.two_le
  calc
    _ ≤ (3 * (p-2))^6 := Nat.pow_le_pow_left (by omega) _
    _ = 3^6 * (p-2)^6 := mul_pow _ _ _
    _ ≤ 3^6 * (11^3 * (factorialResidues p).card^11) :=
      Nat.mul_le_mul_left _ factorialResidues_cleared_six_elevenths
    _ = _ := by ring

end MerelyTrue.FactorialResidues
