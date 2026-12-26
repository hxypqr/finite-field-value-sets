import MerelyTrue.FiniteFieldValueSets.QuotientEnergy

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Quotient
open Finset MobiusMatrix
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]


/-- Incidences on X × Y, summed by the second coordinate. -/
def rect (X Y : Finset F) (Q : Finset (MobiusMatrix F)) : ℕ :=
  ∑ y ∈ Y, ∑ A ∈ Q, (X.filter fun x => bourgainCurve A x y).card

lemma rect_sq (X : Finset F) (Q : Finset (MobiusMatrix F)) :
    rect X X Q = matrixSetIncidence X Q := by
  rw [rect, sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp only [matrixIncidence, matrixCurvePoints, card_filter, sum_product_right]

/-- Warren–Wheeler, *Incidences of Möbius transformations in F_p* (2023),
Theorem 4, arXiv:2107.12286, restricted to determinant-one representatives
of distinct projective maps. Taking tenth powers replaces the implicit
absolute constant by another one, since (s+t)^10 ≤ 2^10 (s^10+t^10).
The curve equation counts no poles since the determinant is nonzero. -/
def WarrenWheeler (K : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X Y : Finset (ZMod p))
    (Q : Finset (MobiusMatrix (ZMod p))), Y.card^2 ≤ p →
      (∀ A ∈ Q, A.det = 1) → separated Q →
      rect X Y Q ^ 10 ≤
        K * (X.card^5 * Y.card^7 * Q.card^6 * energy Q + Y.card^5 * Q.card^10)

/- Remove a least-weight element until only n remain. The mean weight
cannot decrease. This replaces the partition and Hölder step. -/
omit [Field F] in
private lemma top_subset (V : Finset F) (w : F → ℕ) (n : ℕ) (hn : 0 < n) (hm : n ≤ V.card) :
    ∃ Y ⊆ V, Y.card = n ∧ n * (∑ y ∈ V, w y) ≤ V.card * (∑ y ∈ Y, w y) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases hm.eq_or_lt with he | hl
    · exact ⟨V, Subset.rfl, he.symm, by rw [he]⟩
    obtain ⟨a,ha,hmin⟩ := V.exists_min_image w (card_pos.mp (hn.trans hl))
    let B := V.erase a
    have hb : B ⊂ V := erase_ssubset ha
    have hcard : B.card+1 = V.card := card_erase_add_one ha
    obtain ⟨Y,hY,hc,hW⟩ := ih B hb (by omega)
    refine ⟨Y,hY.trans hb.1,hc,?_⟩
    have hw : B.card * w a ≤ ∑ b ∈ B, w b := by
      simpa using sum_le_sum (s := B) (f := fun _ => w a) (g := w)
        (fun b h => hmin b (hb.1 h))
    have hsum : (∑ b ∈ V, w b) = (∑ b ∈ B, w b) + w a :=
      (sum_erase_add _ _ ha).symm
    apply Nat.le_of_mul_le_mul_left _ (show 0 < B.card by omega)
    rw [hsum,← hcard]
    nlinarith only [Nat.mul_le_mul_left n hw, Nat.mul_le_mul_left (B.card+1) hW]

private lemma rect_bound {m n q e i K : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hq : q ≤ m^2) (he : e ≤ 9*m^5)
    (hi : i^10 ≤ K * (m^5*n^7*q^6*e+n^5*q^10)) :
    i^10 ≤ (10*K)*m^22*n^7 := by
  calc
    _ ≤ K * (m^5*n^7*(m^2)^6*(9*m^5) + n^5*(m^2)^10) := hi.trans (by gcongr)
    _ ≤ K * (m^5*n^7*(m^2)^6*(9*m^5) + n^7*m^22) := by
      rw [← pow_mul m 2 10]
      gcongr
      all_goals first | assumption | decide
    _ = _ := by ring

private lemma grid_incidence_bound {p K : ℕ} [Fact p.Prime] (ww : WarrenWheeler K)
    (V : Finset (ZMod p)) (C : MobiusCoefficients (ZMod p))
    (hv : ∀ a ∈ V, a ≠ 0) (Q : Finset (MobiusMatrix (ZMod p)))
    (hq : Q ⊆ HSet V C) (hsep : separated Q) (n : ℕ)
    (hn : 0 < n) (hnm : n ≤ V.card) (hnp : n^2 ≤ p) :
    matrixSetIncidence V Q ^ 10 * n^3 ≤ (10*K)*V.card^32 := by
  obtain ⟨Y,_,hc,hs⟩ := top_subset V
    (fun y => ∑ A ∈ Q, (V.filter fun x => bourgainCurve A x y).card) n hn hnm
  change n * rect V V Q ≤ V.card * rect V Y Q at hs
  rw [rect_sq] at hs
  have hi := ww p V Y Q (hc.symm ▸ hnp : Y.card^2 ≤ p)
    (fun A hA => (hset_props V C hv (hq hA)).1) hsep
  rw [hc] at hi
  have hr := rect_bound (hn.trans_le hnm) hn ((card_le_card hq).trans (card_hset_le V C))
    (energy_bound V C hv Q hq hsep) hi
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn 7)
  calc
    _ = (n * matrixSetIncidence V Q)^10 := by ring
    _ ≤ (V.card * rect V Y Q)^10 := Nat.pow_le_pow_left hs _
    _ ≤ _ := by rw [mul_pow]; exact (Nat.mul_le_mul_left _ hr).trans_eq (by ring)

def loss (K : ℕ) : ℕ := 2^10 * (1 + 2^10 * (10*K))

lemma loss_pos (K : ℕ) : 0 < loss K := by unfold loss; positivity

private lemma collapse {m i L n K : ℕ} (hm : 1 ≤ m) (hn : n ≤ m)
    (hcs : L^2 ≤ m * (m^2 + 2*i)) (hi : i^10*n^3 ≤ (10*K)*m^32) :
    L^20*n^3 ≤ loss K * m^42 := by
  have hsum : (m^2 + 2*i)^10*n^3 ≤ (2^10 * (m^32 + 2^10 * (10*K)*m^32)) := by
    have hf : (m^2)^10*n^3 ≤ m^32 := by
      calc
        _ ≤ (m^2)^10*m^3 := by gcongr
        _ = m^23 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hm (by decide)
    rcases le_total (m^2) (2*i) with ht | ht
    · calc
        _ ≤ (2*(2*i))^10*n^3 := by gcongr; omega
        _ = 2^10 * (2^10 * (i^10*n^3)) := by ring
        _ ≤ 2^10 * (2^10 * ((10*K)*m^32)) := by gcongr
        _ ≤ _ := by ring_nf; omega
    · calc
        _ ≤ (2*(m^2))^10*n^3 := by gcongr; omega
        _ = 2^10 * ((m^2)^10*n^3) := by ring
        _ ≤ 2^10 * m^32 := Nat.mul_le_mul_left _ hf
        _ ≤ _ := by omega
  calc
    _ = (L^2)^10*n^3 := by ring
    _ ≤ (m * (m^2 + 2*i))^10*n^3 := by gcongr
    _ = m^10 * ((m^2 + 2*i)^10*n^3) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := (Nat.mul_le_mul_left _ hsum).trans_eq (by unfold loss; ring)

def count (V : Finset F) (C : MobiusCoefficients F) :=
  internalTransitionCount V V (mobiusGood V C)

/-- Both regimes of Theorem 4.1 follow from this single estimate. -/
theorem interpolated {p K : ℕ} [Fact p.Prime] (ww : WarrenWheeler K)
    (V : Finset (ZMod p)) (C : MobiusCoefficients (ZMod p)) (hv : ∀ a ∈ V, a ≠ 0)
    (n : ℕ) (hnm : n ≤ V.card) (hnp : n^2 ≤ p) :
    count V C ^ 20 * n^3 ≤ loss K * V.card^42 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨Q,hq,hsep,hcov⟩ := transversal (HSet V C)
  have hi := grid_incidence_bound ww V C hv Q hq hsep n hn hnm hnp
  have hcs := mobiusTransitionCount_sq_le_card_mul_card_sq_add_incidence C hv
  exact collapse (hn.trans_le hnm) hnm
    (hcs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (incidence_cover V hcov) _))) hi

end MerelyTrue.FiniteFieldValueSets.Quotient
