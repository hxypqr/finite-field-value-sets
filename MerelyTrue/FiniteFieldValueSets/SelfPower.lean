import MerelyTrue.FiniteFieldValueSets.SelfScaling
import MerelyTrue.FiniteFieldValueSets.SelfExponent

/-! §2. Theorem 1.1 with the Katz–Tao projection theorem as its sole external input. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

/-- Absorb all small primes uniformly for every admissible size at once. -/
lemma absorb_small (r : ℝ) (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ p X L : ℕ,
    0 < X → X ≤ p → 0 < L → (N ≤ p → (X:ℝ)^r ≤ L) → c*(X:ℝ)^r ≤ L := by
  let A := ((N:ℝ)+1)^(max 0 r)
  have hA : 1 ≤ A := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) N])
    (le_max_left _ _)
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨1/A,by positivity,fun p X L hx hxp hl h => ?_⟩
  by_cases hp : N ≤ p
  · exact (mul_le_of_le_one_left (by positivity) ((div_le_one ha).mpr hA)).trans (h hp)
  have hxl : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hu : (X:ℝ)^r ≤ A := (Real.rpow_le_rpow_of_exponent_le hxl (le_max_right _ _)).trans
    (Real.rpow_le_rpow (by positivity)
      (by linarith [show (X:ℝ) ≤ N by exact_mod_cast (by omega : X ≤ N)]) (le_max_left _ _))
  rw [one_div,inv_mul_le_iff₀ ha]
  exact hu.trans (le_mul_of_one_le_right ha.le (by exact_mod_cast hl))

lemma initial_eventual {κ₀ θ r : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀)
    (hθ : 0 < θ) (hr : r < 1/κ₀) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ X : ℕ, (p:ℝ)^θ ≤ X → X < p →
      (X:ℝ)^r ≤ (initial p X).card := by
  obtain ⟨D,κ,C,hκ,hC,hrκ,hproj⟩ := projection_choice h hk hr
  obtain ⟨α,hα,hα₁⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) hrκ)
  have ha := (le_max_left _ _).trans_lt hα
  have hr' := (le_max_right _ _).trans_lt hα
  filter_upwards [scale_base hθ ha hα₁ D,
    eventual_scale hθ (grow_floor ha hr' (C*((D:ℝ)+1)^κ))] with p hbase hg
  intro inst X hx hxp
  have hp := (Fact.out:p.Prime).pos
  have hx0 : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx : (0:ℝ)<X)
  obtain ⟨b,hb,hbp,hc,hd,hs⟩ := hbase X hx hxp
  exact card_lower hκ hC hx0 (hg X hx)
    (initial_bound (D:=D) hproj hb hbp hc hd hs hxp)

lemma values_pos {p X : ℕ} (j : ℕ) (hx : 0 < X) :
    0 < (values p j (Icc 1 X)).card :=
  card_pos.mpr ((nonempty_Icc.mpr hx).image _)

theorem interval_bound {κ₀ θ ε : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀)
    (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (X : ℕ), (p:ℝ)^θ ≤ X → X < p →
      c*(X:ℝ)^(1/κ₀-ε) ≤ (initial p X).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (initial_eventual h hk hθ (sub_lt_self _ hε))
  obtain ⟨c,hc,hc'⟩ := absorb_small (1/κ₀-ε) N
  refine ⟨c,hc,fun p inst X hx hxp => ?_⟩
  have hp := (Fact.out:p.Prime).pos
  have hx0 : 0 < X := by exact_mod_cast (lt_of_lt_of_le (by positivity) hx : (0:ℝ)<X)
  exact hc' p X _ hx0 hxp.le (values_pos _ hx0) (fun hp' => hN p hp' X hx hxp)

/-- The finite-slope reduction of §2, valid in fact for rational slopes. -/
theorem slope_reduction {T : Finset ℚ} (hT : 2 ≤ T.card) {θ ε : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (X : ℕ), (p:ℝ)^θ ≤ X → X < p →
      c*(X:ℝ)^(1/exponent T-ε) ≤ (initial p X).card :=
  interval_bound (exponent_input hT) (zero_lt_one.trans_le (one_le_exponent hT)) hθ hε

theorem full_eventual {κ₀ r : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀)
    (hr : r < 1/κ₀) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (p:ℝ)^r ≤ (initial p (p-1)).card := by
  obtain ⟨s,hs,hsk⟩ := exists_between (max_lt (by positivity : (0:ℝ) < 1/κ₀) hr)
  have hs₀ := (le_max_left _ _).trans_lt hs
  have hrs := (le_max_right _ _).trans_lt hs
  filter_upwards [initial_eventual h hk (by norm_num : (0:ℝ)<1/2) hsk,
    eventually_pow_gap hrs ((2:ℝ)^s), eventually_ge_atTop 3] with p hv hg hp
  intro inst
  have hpr : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hl : (p:ℝ)^(1/2:ℝ) ≤ ((p-1:ℕ):ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
    nlinarith
  apply le_trans _ (hv (p-1) hl (by omega))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^s)).mp
  apply hg.trans
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]; linarith) hs₀.le

theorem full_bound {κ₀ ε : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime],
      c*(p:ℝ)^(1/κ₀-ε) ≤ (initial p (p-1)).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (full_eventual h hk (sub_lt_self _ hε))
  obtain ⟨c,hc,hc'⟩ := absorb_small (1/κ₀-ε) N
  refine ⟨c,hc,fun p inst => ?_⟩
  have hp := (Fact.out:p.Prime).two_le
  exact hc' p p _ (by omega) le_rfl (values_pos _ (by omega : 0 < p-1)) (fun hp' => hN p hp')

/-- Theorem 1.1. The constant depends only on ε, and the estimate includes p = 2. -/
theorem theorem_1_1 (hKT : KatzTao kappaStar) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime],
    c*(p:ℝ)^(1/kappaStar-ε) ≤
      (((Icc 1 (p-1)).image (fun n : ℕ => (n : ZMod p)^n)).card : ℝ) := by
  intro ε hε
  simpa [initial,values] using full_bound hKT (zero_lt_one.trans kappaStar_spec.1) hε

end MerelyTrue.SelfPower
