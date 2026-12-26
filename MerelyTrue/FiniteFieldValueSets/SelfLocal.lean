import MerelyTrue.FiniteFieldValueSets.SelfNearby

/-! The local form of the self-power estimate. -/

noncomputable section
namespace MerelyTrue.SelfPower
open Finset Filter

lemma local_window {a b A B p D M : ℕ} (ha : 0 < a) (hab : a ≤ b) (hA : 0 < A)
    (hB : B < p) (hAB : A ≤ B) (hm : 2*b^D*M ≤ B+1-A)
    (hg : 2*(b^D-a^D)*p ≤ a^D*(B+1-A)) :
    ∃ u : ℕ, ∀ n ∈ Ioc u (u+M), ∀ t : ℕ, t ≤ D → a^(D-t)*b^t*n ∈ Icc A B := by
  let u := (A-1)/a^D
  have h₀ := pow_pos ha D
  have h₁ := Nat.pow_le_pow_left hab D
  have hu : u*a^D ≤ A-1 := Nat.div_mul_le_self _ _
  have hh : 2*(b^D-a^D)*u ≤ B+1-A := by
    apply Nat.le_of_mul_le_mul_right _ h₀
    rw [Nat.mul_assoc (2*_),Nat.mul_comm (B+1-A)]
    exact (Nat.mul_le_mul_left _ (show u*a^D ≤ p by omega)).trans hg
  have hu' : b^D*(u+M) ≤ B := by
    rw [Nat.mul_sub, Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc] at hh
    rw [Nat.mul_add]
    rw [Nat.mul_assoc] at hm
    rw [Nat.mul_comm u] at hu
    omega
  refine ⟨u,fun n hn t ht => mem_Icc.mpr ⟨?_,?_⟩⟩
  · have hlow : A ≤ a^D*n := by
      have h := (Nat.div_lt_iff_lt_mul h₀).mp (show (A-1)/a^D < n from (mem_Ioc.mp hn).1)
      rw [Nat.mul_comm] at h
      omega
    apply hlow.trans
    apply Nat.mul_le_mul_right
    calc
      a^D = a^(D-t)*a^t := by rw [← pow_add,Nat.sub_add_cancel ht]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab t)
  · apply le_trans _ hu'
    apply Nat.mul_le_mul _ (mem_Ioc.mp hn).2
    calc
      _ ≤ b^(D-t)*b^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel ht]

variable {p : ℕ} [Fact p.Prime]

lemma local_identity {a b n D t : ℕ} (ha : 0 < a) (hap : a < p)
    (hb : 0 < b) (hbp : b < p) (hn : 0 < n) (hnp : n < p) (ht : t ≤ D) :
    (((a^(D-t)*b^t*n : ℕ) : ZMod p)^(a^(D-t)*b^t*n))^(a^t*b^(D-t)) =
    (((unit p a ^D * unit p n)^((a*b)^D*n) *
      ((unit p b / unit p a)^((a*b)^D*n))^t : (ZMod p)ˣ) : ZMod p) := by
  have he : a^(D-t)*b^t*n*(a^t*b^(D-t)) = (a*b)^D*n := by
    rw [mul_pow]
    calc
      _ = (a^(D-t)*a^t)*(b^t*b^(D-t))*n := by ring
      _ = _ := by rw [← pow_add,← pow_add,Nat.sub_add_cancel ht,Nat.add_sub_of_le ht]
  have hgroup : unit p a ^D * unit p n * (unit p b / unit p a)^t =
      unit p a ^(D-t)*unit p b^t*unit p n := by
    nth_rw 1 [show D = (D-t)+t from (Nat.sub_add_cancel ht).symm]
    rw [pow_add,div_pow,div_eq_mul_inv]
    calc
      _ = unit p a ^(D-t)*unit p b^t*unit p n * (unit p a^t*(unit p a^t)⁻¹) := by
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _ = _ := by rw [mul_inv_cancel,mul_one]
  rw [← pow_mul,he,pow_right_comm (unit p b / unit p a),← mul_pow,hgroup]
  simp only [Nat.cast_mul,Nat.cast_pow,Units.val_pow_eq_pow_val,Units.val_mul,
    unit_val ha hap,unit_val hb hbp,unit_val hn hnp]

theorem local_bound {D : ℕ} {κ C : ℝ} (hproj : UniformProjection D κ C)
    {a b A B M : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbp : b < p)
    (hc : (a*b).Coprime (p-1)) (hd : M ≤ orderOf (unit p b / unit p a))
    (hA : 0 < A) (hB : B < p) (hAB : A ≤ B) (hm : 2*b^D*M ≤ B+1-A)
    (hg : 2*(b^D-a^D)*p ≤ a^D*(B+1-A)) :
    (M:ℝ) ≤ C * (((D+1)*(values p 1 (Icc A B)).card:ℕ):ℝ)^κ := by
  obtain ⟨u,hu⟩ := local_window ha hab hA hB hAB hm hg
  have hcard : (Ioc u (u+M)).card = M := by rw [Nat.card_Ioc]; omega
  rw [← hcard]
  apply group_transfer hproj (Ioc u (u+M))
    (fun n => (unit p a ^D * unit p n)^((a*b)^D*n))
    (fun n => (unit p b / unit p a)^((a*b)^D*n))
  · intro n hn m hm he
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
    obtain ⟨hm1,hm2⟩ := mem_Ioc.mp hm
    rw [pow_eq_pow_iff_modEq] at he
    have hcop := (hc.pow_left D).of_dvd_right (order_dvd (unit p b / unit p a))
    exact (Nat.ModEq.cancel_left_of_coprime hcop.symm he).eq_of_abs_lt
      (abs_lt.mpr (by constructor <;> omega))
  · intro t ht
    refine ⟨a^t*b^(D-t),fun n hn => ?_⟩
    have hv := hu n hn t ht
    have hb := ha.trans_le hab
    have hn0 : 0 < n := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    have hnp := (Nat.le_mul_of_pos_left n
      (Nat.mul_pos (pow_pos ha (D-t)) (pow_pos hb t))).trans_lt ((mem_Icc.mp hv).2.trans_lt hB)
    exact ⟨_,mem_image_of_mem _ hv,by simpa only [pow_one] using
      (local_identity ha (hab.trans_lt hbp) hb hbp hn0 hnp ht)⟩

theorem local_reduction {κ₀ ε : ℝ} (h : KatzTao κ₀) (hk : 0 < κ₀) (hε : 0 < ε) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ),
      0 < A → B < p → (p:ℝ)^(1-δ) ≤ (Icc A B).card →
      c*(p:ℝ)^(1/κ₀-ε) ≤ (values p 1 (Icc A B)).card := by
  let r := 1/κ₀-ε
  obtain ⟨D,κ,C,hκ,hC,hrκ,hproj⟩ := projection_choice h hk (show r < 1/κ₀ from sub_lt_self _ hε)
  obtain ⟨α,hα,hα₁⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 1) hrκ)
  have ha := (le_max_left _ _).trans_lt hα
  have hr' := (le_max_right _ _).trans_lt hα
  obtain ⟨δ,hδ,hδ',hbase⟩ := nearby_bases ha hα₁ D
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hbase.and (grow_floor ha hr' (C*((D:ℝ)+1)^κ)))
  obtain ⟨c,hc,hc'⟩ := absorb_small r N
  refine ⟨δ,c,hδ,hδ',hc,fun p inst A B hA hB hH => ?_⟩
  have hp := (Fact.out : p.Prime).pos
  have hp' : 0 < (Icc A B).card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hH : (0:ℝ) < (Icc A B).card)
  have hAB := nonempty_Icc.mp (card_pos.mp hp')
  apply hc' p p _ hp le_rfl (card_pos.mpr ((card_pos.mp hp').image _))
  intro hNp
  obtain ⟨hb,hg⟩ := hN p hNp
  rw [Nat.card_Icc] at hH
  obtain ⟨a,b,ha,hab,hbp,hc,hd,hm,hg'⟩ := hb _ hH
  exact card_lower hκ hC hp hg (local_bound (D:=D) hproj ha hab hbp hc hd hA hB hAB hm hg')

theorem local_slopes {T : Finset ℚ} (hT : 2 ≤ T.card) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ),
      0 < A → B < p → (p:ℝ)^(1-δ) ≤ (Icc A B).card →
      c*(p:ℝ)^(1/exponent T-ε) ≤ (values p 1 (Icc A B)).card :=
  local_reduction (exponent_input hT) (zero_lt_one.trans_le (one_le_exponent hT)) hε

theorem local_intervals (hKT : KatzTao kappaStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : ℕ),
      0 < A → B < p → (p:ℝ)^(1-δ) ≤ (Icc A B).card →
      c*(p:ℝ)^(1/kappaStar-ε) ≤ (values p 1 (Icc A B)).card :=
  local_reduction hKT (zero_lt_one.trans kappaStar_spec.1) hε

end MerelyTrue.SelfPower
