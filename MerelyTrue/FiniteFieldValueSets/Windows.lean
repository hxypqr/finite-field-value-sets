import MerelyTrue.FiniteFieldValueSets.WindowsExceptional
import MerelyTrue.FiniteFieldValueSets.WindowsDensity
import MerelyTrue.FiniteFieldValueSets.ModelCover

/-! Proposition (local windows). The construction is uniform in the
nonconstant linear-fractional ratio, with explicit constants and
an eventual threshold depending only on the requested window length. -/

noncomputable section
namespace MerelyTrue.FiniteFieldValueSets.Windows
open Finset
open Coset
variable {p : ℕ} [Fact p.Prime]


open Filter Real

def psi (f : Ratio p) (K : ℕ) (n : ZMod p) (j : Fin K) : Equiv.Perm (ZMod p)ˣ :=
  Equiv.mulRight (factor f n j.val)

theorem from_cover (f : Ratio p) (K : ℕ) (B : Finset (ZMod p)ˣ) (n : ZMod p)
    (hn : n ∈ starts f K)
    (hc : ∃ t, ∀ j : Fin K, psi f K n j t ∈ B) : hasWindow f K B n := by
  obtain ⟨t,ht⟩ := hc
  refine ⟨hn,t,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ht ⟨j,mem_range.mp hj⟩

def boundAll (K p : ℕ) :=
  (2 * (coef K) ^ (K:ℝ)⁻¹) * (p:ℝ)^(1-(K:ℝ)⁻¹) * (log p)^(K:ℝ)⁻¹

def boundHalf (K p : ℕ) := (4 * (coef K) ^ (K:ℝ)⁻¹) * (p:ℝ)^(1-(K:ℝ)⁻¹)

/-- Every legal short start is represented. -/
def AllStarts (f : Ratio p) (K : ℕ) : Prop :=
  ∃ B : Finset (ZMod p)ˣ, (B.card:ℝ) ≤ boundAll K p ∧
    (∀ n ∈ starts f K, hasWindow f K B n) ∧ ∀ n, ¬hasWindow f (long K) B n

/-- Half the legal short starts suffice to remove the logarithmic factor. -/
def HalfStarts (f : Ratio p) (K : ℕ) : Prop :=
  ∃ B : Finset (ZMod p)ˣ, (B.card:ℝ) ≤ boundHalf K p ∧
    (∃ J ⊆ starts f K, (starts f K).card ≤ 2*J.card ∧
      ∀ n ∈ J, hasWindow f K B n) ∧ ∀ n, ¬hasWindow f (long K) B n

theorem local_windows (K : ℕ) (hK : 2 ≤ K) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : Ratio p), AllStarts f K ∧ HalfStarts f K := by
  filter_upwards [small K hK,eventually_gt_atTop (long K),eventually_ge_atTop 3]
    with p hq hp hp' inst f
  have hP : 2 ≤ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units];omega
  have hI := starts_lt f K hK
  have hk : 1 ≤ K := by omega
  obtain ⟨ha,hb,ha',hb',hle⟩ := parameters K p hK hp'
  have hba := hq _ ha.le ha'.le
  have hbb := hq _ hb.le (hb'.le.trans hle)
  have hta := (forbidden_sum f K hp _ ha.le hba.1).trans_lt hba.2
  have htb := (forbidden_sum f K hp _ hb.le hbb.1).trans_lt hbb.2
  have hl := threshold K p hK hp'
  constructor
  · obtain ⟨B,hB,hc,he⟩ := Model.cover_all (starts f K) (psi f K) hP hI hk _
      ha hba.1 (Or.inr (by rw [ZMod.card_units]; exact hl.1)) (forbidden f K) hta
    refine ⟨B,?_,fun n hn => from_cover f K B n hn (hc n hn),avoids f K B he⟩
    rw [ZMod.card_units] at hB
    exact hB.trans (size_est K p hK hp' 2 (log p) (by norm_num)
      (log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))))
  · obtain ⟨B,hB,⟨J,hJ,hJ',hc⟩,he⟩ := Model.cover_half (starts f K) (psi f K) hP hI hk _
      hb hbb.1 (Or.inr (by rw [ZMod.card_units];exact hl.2)) (forbidden f K) htb
    refine ⟨B,?_,⟨J,hJ,hJ',fun n hn => from_cover f K B n (hJ hn) (hc n hn)⟩,avoids f K B he⟩
    rw [ZMod.card_units] at hB
    refine hB.trans ?_
    simpa only [mul_one,Real.one_rpow,probHalf,boundHalf] using
      size_est K p hK hp' 4 1 (by norm_num) (by norm_num)

end MerelyTrue.FiniteFieldValueSets.Windows
