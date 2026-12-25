import Reservations.ProposalNextLower
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # From integer bisections to the continuous high-excess inequality -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access
set_option maxHeartbeats 2200000
set_option maxRecDepth 6900
variable {m e a b l r k K c W : ℝ}

theorem regular_price (hm : m ≤ 0.7115) (ha : a ≤ m) (he : 0.4 ≤ e)
    (he' : e ≤ 2) (hr : e ≤ r) (hW : 0 ≤ W)
    (h₁ : (Child.localRebate l-a)*(0.356-heavyCut a) ≤ W)
    (h₂ : Child.localRebate l-a ≤ 9*W)
    (h₃ : (Child.localRebate l-a)*(4+r) ≤ 23.4*(2-r)*W) :
    Child.localRebate l - a ≤ weight m e * W := by
  by_cases h : Child.localRebate l-a ≤ 0
  · exact h.trans (mul_nonneg (weight_nn hm he he') hW)
  have hpos := le_of_not_ge h
  have hd : gap m ≤ 0.356-heavyCut a :=
    sub_le_sub_left (max_le_max le_rfl (by linarith only [ha])) _
  rw [weight,min_mul_of_nonneg _ _ hW,min_mul_of_nonneg _ _ hW]
  refine le_min ?_ (le_min h₂ ?_)
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (gap_pos hm)]
    exact (mul_le_mul_of_nonneg_left hd hpos).trans h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [he] : 0 < 4+e)]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hpos).trans (h₃.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _)
    (by norm_num)) hW

theorem last_price (hm₀ : 0 ≤ m) (hm : m ≤ 0.7115) (he : 1.6 ≤ e) (he' : e ≤ 2)
    (ha : a ≤ m) (hW : 0 ≤ W) (h : 0.653 ≤ 2.5*a + 3.9*W) :
    Child.localRebate e ≤ m + weight m e * W := by
  rw [Child.localRebate,ite_eq_right (by linarith only [he]),max_eq_right (sub_nonneg.mpr he')]
  have h₀ : 0.653 ≤ 2.5*m + 3.9*W := by linarith only [ha,h]
  have h₁ := mul_le_mul_of_nonneg_right (weight_last hm he he') hW
  have h₂ := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr he')
  have h₃ := mul_le_mul_of_nonneg_left he hm₀
  linarith only [h₁,h₂,h₃]

theorem price_of_pass (hk : 0 ≤ k) (hK : 1 ≤ K) (hm₀ : 0 ≤ m) (hm : m ≤ 0.7115)
    (ha : a ≤ m) (hb : m ≤ b) (hl₀ : 0.4 ≤ l) (hl : l ≤ e) (hr : e ≤ r) (hr' : r ≤ 2)
    (hc : c ≤ upper k K m e) (p : Pass k K a b l r) :
    Child.localRebate e ≤ m + weight m e * saving k m e c := by
  have he := hl₀.trans hl
  have he' := hr.trans hr'
  have h₀ : 0 ≤ lower k K a b l r := le_max_left _ _
  have h₁ := part_le hm ha hb hl (hc.trans (upper_mono hk hK hb hr))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (weight_nn hm he he')))
  rcases p with ⟨ht,h⟩|⟨h₂,h₃,h₄⟩
  · exact last_price hm₀ hm (by linarith only [ht,hl]) he' ha h₀ h
  have h := regular_price hm ha he he' hr h₀ h₂ h₃ h₄
  linarith only [h,ha,rebate_drop hl he']

theorem high_bound {k : ℕ} (hk : k ≤ 19)
    (hm₀ : 0 ≤ m) (hm : m ≤ 0.7115) (he₀ : 0.4 ≤ e) (he : e ≤ 2)
    (hc : c ≤ upper k (den k) m e) :
    Child.localRebate e ≤ m + weight m e * saving k m e c := by
  obtain ⟨_,_,_,_,ha,hb,hl₀,hl,hr,hr',p⟩ := covered hk hm₀ hm he₀ he
  exact price_of_pass (by positivity) (den_pos k) hm₀ hm ha hb hl₀ hl hr hr' hc p

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.high_bound
