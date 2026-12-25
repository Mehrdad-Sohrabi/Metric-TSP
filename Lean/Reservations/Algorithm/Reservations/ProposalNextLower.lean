import Reservations.ProposalNextCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Interpolating the bound throughout an accepted rectangle -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200

def gap (m : ℝ) := 0.356 - heavyCut m
def weight (m e : ℝ) := min (1/gap m) (min 9 (23.4*(2-e)/(4+e)))
def saving (k m e c : ℝ) := max 0 (part k c e (heavyCut m) (heavyCut m))

variable {k K m e a b l r c : ℝ}

theorem gap_pos (hm : m ≤ 0.7115) : 0 < gap m := by
  rw [gap,heavyCut,sub_pos]
  exact max_lt (by norm_num) (by linarith only [hm])

theorem weight_nn (hm : m ≤ 0.7115) (he : 0.4 ≤ e) (he' : e ≤ 2) :
    0 ≤ weight m e :=
  le_min (div_nonneg zero_le_one (gap_pos hm).le)
    (le_min (by norm_num) (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he'))
      (by linarith only [he])))

theorem weight_last (hm : m ≤ 0.7115) (he : 1.6 ≤ e) (he' : e ≤ 2) :
    3.9*(2-e) ≤ weight m e := by
  refine le_min ((show 3.9*(2-e) ≤ 2 by linarith only [he]).trans ?_) (le_min ?_ ?_)
  · rw [le_div_iff₀ (gap_pos hm)]
    unfold gap heavyCut
    linarith only [le_max_left (0.20:ℝ) (m/2)]
  · linarith only [he]
  rw [le_div_iff₀ (show 0 < 4+e by linarith only [he])]
  nlinarith only [sq_nonneg (2-e)]

theorem rebate_drop (hl : l ≤ e) (he : e ≤ 2) :
    Child.localRebate e ≤ Child.localRebate l := by
  rw [Child.localRebate,Child.localRebate,max_eq_right (sub_nonneg.mpr he),
    max_eq_right (sub_nonneg.mpr (hl.trans he))]
  split_ifs with h₁ h₂ h₂
  · exact min_le_min le_rfl (by linarith)
  · linarith
  · exact le_min (by linarith) (by linarith)
  linarith

theorem upper_mono (hk : 0 ≤ k) (hK : 1 ≤ K) (hb : m ≤ b) (hr : e ≤ r) :
    upper k K m e ≤ upper k K b r := by
  have hn : 0 ≤ 1-1/K := sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hK)).mpr
    (by simpa only [one_mul] using hK))
  exact min_le_min (mul_le_mul_of_nonneg_left hb hk)
    (add_le_add hb (mul_le_mul_of_nonneg_right (add_le_add le_rfl hr) hn))

theorem part_le (hm : m ≤ 0.7115) (ha : a ≤ m) (hb : m ≤ b)
    (hl : l ≤ e) (hc : c ≤ upper k K b r) :
    lower k K a b l r ≤ saving k m e c := by
  let C := upper k K b r
  let u := heavyCut a
  let v := heavyCut b
  let t := heavyCut m
  have h₁ : u ≤ t := max_le_max le_rfl (by linarith only [ha])
  have h₂ : t ≤ v := max_le_max le_rfl (by linarith only [hb])
  have h₃ : 0 ≤ u := le_trans (by norm_num) (le_max_left (0.20:ℝ) _)
  have h₄ : 0 ≤ 0.356-t := (gap_pos hm).le
  have h₅ : 0 ≤ max 0 (0.356*k-C) := le_max_left _ _
  have h₆ : max 0 (0.356*k-C) ≤ max 0 (0.356*k-c) := max_le_max le_rfl (sub_le_sub_left hc _)
  refine max_le_max le_rfl (le_trans (b:=part k C l u t) ?_ ?_)
  · change min (part k C l u u) (part k C l u v) ≤ _
    unfold part
    rcases le_total 0 (2+l/2-C) with h|h
    · exact min_le_of_right_le (add_le_add (mul_le_mul_of_nonneg_right
        (sub_le_sub_left h₂ _) h) le_rfl)
    exact min_le_of_left_le (add_le_add (mul_le_mul_of_nonpos_right
      (sub_le_sub_left h₁ _) h) le_rfl)
  exact add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add le_rfl (by linarith only [hl])) hc) h₄)
    (mul_le_mul h₁ h₆ h₅ (h₃.trans h₁))

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.part_le
#print axioms Reservations.Laminar.HeadSite.HighGrid.weight_last
