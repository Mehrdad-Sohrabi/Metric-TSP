import Reservations.ProposalThreshold
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The actual 76-entry surviving-cell table

The current rate lookup uses the first upper endpoint containing the
excess. The coefficient at a lower interval endpoint is enough for its
whole interval, by the parent-rate calculation below. Endpoints shared
by two rows are included.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Column HeadPole
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def validChart : ℚ → List (ℚ × ℚ) → Bool
  | l, [] => decide (l = 0.093)
  | l, (r,q)::rs => decide (0 < l ∧ K ≤ q) && validChart r rs

theorem chart_check : validChart y0 headData = true := by decide +kernel

theorem find_chart {e : ℝ} (he : e < 0.093)
    (l : ℚ) (rs : List (ℚ × ℚ)) (h : validChart l rs = true) (hl : (l:ℝ) ≤ e) :
    ∃ u q : ℚ, (u,q) ∈ rs ∧ e ≤ (u:ℝ) ∧ K ≤ q ∧
      ∃ z : ℝ, 0 < z ∧ z ≤ e ∧
        (Child.lookup e l rs : ℝ) = 1.5+(1-(K:ℝ)/q)*(1/(2*z)-1) := by
  induction rs generalizing l with
  | nil =>
    simp [validChart] at h
    rw [h] at hl
    norm_num at hl he
    linarith only [hl,he]
  | cons row rs ih =>
    obtain ⟨u,q⟩ := row
    rw [validChart,Bool.and_eq_true] at h
    rw [Child.lookup]
    split
    · rename_i hu
      obtain ⟨hz,hq⟩ := of_decide_eq_true h.1
      refine ⟨u,q,List.mem_cons_self,hu,hq,l,Rat.cast_pos.mpr hz,hl,?_⟩
      norm_num
    rename_i hu
    obtain ⟨r,p,hr,ha,hb,z,hz,ht,hg⟩ := ih u h.2 (le_of_not_ge hu)
    exact ⟨r,p,List.mem_cons_of_mem _ hr,ha,hb,z,hz,ht,hg⟩

theorem benchmark_rate {e z q : ℝ} (hl : (y0:ℝ) < e) (he : e < 0.093)
    (hz : 0 < z) (hze : z ≤ e) (hq : (K:ℝ) ≤ q)
    (hc : Child.coeff e = 1.5+(1-(K:ℝ)/q)*(1/(2*z)-1)) :
    benchmark e ≤ (K:ℝ)/q := by
  have hK : 0 < (K:ℝ) := by norm_num [K]
  have h0 : 0 < q := hK.trans_le hq
  have h₁ : 0 ≤ 1-(K:ℝ)/q := sub_nonneg.mpr ((div_le_one h0).mpr hq)
  have hz' : 1/2-e ≤ (1/(2*z)-1)*e := by
    have ht : 1/2 ≤ e/(2*z) := by rw [le_div_iff₀ (by positivity)]; linarith only [hze]
    rw [sub_mul,one_mul,one_div (2*z),inv_mul_eq_div]
    exact sub_le_sub ht le_rfl
  have hb := mul_le_mul_of_nonneg_left hz' h₁
  have hf := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.5)
    (hz.le.trans hze)) (F_le e)
  rw [benchmark,parent_fine hl he,hc,sub_le_comm,le_div_iff₀ (by linarith only [he])]
  linarith only [hb,hf]

theorem benchmark_row {e : ℝ} (hn : 0 ≤ e) (he : e < 0.093) :
    ∃ r q : ℚ, (r,q) ∈ headData ∧ e ≤ (r:ℝ) ∧ (0:ℝ) < q ∧ benchmark e ≤ (K:ℝ)/q := by
  have hK : 0 < (K:ℝ) := by norm_num [K]
  rcases le_or_gt e (y0:ℝ) with hl|hl
  · refine ⟨0.0091,K,?_,hl.trans (by norm_num [y0]),hK,?_⟩
    · exact List.mem_cons_self
    rw [div_self hK.ne']
    exact benchmark_le e hn (he.le.trans (by norm_num))
  obtain ⟨r,q,hr,hu,hq,z,hz,ht,hc⟩ := find_chart he y0 headData chart_check hl.le
  have hp := (Rat.cast_le (K:=ℝ)).mpr hq
  exact ⟨r,q,hr,hu,hK.trans_le hp,benchmark_rate hl he hz ht hp hc⟩

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.benchmark_row
