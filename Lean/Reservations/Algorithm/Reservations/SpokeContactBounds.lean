import Reservations.SpokePeaks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Physical contact bounds for the piece estimate (§11)
At a child charged to a large member the missing incidence counts
both ends of the step, even if the weight itself was split.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP Column Grid
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    (q : Schedule R R.children)

theorem rises_le_missing (hx : x ∈ subtourLP n) {V : Piece n} (hv : V ∈ q.final) :
    (∑ s ∈ q.steps, q.rise thresholdQ V s) ≤ q.loss V := by
  have h : ∀ s ∈ q.steps, q.rise thresholdQ V s ≤ q.time V s.rest - q.time V s.live := by
    intro s hs
    rw [q.time_step V hs]
    refine (Incidence.rise_truncated Incidence.paperPolicy.theta_nn
      Incidence.paperPolicy.theta_lt (R.load_nn hx s V)).trans ?_
    have hm := R.load_nn hx s V
    rcases le_total thresholdQ (q.time V s.live) with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)]
      linarith
    rw [min_eq_right h]
    exact sub_le_sub_right (min_le_right _ _) _
  refine (sum_le_sum h).trans ?_
  rw [q.telescope (fun S => q.time V S),q.time_initial hv,q.time_final]
  exact sub_le_self _ (add_nonneg (R.outer_nn hx V) (q.bounds_unpriced hx hv).1)
end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
open Bands.Region.Schedule (thresholdQ)
set_option maxHeartbeats 3600000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x)
theorem weight_and_loss (full : ∀ R, (L.localPlan R).Full)
    {j : ℤ} {V : Piece (n+1)} {i : Fin L.m} (hi : i ∈ attached L rx j V) :
    let q := L.localPlan (L.site i)
    cutSum x V - 2 < 0.283 ∧ 0.30 ≤ 1 - (L.trial i).z ∧
    1 - (L.trial i).z ≤ q.loss V ∧
    (∑ k ∈ attached L rx j V, weight L k V) ≤ min (q.loss V) 0.367 := by
  intro q
  have hmem := (mem_filter.mp hi).2
  obtain ⟨hf,_,_,⟨a,safe⟩,small,_⟩ := mem_filter.mp (members L hmem).1
  have hz := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2.2.2.1
  have hr := (mem_filter.mp (mem_filter.mp hmem).1).2
  obtain ⟨w,_,_,lb,ub,_⟩ := safe.increase_contact hx (full _) small (L.in_plan i) hr
  have loss : 1 - (L.trial i).z ≤ q.loss V := by
    have est := q.time_le_loss hx V (q.after _ (L.in_plan i))
    rw [q.time_step V (L.in_plan i)] at est
    exact lb.trans ((add_le_add_right ub _).trans est)
  refine ⟨small.trans_lt ?_, by linarith,loss,le_min ?_ ((total_weight L rx j V).trans ?_)⟩
  · change (Column.y:ℝ) < _
    norm_num [Column.y]
  · have sub : (attached L rx j V).image L.step ⊆ q.steps := by
      intro s hs
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
      unfold q
      rw [common_region L rx hi hk]
      exact L.in_plan k
    have inj : Set.InjOn L.step (attached L rx j V) := by
      intro k hk r hrd he
      exact L.same_step (common_region L rx hk hrd) he
    have ine := sum_le_sum_of_subset_of_nonneg (f := fun s => q.rise thresholdQ V s)
      sub (fun _ _ _ => le_max_left _ _)
    rw [sum_image inj] at ine
    refine le_trans (sum_le_sum ?_) (ine.trans (q.rises_le_missing hx hf))
    intro k hk
    unfold q
    rw [common_region L rx hi hk]
    exact sub_nonneg.mp ((L.localPlan (L.site k)).high_split_nn hx (L.step k) (largerEnd L k) V).2
  · change (Column.theta:ℝ) ≤ _
    norm_num [Column.theta]

#print axioms weight_and_loss
end Reservations.Assembly.Discount
