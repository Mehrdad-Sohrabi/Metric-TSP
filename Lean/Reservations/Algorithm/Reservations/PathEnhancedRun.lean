import Reservations.PathImprovedDecision
import Reservations.PathActualSearch

/-!
# Simultaneous path choices with two-color recovery, Lemma 6.3

On every block the responder chooses the larger of the two guaranteed
credits. The comparison excludes all low-conflict components even if
they have high predecessor prices or edited vertices.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)}
  (a : Played P W)

def postGain (R : d.Region) := R.price * ∑ J ∈ (L.localPlan R).blocks.blocks,
  (P.search R).improved (a.dirs R) (a.pairs.earlier R) J

def newNeed := ∑ R, R.price * ∑ J ∈ (L.localPlan R).blocks.blocks,
  (P.search R).extraNeeded (a.dirs R) (a.pairs.earlier R) J

theorem need_post (full : ∀ R, (L.localPlan R).Full)
    (ha : ∀ R, (a.dirs R).AllShares) :
    a.needed + (∑ R, Tracking.baseline a R) ≤ (∑ R, a.postGain R) + a.newNeed := by
  unfold needed newNeed
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  unfold Tracking.baseline floorAt postGain PriceRun.remainingGain
  rw [← mul_sum,← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ hj =>
    (P.search R).needed_gap (a.dirs R) (a.pairs.earlier R) hx (full R) (ha R) hj)
      (d.positive R.level).le

theorem newNeed_eq_zero (he : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
    ¬ (P.search R).difficult (a.dirs R) (a.pairs.earlier R) J) : a.newNeed = 0 := by
  refine sum_eq_zero fun R _ => mul_eq_zero_of_right _ (sum_eq_zero fun J hj => ?_)
  rw [PriceRun.extraNeeded,ite_eq_right (he R J hj)]

namespace Tracking
variable {a} (t : a.Tracking)

structure Strong : Prop extends t.Prepared where
  post : ∀ R, a.postGain R ≤ t.net R

theorem stronger (P : PriceFamily L (L.quoted chords))
    (W : Schedules.Realized L T) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) :
    ∃ a : Played P W, ∃ t : a.Tracking, t.Strong := by
  choose A hf hs ha using fun R => (P.search R).saturated hx (full R)
  let w := fun R G J => R.price * (P.search R).improved (A R) G J
  obtain ⟨a,t,rfl,h,h₁⟩ := P.simultaneous W A hf w hn hc
    (fun R G _ hj => (P.search R).achieve (A R) G hx (full R) (ha R) hj)
  refine ⟨a,t,⟨⟨h,?_⟩,hs,ha⟩,?_⟩
  · exact fun R => (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
      ((P.search R).base_le_improved (a.dirs R) (a.pairs.earlier R) J)
      (d.positive R.level).le).trans (h₁ R)
  intro R
  rw [postGain,mul_sum]
  exact h₁ R

theorem enhanced (L : d.Schedules hx) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (W : Schedules.Realized L T) :
    ∃ P : PriceFamily L (L.quoted (paperChords L)), (∀ R, (P.search R).Bound) ∧
      ∃ (a : Played P W) (t : a.Tracking), t.Strong := by
  obtain ⟨P,hP⟩ := exists_bound (L.quoted (paperChords L)) full
  exact ⟨P,hP,stronger P W hn hc full⟩

theorem better_gain (h : t.Strong) (full : ∀ R, (L.localPlan R).Full) :
    ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus) + (Column.B:ℝ)*t.bypass ≤
    (∑ R, t.net R) + P.previous a.dirs a.pairs.earlier + a.newNeed := by
  have hs := sum_le_sum (s := univ) fun R _ => h.post R
  linarith only [t.baseline_gain h.toReady,a.need_post full h.shares,hs]

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.enhanced
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.better_gain
