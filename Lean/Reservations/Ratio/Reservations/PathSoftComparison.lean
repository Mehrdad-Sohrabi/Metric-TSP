import Reservations.PathSoftStrategy
import Reservations.PathFocused

/-!
# Proposition 6.1, simultaneous one-way releases on the actual metric

The only remaining condition in this route is the scalar comparison
of the optimized physical scores and local prices. Positive shortfalls
can come only from the indicated witness and contact classes. The
maximization here proves existence and makes no runtime claim.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def softComparison : Prop := a.afterSoft + (Column.v:ℝ)*a.afterBridges ≤
    P.chordSaving + α*P.middleTotal + (Column.v:ℝ)*L.smallSupport

namespace Tracking
variable {a} (t : a.Tracking)

theorem priced_of_softComparison (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.SoftStrategy) (hs : a.softComparison) : t.priced hc r := by
  have hp := mul_le_mul_of_nonneg_left (a.afterBridges_bound hc r full) v_pos.le
  rw [mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at hp
  unfold softComparison at hs
  unfold priced freeLocal
  linarith only [hp,hs,t.afterSoft_bound h]

theorem softComparison_of_blockwise (full : ∀ R, (L.localPlan R).Full)
    (h : t.SoftStrategy)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).softGap (a.dirs R) (a.pairs.earlier R) J ≤ 0)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).Focused J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.softComparison := by
  have hg : a.afterSoft ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => le_of_not_gt fun hp => ?_)
    exact hp.not_ge (gain R J hj ((P.search R).uncovered_of_pos (a.dirs R)
      (a.pairs.earlier R) hx (full R) (h.shares R) hj (hp.trans_le
      ((P.search R).soft_le (a.dirs R) (a.pairs.earlier R) J))))
  have hp : a.afterBridges ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => le_of_not_gt fun hp => ?_)
    exact hp.not_ge (price R J hj ((P.search R).focused_of_pos (a.dirs R) (a.pairs.earlier R)
      hx (full R) (ordinary L R) (a.funded R) (h.saturated R) (h.parallel R) hj hp))
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  exact le_trans (add_nonpos hg (mul_nonpos_of_nonneg_of_nonpos v_pos.le hp))
    (add_nonneg (add_nonneg P.chord_nn (mul_nonneg hα P.middle_nn))
      (mul_nonneg v_pos.le L.smallSupport_nn))

end Tracking
end Grid.PriceFamily.Played
end Reservations
namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def PathSoftComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T,
      ∃ P : PriceFamily L (L.quoted (paperChords L)),
      ∃ (a : Played P W) (t : a.Tracking), t.SoftStrategy ∧ a.softComparison

theorem pathEstimates_of_softComparison (h : PathSoftComparison) : PathEstimates := by
  intro n c x d hx L hn hc unit K ht full T hT W
  obtain ⟨P,a,t,hh,hp⟩ := h L hn hc unit full T hT W
  exact ⟨P.bases,t.priced_payment hc (Fin.last n) hn unit ht full hh.toPrepared
    (t.priced_of_softComparison hc (Fin.last n) full hh hp)⟩

theorem soft_of_softComparison (h :
    ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
      (L : D.Schedules hx), 3 ≤ n+1 → IsMetric c → lpCost c x = 1 →
      (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
      ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.SoftStrategy → a.softComparison) : PathSoftComparison := by
  intro n c x d hx L hn hc unit full T hT W
  obtain ⟨P,hP,a,t,hh⟩ := softStrategy L hn hc full W
  exact ⟨P,a,t,hh,h L hn hc unit full T hT W P hP a t hh⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.pathEstimates_of_softComparison
#print axioms Reservations.Manuscript.soft_of_softComparison

#print axioms Reservations.Grid.PriceFamily.Played.Tracking.softComparison_of_blockwise
