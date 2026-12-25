import Reservations.PathParallelReserve
import Reservations.PathSignedPayment

/-!
# Section 6, simultaneous price runs with parallel strings

The two-terminal groups and the witness selection are made for the
same actual schedule. In particular the triangle estimate continues
to use the post-edit two-color recovery on those blocks.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  {a : Played P W} (t : a.Tracking)

structure Strategy : Prop extends t.Strong where
  parallel : ∀ R, (a.dirs R).Parallel

theorem strategy_for (P : PriceFamily L (L.quoted (paperChords L)))
    (W : Schedules.Realized L T) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) :
    ∃ a : Played P W, ∃ t : a.Tracking, t.Strategy := by
  choose A hf hs ha hp using fun R => (P.search R).reserve hx (full R)
  let w := fun R G J => R.price * (P.search R).improved (A R) G J
  obtain ⟨a,t,rfl,h,h₁⟩ := P.simultaneous W A hf w hn hc
    (fun R G _ hj => (P.search R).achieve (A R) G hx (full R) (ha R) hj)
  refine ⟨a,t,⟨⟨⟨h,?_⟩,hs,ha⟩,?_⟩,hp⟩
  · exact fun R => (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left
      ((P.search R).base_le_improved (a.dirs R) (a.pairs.earlier R) J)
      (d.positive R.level).le).trans (h₁ R)
  intro R
  rw [postGain,mul_sum]
  exact h₁ R

theorem strategy (L : d.Schedules hx) (hn : 3 ≤ n) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (W : Schedules.Realized L T) :
    ∃ P : PriceFamily L (L.quoted (paperChords L)), (∀ R, (P.search R).Bound) ∧
      ∃ (a : Played P W) (t : a.Tracking), t.Strategy := by
  obtain ⟨P,hP⟩ := exists_bound (L.quoted (paperChords L)) full
  exact ⟨P,hP,strategy_for P W hn hc full⟩

end Reservations.Grid.PriceFamily.Played.Tracking

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def PathSettlement : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T,
      ∃ P : PriceFamily L (L.quoted (paperChords L)),
      ∃ (a : Played P W) (t : a.Tracking), t.Prepared ∧ t.settled hc (Fin.last n)

theorem pathEstimates_of_settlement (h : PathSettlement) : PathEstimates := by
  intro n c x d hx L hn hc unit K ht full T hT W
  obtain ⟨P,a,t,hh,hp⟩ := h L hn hc unit full T hT W
  exact ⟨P.bases,t.signed_payment hc (Fin.last n) hn unit ht full hh hp⟩

theorem settlement_of_strategy (h :
    ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
      (L : D.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
      (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
      ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) → ∀ (a : Played P W) (t : a.Tracking),
      t.Strategy → t.settled hc (Fin.last n)) : PathSettlement := by
  intro n c x d hx L hn hc unit full T hT W
  obtain ⟨P,hP,a,t,hh⟩ := strategy L hn hc full W
  exact ⟨P,a,t,hh.toPrepared,h L hn hc unit full T hT W P hP a t hh⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.pathEstimates_of_settlement
#print axioms Reservations.Manuscript.settlement_of_strategy
