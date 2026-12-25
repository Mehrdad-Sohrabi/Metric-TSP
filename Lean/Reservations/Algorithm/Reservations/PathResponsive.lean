import Reservations.PathMixedStrategy
import Reservations.PathPendingGap
import Reservations.PathTriadExceptional

/-!
# Proposition 6.1 after simultaneous edited releases and triad payments

The path strategy here is unconditional. The outstanding numerical
comparison is a signed sum over that strategy. A stronger, blockwise
alternative requires price estimates only on narrow residual classes.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def unresolved (J : Finset (Piece n)) : Prop :=
  P.pendingLocal J ∧ (q.Triad J → P.singleException J)

def afterTriads := ∑ J ∈ q.cyclic.filter P.unresolved, P.remainingPrice A G J

theorem triad_total (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) :
    P.unpaid A G ≤ P.afterTriads A G := by
  rw [unpaid,afterTriads,sum_filter,sum_filter]
  refine sum_le_sum fun J hj => ?_
  by_cases hl : P.pendingLocal J
  · rw [ite_eq_left hl]
    by_cases h : P.unresolved J
    · rw [ite_eq_left h]
    rw [ite_eq_right h]
    obtain ⟨g,he⟩ := not_forall.mp (show ¬∀ g : q.Triad J, P.singleException J from
      fun hh => h ⟨hl,hh⟩)
    rw [remainingPrice]
    linarith only [P.triad_reduction A G hx hq hS hsat g he,
      P.xp_nn A G hx hq hf (mem_filter.mp hj).1]
  rw [ite_eq_right hl,ite_eq_right (show ¬P.unresolved J from fun h => hl h.1)]

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def afterTriads := ∑ R, R.price*(P.search R).afterTriads (a.dirs R) (a.pairs.earlier R)

def balance : Prop := a.afterEdits + (Column.v:ℝ)*a.afterTriads ≤
    P.chordSaving + α*P.middleTotal + (Column.v:ℝ)*(L.articulationDraw + L.smallSupport)

namespace Tracking
variable {a} (t : a.Tracking)

theorem invoice_of_balance (full : ∀ R, (L.localPlan R).Full)
    (h : t.Responsive) (hs : a.balance) : t.invoice := by
  have hp : a.unpaid ≤ a.afterTriads :=
    sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
      ((P.search R).triad_total (a.dirs R) (a.pairs.earlier R) hx (full R)
        (ordinary L R) (a.funded R) (h.saturated R)) (d.positive R.level).le
  unfold invoice
  unfold balance at hs
  linarith only [hs,t.afterEdits_bound h,mul_le_mul_of_nonneg_left hp v_pos.le]

theorem balance_of_blockwise (full : ∀ R, (L.localPlan R).Full)
    (h : t.Responsive)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).outstanding (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).pendingGap (a.dirs R) (a.pairs.earlier R) J ≤ 0)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).unresolved J →
      (P.search R).remainingPrice (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.balance := by
  have hg : a.afterEdits ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => le_of_not_gt fun hp => ?_)
    exact hp.not_ge (gain R J hj ((P.search R).outstanding_of_pos (a.dirs R)
      (a.pairs.earlier R) hx (full R) (h.shares R) hj hp))
  have hp : a.afterTriads ≤ 0 := sum_nonpos fun R _ =>
    mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => price R J (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  have ha : 0 ≤ L.articulationDraw := sum_nonneg fun R _ =>
    mul_nonneg (d.positive R.level).le (sum_nonneg fun U hu => (L.localPlan R).drawVa_nn hx hu)
  exact le_trans (add_nonpos hg (mul_nonpos_of_nonneg_of_nonpos v_pos.le hp))
    (add_nonneg (add_nonneg P.chord_nn (mul_nonneg hα P.middle_nn))
      (mul_nonneg v_pos.le (add_nonneg ha L.smallSupport_nn)))

end Tracking
end Grid.PriceFamily.Played
end Reservations

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def PathResponsive : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T,
      ∃ P : PriceFamily L (L.quoted (paperChords L)),
      ∃ (a : Played P W) (t : a.Tracking), t.Responsive ∧ a.balance

theorem invoice_of_responsive (h : PathResponsive) : PathInvoice := by
  intro n c x d hx L hn hc unit full T hT W
  obtain ⟨P,a,t,ht,ha⟩ := h L hn hc unit full T hT W
  exact ⟨P,a,t,ht.toStrategy,t.invoice_of_balance full ht ha⟩

theorem pathEstimates_of_responsive (h : PathResponsive) : PathEstimates :=
  pathEstimates_of_invoice (invoice_of_responsive h)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.pathEstimates_of_responsive
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.balance_of_blockwise
