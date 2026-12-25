import Reservations.PathUnpaid

/-!
# Proposition 6.1, remaining scalar comparison for a physical strategy

This route needs a single signed comparison. The play and strategy
exist without that inequality. Under the pointwise version of the
comparison all unblocked terms of sufficiently low conflict and all
local costs certified by the contact profiles disappear.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  {a : Played P W} (t : a.Tracking)

theorem invoice_of_local (full : ∀ R, (L.localPlan R).Full) (h : t.Strategy)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).difficult (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).needed (a.dirs R) (a.pairs.earlier R) J +
        (P.search R).allowance (a.dirs R) (a.pairs.earlier R) J ≤
        (P.search R).improved (a.dirs R) (a.pairs.earlier R) J)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic →
      (P.search R).pendingLocal J →
      (P.search R).remainingPrice (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    t.invoice := by
  have hg : a.newNeed ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => ?_)
    rw [PriceRun.extraNeeded]
    split
    · exact sub_nonpos.mpr (gain R J hj ‹_›)
    exact le_rfl
  have hp : a.unpaid ≤ 0 := sum_nonpos fun R _ =>
    mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => price R J (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  have ha : 0 ≤ L.articulationDraw := sum_nonneg fun R _ =>
    mul_nonneg (d.positive R.level).le (sum_nonneg fun U hu => (L.localPlan R).drawVa_nn hx hu)
  exact t.invoice_of_gaps full h (le_trans (add_nonpos hg
    (mul_nonpos_of_nonneg_of_nonpos v_pos.le hp)) (add_nonneg
      (add_nonneg (add_nonneg (mul_nonneg zeta_nn a.edit_nn) P.chord_nn)
        (mul_nonneg hα P.middle_nn)) (mul_nonneg v_pos.le
          (add_nonneg ha L.smallSupport_nn))))

theorem invoice_payment (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (r : Fin n)
    (h : t.Strategy) (pay : t.invoice) (C : ChildTrees d)
    (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u :=
  t.priced_payment hc r hn unit ht full h.toPrepared (t.priced_of_invoice hc r full h pay) C sub

end Reservations.Grid.PriceFamily.Played.Tracking

namespace Reservations.Manuscript
open TSPGap Finset Classical RecursiveTSP Bands Grid Grid.PriceFamily
open Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def PathInvoice : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 3 ≤ n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T,
      ∃ P : PriceFamily L (L.quoted (paperChords L)),
      ∃ (a : Played P W) (t : a.Tracking), t.Strategy ∧ t.invoice

theorem pathEstimates_of_invoice (h : PathInvoice) : PathEstimates := by
  intro n c x d hx L hn hc unit K ht full T hT W
  obtain ⟨P,a,t,hh,hp⟩ := h L hn hc unit full T hT W
  exact ⟨P.bases,t.invoice_payment hn hc unit ht full (Fin.last n) hh hp⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.pathEstimates_of_invoice
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.invoice_of_local
