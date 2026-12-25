import Reservations.PathNetCharge
import Reservations.PathEnhancedRun
import Reservations.PathEstimates

/-!
# Proposition 6.1 with actual covering losses and simultaneous replies

Charge the whole difference between the covering-tree allowance and
the cost of the optimized locked bases. On the tour side an above-floor
reply remains available in the triangle comparison.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  (a : Played P W) (hc : IsMetric c) (r : Fin n)

def freeLocal (hc : IsMetric c) (L : d.Schedules hx) (r : Fin n) :=
  L.articulationDraw + L.childE + wi*(L.HO + 2*rootCharge hc d r)

def transferLocal := freeLocal hc L r - a.afterLocal

def netLedger (m : ℝ) : Ledger :=
  {a.plan.ledger (P.affected (a.ledger m)) with XF := a.treeSurplus}

theorem local_net (full : ∀ R, (L.localPlan R).Full) (hs : ∀ R, (a.dirs R).Saturated) :
    P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      a.transferLocal hc r + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
    (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      a.treeSurplus + L.childE + wi*(L.HO + 2*rootCharge hc d r) := by
  unfold transferLocal freeLocal
  linarith only [a.subtotal (ordinary L) full,a.active_subtotal (ordinary L) full,
    a.complex_only full hs,a.complex_net full]

namespace Tracking
variable {a} (t : a.Tracking)

def signedGap := ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus) + (Column.B:ℝ)*t.bypass -
    ((∑ R, t.net R) + P.previous a.dirs a.pairs.earlier)

theorem signedGap_le (h : t.Strong) (full : ∀ R, (L.localPlan R).Full) :
    t.signedGap ≤ a.newNeed := by
  unfold signedGap
  linarith only [t.better_gain h full]

def settled : Prop := t.signedGap + (Column.v:ℝ)*a.afterLocal ≤
    ζ*a.editCost + P.chordSaving + α*P.middleTotal + (Column.v:ℝ)*freeLocal hc L r

theorem settled_of_new (h : t.Strong) (full : ∀ R, (L.localPlan R).Full)
    (hp : a.newNeed + (Column.v:ℝ)*a.afterLocal ≤
      ζ*a.editCost + P.chordSaving + α*P.middleTotal + (Column.v:ℝ)*freeLocal hc L r) :
    t.settled hc r :=
  (add_le_add (t.signedGap_le h full) le_rfl).trans hp

theorem signed_payment (hn : 3 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.Prepared) (hp : t.settled hc r)
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u := by
  let m := a.transferLocal hc r
  refine ⟨a.netLedger m,a.plan.terms (a.terms (a.ledger m) t.booked),
    a.net_tree C sub hc ht _,⟨rfl,?_,t.claim hc h.rank h.unmarked,?_⟩,?_,a.edit_cap⟩
  · change ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus - a.editCost) +
      (Column.B:ℝ)*t.bypass ≤ a.score (a.ledger m) t.token +
        (P.chordSaving + P.previous a.dirs a.pairs.earlier) +
        (Column.v:ℝ)*Paths.Global.middle (P.markedLinks hc ht sub)
    rw [t.net_score m]
    unfold settled signedGap at hp
    dsimp only [m,transferLocal]
    linarith only [hp,P.middle_paid hc ht sub]
  · obtain ⟨v,w,hw,hcost⟩ := a.tour hn hc (a.ledger m) t.booked
    exact ⟨v,w,hw,hcost.trans (P.joint_upper a.dirs a.pairs hc unit ht full a.funded W
      a.bound (a.ledger m) (a.earned (a.ledger m) t.booked))⟩
  · change P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      a.transferLocal hc r + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      a.treeSurplus + 0 + L.childE + wi*(L.HO + 2*rootCharge hc d r)
    rw [add_zero]
    exact a.local_net hc r full h.saturated

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.signed_payment
