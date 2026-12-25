import Reservations.PathTwoTerminal
import Reservations.PathParallelRun
import Reservations.PathJointPremium

/-!
# Proposition 6.1, passing the real premium difference to the tour

The premiums saved by the groups are available in the same units as
the score. Changing this one field of the tour terms charges the
difference exactly once.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  (a : Played P W) (hc : IsMetric c) (r : Fin n)

def premiums := P.XP a.dirs a.pairs.earlier

def enhancedTerms (m : ℝ) (u : TourTerms) : TourTerms :=
  let b := a.plan.terms (a.terms (a.ledger m) u)
  {b with score := b.score + a.premiums}

include hc in
theorem premium_tour (hn : 3 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (m : ℝ) (u : TourTerms) :
    TourAt c (upper L K W (a.netLedger m) (a.enhancedTerms m u)) := by
  obtain ⟨v,w,hw,hcost⟩ := a.tour hn hc (a.ledger m) u
  refine ⟨v,w,hw,hcost.trans ?_⟩
  have h := P.joint_premium a.dirs a.pairs hc unit ht full a.funded W a.bound
    (a.ledger m) (a.earned (a.ledger m) u)
  change _ + a.premiums ≤ upper L K W (a.netLedger m)
    (a.plan.terms (a.terms (a.ledger m) u)) at h
  simp only [Paths.Global.upper,enhancedTerms] at h ⊢
  linarith only [h]

namespace Tracking
variable {a} (t : a.Tracking)

def priced : Prop := t.signedGap + (Column.v:ℝ)*a.afterLocal ≤
    ζ*a.editCost + P.chordSaving + α*P.middleTotal + (Column.v:ℝ)*freeLocal hc L r + a.premiums

theorem priced_payment (hn : 3 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)
    (full : ∀ R, (L.localPlan R).Full) (h : t.Prepared) (hp : t.priced hc r)
    (C : ChildTrees d) (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :
    ∃ g u, PaperComparisons hc (P.markedLinks hc ht sub) W r g u := by
  let m := a.transferLocal hc r
  refine ⟨a.netLedger m,a.enhancedTerms m t.booked,
    a.net_tree C sub hc ht _,⟨rfl,?_,t.claim hc h.rank h.unmarked,
      a.premium_tour hc hn unit ht full m t.booked⟩,?_,a.edit_cap⟩
  · change ζ*(a.plan.bill.unblocked - a.plan.bill.dPlus - a.editCost) +
      (Column.B:ℝ)*t.bypass ≤ a.score (a.ledger m) t.token + a.premiums +
        (P.chordSaving + P.previous a.dirs a.pairs.earlier) +
        (Column.v:ℝ)*Paths.Global.middle (P.markedLinks hc ht sub)
    rw [t.net_score m]
    unfold priced signedGap at hp
    dsimp only [m,transferLocal]
    linarith only [hp,P.middle_paid hc ht sub]
  · change P.bases.rankCharge + (1+Paths.Global.T)*a.plan.bill.beyond +
      a.transferLocal hc r + (Column.R:ℝ)*L.markSum + cs*P.selected ≤
      (Column.R:ℝ)*L.termRank + qE*L.QC + L.articulationDraw + L.extra +
      a.treeSurplus + 0 + L.childE + wi*(L.HO + 2*rootCharge hc d r)
    rw [add_zero]
    exact a.local_net hc r full h.saturated

end Tracking
end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.priced_payment
