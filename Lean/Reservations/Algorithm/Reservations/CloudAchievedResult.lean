import Reservations.CloudAchievedDirect
import Reservations.CloudAchievedLimit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! It suffices to bound the actual returned cost for rational test
points only. The selected candidate may change at every test point. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 4300000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {T K : Finset (Label (n+1))} (hc : IsMetric c)
  (ht : IsKruskal (-c) K) (W : Realized L T) (C : ChildTrees D)


theorem printed_cost {scale y : ℝ} (positive : 0 < scale) (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (rx : RationalData x)
    {Z : SiteRequests L} (H : Z.Selection) (E : H.plan.Placed C)
    (tab : Retention.Table) (mid : Finset (Fin (C.fullPrescription K).count))
    {X : Finset C.Edge} {surplus reference rebate ε δ : ℝ}
    (disjoint : Disjoint X E.credited) (edges : ∀ a ∈ E.credited, CreditEdge C L a)
    (valid : ∀ a ∈ X, CreditEdge C L a) (extra : surplus ≤ chargedAmount C L X)
    (cap : let links := ((C.fullPrescription K).withMid mid).links L hc ht
      links.path - pathAt hc links W L.sideCredit uniform ≤
        -((R:ℝ)*L.art) - atSites L (Paths.Global.improvement L))
    (tol : ε + δ ≤ (Column.precision:ℝ))
    (sep : MiddleSeparates C L (K:=K) mid)
    (head : headAt hc L tab (L.mixedScore (HeadT1.bestSplit L)) uniform ≤
      reference - rebate + (extCost:ℝ)*ε)
    (bill : let m := metricData hn hc hx unit ht
       (∑ i, Discount.rest rx W (physicalPrice H E) i) + (reference + pathDebit hc ht W C uniform)
         - surplus - (extCost:ℝ)*δ - rebate -
         (Reservations.Directed.childRoom hc L + exteriorCredit L uniform) +
         Discount.Cutoff.earnings rx W ≤
           sharedAllowance W hc (m.H D.u) (m.D D.u) uniform +
           shiftRoom (m.H D.u) (m.D D.u) (m.residual D.u))
    (covers : let links := ((C.fullPrescription K).withMid mid).links L hc ht
      ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
        y ≤ (Retention.term (Retention.net links.ledger.F
          (mergeGap c x K D.u) links.ledger.fix tab.value) z + (debit:ℝ)) * scale) :
    y < uniform * scale := by
  obtain ⟨R⟩ := paid_rows (scale:=scale) (offer:=fun b => y ≤ b) hc ht W C hn unit rx H E tab mid
    disjoint edges valid extra cap tol sep head bill
    (tab.closed_offer (offer:=fun b => y ≤ b) isClosed_Ici covers)
  exact R.paid positive (fun _ h => h)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.printed_cost
