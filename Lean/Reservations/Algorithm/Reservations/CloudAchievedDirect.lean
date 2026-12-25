import Reservations.CloudAchievedContact
import Reservations.CloudSupportAchieved
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single retention plan is enough once direct payment has been
established for this plan. Neither the list of covered intervals nor the
charge requires a second comparison with a rounded tariff. -/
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


theorem paid_rows {scale : ℝ} {offer : ℝ → Prop} (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (rx : RationalData x)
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
      ∀ l ∈ tab.starts, offer (tab.rightPrice links.ledger.F
        (mergeGap c x K D.u) links.ledger.fix l * scale)) :
    Nonempty (FiniteRows scale hn hc unit ht W offer) := by
  obtain ⟨good,price⟩ := joint_price_at_target hc ht W C hn unit rx H E tab mid
    disjoint edges valid extra cap head (credit_at_target L tol) (by
      dsimp only at bill ⊢
      linarith only [bill])
  exact ⟨⟨C,tab,fun _ _ => 0,X ∪ E.credited,good,mid,sep,price,covers⟩⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.paid_rows
