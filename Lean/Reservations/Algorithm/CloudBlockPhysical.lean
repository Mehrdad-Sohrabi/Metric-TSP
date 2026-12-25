import CloudBlockReady
import CloudKeepBatchPlan
import CloudWallDirections
import CloudSupportFloor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # One common computed tree for the path, contacts and signed purchases

This record keeps the selected site assignments, their printed child tree,
and the price inequality obtained from the actual path tour together.
The equality of executions later transports all fields simultaneously.
-/
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Assembly.Cheap SmallCut Flex Flex.Measure Attach Reservations.Paper.Basis
open Purchase Purchase.Offer HeadSite Review
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
set_option quotPrecheck false
noncomputable section
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
    {L : d.Schedules (Near.feasible_gap hx)} {K T : Labels (n+1)}
    {b : ShiftMachine.Bundle} {base : Retail.Supplier}

local notation "x₀" => edgeVec (n+1) xs
local notation "data₀" => ((((input c,s),xs),n),b.1)

structure Paid (hc : Metric c) (W : Realized L T) (rx : RationalData (edgeVec (n+1) xs))
    (ht : IsKruskal (-(realCost c)) K) (out : Flex.Sides × Flex.Cells) where
  p : Fin L.m → ℝ
  q : Fin L.m → Piece (n+1) → ℝ
  t : Fin L.m → ℝ
  l : Fin L.m → ℝ
  w : Fin L.m → ℝ
  far : Fin L.m → ℝ
  medium : MediumDirections L p
  pool : ∀ i, isMedium L i → (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i)
  low : LowDirections L rx q
  high : HighDirections L t
  count : CountDirections L rx l
  witness : WitnessDirections L w
  second : SecondaryPaid L rx w
  distant : FarDirections L far
  net : ∀ i, siteCharge L L.sideCredit i + memberBill L i -
        Paths.Global.improvement L i ≤ countedSiteCost L rx p q t l i
  lists : ListsPool (fundedRequests L p q t l w) out.2
  H : (fundedRequests L p q t l w).Selection
  C : ChildTrees d
  tree : ReadsTree C out.1
  extra : H.LowAdditional C ((Cheap.plan L rx).far far) (Cheap.plan L rx).inc
    ((Cheap.plan L rx).en rx) ((Cheap.plan L rx).pair rx)
  found : pairFound L C ((Cheap.plan L rx).en rx) ((Cheap.plan L rx).pair rx)
  reverse : ReverseCover L C
  E : H.plan.Placed C
  edges : ∀ e ∈ E.credited, CreditEdge C L e
  X : Finset C.Edge
  disjoint : Disjoint X E.credited
  valid : ∀ e ∈ X, CreditEdge C L e
  charged : (∑ i, Cheap.take L i) ≤ chargedAmount C L X
  mid : Finset (Fin (C.fullPrescription K).count)
  sep : MiddleSeparates C L (K:=K) mid
  cap : let links := ((C.fullPrescription K).withMid mid).links L (metric_gap hc) ht
        links.path - pathAt (metric_gap hc) links W L.sideCredit uniform ≤
          -((Column.R:ℝ)*L.art) - atSites L (Paths.Global.improvement L)

variable {old : Prices (n+1)} (hc : Metric c) (v : Built d hx b)
    (rx : RationalData (edgeVec (n+1) xs))
local notation "result₀" => constructForest (input old,xs)
attribute [local irreducible] wirePlan pathOnly batch constructForest

theorem pay_at (hn : 3 ≤ n+1) (hs : (s:ℝ) = d.u)
    (norm : (result₀).1.2.2.1 = input c)
    (shift : (result₀).1.2.2.2.2 = s)
    (history : (result₀).2.1 = b.1)
    (full : ∀ R, (v.P.localPlan R).Full)
    (owner : FirstOwner v.P) (source : FirstSource v.P)
    (ht : IsKruskal (-(realCost c)) K)
    (unit : TSPGap.lpCost (realCost c) x₀ = 1)
    (tight : 1-(Column.margin:ℝ) < ∑ e ∈ K, realCost c e)
    (good : Retail.Ready base v.P) (stable : Retail.Stable base) (order : Retail.Ordered v.P)
    (floor : ∀ t ∈ pathOnly (Retail.reduced base) (batch (input old,xs)),
      ∀ h : MetricTSP.IsTour (n+1) t, uniform ≤ cycleCost c h) :
    Nonempty (Paid (hx:=hx) hc v.Q rx ht (wirePlan data₀)) := by
  obtain ⟨p,hm,hpool,q,hq,t,htop,l,hl,w,hw,ws,a,hfar,net,
    F,opt,lists,H,C,tree,extra,found,rev,sub,E,edges,_,_,X,disj,valid,charged⟩ :=
    wirePlan_funded hc hx v rx hs owner source full
  obtain ⟨mid,sep,cap⟩ := pathOnly_spec (Retail.reduced base) hc hx v hn hs norm shift
    history full opt tree sub ht unit tight (good.bids stable order) floor
  exact ⟨p,q,t,l,w,a,hm,hpool,hq,htop,hl,hw,ws,hfar,net,lists,H,C,tree,extra,found,rev,E,
    edges,X,disj,valid,charged,mid,sep,cap⟩

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.pay_at
