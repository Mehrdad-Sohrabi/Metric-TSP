import CloudKeepCheckedWire
import CloudFlexXFar
import Reservations.CloudCyclePool
import Reservations.SiteSecondaryReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Only the funded directions, their signs and their links enter the
machine. The directional amounts occurring in the comparison can be
chosen simultaneously for this particular computed plan. -/
noncomputable section
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Assembly.Cheap SmallCut Flex Flex.Measure Attach Basis
open Purchase Purchase.Offer HeadSite
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14500
set_option quotPrecheck false

variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    (rx : RationalData (edgeVec (n+1) xs))

local notation "𝕃" => v.P
local notation "𝒜" => Cheap.plan v.P rx
local notation "data₀" => ((((input c,s),xs),n),b.1)

include hc in
theorem wirePlan_funded (hs : (s:ℝ) = d.u)
    (owner : FirstOwner v.P) (source : FirstSource v.P)
    (full : ∀ R, (v.P.localPlan R).Full) :
    let out := wirePlan (data₀)
    ∃ p : Fin v.P.m → ℝ, MediumDirections v.P p ∧
      (∀ i, isMedium v.P i →
        (v.P.localPlan (v.P.site i)).mediumPool (v.P.step i) (smallerEnd v.P i) (p i)) ∧
    ∃ q : Fin v.P.m → Piece (n+1) → ℝ, LowDirections v.P rx q ∧
    ∃ t : Fin v.P.m → ℝ, HighDirections v.P t ∧
    ∃ l : Fin v.P.m → ℝ, CountDirections v.P rx l ∧
    ∃ w : Fin v.P.m → ℝ, WitnessDirections v.P w ∧ SecondaryPaid v.P rx w ∧
    ∃ a : Fin v.P.m → ℝ, FarDirections v.P a ∧
      (∀ i, siteCharge v.P v.P.sideCredit i + memberBill v.P i -
        Paths.Global.improvement v.P i ≤ countedSiteCost v.P rx p q t l i) ∧
    let Z := fundedRequests v.P p q t l w
    ∃ F : Grid.Blocks v.P, (∀ R, Optimal (v.P.localPlan R) (F R)) ∧
    ListsPool Z out.2 ∧
    ∃ (H : Z.Selection) (C : ChildTrees d),
      ReadsTree C out.1 ∧
      H.LowAdditional C ((𝒜).far a) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx) ∧
      pairFound v.P C ((𝒜).en rx) ((𝒜).pair rx) ∧
      ReverseCover v.P C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C v.P e) ∧
      chargedAmount C v.P E.credited = atSites v.P (H.fixed E) ∧
      (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C v.P e) ∧
        (∑ i, Cheap.take v.P i) ≤ chargedAmount C v.P X := by
  obtain ⟨p,hp,hpool,_,q,hq,_,t,ht,_,l,hl,net⟩ := counted_joint_price_pool v.P rx full
  obtain ⟨w,hw,ws⟩ := secondary_ready v.P rx
  obtain ⟨a,ha⟩ := far_choice v.P full
  refine ⟨p,hp,hpool,q,hq,t,ht,l,hl,w,hw,ws,a,ha.1,net,?_⟩
  have medium : MediumChoice v.P p := ⟨hp.1,hpool⟩
  exact wirePlan_spec hc hx v hs owner source full medium hq ht hl hw ha

end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.wirePlan_funded
