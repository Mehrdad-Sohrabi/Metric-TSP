import CloudExteriorDelivered
import CloudExteriorCounter
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A single sampled outcome paying the measured ledger

The LP fit and the physical repair receive identical response bits.
If every valid emitted tour has price at least the target, so does
the exposed single-exit expression. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Exposure Paper.Flex Paper.SmallCut Paper.Cable Bands.Schedules
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 10400

variable {n : ℕ} {d : Reservations.Prices (n+1)} {xs costs : List ℚ} {c : Vec (n+1)}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {F : Bands c (edgeVec (n+1) xs)} {H : F.Schedules hx}
    {B : List Cluster} {K : Cells} {counter : Counter}

attribute [local irreducible] Reservations.Price.run matrix

theorem selected_single (spec : Counts counter) (hn : 2 ≤ n)
    (hd : Metric d) (cost : edgeVec (n+1) costs = c) (same : c = realCost d)
    (unit : lpCost c (edgeVec (n+1) xs) = 1)
    (hb : Clusters F B) (hr : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ H.removals)
    (floor : ∀ t ∈ singleTours counter (input d,((n,xs),costs,K,B)),
      ∀ ht : MetricTSP.IsTour (n+1) t, uniform ≤ cycleCost d ht) :
    ∃ T i j, H.singleExit T i j ≤ splitMean hx (fitted hn (search counter n xs)) H.singleExit ∧
      uniform ≤ H.singleExit T i j := by
  subst c
  obtain ⟨⟨T,i,j⟩,eq,_,win⟩ := selected (data:=Prod.fst) hn hx rfl H.singleExit
    (measured_single spec hn unit (prepared hb hr))
  obtain ⟨demand,mem,t,le⟩ := demands_result
    (pay:=fun j => Reservations.Price.run (input d,j)) (T:=T) (i:=i) (j:=j)
    spec hn (pays_ranked hn hd _ hx) same (prepared hb hr)
  refine ⟨T,i,j,win,(floor _ ?_ t).trans le⟩
  change singleFrom counter ((n,xs),costs,K,B) = _ at eq
  unfold singleTours
  dsimp only
  rw [eq,ready]
  exact List.mem_map.mpr ⟨demand,mem,rfl⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.selected_single
