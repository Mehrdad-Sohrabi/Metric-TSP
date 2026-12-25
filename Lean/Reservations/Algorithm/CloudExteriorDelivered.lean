import CloudExteriorRankPrice
import CloudExteriorDriver
import CloudExteriorDeliveryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Actual single-exit tour candidates. The comparison theorem returns
the exterior payment or one of the explicitly computed city lists. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Exposure Paper.Flex Paper.SmallCut Paper.Cable Bands.Schedules
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
set_option maxHeartbeats 1670000
set_option maxRecDepth 9100

def singleTours (counter : Counter) (p : MatrixInput × Raw) : List (List ℕ) :=
  (demands counter (ready p.2) (singleFrom counter p.2)).map
    (fun J => Reservations.Price.run (p.1,J))

attribute [local irreducible] demands ready singleFrom encList encPair encRat encNat encUnary encBits
variable {counter : Counter}

theorem singleTours_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (singleTours counter) (encPair matrixEncoding rawCode)
      (encList natEncoding) := by
  have g := (demands_time time).comp ((ready_time.prod (singleFrom_time time)).comp
    (snd matrixEncoding rawCode))
  exact mapWith Reservations.Price.run_poly (fst matrixEncoding rawCode) g

variable {n : ℕ} {d : Reservations.Prices (n+1)} {xs costs : List ℚ} {c : Vec (n+1)}
    {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
    {F : Bands c (edgeVec (n+1) xs)} {H : F.Schedules hx}
    {B : List Cluster} {K : Cells}

theorem pays_ranked (hn : 2 ≤ n) (hd : Metric d) (x : Vec (n+1)) (feasible : x ∈ subtourLP (n+1)) :
    Pays d x (fun j => Reservations.Price.run (input d,j)) := by
  intro G D p U es rows hG instr h
  have diag : ∀ i ∈ D, ¬ (p i).IsDiag := fun i hi =>
    (mem_internalEdges.mp (mem_inter.mp (h.links i hi)).2).1
  obtain ⟨t,le⟩ := ranked_price (by omega) hd feasible hG instr h.loopless diag h.ranked
  refine ⟨t,le.trans_eq (congrArg (fun z =>
    RecursiveTSP.Pricing.cost (realCost d) (G + RecursiveTSP.Pricing.copies D p) +
      lpCost (realCost d) x / 2 - z) (sum_congr rfl ?_))⟩
  exact fun i hi => by rw [outer_weight x (show U i ⊆ i from h.hierarchy.child _ hi)]

attribute [local irreducible] Reservations.Price.run
theorem singleTours_result (spec : Counts counter) (hn : 2 ≤ n)
    (hd : Metric d) (cost : edgeVec (n+1) costs = c) (same : c = realCost d)
    (hc : IsMetric c) (unit : lpCost c (edgeVec (n+1) xs) = 1)
    (hb : Clusters F B) (hr : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ H.removals)
    {z : ℝ} (paid : H.Priced z) :
    z + (Column.precision:ℝ)/2 ≤ 3/2-uniform+Column.precision+
      (Collection.extMultiplier:ℝ)*Grid.missingMass c (edgeVec (n+1) xs) F.u ∨
    ∃ tour ∈ singleTours counter (input d,((n,xs),costs,K,B)),
      ∃ ht : MetricTSP.IsTour (n+1) tour, cycleCost d ht < uniform := by
  subst c
  obtain ⟨⟨T,i,j⟩,eq,h|⟨cheap,_⟩⟩ := singleFrom_result spec hn rfl hc unit hb hr paid
  · exact .inl h
  right
  obtain ⟨demand,mem,t,le⟩ := demands_result (pay:=fun j => Reservations.Price.run (input d,j)) (T:=T) (i:=i) (j:=j)
    spec hn (pays_ranked hn hd _ hx) same (prepared hb hr)
  refine ⟨_,?_,t,le.trans_lt cheap⟩
  unfold singleTours
  dsimp only
  rw [eq,ready]
  exact List.mem_map.mpr ⟨demand,mem,rfl⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.singleTours_time
#print axioms Reservations.Exterior.Code.singleTours_result
