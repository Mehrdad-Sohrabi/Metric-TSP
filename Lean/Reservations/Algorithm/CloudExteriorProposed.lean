import CloudExteriorRankPrice
import CloudExteriorMixed
import CloudExteriorIssueTime
import CloudWallOutcome
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The three groups are passed to the actual parity machine. A
successful proposal comparison therefore supplies a list of cities,
including its tour certificate and the strict uniform-cost bound. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure Paper.Proposals Proposals Paper.Cable
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
set_option maxHeartbeats 1460000
set_option maxRecDepth 8200

def proposalTours (counter : Counter) (p : MatrixInput × Ticket) : List (List ℕ) :=
  let z := p.2
  let X := jobs z.1.1 z.1.2 z.2.2 (proposals counter z)
  X.map (fun J => Reservations.Price.run (p.1,J))

attribute [local irreducible] jobs proposals encList encPair encRat encNat encUnary encBits
variable {counter : Counter}

theorem proposalTours_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (proposalTours counter) (encPair matrixEncoding ticketEnc)
      (encList natEncoding) := by
  have z := snd matrixEncoding ticketEnc
  have g := jobs_time z.fst'.fst' z.fst'.snd' z.snd'.snd' ((proposals_time time).comp z)
  exact mapWith Reservations.Price.run_poly (fst matrixEncoding ticketEnc) g

variable {n : ℕ} {d : Reservations.Prices (n+1)} {xs costs : List ℚ}
    {H : Bands (realCost d) (edgeVec (n+1) xs)} {B : Listing H} {Z : List Scored}

theorem proposalTours_result (spec : Counts counter) (hn : 2 ≤ n)
    (hd : Metric d) (costs_eq : edgeVec (n+1) costs = realCost d)
    (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (unit : lpCost (realCost d) (edgeVec (n+1) xs) = 1)
    (plan : Planned B) (rep : OnListing B Z)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ) :
    (∑ R ∈ B.regions, R.price * Proposals.expected hx μ R.P (B.inner R)
      (B.parent R) (B.first R) (B.second R)) ≤ 3 * (3/2-uniform+(Column.precision:ℝ)) ∨
    ∃ tour ∈ proposalTours counter (input d,((n,xs),costs,Z)),
      ∃ ht : MetricTSP.IsTour (n+1) tour, cycleCost d ht < uniform := by
  have hc : IsMetric (realCost d) := by
    refine ⟨fun e => Rat.cast_nonneg.mpr (hd.nonneg e),?_⟩
    intro i j k
    unfold realCost
    exact_mod_cast hd.triangle i j k
  obtain ⟨o,eq,small|⟨cheap,_⟩⟩ :=
    proposal_result_cost spec hn costs_eq hc hx unit plan rep μ entropy
  · exact .inl small
  right
  obtain ⟨W,hw,D,A,p,f,F,list,ok,total,joint,save⟩ := affordable plan rep (decoded o)
  let L := decode n (responses o)
  have data : Ordered (F + RecursiveTSP.Pricing.copies D p) L := by
    rw [total]
    exact decoded o
  obtain ⟨ht,le⟩ := proposal_price (by omega) hd hx (Code.remaining list ok joint data) (Code.tests list ok) joint
  refine ⟨_,?_,ht,le.trans_lt (save.trans_lt cheap)⟩
  unfold proposalTours
  dsimp only
  rw [eq,jobs]
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨W,hw,rfl⟩,rfl⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.proposalTours_time
#print axioms Reservations.Exterior.Code.proposalTours_result
