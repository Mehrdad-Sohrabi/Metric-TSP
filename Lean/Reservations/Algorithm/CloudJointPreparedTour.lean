import CloudJointBatchAnswer
import CloudJointInputSpec
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Tours from member lists and eligible final contacts -/
namespace Reservations.Paper.Cable.Pins
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 990000
set_option maxRecDepth 9300

abbrev Job := MatrixInput × Bundle
abbrev jobCode := encPair matrixEncoding bundleCode

def bridge (z : Job) := Receipt.bridge (z.1,board z.2,stock z.2)
def spine (z : Job) := Receipt.fromRoster (z.1,roster z.2,stock z.2)

section
attribute [local irreducible] encPair encList encNat encUnary encRat board stock roster
theorem bridge_poly : ComputableInPolyTime bridge jobCode natEncoding := by
  have q := fst matrixEncoding bundleCode
  have b := snd matrixEncoding bundleCode
  exact Receipt.bridge_poly.comp (q.prod ((board_poly.comp b).prod (stock_poly.comp b)))

theorem spine_poly : ComputableInPolyTime spine jobCode natEncoding := by
  have q := fst matrixEncoding bundleCode
  have b := snd matrixEncoding bundleCode
  exact Receipt.fromRoster_poly.comp (q.prod ((roster_poly.comp b).prod (stock_poly.comp b)))
end
end Reservations.Paper.Cable.Pins

noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.Quoted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle Paper.Cable
set_option maxHeartbeats 1500000
set_option maxRecDepth 10600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}
  (H : Quoted W pay S) (full : ∀ R, (L.localPlan R).Full)
  (hT : Bands.Greedy L.priorityKey T) {code : ℤ ↪ ℕ}
  {q : Reservations.Prices (n+1)} (hc : IsMetric c) (hn : 2 ≤ n)
  (unit : lpCost c x = 1) (hq : Reservations.Metric q) (eq : realCost q = c)
  {b : Pins.Bundle} {p : Fin H.batch.sites.card → Pins.Occupied}

include full hT hc hn unit hq eq

theorem bridge_prepared (miss : ∀ i ∈ S, ¬Stayed L i)
    (ok : Pins.Data H.batch code 0.07204 (univ.filter (bridge_side L)) b p) :
    ∃ ht : MetricTSP.IsTour (n+1) (Pins.bridge (input q,b)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) :=
  H.bridge_tour full hT hc hn unit hq eq (ok.goods full) miss
    (ok.bridge full (H.bridges full hT miss) rfl)

theorem spine_prepared (cuts : PathCuts L T S) (F : Finset (Fin L.m))
    (own : ∀ i ∈ S, PrimaryOwn L F i) (stay : ∀ i ∈ S, Stayed L i)
    (ok : Pins.Data H.batch code 0.025 F b p) (tree : Records T b.2.1) :
    ∃ ht : MetricTSP.IsTour (n+1) (Pins.spine (input q,b)),
      cycleCost q ht ≤ Batch.Network.priceCap W (∑ i ∈ S, pay i) :=
  H.roster_tour full hT hc hn unit hq eq (ok.goods full) cuts F own stay
    (b:=Pins.roster b) (code:=code)
    ⟨ok.base,ok.items,_,ok.stations full tree,ok.stationLabels full⟩
end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Paper.Cable.Pins.bridge_poly
#print axioms Reservations.Paper.Cable.Pins.spine_poly
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.bridge_prepared
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.spine_prepared
