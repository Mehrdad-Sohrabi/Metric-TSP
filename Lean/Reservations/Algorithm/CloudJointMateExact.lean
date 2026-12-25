import CloudJointMateBranchTime
import CloudWallAdvance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The concrete spoke program, on the shared physical offer. -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Manuscript.Sparse.Shore
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000

def branch : Offer → List (List ℕ) := Post.candidates Due.pulse

theorem sound : Post.Sound Due.pulse := by
  intro n c x d hx L T W h J A hh Y b E hc hT Z u ord slab
    stock ok sim listed v R i p assigned static validRows order cur
  exact stock.advances (b:=b) ok sim listed v i assigned static validRows order cur

theorem branch_spec {n : ℕ} {q : Reservations.Prices (n+1)} {x : Vec (n+1)}
    {d : Bands (realCost q) x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T : Finset (Label (n+1))} {W : Realized L T}
    {a : OldRows.Program} (ok : OldRows.Good W a)
    (hc : IsMetric (realCost q)) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :
    Emits W hc rx full hT hh (branch (input q,a)) :=
  Post.emits sound ok hc rx full hT hh

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.branch_spec
