import CloudJointMateInitial
import CloudJointPolicyOffers
import CloudWallMate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Trial list for the simultaneous mate comparison. Every real threshold
is represented by a rational trial with precisely the same active edges. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false


def tour (step : Pulse) (p : Offer) (r : ℚ) :=
  Reservations.Price.run (p.1,output step (p.2,r))

def candidates (step : Pulse) (p : Offer) :=
  (Due.shifts p.2).map (tour step p)

noncomputable section
open scoped Classical
open Manuscript.Sparse.Shore

variable {n : ℕ} {q : Reservations.Prices (n+1)} {x : Vec (n+1)}
  {d : Bands (realCost q) x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {a : OldRows.Program} {step : Pulse} {h : ℝ}

attribute [local irreducible] Due.entries Due.agenda Due.edits Due.purchases
  Due.shifts basis play finish Assembly.Discount.levels Assembly.Discount.activeSpokes
  Reservations.Price.run

theorem emits (sound : Sound step) (ok : OldRows.Good W a)
    (hc : IsMetric (realCost q)) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204) :
    Emits W hc rx full hT hh (candidates step (input q,a)) := by
  obtain ⟨r,hr,sim⟩ := Due.shifts_spec ok rx hh
  let b : Due.Trial := (a,r)
  let J := Assembly.Discount.levels L rx
  let A := board L rx full
  have stock := Due.entries_spec (b:=b) ok hc full hh sim
  have listed : Listed J A hh (purchasesAt b) := by
    have count : b.1.1.1.1 = n+1 := ok.count
    rw [purchasesAt,count]
    exact stock.listed
  obtain ⟨Z,v,paid,ed⟩ := stock.edits_spec (b:=b) ok sim hc hT
  have ready := Refund.ready_spec (b:=b) ok hc full hh sim listed
  have init := core_spec (b:=b) stock ok ready v ed
  have done := play_spec (b:=b) sound stock ok sim listed v init
  refine ⟨Z,v,cart J A hh W,(output step b).1,(output step b).2,paid,done,?_⟩
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.emits
