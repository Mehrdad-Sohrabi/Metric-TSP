import CloudJointPolicyOffers
import CloudWallSelectors
import CloudWallSelectorTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The physical connector procedure on an unfiltered table

The input supplies a rational matrix and the original site records.
The procedure computes the three filters, separates the spine sites
into two classes, and prices a tour for each of the four lists. -/
namespace Reservations.Paper.Cable
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1340000
set_option maxRecDepth 11500

def groups (a : OldRows.Program) : Groups :=
  (Due.markerIds a,Due.bridgeIds a,Due.spineIds a)

def connectors (x : Offer) : List (List ℕ) := offers (x,groups x.2)

section
attribute [local irreducible] encList encPair encRat encNat encBits encUnary offers

theorem connectors_poly :
    ComputableInPolyTime connectors offerCode (encList natEncoding) := by
  have g := Due.markerIds_poly.prod (Due.bridgeIds_poly.prod Due.spineIds_poly)
  exact offers_poly.comp ((id' (encIn:=offerCode)).prod
    (g.comp (snd matrixEncoding OldRows.programCode)))

end

noncomputable section
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff
open Manuscript.Sparse Manuscript.Sparse.Shore
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {pay : Fin L.m → ℝ} {q : Reservations.Prices (n+1)} {a : OldRows.Program}
  (ok : OldRows.Good W a) (own : Flex.Measure.FirstOwner L)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
  (hn : 2 ≤ n) (unit : lpCost c x = 1) (hq : Reservations.Metric q)
  (eq : realCost q = c) (P : Reservations.Manuscript.Sparse.Prices W pay)
include ok own hc hT full hn unit hq eq P

theorem connectors_spec :
    QuotedBy q (connectors (input q,a)) (markerCost W pay) ∧
    QuotedBy q (connectors (input q,a)) (bridgeCost W pay) ∧
    QuotedBy q (connectors (input q,a)) (spineCost W pay) := by
  have h : GroupsAt W (groups a) :=
    ⟨Due.markerIds_spec ok own hc hT full,Due.bridgeIds_spec ok own hc hT full,
      Due.spineIds_spec ok own hc hT full⟩
  exact quoted_by ok h hc hT full hn unit hq eq P

theorem connectors_cost {y : ℝ}
    (floor : ∀ l ∈ connectors (input q,a), ∀ ht : MetricTSP.IsTour (n+1) l, y ≤ cycleCost q ht) :
    y ≤ markerCost W pay ∧ y ≤ bridgeCost W pay ∧ y ≤ spineCost W pay := by
  obtain ⟨m,g,s⟩ := connectors_spec ok own hc hT full hn unit hq eq P
  exact ⟨m.bound floor,g.bound floor,s.bound floor⟩

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.connectors_poly
#print axioms Reservations.Paper.Cable.connectors_spec
#print axioms Reservations.Paper.Cable.connectors_cost
