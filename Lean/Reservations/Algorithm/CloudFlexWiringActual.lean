import CloudFlexWiringQuota
import CloudFlexWiringInputs
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paid attachment records with the actual credit and quota identities

This comparison uses one tree family for the input to the retention
program, the prescribed block edges, the exposure witnesses, and the
physical outgoing capacities.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Flex
set_option maxHeartbeats 2800000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem attachments_actual (H : (𝒵).Selection) (hh : H.CompatibleFar a)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    {A : ExtraAttachments L} (hA : A.Valid H) (F : Grid.Blocks L)
    (W : Destinations A a)
    {I : List D.Region} {V : D.Region → RegionData}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hv : ∀ R, RegionLog (W.plan hh hA) F R (V R)) :
    ∃ (C : ChildTrees D), ReadsTree C (linksFrom (n+1) (I.map V)) ∧
      H.LowAdditional C (A.far a) A.inc (A.en rx) (A.pair rx) ∧
      pairFound L C (A.en rx) (A.pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j) := by
  obtain ⟨C,hs,hr,hc,hm,⟨G⟩⟩ := linksFrom_spec hi hall hv
  let E := Destinations.primary G
  exact ⟨C,hs,Destinations.allowance rx G,hA.covered hh hl hw hm,hr,hc,E,
    E.credited_valid,H.fixed_eq E,H.actual_portion E⟩

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.attachments_actual
