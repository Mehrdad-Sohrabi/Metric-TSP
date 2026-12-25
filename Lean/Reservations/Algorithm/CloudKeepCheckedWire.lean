import CloudKeepCheckedExecute
import CloudFlexBWire
import CloudFlexBOptimizeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Building the paid tree and pool from a completed trace

The selection and forest are proof witnesses only. All entries of the
retention program are functions of the initial input and its history. -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000
set_option quotPrecheck false

def wirePlan (p : SweepRoot × Layout) : Flex.Sides × Flex.Cells :=
  Basis.wire (archive p,historyRows p.2)

def completeProgram (p : SweepRoot × Layout) (mode : Bool) : Program :=
  (p,mode,wirePlan p)

section
attribute [local irreducible] encUnary encNat encRat encPair encList archive historyRows Basis.wire

theorem wirePlan_poly :
    ComputableInPolyTime wirePlan runEnc (encPair Flex.rowsOfSides Flex.nodesCode) :=
  Basis.wire_poly.comp (archive_poly.prod (historyRows_poly.comp (snd sweepRootEnc layoutEnc)))

theorem completeProgram_poly (mode : Bool) :
    ComputableInPolyTime (fun p => completeProgram p mode) runEnc programEnc :=
  (id' (encIn:=runEnc)).prod ((const mode).prod wirePlan_poly)
end

noncomputable section
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Assembly.Cheap SmallCut Flex Flex.Measure Attach Basis
open Purchase Purchase.Offer HeadSite
open scoped Classical

variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {rx : RationalData (edgeVec (n+1) xs)}
    {p t l w a : Fin v.P.m → ℝ} {q : Fin v.P.m → Piece (n+1) → ℝ}

local notation "𝕃" => v.P
local notation "𝒵" => fundedRequests v.P p q t l w
local notation "𝒜" => Cheap.plan v.P rx
local notation "data₀" => ((((input c,s),xs),n),b.1)

include hc in
theorem wirePlan_spec (hs : (s:ℝ) = d.u)
    (owner : FirstOwner v.P) (source : FirstSource v.P)
    (full : ∀ R, (v.P.localPlan R).Full)
    (hp : MediumChoice v.P p) (hq : LowDirections v.P rx q)
    (ht : HighDirections v.P t) (hl : CountDirections v.P rx l) (hw : WitnessDirections v.P w)
    (ha : FarChoice v.P a) :
    let out := wirePlan (data₀)
    ∃ F : Grid.Blocks v.P, (∀ R, Optimal (v.P.localPlan R) (F R)) ∧
    ListsPool (𝒵) out.2 ∧
    ∃ (H : (𝒵).Selection) (C : ChildTrees d),
      ReadsTree C out.1 ∧
      H.LowAdditional C ((𝒜).far a) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx) ∧
      pairFound v.P C ((𝒜).en rx) ((𝒜).pair rx) ∧
      ReverseCover v.P C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C v.P e) ∧
      chargedAmount C v.P E.credited = atSites v.P (H.fixed E) ∧
      (∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C v.P e) ∧
        (∑ i, Cheap.take v.P i) ≤ chargedAmount C v.P X := by
  have hk (U) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = U) ↔ U ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have event (e : ShiftMachine.Event) :
      Flex.Measure.extract (n+1) e = interpret (n+1) e.2.1 e.2.2 := by
    simp only [Flex.Measure.extract,interpret,family,funext (SmallCut.members_decode (n+1))]
  simp only [wirePlan,archive,normalize_input,Prim.cities_correct]
  refine Basis.wire_spec (hierarchy_clusters hc hs) hk ?_ ?_ owner source
    (prices_correct hc) rfl full hp hq ht hl hw ha
  · intro e he
    obtain ⟨i,_,hi⟩ := v.records.sound e he
    exact ⟨i,(event e).trans hi⟩
  intro i
  obtain ⟨e,he,_,hi⟩ := v.records.complete i
  exact ⟨e,he,(event e).trans hi⟩

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.wirePlan_spec
#print axioms Reservations.Paper.Keep.Checked.completeProgram_poly
