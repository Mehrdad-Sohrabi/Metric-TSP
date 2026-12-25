import CloudKeepCheckedWire
import CloudKeepBreakTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All ordered §6 searches with directed tests directly from the trace -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime Basis Basis.ScanPrice Basis.Sections
set_option maxHeartbeats 4300000
set_option maxRecDepth 14000
set_option quotPrecheck false

def sectionPlan (p : SweepRoot × Layout) : List Sections.Entry :=
  Sections.dispatch (archive p,historyRows p.2) (wirePlan p).1

section
attribute [local irreducible] encUnary encNat encRat encPair encList archive historyRows wirePlan Sections.dispatch

theorem sectionPlan_poly :
    ComputableInPolyTime sectionPlan runEnc (encList Sections.entryEnc) :=
  Sections.dispatch_poly.comp ((archive_poly.prod (historyRows_poly.comp (snd sweepRootEnc layoutEnc))).prod
    wirePlan_poly.fst')
end

noncomputable section
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Grid Grid.PriceFamily
open Bands.Schedules SmallCut Flex Flex.Measure
open scoped Classical

variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {A : Grid.Blocks v.P} {C : ChildTrees d}

local notation "data₀" => ((((input c,s),xs),n),b.1)

include hc in
theorem sectionPlan_spec (hs : (s:ℝ) = d.u)
    (full : ∀ R, (v.P.localPlan R).Full)
    (optimal : ∀ R, Optimal (v.P.localPlan R) (A R))
    (hd : ReadsTree C (wirePlan data₀).1) (sub : ∀ R, (A R).lift ⊆ C.tree R) :
    ∃ P : PriceFamily v.P (v.P.quoted (paperChords v.P)),
      (∀ R, (P.bases R).Optimizes (A R)) ∧ (∀ R, (P.search R).Bound) ∧
      ∃ A : P.Directions, P.admissible A ∧ (∀ R, (A R).Saturated) ∧
      (∀ R, (A R).AllShares) ∧ (∀ R, (A R).Parallel) ∧ Sections.Entries P A (sectionPlan data₀) := by
  have hk (U) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = U) ↔ U ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have event (e : ShiftMachine.Event) :
      Flex.Measure.extract (n+1) e = interpret (n+1) e.2.1 e.2.2 := by
    simp only [Flex.Measure.extract,interpret,family,funext (SmallCut.members_decode (n+1))]
  simp only [sectionPlan,archive,normalize_input,Prim.cities_correct]
  refine Sections.dispatch_spec (hierarchy_clusters hc hs) (prices_correct hc) rfl hk ?_ ?_ full optimal hd sub
  · intro e he
    obtain ⟨i,_,hi⟩ := v.records.sound e he
    exact ⟨i,(event e).trans hi⟩
  intro i
  obtain ⟨e,he,_,hi⟩ := v.records.complete i
  exact ⟨e,he,(event e).trans hi⟩

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.sectionPlan_spec
#print axioms Reservations.Paper.Keep.Checked.sectionPlan_poly
