import CloudCoverFairFinance
import CloudCoverFairShifts
import Reservations.DonorAdvanceSkyResult
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A common selective allocation with uniformly local first-stage
adjustments for every physical signed instance. The construction
retains the actual sparse routing witness through reimbursement. -/
namespace Reservations.Paper.Fair

def adjustmentLimit := shiftLimit (999 + peerLimit * 2154)
def errorLimit := 27 + 4 * adjustmentLimit

end Reservations.Paper.Fair

noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Paper.Fair
open Finset TSPGap Selection.System Selection.System.Transfer Selection.System.Transfer.Isolated
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)

include span cut del in
theorem local_transfers :
    ∃ (Z : o.system.Family) (N : CycleTree.Owners A.basis f → Totals)
      (P : Transfers Z N), SelectiveScan.RawCounts Z N ∧
        ShiftBound o.system (fun j => (P.source j).shift) adjustmentLimit := by
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  have cert := FixedShares.PortLaw.Higher.selection reg hh (o.child_restriction law) Z
  let a := Classical.choice (A.singleton_tickets o span cut del)
  let base := Classical.choose cert
  let raw := revise Z base
  have p₀ : PrimaryRecords Z base := (Classical.choose_spec cert).1
  have p : PrimaryRecords Z raw := revise_records reg hh p₀
  have ex := o.top_exclusion law reg hh
  have zero := ZeroData.zero_complete reg hh (A.actual o span cut) ex Z
  have words := FixedShares.PortLaw.Higher.words reg hh (A.actual o span cut)
    (o.child_restriction law) p₀ (Classical.choose_spec cert).2.1
    (Classical.choose_spec cert).2.2.2.1 (Classical.choose_spec cert).2.2.2.2
  obtain ⟨T,sol,small⟩ := sparse_revised reg hh (A.actual o span cut) ex p₀
    (Classical.choose_spec cert).2.1 (Classical.choose_spec cert).2.2.1
    (FixedShares.pathFacts reg hh (A.actual o span cut) Z) zero words
  let u := o.route law reg hh Z T.split
  have read : StateRule Z u.S := o.state_table law reg hh _
  have matchT : T.Matches u := by
    intro j k i b x s tie nf
    exact o.table_share law reg hh _ x s tie nf
  have pay := actual_budget reg hh T u matchT a sol
  have hw := u.state_plan a reg hh read pay
  have fr := Allocation.full_demand reg hh pay
  have single := Allocation.assigned_singletons reg hh pay
  have tkt := Allocation.tickets reg hh pay
  have tri := Allocation.triangles reg hh pay
  have pending := Transfer.pending reg hh hw fr single tkt tri ex
    (Allocation.pair_funding reg hh pay)
    (fun j p hp _ _ _ _ _ _ => o.no_triple_paired law hh p hp) rfl p
  have checks := uses_records reg hh hw fr single tri rfl p pending
  have pos := panel_checks reg hh hw fr single tkt (Allocation.zero_pairs reg hh pay) tri
    (P₀ := localCount Z raw) rfl checks
  let w := u.plan a reg hh pay
  have m : MeanBounds w := from_positive reg hh hw fr single
    (P₀:=localCount Z raw) (show w.numbers = tableNumbers Z reg hh (localCount Z raw) from rfl) pos
  have e := earlyBounds_of_readable reg hh w hw
  have localDue := o.request_bound law reg hh T small a
  have bounds : NeedsBound w (999 + peerLimit * 2154) := ⟨localDue,fun j _ => localDue j⟩
  exact ⟨Z,tableNumbers Z reg hh (localCount Z raw),
    Allocation.transfers reg hh pay m e (o.child_restriction law),
    counts Z reg hh (localCount Z raw),bounds.shifts m e hh⟩

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.local_transfers
