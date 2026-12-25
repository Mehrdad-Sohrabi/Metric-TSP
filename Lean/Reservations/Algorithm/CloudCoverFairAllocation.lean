import CloudCoverFairTransfers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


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

theorem allocation_from_projection {U J V : Type} [AddCommGroup V] [Module Parity.F V]
    {D : Selection.System U J V} [Fintype J] (hh : D.Distinct) (reg : D.Regular)
    (rest : D.ChildRestriction) {Z : D.Family} {N : J → Totals}
    (P : Transfers Z N) (small : ShiftBound D (fun j => (P.source j).shift) adjustmentLimit)
    (data : D.ProjectedCounts hh Z N) :
    ∃ (Ω : Type) (_ : Fintype Ω) (scan : D.SelectiveScan Ω)
      (a : scan.Allocation), ShiftBound D a.shifts adjustmentLimit := by
  obtain ⟨F,cnts⟩ := data
  let δ := F.descend
  let scan := δ.scan hh
  have shape := δ.scan_shapes hh reg.complete
  have single := scan.slot_counts hh reg shape (fun _ q _ lt => δ.early hh reg q lt) cnts
  let a := scan.allocation hh reg shape (P.panels reg hh rest) (scan.of_counts hh reg shape single)
  exact ⟨TrialWords J,inferInstance,scan,a,small⟩

include span cut del in
theorem local_allocation :
    ∃ (Ω : Type) (_ : Fintype Ω) (scan : o.system.SelectiveScan Ω)
      (a : scan.Allocation), ShiftBound o.system a.shifts adjustmentLimit := by
  let hh := A.system_distinct o del cut
  let reg := A.regular o span cut
  let rest := o.child_restriction (A.childLaw o span cut del)
  obtain ⟨Z,N,P,raw,small⟩ := A.local_transfers o span cut del
  exact allocation_from_projection hh reg rest P small (A.projection_data o span cut del hh Z N raw)

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.local_allocation
