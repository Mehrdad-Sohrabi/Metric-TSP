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

theorem identified_allocation {U J V : Type} [AddCommGroup V] [Module Parity.F V]
    {D : Selection.System U J V} [Fintype J] (hh : D.Distinct) (reg : D.Regular)
    (rest : D.ChildRestriction) {Z : D.Family} {N : J → Totals}
    (P : Transfers Z N) (small : ShiftBound D (fun j => (P.source j).shift) adjustmentLimit)
    (F : D.Projection) (cnts : (F.descend.scan hh).SlotCounts Z N) :
    ∃ a : (F.descend.scan hh).Allocation, ShiftBound D a.shifts adjustmentLimit ∧
      (F.descend.scan hh).SlotCounts a.Z a.gains.numbers := by
  let δ := F.descend
  let scan := δ.scan hh
  have shape := δ.scan_shapes hh reg.complete
  have single := scan.slot_counts hh reg shape (fun _ q _ lt => δ.early hh reg q lt) cnts
  let a := scan.allocation hh reg shape (P.panels reg hh rest) (scan.of_counts hh reg shape single)
  exact ⟨a,small,cnts⟩

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.identified_allocation
