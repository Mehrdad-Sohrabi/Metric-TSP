import CloudCoverFairStrict
import CloudCoverFairOutstanding
import CloudCoverFairGrid
import Reservations.TransferCells
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A live sharing edge is witnessed by a fixed finite observation.
Its activation probability therefore lies on an instance-independent
dyadic grid, including at unmarked heights. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8600

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {x y : Mask A} {s t : J → Bool}

theorem primary_bound (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht i) (D.mark j)) (Z : D.Family) :
    Depends D 984 (primary Z j) :=
  (protected_bound Z j).pair ((main_bound reg top Z).pair (strict_bound reg hh Z j) Or)
    (fun h p => ¬h ∧ p)

theorem top_of_marked (reg : D.Regular) (hh : D.Distinct) (h : ¬Transfer.unmarked D j) :
    ∃ M, D.Top (D.ht M) (D.mark j) := by
  unfold Transfer.unmarked at h
  push Not at h
  obtain ⟨M,hm⟩ := h
  exact ⟨M,hm.symm ▸ (show D.Top (Transfer.level D j) (D.mark j) from D.height_top reg (hh.nz j))⟩

theorem settled_bound (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j : J) :
    Depends D 1027 (Transfer.settled Z j) := by
  have h : Depends D 984 (fun x s => number (Z j).code = 100 ∧ primary Z j x s) := by
    by_cases u : Transfer.unmarked D j
    · have no : number (Z j).code ≠ 100 := by rw [empty_code reg hh u]; decide
      exact ((Depends.const D False).mono (l:=984) (by decide)).of_eq
        (fun _ _ => propext ⟨False.elim,fun t => no t.1⟩)
    obtain ⟨M,top⟩ := top_of_marked reg hh u
    exact (primary_bound reg hh top Z).map (fun p => number (Z j).code = 100 ∧ p)
  exact (protected_bound Z j).pair ((upfront_bound Z j).pair h Or) Or

theorem live_bound (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j k i : J) (b : Bool) :
    Depends D 2061 (live Z j k i b) :=
  (pair_bound D j k i b).pair ((settled_bound reg hh Z j).pair (settled_bound reg hh Z k)
    (fun a b => ¬a ∧ ¬b)) (fun p q => Transfer.level D k = Transfer.level D j ∧ p ∧ q)

theorem mass_grid (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j k i : J) (b : Bool) :
    Dyadic 2061 (Transfer.mass Z j k i b) := by
  have h := (live_bound reg hh Z j k i b).dyadic
  rw [Transfer.mass,two_mul]
  exact h.add h

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.mass_grid
