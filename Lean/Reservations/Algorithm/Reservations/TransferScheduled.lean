import Reservations.TransferTier
import Reservations.TransferCapacity
import Reservations.PaperUpperMarked
import Reservations.PrimaryRecords

/-!
# The two flows and the equal-slot records

The graph-scale Hall tests select a simultaneous state table.
Using its actual split, all zero-type and type-one budget tests
follow from the local and primary counts. The short and exceptional
records settle both source tests at equal slot level.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {w : OwnerPlan Z} {a : Tickets D}
    {raw : J → ℕ}

structure Pending (w : OwnerPlan Z) : Prop where
  paired : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → Transfer.paired q → markedHigher q →
    (level D q.k < D.ht q.i ∨ D.ht q.i < level D q.k) → paidBoth w q
  freeC : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.ht q.i < level D q.k → ¬Transfer.paired q →
    number (Z q.i).code = 100 → ∀ b C, cSide w q b C
  freeB : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → D.ht q.i < level D q.k → ¬Transfer.paired q →
    D.Represented (D.mark q.i) → ∀ b C, bSide w q b C

theorem uses_records (reg : D.Regular) (hh : D.Distinct)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (tr : TrianglesNeed w) (hn : w.numbers = tableNumbers Z reg hh (localCount Z raw))
    (p : PrimaryRecords Z raw) (pending : Pending w) : PanelChecks w (localCount Z raw) where
  paired := pending.paired
  freeC := pending.freeC
  freeB := pending.freeB
  upper j q hz hp rep eq marked := by
    apply paid_upper_marked reg hh Z w hw tr hfr ha q hp hz hn eq marked rep
    intro tw lower short
    rw [local_single raw q hz,firstCount,ite_eq_left rep]
    exact p.short j q hz hp tw eq marked lower short
  exceptional j q hz hp tw eq no := by
    rw [local_single raw q hz,firstCount,ite_eq_left tw.repr]
    exact p.exceptional j q hz hp tw eq no

namespace Schedule
variable (S : Schedule Z) (lim : S.Limits raw)

def realize : StateTable Z :=
  S.table (Classical.choice (S.scheme.route lim.hall))

theorem financed : (S.realize lim).Solvent raw := S.solvent _ lim

end Schedule
end Reservations.Selection.System.Transfer

namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity Selection.System Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1600000
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]
    (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    {Z : o.system.Family} (S : Schedule Z) {raw : Owners B s → ℕ}
    (p : PrimaryRecords Z raw) (lim : S.Limits raw)

def scheduled : Allocation Z := o.route law reg hh Z (S.realize lim).split

theorem state_control : StateRule Z (o.scheduled law reg hh S lim).S :=
  o.state_table law reg hh _

include p in
theorem local_loads : (o.scheduled law reg hh S lim).Loads (localCount Z raw) := by
  let u := o.scheduled law reg hh S lim
  have h : (S.realize lim).Matches u := by
    intro j k i b x s tie nf
    exact o.table_share law reg hh _ x s tie nf
  exact u.loads reg hh ((S.realize lim).edge_tests u h reg hh (S.financed lim) p.positive)

end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Cover.CycleTree.Order.local_loads
#print axioms Reservations.Selection.System.Transfer.uses_records
