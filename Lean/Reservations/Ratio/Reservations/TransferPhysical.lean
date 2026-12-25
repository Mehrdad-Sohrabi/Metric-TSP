import Reservations.TransferScheduled

/-!
# The remaining equal-top allocation on an actual order

The physical graph supplies a singleton assignment and the type of
every mark. The two tables already imply all deletion and incidence
counts for the very same allocation. Only the loads and the indicated
positive-n source estimates are supplied separately.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def HasTransfers : Prop :=
  ∃ (Z : D.Family) (N : J → Totals), Nonempty (Transfers Z N) ∧ SelectiveScan.RawCounts Z N

namespace Transfer
variable {D} {Z : D.Family} (reg : D.Regular) (hh : D.Distinct)
    (u : Allocation Z) (a : Tickets D) {P₀ : J → ℕ}

theorem funded_plan (rest : D.ChildRestriction) (read : StateRule Z u.S)
    (load : u.Loads P₀)
    (positive : PositiveSources (u.plan a reg hh (u.load_budget a reg hh load))) :
    D.HasTransfers := by
  let pay := u.load_budget a reg hh load
  let w := u.plan a reg hh pay
  have hw := u.state_plan a reg hh read pay
  have hfr := Allocation.full_demand reg hh pay
  have ha := Allocation.assigned_singletons reg hh pay
  have m : MeanBounds w := from_positive reg hh hw hfr ha
    (P₀:=P₀) (show w.numbers = tableNumbers Z reg hh P₀ from rfl) positive
  have e := earlyBounds_of_readable reg hh w hw
  exact ⟨Z,tableNumbers Z reg hh P₀,
    ⟨Allocation.transfers reg hh pay m e rest⟩,counts Z reg hh P₀⟩
end Transfer
end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)

/-- Numerical allocation still required for the represented and marked
vertices. The types, orientation of unmarked edges and the two sets of
trial counts are fixed by this construction. -/
def MarkedAllocation (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : Prop :=
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  let a := Classical.choice (A.singleton_tickets o span cut del)
  ∃ (S : Schedule Z) (raw : Owners A.basis f → ℕ) (p : PrimaryRecords Z raw)
      (lim : S.Limits raw),
    let u := o.scheduled law reg hh S lim
    let load := o.local_loads law reg hh S p lim
    Pending (u.plan a reg hh (u.load_budget a reg hh load))

theorem transfers_of_marked (h : A.MarkedAllocation o span cut del) : o.system.HasTransfers := by
  obtain ⟨S,raw,p,lim,pending⟩ := h
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  let a := Classical.choice (A.singleton_tickets o span cut del)
  let u := o.scheduled law reg hh S lim
  have read := o.state_control law reg hh S lim
  let load := o.local_loads law reg hh S p lim
  let pay := u.load_budget a reg hh load
  have checks := uses_records reg hh (u.state_plan a reg hh read pay)
    (Allocation.full_demand reg hh pay) (Allocation.assigned_singletons reg hh pay)
    (Allocation.triangles reg hh pay) rfl p pending
  have pos := panel_checks reg hh (u.state_plan a reg hh read pay)
    (Allocation.full_demand reg hh pay) (Allocation.assigned_singletons reg hh pay)
    (Allocation.tickets reg hh pay) (Allocation.zero_pairs reg hh pay)
    (Allocation.triangles reg hh pay) (P₀ := localCount Z raw) rfl checks
  exact Transfer.funded_plan reg hh u a (o.child_restriction law) read load pos

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.transfers_of_marked
