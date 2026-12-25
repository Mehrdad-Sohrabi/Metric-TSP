import Reservations.IsoTodayAll
import Reservations.DonorSurplus
import Reservations.TransferPathGeometry
import Reservations.TransferPending
import Reservations.TransferPhysical
/-!
# §13, reducing the signed construction to zero checks and path words

All source records continue to use the original panel counts. The
charge used to pay Allocation.Budget is the actual primary count.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Parity
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem available_enlarged (Z : D.Family) (raw : J → ℕ) :
    Available Z raw (FixedShares.enlarged Z raw) where
  path _ _ hz _ h pri cap := FixedShares.enlarged_bound (raw:=raw) hz h pri cap
  away _ h C := (FixedShares.enlarged_clear h Z raw C).le

end Reservations.Selection.System.Transfer.Isolated

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System Selection.System.Transfer Selection.System.Transfer.Isolated
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)

def TwoChecksAt (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : Prop :=
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  let cert := select_all reg hh (o.child_restriction law) Z
  ZeroData.LocalTests Z ∧ FixedShares.Words Z (FixedShares.enlarged Z (Classical.choose cert))

theorem transfers_of_two (h : A.TwoChecksAt o span cut del) : o.system.HasTransfers := by
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  have cert := select_all reg hh (o.child_restriction law) Z
  let a := Classical.choice (A.singleton_tickets o span cut del)
  let raw := Classical.choose cert
  have p : PrimaryRecords Z raw := (Classical.choose_spec cert).1
  have ex := o.top_exclusion law reg hh
  obtain ⟨T,sol⟩ := route_without_owners reg hh (A.actual o span cut) ex p
    (Classical.choose_spec cert).2.1 (Classical.choose_spec cert).2.2
    (FixedShares.pathFacts reg hh (A.actual o span cut) Z) h.1 (available_enlarged Z raw) h.2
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
  exact ⟨Z,tableNumbers Z reg hh (localCount Z raw),
    ⟨Allocation.transfers reg hh pay m e (o.child_restriction law)⟩,counts Z reg hh (localCount Z raw)⟩

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.transfers_of_two
