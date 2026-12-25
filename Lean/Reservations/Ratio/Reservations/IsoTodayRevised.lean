import Reservations.IsoTodayRevise
import Reservations.IsoTodayPhysical
/-!
# §13, the two flows with the complete-pair allowance

The common count selection is made before either flow. Its revision
affects precisely the repeated-index single representations in
the upper-pivot case. The second flow may use the resulting surplus.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical TwoFlows
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3600000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {q : D.SinglePair j}
    (reg : D.Regular) (hh : D.Distinct) {raw : J → ℕ}
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
include reg hh hg

theorem route_revised (ex : TopExclusion D)
    (p : PrimaryRecords Z raw)
    (sel : ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j))
    (pay : ∀ j (q : D.SinglePair j), Z j = .single q → paid Z q (raw j))
    (facts : FixedShares.PathFacts Z) (zero : ZeroData.LocalTests Z)
    (paths : FixedShares.Words Z (FixedShares.enlarged Z (revise Z raw))) :
    ∃ M : StateTable Z, Solvency M (revise Z raw) := by
  obtain ⟨T,c,r,e,s⟩ := ZeroData.from_checks reg hh hg ex (zero.checks reg hh)
  exact flexible reg hh ex T c (T.geometric reg hh hg ex r e s)
    (fun _ q hz hp => (revise_records reg hh p).primary_le reg hh q hz hp)
    (revise_owners reg hh (owner_pass reg hh hg p sel pay))
    (available_enlarged Z (revise Z raw)) (FixedShares.words_fit facts paths)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.route_revised

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System Selection.System.Transfer Selection.System.Transfer.Isolated
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)

def TwoChecksRevised (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) : Prop :=
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  let cert := select_all reg hh (o.child_restriction law) Z
  ZeroData.LocalTests Z ∧ FixedShares.Words Z (FixedShares.enlarged Z (revise Z (Classical.choose cert)))

theorem transfers_of_revised (h : A.TwoChecksRevised o span cut del) : o.system.HasTransfers := by
  let reg := A.regular o span cut
  let hh := A.system_distinct o del cut
  let law := A.childLaw o span cut del
  let Z : o.system.Family := fun j => Classical.choice (o.system.has_profile hh j)
  have cert := select_all reg hh (o.child_restriction law) Z
  let a := Classical.choice (A.singleton_tickets o span cut del)
  let base := Classical.choose cert
  let raw := revise Z base
  have p₀ : PrimaryRecords Z base := (Classical.choose_spec cert).1
  have p : PrimaryRecords Z raw := revise_records reg hh p₀
  have ex := o.top_exclusion law reg hh
  obtain ⟨T,sol⟩ := route_revised reg hh (A.actual o span cut) ex p₀
    (Classical.choose_spec cert).2.1 (Classical.choose_spec cert).2.2
    (FixedShares.pathFacts reg hh (A.actual o span cut) Z) h.1 h.2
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
#print axioms Reservations.Cover.CycleTree.Physical.transfers_of_revised
