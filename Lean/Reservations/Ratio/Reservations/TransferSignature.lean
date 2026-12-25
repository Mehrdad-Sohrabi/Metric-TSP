import Reservations.TransferPhysical
import Reservations.PaperIssued
import Reservations.PaperProjectionData

/-!
# From physical donor checks to the signed projection

The transfers can spend a guaranteed increase on another vertex's
negative entry. Their panel proof is independent of the construction
of the selective comparison from the incidence and deletion counts.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

theorem trials_for_transfers (hh : D.Distinct) (g : D.Regular)
    (rest : D.ChildRestriction)
    (project : ∀ Z N, SelectiveScan.RawCounts Z N → D.ProjectedCounts hh Z N)
    (h : D.HasTransfers) :
    ∃ (Ω : Type) (_ : Fintype Ω) (scan : D.SelectiveScan Ω),
      scan.Shapes ∧ ∃ (Z : D.Family) (N : J → Totals),
        Nonempty (SelectiveScan.Panels Z N) ∧ scan.SingleCounts Z N := by
  obtain ⟨Z,N,⟨T⟩,raw⟩ := h
  obtain ⟨P,counts⟩ := project Z N raw
  let δ := P.descend
  have shape := δ.scan_shapes hh g.complete
  exact ⟨TrialWords J,inferInstance,δ.scan hh,shape,Z,N,⟨T.panels g hh rest⟩,
    (δ.scan hh).slot_counts hh g shape (fun _ q _ lt => δ.early hh g q lt) counts⟩
end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Selection.System
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

def HasDonors : Prop := o.system.HasTransfers

theorem signed_of_transfers (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (h : A.HasDonors o) : A.SignedOK f := by
  have hh := A.system_distinct o del cut
  have reg := A.regular o span cut
  obtain ⟨Ω,inst,scan,shape,Z,N,⟨panels⟩,single⟩ :=
    o.system.trials_for_transfers hh reg (o.child_restriction (A.childLaw o span cut del))
      (A.projection_data o span cut del hh) h
  exact A.signed_of_selective_cases o span cut del scan shape panels
    (scan.of_counts hh reg shape single)

end Reservations.Cover.CycleTree.Physical

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

def TransfersAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M) (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    ∀ o : CycleTree.Order A.basis s (D.index m r),
      A.HasDonors o

omit [Fintype P] [(p : P) → Fintype (V p)] in
theorem projAt_of_transfers (lam : D.Nested) (h : D.TransfersAt c) : D.ProjAt c := by
  intro x take M m r s A feasible bound span size del cut
  let o := D.ordered m r lam span cut
  exact A.signed_of_transfers o span cut del (h M m r s feasible bound span size del cut o)

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.projAt_of_transfers
