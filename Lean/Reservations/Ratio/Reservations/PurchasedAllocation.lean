import Reservations.LocalAllocation

/-! # Applying local allocations to the purchased system -/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

def Allocations (A : Physical G E) {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx) : Prop :=
  o.system.Regular → o.system.Distinct → o.ChildLaw →
  Represents (labels A.basis.tree A.basis.chord) o.system.raw univ → o.system.BaseTables → o.system.LocalAllocation

theorem first_of_allocations (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (allocations : A.Allocations o) : A.First o := by
  have reg := A.regular o span cut
  have hh := A.system_distinct o del cut
  exact o.system.first_of_allocation reg hh (o.child_restriction (A.childLaw o span cut del))
    (allocations reg hh (A.childLaw o span cut del) (A.actual o span cut)
      (A.purchased_tables o span cut del))

end Reservations.Cover.CycleTree.Physical

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [DecidableEq I]
    [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

/-- It suffices to fund each owner locally on the actual systems constructed
from feasible directed purchases. -/
def AllocationsAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n))
    (o : CycleTree.Order (m.physical r).basis s (D.index m r)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s → A.Allocations o

theorem first_of_allocations (allocations : D.AllocationsAt c) : D.FirstAt c := by
  intro x take M m r s o A feasible bound span size del cut
  exact A.first_of_allocations o span cut del
    (allocations M m r s o feasible bound span size del cut)

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.first_of_allocations
