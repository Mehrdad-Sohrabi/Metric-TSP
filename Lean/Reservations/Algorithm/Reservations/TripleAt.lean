import Reservations.SignedPurchase
import Reservations.FlowEightCover

/-!
# Covering triples as the signed input of a purchase

`ProjAt` is the signed input that `OnFlows` and `OnLinks` require for every
system purchased by a diagram. `FirstAt.toProjAt` and `PanelsAt.toProjAt`
recover it from the earlier price-vector estimates. This file gives a third
source: three chord lists of each purchased system that detect every nonzero
ordinary row and every mark.

In graph terms, a chord list is an even subgraph of the occurrence graph,
and a row is detected when the occurrence lies in it (a mark is detected when
exactly one member of its group does). The hypothesis therefore asks for a
nowhere-zero `ℤ₂³`-flow whose values differ on the two members of each group.
The averaging over seven combinations then gives `4/7 > pHat` on every row.
-/

noncomputable section
namespace Reservations.Cover.CycleTree
open Finset
open scoped Classical

/-- Three chord lists that together detect every nonzero ordinary row and every
mark of a physical system. -/
def Physical.Triple {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    (s : Physical.Sides (I := I) (n := n)) : Prop :=
  ∃ l : Fin 3 → List A.Chord, ∀ row : A.Chord → F, row ≠ 0 →
    ((A.rows s).Ordinary row ∨ ∃ i, (A.rows s).mark i = row) →
    ∃ k, mask column (l k) row = true

theorem Physical.signedOK_of_triple {n : ℕ} {I K E : Type} [Fintype I] [Fintype E]
    {G : Groups n I K} (A : Physical G E) (s : Physical.Sides (I := I) (n := n))
    (h : A.Triple s) : A.SignedOK s := by
  obtain ⟨l, hl⟩ := h
  exact projection_of_triple (A.rows s) column l hl

end Reservations.Cover.CycleTree

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

/-- Every purchased physical system has three chord lists that together
detect every nonzero ordinary row and every mark. -/
def TripleAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    A.Triple s

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem TripleAt.toProjAt (est : D.TripleAt c) : D.ProjAt c := by
  intro x take M m r s A feasible bound span size del cut
  exact A.signedOK_of_triple s (est M m r s feasible bound span size del cut)

end Reservations.Purchase.Offer.Diagram

#print axioms Reservations.Purchase.Offer.Diagram.TripleAt.toProjAt
