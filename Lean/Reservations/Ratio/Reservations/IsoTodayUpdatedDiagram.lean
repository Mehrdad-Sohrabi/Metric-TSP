import Reservations.IsoTodayRevised
import Reservations.TransferSignature

noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

def RevisedChecks (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M) (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    ∀ span : Spans M.groups Set.univ, Fintype.card I + 1 = n →
    ∀ (del : A.basis.Deletable) (cut : A.Elementary s),
    ∀ o : CycleTree.Order A.basis s (D.index m r),
      A.TwoChecksRevised o span cut del


omit [Fintype P] [(p : P) → Fintype (V p)] in
theorem projAt_of_revised (lam : D.Nested) (h : D.RevisedChecks c) : D.ProjAt c := by
  apply D.projAt_of_transfers lam
  intro x take M m r s A feasible bound span size del cut o
  exact A.transfers_of_revised o span cut del
    (h M m r s feasible bound span size del cut o)

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.projAt_of_revised
