import Reservations.TransferSignature
import Reservations.PanelPhysical
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Reduction of the signed comparison to the marked donor allocations

This is the construction needed on the specific assigned diagrams of
the joint comparison. Each diagram uses its own occurrence order.
-/
noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

def DonorChecks (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M) (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    ∀ span : Spans M.groups Set.univ, Fintype.card I + 1 = n →
    ∀ (del : A.basis.Deletable) (cut : A.Elementary s),
    ∀ o : CycleTree.Order A.basis s (D.index m r),
      A.MarkedAllocation o span cut del


omit [Fintype P] [(p : P) → Fintype (V p)] in
theorem projAt_of_donors (lam : D.Nested) (h : D.DonorChecks c) : D.ProjAt c := by
  apply D.projAt_of_transfers lam
  intro x take M m r s A feasible bound span size del cut o
  exact A.transfers_of_marked o span cut del (h M m r s feasible bound span size del cut o)

end Reservations.Purchase.Offer.Diagram
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 5500000

def DonorConstruction : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (hc : IsMetric c) (C : ChildTrees (ProjectionBound.band c x s hs))
    {K : Finset (Label (n+1))} (ht : IsKruskal (-c) K) (hn : 2 ≤ n+1)
    (z : ℚ), (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (assignedDiagram hc C ht hn z).DonorChecks c


theorem signed_of_donors (h : DonorConstruction) : SignedConstruction := by
  intro n c x s hs hc C K ht hn z hz
  exact Purchase.Offer.Diagram.projAt_of_donors _
    (diagramWith_nested (Nat.succ_pos n) (Fin.last n) _ _ hn ht hc) (h hc C ht hn z hz)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.signed_of_donors
