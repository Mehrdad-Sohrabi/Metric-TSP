import CloudCoverAnyPhysical
import CloudCoverLift
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Integrating geometric construction, directed cover and physical
purchases on arbitrary lists of retained nodes, head pairs and labels. -/
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi Wall SmallCut Hierarchy
open TSPGap Purchase Purchase.Offer Purchase.Offer.Diagram
open Reservations.Laminar Flex
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

abbrev Market := FamilyInput × List Ticket

def retainedPurchase (solve : Solver) (p : Market) :=
  let q := p.1
  purchase solve ((preparedPlan q.1.1.1 q.1.1.2 q.1.2 q.2.1,q.2.2),p.2)

noncomputable section
variable {n count : ℕ} {K : Flex.Cells} {E : Sides} {L : Family n}
  {heads : Fin count → Heads L}
  {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
  {F : Offer n I L.Node C} (D : Diagram F L.cells)
  {c : Edge n → ℝ} {S : ∀ p, Finset (Test (L.Child p))} {budget : ℝ}
  {least : I → Edge n} {xs : List ℚ} {d : Dir I → ℕ}
  {Q : Orders} {J : List Ticket}

theorem retainedPurchase_spec {solve : Solver} (hs : Exact solve)
    (h : ListsFamily L K) (hh : ListsHeads heads E) (he : D.adj = virtualAdj heads)
    (hc : IsMetric c) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c least) (off : ∀ i, ¬(least i).IsDiag)
    (tree : Original F.buy least Set.univ)
    (supply : ∀ t, ∃ j e, F.buy j = .primary t e)
    (extras : ∀ v, v ≠ Fin.last n → ∃ j e, F.buy j = .extra e ∧ F.edge j = (v,Fin.last n))
    (offer : let A := incidence S (F.arcs L.cells) F.target
             ∀ y ∈ TDI.packing A (costs F c), Multi.Laminar y → ∃ w : C → ℝ, 0 ≤ w ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ w) i) ∧
               costs F c ⬝ᵥ w + (2-3*p)*(∑ i, c (least i)) ≤ budget)
    (a : C ≃ Fin xs.length) (prices : readCopies a xs = costs F c)
    (hd : Function.Injective d)
    (label : Edge n → ℕ)
    (w : ListsOrders h a d F.scope F.parent F.edge Q)
    (receiptList : ReadTickets F a d label J) :
    let out := retainedPurchase solve ((((n,K),E),Q,xs),J)
    ∃ x ∈ instanceSet S (F.arcs L.cells) F.target, Digits x ∧
      ∃ (take : Dir I ↪ Units x) (M : Packets c x take (costs F c)),
        (∀ t, (take t).2.val = 0) ∧
        out.1.Perm ((univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val))) ∧
        out.2.Perm (records F a label x M.main) ∧
        (∀ b, b ∈ out.2 ↔ ∃ k : Units x, issuedRow a label M k = b) ∧
        M.least = least ∧ F.Issued M ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget := by
  refine SelectionOrder.purchase_spec D hs hc all good off tree supply extras offer a prices
    (nodeNumbers h).inj hd (fun p => (childNumbers h ((nodeNumbers h).get p)).inj)
    label ?_ receiptList
  rw [he]
  exact assembled h hh w

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.retainedPurchase_spec
