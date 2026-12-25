import CloudCoverPhysical
import CloudCoverAnyDiagram
import CloudCoverAnySlots

/-! Arbitrarily ordered physical packet receipts. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi Wall SmallCut Hierarchy
open TSPGap Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
variable {n : ℕ} {I P C : Type} [PartialOrder P] [DecidableEq P] {V : P → Type}
  {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
  [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
  [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {c : Edge n → ℝ} {S : ∀ p, Finset (Test (V p))} {budget : ℝ}
  {least : I → Edge n} {xs : List ℚ} {u : P → ℕ} {d : Dir I → ℕ} {r : ∀ p, V p → ℕ}


variable {Q : Plans} {J : List Ticket}

namespace SelectionOrder

theorem purchase_spec {solve : Solver} (hs : Exact solve)
    (hc : IsMetric c) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c least) (off : ∀ i, ¬(least i).IsDiag)
    (tree : Original F.buy least Set.univ)
    (supply : ∀ t, ∃ j e, F.buy j = .primary t e)
    (extras : ∀ v, v ≠ Fin.last n → ∃ j e, F.buy j = .extra e ∧ F.edge j = (v,Fin.last n))
    (offer : let A := incidence S (F.arcs H) F.target
             ∀ y ∈ TDI.packing A (costs F c), Laminar y → ∃ w : C → ℝ, 0 ≤ w ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ w) i) ∧
               costs F c ⬝ᵥ w + (2-3*p)*(∑ i, c (least i)) ≤ budget)
    (a : C ≃ Fin xs.length) (prices : readCopies a xs = costs F c)
    (hu : Function.Injective u) (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (label : Edge n → ℕ)
    (plan : ReadPlans H a Fin.val u d r D.adj F.scope F.parent F.edge Q)
    (receiptList : ReadTickets F a d label J) :
    let out := purchase solve ((Q,xs),J)
    ∃ x ∈ instanceSet S (F.arcs H) F.target, Digits x ∧
      ∃ (take : Dir I ↪ Units x) (M : Packets c x take (costs F c)),
        (∀ t, (take t).2.val = 0) ∧
        out.1.Perm ((univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val))) ∧
        out.2.Perm (records F a label x M.main) ∧
        (∀ b, b ∈ out.2 ↔ ∃ k : Units x, issuedRow a label M k = b) ∧
        M.least = least ∧ F.Issued M ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget := by
  obtain ⟨hx,hb,pick,N,hfirst,hmark,hmin,issued,span,hprice⟩ :=
    diagram_book D hs hc all good off tree supply extras offer a prices hu hd hr plan
  have eq := paid_correct (z:=(book solve (Q,xs)).1) hd label issued.main hmark receiptList
  refine ⟨_,hx,hb,pick,N,hfirst,hmark,eq,?_,hmin,issued,span,hprice⟩
  intro b
  exact eq.mem_iff.trans (record_iff issued b)

end SelectionOrder
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.SelectionOrder.purchase_spec
