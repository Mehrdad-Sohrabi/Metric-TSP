import CloudCoverRetained
import CloudCoverOfferHits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! End-to-end purchase from a list of unnumbered copy offers. -/
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi Wall SmallCut Hierarchy
open TSPGap Purchase Purchase.Offer Purchase.Offer.Diagram
open Reservations.Laminar Flex
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500

def orderSheet (q : Auction) : DirectedLP.Market :=
  ( (q.1,(strings q.2.2,q.2.1),priceTags q.2.2), slips q.2.2 )

def auction (solve : Solver) (q : Auction) := retainedPurchase solve (orderSheet q)

noncomputable section
variable {n count : ℕ} {K : Flex.Cells} {E : Sides} {L : Family n}
  {heads : Fin count → Heads L}
  {I C : Type} [Fintype I] [Fintype C] [DecidableEq I]
  {F : Offer n I L.Node C} (D : Diagram F L.cells)
  {c : Edge n → ℝ} {S : ∀ p, Finset (Test (L.Child p))} {budget : ℝ}
  {least : I → Edge n} {xs : List ℚ} {d : Dir I → ℕ}
  {B : Sheet} {R : List ℕ}

theorem auction_spec {solve : Solver} (hs : Exact solve)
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
    (hd : Function.Injective d) (label : Edge n → ℕ)
    (directions : Lists R (fun i => d i+1))
    (listed : ValidSheet F c label (nodeNumbers h).id d B) :
    let out := auction solve (((n,K),E),R,B)
    ∃ a : C ≃ Fin (priceTags B).length, SlotsValid F c label (nodeNumbers h).id d B a ∧
    ∃ x ∈ instanceSet S (F.arcs L.cells) F.target, Digits x ∧
      ∃ (take : Dir I ↪ Units x) (M : Packets c x take (costs F c)),
        (∀ t, (take t).2.val = 0) ∧
        out.1.Perm ((univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val))) ∧
        out.2.Perm (records F a label x M.main) ∧
        (∀ b, b ∈ out.2 ↔ ∃ k : Units x, issuedRow a label M k = b) ∧
        M.least = least ∧ F.Issued M ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget := by
  obtain ⟨a,ha⟩ := listed.number
  exact ⟨a,ha,retainedPurchase_spec D hs h hh he hc all good off tree supply extras offer
    a ha.prices hd label (Q:=(strings B,R)) ⟨ha.strings_perm,directions⟩ ha.tickets⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.auction_spec
