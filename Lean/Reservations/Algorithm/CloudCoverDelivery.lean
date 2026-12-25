import CloudCoverPortfolio
import CloudCoverSupport
import CloudCoverAuction
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The directed covering stage produces an integral, spanning
purchase at the budget proved for the prescribed special walls.
Enlarging the split menu or moving a representative within its
child is harmless. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Paths.Graphic Flex SmallCut Laminar

abbrev Display := List Pair × List Receipt

def assembleOffers (p : MatrixInput) (r : ℕ) (K : Flex.Cells)
    (E U : Sides) (W : List Proposal) : Auction :=
  (((p.1,K),E),directionList U,portfolio p r K U W)

noncomputable section
open Matrix Classical Hierarchy Multi Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 2350000
set_option maxRecDepth 9300
variable {n m : ℕ} {L : Family n} {K : Flex.Cells} {U E : Sides}
  {heads : Fin m → Heads L}
  {labels : Fin m → Finset (Label n)}
  {a : Dir (Fin m) ≃ Fin U.length} {c : Prices n} {r : Fin n}
  {A J : Type} [Fintype A] [Fintype J] {D : Diagram (offer r heads labels) L.cells}
  {Y : A → Placed D} {W : List Proposal}
  {S : ∀ p, Finset (Test (L.Child p))} {budget : ℝ} {least : Fin m → Edge n}

def Delivery {C : Type} [Fintype C] (F : Offer n (Fin m) L.Node C)
    (S : ∀ p, Finset (Test (L.Child p))) (c : Edge n → ℝ)
    (d : Dir (Fin m) → ℕ) (least : Fin m → Edge n) (budget : ℝ) (out : Display) : Prop :=
  ∃ (xs : List ℚ) (a : C ≃ Fin xs.length),
    ∃ x ∈ instanceSet S (F.arcs L.cells) F.target, Digits x ∧
      ∃ (take : Dir (Fin m) ↪ Units x) (M : Packets c x take (costs F c)),
        (∀ t, (take t).2.val = 0) ∧
        out.1.Perm ((univ : Finset (Dir (Fin m))).toList.map (fun t => (d t+1,(a (take t).1).val))) ∧
        out.2.Perm (records F a Scan.number x M.main) ∧
        (∀ b, b ∈ out.2 ↔ ∃ k : Units x, issuedRow a Scan.number M k = b) ∧
        M.least = least ∧ F.Issued M ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ budget

local notation "G" => offer r heads labels

theorem delivery_spec {solve : Solver} (hs : Exact solve)
    (h : ListsFamily L K) (hh : ListsHeads heads E) (he : D.adj = virtualAdj heads)
    (hd : Channels heads U a) (complete : CompleteLabels heads labels)
    (hc : IsMetric (realCost c)) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, ((G).buy j).Good (realCost c) least) (off : ∀ i, ¬(least i).IsDiag)
    (tree : Original (G).buy least Set.univ)
    (hw : Proposals Y (fun i => (a i).val) (nodeNumbers h).id W)
    (X : J → Special D) (covered : ∀ j, ∃ k, (Y k).wall = X j)
    (paid : Supported ((G).withAux (fun j => (X j).col (realCost c))) L.cells S
      (realCost c) (budget - (2-3*p)*(∑ i, realCost c (least i)))) :
    Delivery ((G).withAux (fun k => (Y k).col (realCost c))) S (realCost c)
      (fun i => (a i).val) least budget
      (auction solve (assembleOffers (input c) r.val K E U W)) := by
  let aux := fun k => (Y k).col (realCost c)
  let F' := (G).withAux aux
  have supply (t : Dir (Fin m)) : ∃ j e, F'.buy j = .primary t e := by
    obtain ⟨v,hv⟩ := L.ne _ ((heads t.1).head t.2).property
    obtain ⟨w,hw⟩ := L.ne _ ((heads t.1).head (!t.2)).property
    have oth := (heads t.1).inside (!t.2) hw
    exact ⟨.inl (.inl ⟨(t,v,w),complete _ _ _ _ hv oth,hv,oth⟩),_,rfl⟩
  have ext (v : Cities n) (_ : v ≠ Fin.last n) :
      ∃ j e, F'.buy j = .extra e ∧ F'.edge j = (v,Fin.last n) :=
    ⟨.inl (.inr (v,Fin.last n)),_,rfl,rfl⟩
  have agood : ∀ j, (F'.buy j).Good (realCost c) least :=
    withAux_good (G) aux good (fun k => (Y k).wall.good (realCost c))
  have fund := Supported.extend X Y covered paid
  have hd' : Function.Injective (fun i => (a i).val) := fun _ _ e => a.injective (Fin.ext e)
  have result := auction_spec (budget:=budget) (D.withAux (G) aux) hs h hh he hc all agood off
    (original_withAux (G) aux tree) supply ext (by
      intro _ y hy hl
      obtain ⟨x,hx,eq,pr⟩ := fund y hy hl
      exact ⟨x,hx,eq,le_sub_iff_add_le.mp pr⟩)
    hd' Scan.number (directions_listed a) (portfolio_valid c h hd complete hw)
  obtain ⟨a',_,out⟩ := result
  exact ⟨_,a',out⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.delivery_spec
