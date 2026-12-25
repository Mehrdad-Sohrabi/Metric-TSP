import CloudCoverOrdinary
import CloudCoverSplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The complete input to the optimizer from a geometric table and
a list of certified splits. The two parts of an offer can be given
in unrelated orders. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Paths.Graphic Flex SmallCut Laminar

def portfolio (p : MatrixInput) (r : ℕ) (K : Flex.Cells) (D : Sides) (W : List Proposal) :=
  ordinary p r K D ++ W.map (splitBid p)

noncomputable section
open Classical Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 1950000
set_option maxRecDepth 9100
variable {n m : ℕ} {L : Family n} {K : Flex.Cells} {U : Sides}
  {heads : Fin m → Heads L}
  {labels : Fin m → Finset (Label n)}
  {a : Dir (Fin m) ≃ Fin U.length} {c : Prices n} {r : Fin n}
  {A : Type} [Fintype A] {D : Diagram (offer r heads labels) L.cells}
  {Y : A → Placed D} {W : List Proposal}

def Proposals (Y : A → Placed D) (d : Dir (Fin m) → ℕ) (u : L.Node → ℕ)
    (W : List Proposal) : Prop :=
  ∃ S : A → Cell, (∀ j, (Y j).represents (S j)) ∧
    Lists W (fun j => (Y j).proposal d u (S j))

theorem portfolio_valid (c : Prices n) (h : ListsFamily L K)
    (hd : Channels heads U a) (hc : CompleteLabels heads labels)
    (hw : Proposals Y (fun i => (a i).val) (nodeNumbers h).id W) :
    ValidSheet ((offer r heads labels).withAux (fun j => (Y j).col (realCost c)))
      (realCost c) Scan.number (nodeNumbers h).id (fun i => (a i).val)
      (portfolio (input c) r.val K U W) := by
  obtain ⟨S,rep,listed⟩ := hw
  let q (j : A) := (Y j).proposal (fun i => (a i).val) (nodeNumbers h).id (S j)
  let norm := printed (heads:=heads) (labels:=labels) c r K U a
  refine ⟨Sum.elim norm (fun j => splitBid (input c) (q j)),?_,?_⟩
  · exact sum_lists (ordinary_listed c r K hd hc) (listed.map (splitBid (input c)))
  let G := (offer r heads labels).withAux (fun j => (Y j).col (realCost c))
  rintro (j|j)
  · exact printed_valid (F:=G) c r h hd Sum.inl (fun _ => rfl) (fun _ => rfl) rfl j
  · exact (Y j).bid_valid (fun i => (a i).val) (nodeNumbers h).id c (rep j)
      (fun _ _ e => a.injective (Fin.ext e)) G (.inr j) rfl rfl rfl

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.portfolio_valid
