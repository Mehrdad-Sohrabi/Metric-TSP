import CloudCoverDirect
import CloudCoverLayers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Transfer from an enumerated retained family to the directed
cover machine. Only the copy list, direction IDs, and prices are
needed in addition to the retained cells and the virtual heads. -/
namespace Reservations.Paper.DirectedLP
open Finset Laminar Flex SmallCut Cover Multi Wall
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
abbrev Orders := List Wire × List ℕ
abbrev FamilyInput := ((ℕ × Flex.Cells) × Sides) × Orders × List ℚ

def preparedPlan (n : ℕ) (K : Flex.Cells) (E : Sides) (Q : Orders) : Plans :=
  (layers n K E,Q)

def retainedSolve (solve : Solver) (q : FamilyInput) :=
  cover solve (preparedPlan q.1.1.1 q.1.1.2 q.1.2 q.2.1,q.2.2)

noncomputable section
open Classical
variable {n count : ℕ} {K : Flex.Cells} {E : Sides} {L : Family n}
  {heads : Fin count → Heads L}
  {C D : Type} [Fintype C] [Fintype D] [DecidableEq D]
  {m : ℕ} {a : C ≃ Fin m} {d : D → ℕ} {sc : C → Scope D L.Node}
  {parent : D → L.Node} {edge : C → Fin (n+1) × Fin (n+1)}
  {Q : Orders}

def ListsOrders (h : ListsFamily L K) (a : C ≃ Fin m) (d : D → ℕ)
    (sc : C → Scope D L.Node) (parent : D → L.Node)
    (edge : C → Fin (n+1) × Fin (n+1)) (Q : Orders) :=
  Q.1.Perm ((univ : Finset C).toList.map
      (wire a Fin.val (nodeNumbers h).id d sc parent edge)) ∧
  Q.2.Perm ((univ : Finset D).toList.map fun i => d i+1)

def assembled (h : ListsFamily L K) (hh : ListsHeads heads E)
    (w : ListsOrders h a d sc parent edge Q) :
    ReadPlans L.cells a Fin.val (nodeNumbers h).id d
      (fun p => (childNumbers h ((nodeNumbers h).get p)).id)
      (virtualAdj heads) sc parent edge (preparedPlan n K E Q) where
  read p := zone n K E ((nodeNumbers h).id p)
  layers := by
    have hp := (nodeNumbers h).range.map (zone n K E)
    rw [List.map_map] at hp
    exact hp
  valid := read_zone h hh
  wires := w.1
  directions := w.2

theorem retained_spec {solve : Solver} (hs : Exact solve)
    (h : ListsFamily L K) (hh : ListsHeads heads E)
    {S : ∀ p, Finset (Test (L.Child p))}
    (conn : ∀ p i j, Relation.ReflTransGen (virtualAdj heads p) i j)
    (tests : ∀ p X, X ∈ S p ↔ X.Valid (virtualAdj heads p))
    (design : ∀ j, L.Child (parent j))
    (ok : L.cells.Primaries sc parent design edge)
    (primary : ∀ t, ∃ i, sc i = .primary t)
    (extras : ∀ u, u ≠ Fin.last n → ∃ i, sc i = .extra ∧ edge i = (u,Fin.last n))
    (hd : Function.Injective d)
    (xs : List ℚ) (ord : C ≃ Fin xs.length) (nn : 0 ≤ readCopies ord xs)
    (w : ListsOrders h ord d sc parent edge Q) :
    let z := readCopies ord (retainedSolve solve (((n,K),E),Q,xs))
    Digits z ∧ TDI.minimizes (instanceSet S (L.cells.arcs sc parent edge)
        (fun i => (sc i).direction)) (readCopies ord xs) z :=
  ReadPlans.optimal hs L.cells conn tests sc parent design edge ok primary (Fin.last n)
    (fun p => Family.last_not p.val) extras Fin.val_injective (nodeNumbers h).inj hd
    (fun p => (childNumbers h ((nodeNumbers h).get p)).inj) ord nn (assembled h hh w)

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.retained_spec
