import Reservations.CloudCycleRows
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The polynomial global retention loop

The step receives a fixed list of original cells and the previous
snapshot. Filtering the original list bounds the size of every state,
including on malformed input and for nonmonotone special-wall tests.
The time bound charges each test at each round at every threshold. -/
namespace Reservations.Paper.Keep.Engine
open Turing Turing.MultiTapeTM Laminar
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

abbrev Cell := List ℕ
abbrev FamilyRows := List Cell
abbrev Sweep := List (ℚ × FamilyRows)
abbrev cellCode := encList encNat
abbrev rowsCode := encList cellCode
abbrev sweepCode := encList (encPair encRat rowsCode)

variable {α : Type} (count : α → ℕ) (pool : α → FamilyRows)
    (base : (α × ℚ) × Cell → Bool) (test : (α × FamilyRows) × Cell → Bool)
    (times : α → List ℚ)

def tick (p : α × ℚ) (K : FamilyRows) : FamilyRows :=
  cellRound (pool p.1) (fun D => base (p,D)) (fun A D => test ((p.1,A),D)) K

def build (p : α × ℚ) : FamilyRows :=
  (tick pool base test p)^[count p.1] ((pool p.1).filter fun D => base (p,D))

def collect (p : α) : Sweep :=
  (times p).map fun m => (m,build count pool base test (p,m))

section
open ComputableInPolyTime
attribute [local irreducible] encNat encUnary encRat encList encPair

variable {e : α ↪ List Bool}
    (hc : ComputableInPolyTime count e encUnary)
    (hp : ComputableInPolyTime pool e rowsCode)
    (hb : ComputableInPolyTime base (encPair (encPair e encRat) cellCode) encBool)
    (ht : ComputableInPolyTime test (encPair (encPair e rowsCode) cellCode) encBool)
    (hs : ComputableInPolyTime times e (encList encRat))

include hp hb ht in
theorem tick_poly :
    ComputableInPolyTime (fun p : (α × ℚ) × FamilyRows => tick pool base test p.1 p.2)
      (encPair (encPair e encRat) rowsCode) rowsCode := by
  let f := encPair (encPair e encRat) rowsCode
  have p := fst f cellCode
  have d := snd f cellCode
  have early := hb.comp (p.fst'.prod d)
  have late := ht.comp ((p.fst'.fst'.prod p.snd').prod d)
  have rows := hp.comp (fst (encPair e encRat) rowsCode).fst'
  exact filterWith (bool_or' early late) id' rows

include hc hp hb ht in
theorem build_poly :
    ComputableInPolyTime (build count pool base test) (encPair e encRat) rowsCode := by
  have a := fst e encRat
  have rows := hp.comp a
  have initial := filterWith hb (ComputableInPolyTime.id' : ComputableInPolyTime
    (fun x : α × ℚ => x) (encPair e encRat) (encPair e encRat)) rows
  exact iterateWithInput_of_bounded_growth (step:=tick pool base test)
    (hc.comp a) initial (tick_poly pool base test hp hb ht)
    (growth:=fun p => (rowsCode (pool p.1)).length)
    ⟨rows.polyBounded_length,fun _ _ =>
      (length_encList_sublist cellCode List.filter_sublist).trans (Nat.le_add_left _ _)⟩

include hc hp hb ht hs in
theorem collect_poly : ComputableInPolyTime (collect count pool base test times) e sweepCode :=
  mapWith ((snd e encRat).prod (build_poly count pool base test hc hp hb ht)) id' hs

end

open Finset
variable {n : ℕ} {x : Vec n} {r : Fin n} {R : RetRule n} {z : ℝ}
    {S : Finset (Finset (Fin n))} {decode : Cell → Finset (Fin n)}
    {read : FamilyRows → Finset (Finset (Fin n))}

theorem build_correct (p : α × ℚ) (reader : ReadsCells read decode)
    (size : count p.1 = n)
    (all : ∀ D, D ∈ read (pool p.1) ↔ D ∈ S)
    (nonempty : ∀ D ∈ S, D.Nonempty)
    (initial : ∀ D, D ∈ read ((pool p.1).filter fun D => base (p,D)) ↔
      D ∈ S ∧ initKeep x r (Retention.eta z) D)
    (loc : R.Local) (within : R.Within S)
    (eval : ∀ K, read K ⊆ S → ∀ row ∈ pool p.1,
      ¬initKeep x r (Retention.eta z) (decode row) →
      (test ((p.1,K),row) = true ↔ r ∉ decode row ∧ R (fun E => E ∈ read K) (decode row)))
    (D : Finset (Fin n)) :
    D ∈ read (build count pool base test p) ↔ D ∈ S ∧ procKeep x r R z D := by
  rw [build,size]
  exact reader.rounds (pool p.1) (fun D => base (p,D)) (fun A D => test ((p.1,A),D))
    all nonempty initial loc within eval D

end Reservations.Paper.Keep.Engine
#print axioms Reservations.Paper.Keep.Engine.collect_poly
#print axioms Reservations.Paper.Keep.Engine.build_correct
