import CloudCoverCanonicalFlood
import CloudCoverCanonicalRecord
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The tree consists of a fixed twin link and the low-directed
member of each pair. Every remaining occurrence is a chord. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset Fair Paths.Graphic

abbrev Wire := ℕ × Pair
abbrev Sheet := ℕ × Grouped

def primary (d : ℕ) := 2*d
def other (i : ℕ) := 2*i+1

def plant (n : ℕ) (r : LinkedRow) : Wire := (primary r.1.1,coordinates n r.2.1.1)
def mate (n : ℕ) (r : LinkedRow) : Wire := (primary r.1.2,coordinates n r.2.1.2)
def loose (s : Sheet) (i : ℕ) : Wire := (other i,coordinates s.1 (s.2.2.getD i 0))

def trees (s : Sheet) : List Wire := (0,0,s.1) :: (leftRows s.2).map (plant s.1)
def chords (s : Sheet) : List Wire :=
  (leftRows s.2).map (mate s.1) ++ (List.range s.2.2.length).map (loose s)

def arcs (a : Wire) : Edges := [a.2,(a.2.2,a.2.1)]

def omitTree (s : Sheet) (w : Wire) : Digraph :=
  (List.range (s.1+1),((trees s).filter fun t => !(t.1 == w.1)).flatMap arcs)

def crosses (s : Sheet) (a b : Wire) : Bool :=
  let L := flood (omitTree s a) a.2.1
  L.contains b.2.1 ^^ L.contains b.2.2

def touches (s : Sheet) (u v : LinkedRow) :=
  !(u.1.1 == v.1.1) && crosses s (plant s.1 u) (mate s.1 v)

def forward (s : Sheet) (u : LinkedRow) : Edges :=
  ((leftRows s.2).filter (touches s u)).map (fun v => (u.1.1,v.1.1))

def links (s : Sheet) : Digraph :=
  ((leftRows s.2).map (fun u => u.1.1),(leftRows s.2).flatMap (forward s))

def offset (s : Sheet) (i : ℕ) :=
  let v := leftRows s.2
  let r := v.getD i default
  s.2.2.length + (flood (links s) r.1.1).length * v.length + i

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

namespace Record
variable (P : Record G u)

def branchId (i : Option (Fin m)) := i.elim 0 (fun j => primary (P.d (j,false)+1))

def chordId (i : Fin m ⊕ Aux K) := Sum.elim
  (fun j => primary (P.d (j,true)+1)) (fun e => other (P.pos (auxBox e)).val) i

def name := Sum.elim P.branchId P.chordId

def branch (i : Option (Fin m)) : Wire :=
  (P.branchId i,(P.A.basis.tree i).1.val,(P.A.basis.tree i).2.val)

def cord (i : Fin m ⊕ Aux K) : Wire :=
  (P.chordId i,(P.A.basis.chord i).1.val,(P.A.basis.chord i).2.val)

def lowRow (i : Fin m) := readRow G P.d (i,false)

theorem plant_eq (i : Fin m) : plant n (P.lowRow i) = P.branch (some i) := by
  change (primary (P.d (i,false)+1),coordinates n (Scan.number (G.left i)+1)) = _
  rw [ends_names]; rfl

theorem mate_eq (i : Fin m) : mate n (P.lowRow i) = P.cord (.inl i) := by
  change (primary (P.d (i,true)+1),coordinates n (Scan.number (G.right i)+1)) = _
  rw [ends_names]; rfl

theorem loose_eq (e : Aux K) :
    loose (n,u) (P.pos (auxBox e)).val = P.cord (.inr e) := by
  unfold loose
  dsimp only
  rw [P.extra,ends_names]
  rcases e with ⟨_|k,h⟩
  · exact (h rfl).elim
  rfl

theorem injective : Function.Injective P.name := by
  have ex (i j : Fin m) (b c : Bool) (he : primary (P.d (i,b)+1) = primary (P.d (j,c)+1)) :
      i = j ∧ b = c := by
    unfold primary at he
    exact Prod.mk.inj (P.inj (by omega : P.d (i,b) = P.d (j,c)))
  have ey (e f : Aux K) (he : other (P.pos (auxBox e)).val = other (P.pos (auxBox f)).val) :
      e = f := by
    unfold other at he
    exact auxBox.injective (P.pos.injective (Fin.ext (by omega)))
  rintro ((_|i)|(i|e)) ((_|j)|(j|f)) he <;>
    simp only [name,Sum.elim_inl,Sum.elim_inr,branchId,chordId,Option.elim_none,Option.elim_some,
      Sum.inl.injEq,Sum.inr.injEq,Option.some.injEq] at he ⊢
  all_goals first
    | trivial
    | exact (ex _ _ _ _ he).1
    | exact (Bool.false_ne_true (ex _ _ _ _ he).2).elim
    | exact (Bool.false_ne_true (ex _ _ _ _ he).2.symm).elim
    | exact ey _ _ he
    | simp only [primary,other] at he; omega

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.injective
