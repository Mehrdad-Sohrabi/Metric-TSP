import CloudCoverGrouped
import CloudCoverDecode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A sign selection is a list of directed identifiers and a list
of positions in the extras. Each uncovered pair contributes two
copies of the repair, one for each directed row. -/
namespace Reservations.Paper.DirectedLP
open Finset Paths.Graphic Flex Cover RecursiveTSP.Pricing Purchase
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

abbrev Decisions := List ℕ × List ℕ

def markedLinks (n : ℕ) (A : List LinkedRow) (x : List ℕ) :=
  (A.filter fun row => x.contains row.1.1).map (fun row => coordinates n row.2.1.1)

def missedLinks (n : ℕ) (A : List LinkedRow) (x : List ℕ) :=
  (A.filter fun row => !(x.contains row.1.1 || x.contains row.1.2)).map
    (fun row => coordinates n row.2.2)

def markedExtras (n : ℕ) (A x : List ℕ) :=
  ((List.range A.length).filter fun i => x.contains i).map
    (fun i => coordinates n (A.getD i 0))

def repairEdges (n : ℕ) (A : Grouped) (x : Decisions) :=
  markedLinks n A.1 x.1 ++ markedExtras n A.2 x.2 ++ missedLinks n A.1 x.1

noncomputable section
open scoped Classical
variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {x : Decisions} {b : Choice (Fin m) K}
    {d : Dir (Fin m) → ℕ}

def bitAt (b : Choice (Fin m) K) (i : Dir (Fin m)) :=
  if i.2 then b.right i.1 else b.left i.1

def emptyAt (b : Choice (Fin m) K) (i : Dir (Fin m)) := !(b.left i.1 || b.right i.1)

structure ReadsDecisions (G : Groups n (Fin m) K) (u : Grouped)
    (x : Decisions) (b : Choice (Fin m) K) where
  dir : Dir (Fin m) → ℕ
  inj : Function.Injective dir
  rows : Lists u.1 (readRow G dir)
  pos : K ≃ Fin u.2.length
  price : ∀ k, u.2.getD (pos k).val 0 = Scan.number (G.extra k)+1
  selected : ∀ i, x.1.contains (dir i+1) = bitAt b i
  extra : ∀ k, x.2.contains (pos k).val = b.extra k

theorem primary_copies (G : Groups n (Fin m) K) (b : Choice (Fin m) K) :
    copies (Cover.chosen (bitAt b)) (selectedEdge G) =
      copies (Cover.chosen b.left) G.left + copies (Cover.chosen b.right) G.right := by
  simp only [selected_copies,Dir,Fintype.sum_prod_type,Fintype.sum_bool,bitAt,
    selectedEdge,Bool.false_eq_true,↓reduceIte,Finset.sum_add_distrib]
  exact add_comm _ _

theorem empty_copies (G : Groups n (Fin m) K) (b : Choice (Fin m) K) :
    copies (Cover.chosen (emptyAt b)) (fun i => G.repair i.1) = G.patches b + G.patches b := by
  simp only [Groups.patches,selected_copies,Dir,Fintype.sum_prod_type,Fintype.sum_bool,
    emptyAt,Finset.sum_add_distrib]
  rfl

theorem ReadsDecisions.output (r : ReadsDecisions G u x b) :
    Cable.Copies (G.repaired b) (repairEdges n u x) := by
  have h : Cable.Copies (copies (Cover.chosen (bitAt b)) (selectedEdge G)) (markedLinks n u.1 x.1) :=
    printed_copies r.rows (fun row => row.2.1.1) (fun row => x.1.contains row.1.1)
      _ r.selected (fun _ => rfl)
  have ht : Cable.Copies (copies (Cover.chosen (emptyAt b)) (fun i => G.repair i.1))
      (missedLinks n u.1 x.1) := by
    apply printed_copies r.rows (fun row => row.2.2)
      (fun row => !(x.1.contains row.1.1 || x.1.contains row.1.2)) _ _ (fun _ => rfl)
    rintro ⟨i,_|_⟩ <;> simp only [readRow,r.selected,bitAt,emptyAt] <;> simp [Bool.or_comm]
  have he : Cable.Copies (copies (Cover.chosen b.extra) G.extra) (markedExtras n u.2 x.2) :=
    printed_copies (lists_range r.pos) (fun k => u.2.getD k 0) (fun k => x.2.contains k)
      _ r.extra r.price
  rw [primary_copies] at h
  rw [empty_copies] at ht
  rw [Groups.repaired,add_assoc]
  exact (h.append he).append ht

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.ReadsDecisions.output
