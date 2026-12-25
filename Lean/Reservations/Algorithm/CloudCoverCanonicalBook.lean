import CloudCoverCanonicalBill
import CloudCoverFairProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Build the explicit book used by the three signed comparisons.
No graph type, order witness, or Fintype instance is an input. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair Fair.Search Fair.Search.Routing

def firstWire (s : Sheet) (w : Wire) :=
  !(form s w == []) &&
    !((full s).any fun t => (form s t == form s w) && decide (t.1 < w.1))

def printRow (x : Source) (w : Wire) : Row :=
  let a := form (sheet x) w
  (w.1,a, if firstWire (sheet x) w then aggregate x a else 0)

def printOwner (x : Source) (k : ℕ) : Owner :=
  let s := sheet x
  let v := (owners s).getD k default
  ((width s+k,aggregate x (paired s v)), printRow x (plant s.1 v), printRow x (mate s.1 v))

def printLink (x : Source) (k : ℕ) : Link :=
  let w := (liveWires (sheet x)).getD k default
  ((k,w.2),printRow x w)

def book (x : Source) : Book :=
  let s := sheet x
  let l := (owners s).length
  ((width s+l,s.1+1),
    ((full s).map (printRow x),(List.range l).map (printOwner x)),
    (List.range (liveWires s).length).map (printLink x))

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open Fair Fair.Search Fair.Search.Routing
namespace Record
variable (P : Record G u)

theorem physical_form (i : P.Ids) :
    form (n,u) (P.physical i) = P.view (P.D.raw i) := P.form_eq i

theorem view_zero : P.view 0 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k
  rw [P.seen,map_zero]
  exact zero_ne_one

theorem first_iff (i : P.Ids) :
    firstWire (n,u) (P.physical i) = true ↔ IsFirst P.D P.tag i := by
  have mem (w : Wire) : w ∈ full (n,u) ↔ ∃ j, P.physical j = w := by
    simp only [P.physical_listing.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]
  have z (a) : P.view a = [] ↔ a = 0 := by
    rw [← P.view_zero,P.view_inj.eq_iff]
  simp only [firstWire,Bool.and_eq_true,Bool.not_eq_true',
    show ∀ b : Bool, (b = false) ↔ ¬ b = true from by decide,List.any_eq_true,mem,
    beq_iff_eq,decide_eq_true_iff,P.physical_form,z]
  constructor
  · rintro ⟨nz,h⟩
    exact ⟨nz,fun j e => le_of_not_gt fun lt =>
      h ⟨_,⟨j,rfl⟩,by rw [P.physical_form,e],lt⟩⟩
  rintro ⟨nz,h⟩
  refine ⟨nz,?_⟩
  rintro ⟨_,⟨j,rfl⟩,he,lt⟩
  rw [P.physical_form] at he
  exact Nat.not_lt_of_le (h j (P.view_inj he)) lt

def row (d : Prices n) (i : P.Ids) := printRow (input d,u) (P.physical i)
def own (d : Prices n) (j : P.OwnersOf) := printOwner (input d,u) (P.posOwner j).val

theorem weight_read (d : Prices n) (i : P.Ids) :
    ((P.row d i).2.2:ℝ) = P.allocated d i := by
  change ((if firstWire (n,u) (P.physical i) then
      aggregate (input d,u) (form (n,u) (P.physical i)) else 0 : ℚ):ℝ) = _
  rw [P.physical_form]
  unfold allocated Fair.Search.Routing.charge
  simp only [P.first_iff,apply_ite Rat.cast,Rat.cast_zero,P.aggregate_eq]

theorem owner_read (d : Prices n) (j : P.OwnersOf) :
    P.own d j =
      ((P.D.n + (P.posOwner j).val,aggregate (input d,u) (P.view (P.D.mark j))),
        P.row d (P.D.p j),P.row d (P.D.v j)) := by
  change ((width (n,u)+_,aggregate (input d,u) (paired (n,u)
      ((owners (n,u)).getD (P.posOwner j).val default))),
    printRow (input d,u) (plant n ((owners (n,u)).getD (P.posOwner j).val default)),
    printRow (input d,u) (mate n ((owners (n,u)).getD (P.posOwner j).val default))) = _
  rw [P.width_eq,P.posOwner_eq,left,P.plant_eq,P.mate_eq,P.paired_eq]
  rfl

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.weight_read
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.owner_read
