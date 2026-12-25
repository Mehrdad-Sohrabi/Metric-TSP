import CloudExteriorSingle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Bucket ordering by integer cardinalities. The program also records
the remaining suffix at each row for conditional integration. -/
namespace Reservations.Exterior.Code
open Finset Paper.Flex Paper.SmallCut
set_option maxHeartbeats 950000

def bucketLines (m : ℕ) (D : List Line) :=
  (List.range (m+1)).reverse.flatMap fun j =>
    D.filter fun r => decide (size m r.2.1 = j)

def scheduled (D : List Line) := D.map fun r => (r,later D r)

variable {m : ℕ} {D : List Line} {r : Line}
local notation "M" => members m

theorem bucketLines_mem : r ∈ bucketLines m D ↔ r ∈ D := by
  simp only [bucketLines,List.mem_flatMap,List.mem_reverse,List.mem_range,List.mem_filter,
    decide_eq_true_eq]
  exact ⟨fun ⟨_,_,hr,_⟩ => hr,fun hr => ⟨_,Nat.lt_succ_of_le
    ((size_eq m r.2.1).trans_le (card_le_univ _ |>.trans_eq (Fintype.card_fin m))),hr,rfl⟩⟩

def InOrder (m : ℕ) (D : List Line) :=
  D.Pairwise (fun p q => members m p.2.1 ≠ members m q.2.1 ∧
    (members m q.2.1).card ≤ (members m p.2.1).card)

theorem bucketLines_order (nd : ((names D).map (M)).Nodup) :
    InOrder m (bucketLines m D) := by
  have order : D.Pairwise (fun p q => M p.2.1 ≠ M q.2.1) := by
    rwa [names,List.map_map,List.Nodup,List.pairwise_map] at nd
  rw [InOrder,bucketLines,List.pairwise_flatMap]
  constructor
  · intro j _
    apply (order.filter _).imp_of_mem
    intro p q hp hq ne
    refine ⟨ne,?_⟩
    rw [←size_eq,←size_eq,of_decide_eq_true (List.mem_filter.mp hp).2,
      of_decide_eq_true (List.mem_filter.mp hq).2]
  rw [List.pairwise_reverse]
  apply List.pairwise_lt_range.imp
  intro a b lt p hp q hq
  have small : (M q.2.1).card < (M p.2.1).card := by
    rw [←size_eq,←size_eq,of_decide_eq_true (List.mem_filter.mp hp).2,
      of_decide_eq_true (List.mem_filter.mp hq).2]
    exact lt
  exact ⟨fun e => (ne_of_lt small) (congrArg Finset.card e.symm),small.le⟩

theorem bucketLines_zones : zones m (names (bucketLines m D)) = zones m (names D) := by
  ext
  simp only [zones,names,List.mem_toFinset,List.mem_map,bucketLines_mem]

theorem InOrder.nd (h : InOrder m D) : ((names D).map (M)).Nodup := by
  rw [names,List.map_map,List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {_ _} z => z.1) h

theorem InOrder.cons (h : InOrder m (r::D)) :
    r ∉ D ∧ M r.2.1 ∉ zones m (names D) ∧
    (∀ Q ∈ zones m (names (r::D)), Q.card ≤ (M r.2.1).card) ∧ InOrder m D := by
  obtain ⟨top,tail⟩ := List.pairwise_cons.mp h
  refine ⟨fun hr => (top r hr).1 rfl,?_,?_,tail⟩
  · simp only [zones,names,List.map_map,List.mem_toFinset,List.mem_map]
    rintro ⟨s,hs,eq⟩
    exact (top s hs).1 eq.symm
  intro Q hq
  simp only [zones,names,List.map_map,List.mem_toFinset,List.mem_map,List.mem_cons,
    Function.comp_apply] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  rcases hp with rfl|hp
  · exact le_rfl
  exact (top p hp).2

theorem scheduled_cons (fresh : r ∉ D) :
    scheduled (r::D) = (r,D) :: scheduled D := by
  rw [scheduled,scheduled,List.map_cons,later_head fresh]
  exact congrArg (_ :: ·) (List.map_congr_left fun x hx => by rw [later_tail fresh hx])

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.bucketLines_order
#print axioms Reservations.Exterior.Code.scheduled_cons
