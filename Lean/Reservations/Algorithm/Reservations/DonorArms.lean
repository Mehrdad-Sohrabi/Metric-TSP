import Reservations.DonorForbid
import Reservations.PrimaryLocalPair

/-!
# §13, actual forward and backward incidences belonging to one pair

The same-pair condition uses the singleton rows themselves. A
representation of the upper mark, a second representation of the
sum, or an additional complete pair each rules it out.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.DonorGeometry
open Finset Parity Classical FixedShares
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l : J} {p : D.SinglePair j}

def singletonRow (D : System I J A) (j k : J) := D.mark j + D.mark k

theorem singleMark (hh : D.Distinct) (p : D.SinglePair j) (h : Adj Z j k)
    (reg : D.Regular) : D.LowSlot (D.ht p.k) (singletonRow D j k) := by
  obtain ⟨i,b,e⟩ := linked_repr h.link
  have u : Paths.Uses D p.k j p.c := ⟨_,_,p.earlier,p.pair.trans (add_comm _ _)⟩
  exact ⟨i,b,(shared_below reg hh e h.facts.2.1.symm).trans_eq (u.lvl reg hh),cancel_left e⟩

theorem rowLow (p : D.SinglePair j) : D.Below (D.ht p.k) (row p) :=
  D.below_add (D.mark_lower _) (value_below_of_lt (D:=D) _ p.earlier)

theorem slot_translated (p : D.SinglePair j) :
    row p + D.value p.k (!p.c) = D.mark j := by
  rw [row_identity,add_assoc,double_zero,add_zero]

variable (reg : D.Regular) (hh : D.Distinct)
    (h : Adj Z j k) (g : Adj Z j l)
    (pair : row p = singletonRow D j k + singletonRow D j l)

include reg hh h g pair
theorem fork_of_pair (d : J → Bool) :
    Fork D d (D.ht p.k) (D.value p.k (!p.c)) (singletonRow D j k) (singletonRow D j l) := by
  have u : Paths.Uses D p.k j p.c := ⟨_,_,p.earlier,p.pair.trans (add_comm _ _)⟩
  have mem {z} (a : Adj Z j z) : D.PresentAt d (D.ht p.k) (D.mark z) := by
    have t := (a.next reg hh u).top
    exact D.mark_present d (D.lower_top t (D.mark_lower z)) t.1
  refine ⟨(D.top _ _).2,singleMark hh p h reg,singleMark hh p g reg,
    fun zero => row_nz p hh (pair.trans zero),D.slot_present d le_rfl _,?_,?_,?_⟩
  · have key := cancel_right pair
    rw [← key,add_right_comm,slot_translated,singletonRow,←add_assoc,double_zero,zero_add]
    exact mem g
  · have key := cancel_left pair
    rw [← key,add_right_comm,slot_translated,singletonRow,←add_assoc,double_zero,zero_add]
    exact mem h
  · rw [←pair,slot_translated]
    exact D.mark_present d p.below u.top.1

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg

theorem no_upper (yes : D.Represented (D.mark p.k)) : False := by
  obtain ⟨w,u,hw,hu,mark,_⟩ := D.pin_choice hh yes (D.value p.i p.b)
  have fr := fork_of_pair reg hh h g pair (fun _ => false)
  have ha : D.LowSlot (D.ht p.k) (D.value p.i p.b) := ⟨_,_,p.earlier,rfl⟩
  apply fr.no_third hg hh ha hu hw
  rw [←pair,row,mark]

theorem no_beside {u t : A} (hu : D.LowSlot (D.ht p.k) u)
    (ht : D.LowSlot (D.ht p.k) t) (r : row p = t + u)
    (a : u ≠ singletonRow D j k) (b : u ≠ singletonRow D j l) : False := by
  have fr := fork_of_pair reg hh h g pair (fun _ => false)
  exact fr.no_other hg hh hu ht a b (pair.symm.trans r)

theorem all_upper (R : RowPair D (row p)) :
    D.value R.u R.a = singletonRow D j k ∨ D.value R.u R.a = singletonRow D j l := by
  by_contra! neg
  have lo := D.lower_top (D.repr_top _ _ R.lt R.eq) (rowLow p)
  exact no_beside reg hh h g pair hg ⟨_,_,lo,rfl⟩ ⟨_,_,R.lt.trans lo,rfl⟩
    (R.eq.trans (add_comm _ _)) neg.1 neg.2

theorem no_twice (tw : twice D (row p)) : False := by
  obtain ⟨u,B⟩ := tw
  obtain ⟨t,a,lt,ea⟩ := B false
  obtain ⟨v,b,lv,eb⟩ := B true
  have left := all_upper reg hh h g pair hg ⟨u,t,false,a,lt,ea⟩
  have right := all_upper reg hh h g pair hg ⟨u,v,true,b,lv,eb⟩
  have ne : D.value u false ≠ D.value u true := fun e => Bool.false_ne_true (value_inj hh e).2
  have sum : row p = D.value u false + D.value u true := by
    rcases left with lk|ll <;> rcases right with rk|rl
    · exact (ne (lk.trans rk.symm)).elim
    · rw [pair,←lk,←rl]
    · rw [pair,←ll,←rk,add_comm]
    · exact (ne (ll.trans rl.symm)).elim
  have x := add_left_cancel (ea.symm.trans sum)
  exact lt.ne (congrArg D.ht (value_inj hh x).1)

end Reservations.Selection.System.Transfer.DonorGeometry
#print axioms Reservations.Selection.System.Transfer.DonorGeometry.no_upper
#print axioms Reservations.Selection.System.Transfer.DonorGeometry.no_twice
