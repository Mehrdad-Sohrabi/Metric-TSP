import CloudCoverFairEvents
import Reservations.TransferPrimary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A strict transfer from an owner is determined by its pivot side.
Only two lower peers can occur, irrespective of the instance size. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8600

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {x y : Mask A} {s t : J → Bool}

theorem lock_bound (Z : D.Family) (j : J) :
    Depends D 2 (fun x _ => locked Z j x) := by
  by_cases h : ∃ p : D.SinglePair j, Z j = .single p
  · obtain ⟨p,hp⟩ := h
    refine ((Depends.mark D p.i).map (fun v => v ≠ 0)).of_eq ?_
    intro x s
    refine propext ⟨fun hv => ⟨p,hp,hv⟩,?_⟩
    rintro ⟨q,hq,hv⟩
    have e := Profile.single.inj (hp.symm.trans hq)
    subst q
    exact hv
  refine ((Depends.const D False).mono (l:=2) (by decide)).of_eq ?_
  exact fun x s => propext ⟨False.elim,fun ⟨q,hq,_⟩ => h ⟨q,hq⟩⟩

variable [Fintype J]
abbrev Edge (J : Type) := J × J × Bool

def strictEdges (D : System I J A) (j : J) :=
  univ.filter fun r : Edge J => Transfer.level D r.1 < Transfer.level D j ∧
    D.mark j = D.mark r.1 + D.value r.2.1 r.2.2

theorem strict_card (reg : D.Regular) (hh : D.Distinct) (j : J) :
    (strictEdges D j).card ≤ 2 := by
  rw [← Fintype.card_bool,← card_univ]
  refine card_le_card_of_injOn (fun r : Edge J => r.2.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨k,i,b⟩ hk ⟨l,a,c⟩ hl (eq : b = c)
  subst c
  change (k,i,b) ∈ strictEdges D j at hk
  change (l,a,b) ∈ strictEdges D j at hl
  unfold strictEdges at hk hl
  obtain ⟨lt,ek⟩ := (mem_filter.mp hk).2
  obtain ⟨low,el⟩ := (mem_filter.mp hl).2
  have e : i = a := D.inj ((strict_top reg hh ek lt).trans (strict_top reg hh el low).symm)
  subst a
  have q : k = l := hh.inj (add_right_cancel (ek.symm.trans el))
  subst l
  rfl

def strictTest (Z : D.Family) (j : J) (r : Edge J) (x : Mask A) (s : J → Bool) :=
  D.PairEventAt x s j r.1 r.2.1 r.2.2 ∧ ¬(Z r.1).protectedAt x s

theorem strictTest_bound (Z : D.Family) (j : J) (r : Edge J) :
    Depends D 22 (strictTest Z j r) :=
  (pair_bound D j r.1 r.2.1 r.2.2).pair (protected_bound Z r.1) (fun a b => a ∧ ¬b)

theorem reserve_bound (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j : J) :
    Depends D 46 (reserve Z j) := by
  have h := Depends.family (strictEdges D j) (strict_card reg hh j)
    (f:=strictTest Z j) (fun r _ => strictTest_bound Z j r)
  refine ((lock_bound Z j).pair h Prod.mk).determines ?_
  intro x s y t eq
  obtain ⟨hl,he⟩ := Prod.mk.inj eq
  have test (k i : J) (b : Bool) (lt : Transfer.level D k < Transfer.level D j)
      (e : D.mark j = D.mark k + D.value i b) :
      strictTest Z j (k,i,b) x s = strictTest Z j (k,i,b) y t :=
    congrFun he (⟨(k,i,b),mem_filter.mpr ⟨mem_univ _,lt,e⟩⟩ : ↥(strictEdges D j))
  apply propext
  unfold reserve
  rw [hl]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨k,i,b,lt,q⟩
    exact ⟨k,i,b,lt,(test k i b lt q.1.2.2.1).mp q⟩
  rintro ⟨k,i,b,lt,q⟩
  exact ⟨k,i,b,lt,(test k i b lt q.1.2.2.1).mpr q⟩

def strictAsk (Z : D.Family) (j : J) (r : Edge J) (x : Mask A) (s : J → Bool) :=
  strictTest Z j r x s ∧ (locked Z j x ∨ (¬upfront Z r.1 x s ∧ ¬reserve Z r.1 x s))

theorem strictAsk_bound (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j : J) (r : Edge J) :
    Depends D 98 (strictAsk Z j r) :=
  (strictTest_bound Z j r).pair ((lock_bound Z j).pair
    ((upfront_bound Z r.1).pair (reserve_bound reg hh Z r.1) (fun a b => ¬a ∧ ¬b)) Or) And

theorem strict_bound (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j : J) :
    Depends D 196 (strict Z j) := by
  refine Depends.bulk (strictEdges D j) (strict_card reg hh j)
    (f:=strictAsk Z j) (fun r _ => strictAsk_bound reg hh Z j r) ?_
  intro x s y t he
  apply propext
  constructor
  · rintro ⟨k,i,b,lt,ev,hp,ht⟩
    have eq := he (k,i,b) (mem_filter.mpr ⟨mem_univ _,lt,ev.2.2.1⟩)
    obtain ⟨⟨q,r⟩,z⟩ := eq.mp ⟨⟨ev,hp⟩,ht⟩
    exact ⟨k,i,b,lt,q,r,z⟩
  rintro ⟨k,i,b,lt,ev,hp,ht⟩
  have eq := he (k,i,b) (mem_filter.mpr ⟨mem_univ _,lt,ev.2.2.1⟩)
  obtain ⟨⟨q,r⟩,z⟩ := eq.mpr ⟨⟨ev,hp⟩,ht⟩
  exact ⟨k,i,b,lt,q,r,z⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.strict_bound
