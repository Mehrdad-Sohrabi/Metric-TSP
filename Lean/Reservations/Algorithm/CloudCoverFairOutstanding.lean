import CloudCoverFairEvents
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The outstanding-triple test also reads funded slots of the
represented owners. The same bounded bank works for this test. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 8600

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {Z : D.Family} {j i : J} {x y : Mask A} {s t : J → Bool}

theorem credit_bound (Z : D.Family) (i : J) (b : Bool) :
    Depends D 22 (slotCredit Z i b) := by
  have h := (read_bound (Z i)).pair ((first_bound Z (Z i)).pair
    (next_bound Z (Z i)) Prod.mk) Prod.mk
  refine (h.pair (Depends.coin D i) Prod.mk).determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨hr,hf,hn⟩,hc⟩ := eq
  have ok : 0 ≤ (0 : J → Bool → ℝ) i b := le_rfl
  simp only [slotCredit,rawPayment,ok,not_true_eq_false,and_false,ite_false,
    booked,Profile.ledger,Profile.rebateCap,Profile.event,Profile.jointC,
    Profile.addr,Profile.item,hr,hf,hn,hc]

variable [Fintype J]

theorem funded_bound (Z : D.Family) (i : J) (b : Bool) :
    Depends D 51 (funded Z i b) :=
  (credit_bound Z i b).pair ((Depends.coin D i).pair (upfront_bound Z i) Prod.mk)
    (fun z q => 1 ≤ z ∨ (q.1 ≠ b ∧ q.2))

def record (Z : D.Family) (i : J) (x : Mask A) (s : J → Bool) :=
  (status D i x s, funded Z i true x s, funded Z i false x s)

theorem record_bound (Z : D.Family) (i : J) :
    Depends D 105 (record Z i) :=
  (status_bound D i).pair ((funded_bound Z i true).pair (funded_bound Z i false) Prod.mk) Prod.mk

theorem outstanding_move (act : x (D.mark j) = y (D.mark j))
    (h : ∀ i ∈ bank D j, record Z i x s = record Z i y t) :
    outstanding Z j x s → outstanding Z j y t := by
  rintro ⟨hx,i,k,l,b,c,e,n,m,o,r,h₁,h₂,h₃,par,ni,nk,nl⟩
  obtain ⟨hi,hk,hl⟩ := triple_bank n m o r
  simp only [record,status,Prod.mk.injEq] at h
  have pay (z : J) (hz : z ∈ bank D j) (a : Bool) : funded Z z a x s = funded Z z a y t := by
    cases a
    · exact (h z hz).2.2
    exact (h z hz).2.1
  rw [(h i hi).1.2,(h k hk).1.2,(h l hl).1.2] at par
  rw [pay i hi] at ni
  rw [pay k hk] at nk
  rw [pay l hl] at nl
  exact ⟨act.symm.trans hx,i,k,l,b,c,e,n,m,o,r,(h i hi).1.1.symm.trans h₁,
    (h k hk).1.1.symm.trans h₂,(h l hl).1.1.symm.trans h₃,par,ni,nk,nl⟩

theorem outstanding_bound (Z : D.Family) (j : J) : Depends D 737 (outstanding Z j) := by
  have h := Depends.family (bank D j) (bank_card D j) (f:=record Z)
    (fun i _ => record_bound Z i)
  refine ((Depends.mark D j).pair h Prod.mk).determines ?_
  intro x s y t eq
  have ac := (Prod.mk.inj eq).1
  have st (i : J) (hi : i ∈ bank D j) := congrFun (Prod.mk.inj eq).2 (⟨i,hi⟩ : ↥(bank D j))
  exact propext ⟨outstanding_move ac st,outstanding_move ac.symm (fun i hi => (st i hi).symm)⟩

theorem main_bound (reg : D.Regular) (top : D.Top (D.ht i) (D.mark j)) (Z : D.Family) :
    Depends D 773 (Allocation.main Z j) :=
  (upfront_bound Z j).pair ((single_bound reg top).pair (outstanding_bound Z j) Or) Or

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.main_bound
