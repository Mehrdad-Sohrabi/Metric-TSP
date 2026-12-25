import CloudCoverFairTriples
import CloudCoverFairBulk
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Uniform support bounds for the local tests of the transfer
allocation, including the disjunction over all triple events. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {i j k : J} {x y : Mask A} {s t : J → Bool}

theorem positive_bound (D : System I J A) (i : J) (b : Bool) :
    Depends D 3 (fun x s => D.PositiveC x s i b) := by
  refine (address_bound D i b).determines ?_
  intro x s y t h
  simp only [address,Prod.mk.injEq,decide_eq_decide] at h
  exact propext (by simp only [PositiveC,h.1,h.2.1,h.2.2])

theorem full_bound [Fintype J] (D : System I J A) (j : J) :
    Depends D 5 (fun x _ => full D j x) := by
  by_cases h : ∃ M, D.Top (D.ht M) (D.mark j)
  · obtain ⟨M,hm⟩ := h
    refine ((Depends.mark D j).pair (address_bound D M true) Prod.mk).determines ?_
    intro x s y t eq
    simp only [Prod.mk.injEq,address] at eq
    exact propext (by simp only [full_equiv hm,map_add,eq.1,eq.2.1,eq.2.2.1])
  refine ((Depends.const D False).mono (l:=5) (by decide)).of_eq ?_
  intro x s
  exact propext ⟨False.elim,fun ⟨_,M,_,ht,_⟩ => h ⟨M,ht⟩⟩

theorem single_bound (reg : D.Regular) (top : D.Top (D.ht i) (D.mark j)) :
    Depends D 8 (fun x s => D.SingleEvent x s j) := by
  have which {k : J} {b : Bool} {a : A}
      (h : D.Ordinary a) (n : ¬ D.slotRow a) (e : D.mark j = D.value k b + a) :
      k = i := by
    obtain ⟨r,rfl⟩ := h
    apply D.inj
    rcases lt_trichotomy (D.ht k) (D.ht i) with lt|same|gt
    · have h := top_add_below top (value_below_of_lt (D:=D) b lt)
      rw [cancel_left e] at h
      obtain ⟨c,hc⟩ := reg.only i r h
      exact (n ⟨_,c,hc⟩).elim
    · exact same
    have h := top_add_below (D.top k b)
      (show D.Below (D.ht k) (D.mark j) from fun l hl => top.1 l (by omega))
    rw [add_comm,cancel_left e] at h
    obtain ⟨c,hc⟩ := reg.only k r h
    exact (n ⟨_,c,hc⟩).elim
  refine ((Depends.mark D j).pair ((positive_bound D i true).pair
    (positive_bound D i false) Prod.mk) Prod.mk).determines ?_
  intro x s y t h
  simp only [Prod.mk.injEq] at h
  have pc (b : Bool) : D.PositiveC x s i b = D.PositiveC y t i b := by
    cases b
    · exact h.2.2
    exact h.2.1
  apply propext
  constructor
  · rintro ⟨act,k,b,a,o,n,e,c⟩
    rw [which o n e,pc] at c
    exact ⟨h.1.symm.trans act,k,b,a,o,n,e,by rw [which o n e];exact c⟩
  rintro ⟨act,k,b,a,o,n,e,c⟩
  rw [which o n e,← pc] at c
  exact ⟨h.1.trans act,k,b,a,o,n,e,by rw [which o n e];exact c⟩

def status (D : System I J A) (i : J) (x : Mask A) (s : J → Bool) := (x (D.mark i),s i)

theorem status_bound (D : System I J A) (i : J) : Depends D 3 (status D i) :=
  (Depends.mark D i).pair (Depends.coin D i) Prod.mk

theorem triple_move (act : x (D.mark j) = y (D.mark j))
    (h : ∀ i ∈ bank D j, status D i x s = status D i y t) :
    D.TripleEvent x s j → D.TripleEvent y t j := by
  rintro ⟨hx,i,k,l,b,c,e,n,m,o,r,h₁,h₂,h₃,par⟩
  obtain ⟨hi,hk,hl⟩ := triple_bank n m o r
  simp only [status,Prod.mk.injEq] at h
  rw [(h i hi).2,(h k hk).2,(h l hl).2] at par
  exact ⟨act.symm.trans hx,i,k,l,b,c,e,n,m,o,r,(h i hi).1.symm.trans h₁,
    (h k hk).1.symm.trans h₂,(h l hl).1.symm.trans h₃,par⟩

theorem triple_bound (D : System I J A) (j : J) :
    Depends D 23 (fun x s => D.TripleEvent x s j) := by
  have h := Depends.family (bank D j) (bank_card D j) (f:=status D)
    (fun i _ => status_bound D i)
  refine ((Depends.mark D j).pair h Prod.mk).determines ?_
  intro x s y t eq
  have ac := (Prod.mk.inj eq).1
  have st (i : J) (hi : i ∈ bank D j) := congrFun (Prod.mk.inj eq).2 (⟨i,hi⟩ : ↥(bank D j))
  exact propext ⟨triple_move ac st,triple_move ac.symm (fun i hi => (st i hi).symm)⟩

theorem upfront_bound [Fintype J] (Z : D.Family) (j : J) :
    Depends D 28 (upfront Z j) :=
  (full_bound D j).pair (triple_bound D j) (fun u v => number (Z j).code = 0 ∧ (u ∨ v))

theorem protected_bound (Z : D.Family) (j : J) :
    Depends D 15 (fun x s => (Z j).protectedAt x s) :=
  (item_bound (Z j)).map (fun c => protectedPair (number (Z j).code) c.key)

theorem pair_bound (D : System I J A) (j k i : J) (b : Bool) :
    Depends D 7 (fun x s => D.PairEventAt x s j k i b) :=
  ((Depends.mark D j).pair (Depends.mark D k) Prod.mk).pair (positive_bound D i b)
    (fun q c => q.1 = 0 ∧ q.2 = 0 ∧ D.mark j = D.mark k + D.value i b ∧ c)

theorem ticket_bound (a : Tickets D) (j : J) (h : unmarked D j) :
    Depends D 14 (a.demand j) := by
  have hg := Depends.family (a.picks j) (a.cap _ h) (f:=fun r : J × Bool =>
    fun x s => D.PositiveC x s r.1 r.2) (fun r _ => positive_bound D r.1 r.2)
  refine ((Depends.mark D j).pair hg Prod.mk).determines ?_
  intro x s y t eq
  have ac := (Prod.mk.inj eq).1
  have st (r : J × Bool) (hr : r ∈ a.picks j) :
      D.PositiveC x s r.1 r.2 = D.PositiveC y t r.1 r.2 :=
    congrFun (Prod.mk.inj eq).2 (⟨r,hr⟩ : ↥(a.picks j))
  apply ind_iff
  rw [ac]
  refine and_congr_right fun _ => ?_
  exact ⟨fun ⟨r,hr,e⟩ => ⟨r,hr,(st r hr) ▸ e⟩,fun ⟨r,hr,e⟩ => ⟨r,hr,(st r hr).symm ▸ e⟩⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.triple_bound
#print axioms Reservations.Paper.Fair.ticket_bound
