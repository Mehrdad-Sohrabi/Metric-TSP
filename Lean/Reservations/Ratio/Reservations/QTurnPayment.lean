import Reservations.QTurnSingle
/-! # §13. Simultaneous D and P exceptions on singly represented paired rows -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

namespace Turning
open Isolated (counted)
def Kind (p : D.SinglePair j) := lowPair p ∧ ¬twice D (row p)
def New (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  ∃ p : D.SinglePair j, Z j = .single p ∧ Kind p ∧
    live Z j k p.i (!p.b) x s ∧ PartnerCharge.turn Z p x s

def joined (Z : D.Family) : Omitted J A :=
  fun j k x s => omitAt Z j k x s ∨ New Z j k x s

def expanded (Z : D.Family) (j : J) : SharedBits.Event J A :=
  match Z j with
  | .single p => if Kind p then wide Z p else PartnerCharge.cap Z j
  | _ => PartnerCharge.cap Z j

variable {x : Mask A} {s : J → Bool}
theorem more (z : PartnerCharge.cap Z j x s) : expanded Z j x s := by
  by_cases active : ∃ p : D.SinglePair j, Z j = .single p ∧ Kind p
  · obtain ⟨p,hp,h⟩ := active
    simp only [expanded,hp,ite_eq_left h]
    apply widen
    simpa only [PartnerCharge.cap,hp,ite_eq_left h.1] using z
  unfold expanded
  cases e : Z j
  all_goals first | exact z | simp only [ite_eq_right (fun u => active ⟨_,e,u⟩)];exact z

include reg hh
theorem no_both (a : Adj Z j k) (c : Adj Z j l) (u : omitAt Z j k x s)
    (v : New Z j l x s) : False := by
  obtain ⟨p,hp,h,l,_⟩ := v
  have t := l.2.1.2.2.2.2.2
  obtain d|d := u
  · exact disjoint reg hh a hp h.1 d
  have yes := (debit_info a hp d).2.2.2.2.2.2.1
  rw [yes] at t
  revert t; cases p.b <;> decide

theorem separate (a : Adj Z j k) (c : Adj Z j l) (ne : k ≠ l)
    (u : joined Z j k x s) (v : joined Z j l x s) : False := by
  rcases u with u|u <;> rcases v with v|v
  · exact PartnerCharge.distinct reg hh a c ne u v
  · exact no_both reg hh a c u v
  · exact no_both reg hh c a v u
  obtain ⟨p,hp,_,m,_⟩ := u
  obtain ⟨q,hq,_,n,_⟩ := v
  obtain rfl := Profile.single.inj (hp.symm.trans hq)
  exact ne (hh.inj (add_right_cancel (m.2.1.2.2.1.symm.trans n.2.1.2.2.1)))

theorem wide_cost (hp : Z j = .single p) (h : Kind p) :
    counted D j (wide Z p) ≤ (boundAt p:ℝ) := by
  obtain ⟨M,d,e⟩ := h.1.2
  rw [boundAt,ite_eq_right h.2]
  split
  · exact_mod_cast wide_bound reg hh hp h.1.1 e h.2
  next no => exact_mod_cast wide_unowned reg hh hp h.1.1 e h.2 no

def envelopes (reg : D.Regular) (hh : D.Distinct) (pre : PrimaryRecords Z raw) :
    Envelopes Z (Isolated.revise Z (changeAt Z raw)) (joined Z) where
  cap := expanded Z
  paid := by
    intro j k a
    obtain ⟨p,hp⟩ := a.is_single
    by_cases h : Kind p
    · have r := low_rep reg hh h.1
      rw [local_single _ p hp,change_eq reg hh hp h.1,firstCount,ite_eq_left r]
      simpa only [expanded,hp,ite_eq_left h,Isolated.counted] using wide_cost reg hh hp h
    have u := (PartnerCharge.accounts reg hh pre).paid a
    simpa only [expanded,hp,ite_eq_right h,PartnerCharge.accounts] using u
  contains := fun a x s z => more ((PartnerCharge.accounts reg hh pre).contains a x s z)
  restore := by
    intro j k a x s z
    rcases z with z|⟨p,hp,h,u,v⟩
    · obtain ⟨m,l,r⟩ := (PartnerCharge.accounts reg hh pre).restore a x s z
      exact ⟨m,more l,r⟩
    refine ⟨u.2.1.1,?_,fun r => u.2.2.1 (.inr (.inr ⟨a.facts.1.1,r⟩))⟩
    simp only [expanded,hp,ite_eq_left h]
    exact .inr v
  distinct := fun a c ne _ _ => separate reg hh a c ne

end Turning
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Turning.envelopes
