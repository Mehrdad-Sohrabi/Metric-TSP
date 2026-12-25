import Reservations.PortLowBudget

/-! # §13. Joint accounting for the D charge in either height order
The original charges and the new charges are on disjoint types of
vertices. Every new charge at an owner determines the neighbor uniquely.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Finset Parity Classical FixedShares SharedBits
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def debitD (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  ∃ p : D.SinglePair j, ∃ i b, Z j = .single p ∧ lowPair p ∧
    live Z j k i b x s ∧ D.value i b = D.mark p.k + D.mark p.i ∧
    x (D.mark p.k) = 0 ∧ s p.i = p.b

def omitAt (Z : D.Family) : Omitted J A :=
  fun j k x s => Switched.used Z j k x s ∨ debitD Z j k x s

def cap (Z : D.Family) (j : J) : SharedBits.Event J A :=
  match Z j with
  | .single q => if lowPair q then unionAt Z q else Switched.invoice Z j
  | _ => Switched.invoice Z j

theorem debit_info (adj : Adj Z j k) (hp : Z j = .single p) (a : debitD Z j k x s) :
    lowPair p ∧ D.mark k = D.mark j + (D.mark p.k + D.mark p.i) ∧
      x (D.mark j) = 0 ∧ extra Z p x s := by
  obtain ⟨r,i,b,hr,low,hit,link,act,sg⟩ := a
  obtain rfl := Profile.single.inj (hp.symm.trans hr)
  have lower := hit.2.1.2.2.2.2.1
  rw [link,map_add,act,zero_add] at lower
  have slot := hit.2.1.2.2.1
  rw [link] at slot
  exact ⟨low,(cancel_right slot).symm,hit.2.1.1,fun off => hit.2.2.1 (.inl off),act,lower,sg,
    Switched.opposite_sign adj hp hit act lower sg,i,b,link.symm,hit.2.1.2.2.2.1,hit.2.1.2.2.2.2.2⟩

include reg hh
theorem disjoint (a : Adj Z j k) (hp : Z j = .single p) (low : lowPair p) :
    ¬Switched.used Z j k x s := by
  have rep := low_rep reg hh low
  rintro ((u|u)|u)
  · exact low.1.asymm (EmptyRow.receiving reg hh a p (u.resolve_left (EmptyRow.ineligible hp rep))).2.2
  · exact EmptyRow.not_active hp (fun h => low.1.asymm h.1) u
  · exact low.1.asymm (Switched.facts hp u).2.1

theorem distinct (a : Adj Z j k) (c : Adj Z j l) (ne : k ≠ l)
    (u : omitAt Z j k x s) (v : omitAt Z j l x s) : False := by
  obtain ⟨p,hp⟩ := a.is_single
  rcases u with u|u <;> rcases v with v|v
  · exact Switched.separate reg hh a c ne u v
  · exact disjoint reg hh a hp (debit_info c hp v).1 u
  · exact disjoint reg hh c hp (debit_info a hp u).1 v
  · exact ne (hh.inj ((debit_info a hp u).2.1.trans (debit_info c hp v).2.1.symm))

def accounts (reg : D.Regular) (hh : D.Distinct) (pre : PrimaryRecords Z raw) :
    Envelopes Z (Isolated.revise Z (changeAt Z raw)) (omitAt Z) where
  cap := cap Z
  paid := by
    intro j k h
    obtain ⟨p,hp⟩ := h.is_single
    by_cases lo : lowPair p
    · have rep := low_rep reg hh lo
      rw [local_single _ p hp,change_eq reg hh hp lo,firstCount,ite_eq_left rep]
      simpa only [cap,hp,ite_eq_left lo,Isolated.counted] using low_bound reg hh hp lo
    have e := (Switched.accounts reg hh pre).paid h
    rw [local_single _ p hp] at e ⊢
    simpa only [cap,hp,ite_eq_right lo,Isolated.revise,changeAt,Switched.accounts] using e
  contains := by
    intro j k h x s z
    obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) h.facts.1.1
    simp only [cap,hp]
    split
    next lo => exact .inl (preliminary_contains reg hh p hp off (low_rep reg hh lo) z)
    exact .inl (.inl (.inl z))
  restore := by
    intro j k h x s z
    obtain ⟨p,hp⟩ := h.is_single
    simp only [cap,hp]
    rcases z with z|z
    · rw [ite_eq_right (fun lo => disjoint reg hh h hp lo z)]
      exact (Switched.accounts reg hh pre).restore h x s z
    obtain ⟨lo,_,act,ev⟩ := debit_info h hp z
    rw [ite_eq_left lo]
    obtain ⟨_,_,_,_,_,hit,_⟩ := z
    exact ⟨act,.inr ev,fun r => hit.2.2.1 (.inr (.inr ⟨h.facts.1.1,r⟩))⟩
  distinct := fun a c ne _ _ => distinct reg hh a c ne

end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.accounts
