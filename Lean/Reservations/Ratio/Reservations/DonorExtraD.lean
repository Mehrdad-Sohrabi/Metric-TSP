import Reservations.DonorQHigh

/-!
# §13, accounting for the other member of a distinct-index pair

One orientation pays the D exception and the other can pay the P
exception. Thus an unowned row with two incidences never needs to
spend the paired-union credit twice on the same sign assignment.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Switched
open Finset Parity Classical FixedShares SharedBits Isolated DonorGeometry EmptyRow
set_option maxHeartbeats 3100000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def activeD (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  ∃ p : D.SinglePair j, ∃ i b, Z j = .single p ∧ D.Represented (row p) ∧
    D.height (D.mark p.k) < D.ht p.i ∧ live Z j k i b x s ∧
    D.value i b = D.mark p.k + D.mark p.i ∧ s p.i = p.b ∧ Isolated.pairedUnion Z p x s

def used (Z : D.Family) : Omitted J A := fun j k x s =>
  relief Z j k x s ∨ activeD Z j k x s

def invoice (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  charged Z j x s ∨ ∃ k, Adj Z j k ∧ activeD Z j k x s

theorem facts (hp : Z j = .single p) (h : activeD Z j k x s) :
    D.Represented (row p) ∧ D.height (D.mark p.k) < D.ht p.i ∧ s p.i = p.b ∧
    D.mark k = D.mark j + (D.mark p.k + D.mark p.i) ∧ Isolated.pairedUnion Z p x s := by
  obtain ⟨r,i,b,hr,yes,hi,ev,eq,sign,t⟩ := h
  obtain rfl := Profile.single.inj (hp.symm.trans hr)
  refine ⟨yes,hi,sign,?_,t⟩
  rw [←eq,cancel_right ev.2.1.2.2.1]

theorem real (h : used Z j k x s) : ∃ i b, live Z j k i b x s := by
  rcases h with (h|⟨_,i,b,_,_,_,ev,_⟩)|⟨_,i,b,_,_,_,ev,_⟩
  · exact genuine h
  · exact ⟨i,b,ev⟩
  exact ⟨i,b,ev⟩

include reg hh
theorem cannot_both (h : Adj Z j k) (g : Adj Z j l)
    (a : relief Z j k x s) (u : activeD Z j l x s) : False := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨rep,_,sg,_⟩ := facts hp u
  have link := unique_when_represented reg hh h hp rep a
  obtain ⟨i,b,ev⟩ := real (.inl a)
  have val := add_left_cancel ((cancel_right ev.2.1.2.2.1).trans link)
  obtain ⟨rfl,op⟩ := value_inj hh val
  have sg' := ev.2.1.2.2.2.2.2
  rw [op,sg] at sg'
  cases e : p.b <;> simp [e] at sg'

theorem separate (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l)
    (a : used Z j k x s) (u : used Z j l x s) : False := by
  obtain ⟨p,hp⟩ := h.is_single
  rcases a with a|a <;> rcases u with u|u
  · exact relief_unique reg hh h g ne a u
  · exact cannot_both reg hh h g a u
  · exact cannot_both reg hh g h u a
  exact ne (hh.inj ((facts hp a).2.2.2.1.trans (facts hp u).2.2.2.1.symm))

theorem paid (pre : PrimaryRecords Z raw) (rates : Prices Z raw) (h : Adj Z j k) :
    counted D j (invoice Z j) ≤ localCount Z raw j := by
  obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) h.facts.1.1
  by_cases can : D.height (D.mark p.k) < D.ht p.i ∧ D.Represented (row p)
  · rw [rates j p hp can.1 can.2]
    apply le_trans _ (paired_count reg hh hp off can.1 can.2)
    apply counted_mono
    rintro x s (ch|⟨_,_,u⟩)
    · rcases ch with (pay|⟨v,hv,event⟩)|⟨_,_,q,_,_,hq,_,_,_,_,_,t⟩
      · exact .inl pay
      · exact .inr (active reg hh hv hp (event.resolve_left (ineligible hp can.2)))
      obtain rfl := Profile.single.inj (hp.symm.trans hq)
      exact t
    exact (facts hp u).2.2.2.2
  apply le_trans _ (charge_paid reg hh pre rates h)
  apply counted_mono
  rintro x s (ch|⟨_,_,u⟩)
  · exact ch
  exact (can ⟨(facts hp u).2.1,(facts hp u).1⟩).elim

def accounts (reg : D.Regular) (hh : D.Distinct) (pre : PrimaryRecords Z raw) :
    Envelopes Z (Isolated.revise Z raw) (used Z) where
  cap := invoice Z
  paid := paid reg hh (revise_records reg hh pre) (fun _ _ hz hi rep => revise_paired raw hz hi rep)
  contains := fun _ _ _ a => .inl (.inl (.inl a))
  restore := by
    intro j k h x s a
    obtain ⟨i,b,ev⟩ := real a
    refine ⟨ev.2.1.1,?_,fun t => ev.2.2.1 (.inr (.inr ⟨h.facts.1.1,t⟩))⟩
    rcases a with (a|a)|a
    · exact .inl (.inl (.inr ⟨k,h,a⟩))
    · exact .inl (.inr ⟨k,h,a⟩)
    exact .inr ⟨k,h,a⟩
  distinct := fun h g ne _ _ => separate reg hh h g ne

end Reservations.Selection.System.Transfer.Switched
#print axioms Reservations.Selection.System.Transfer.Switched.accounts
