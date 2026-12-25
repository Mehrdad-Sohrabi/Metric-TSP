import Reservations.DonorRoles

/-!
# §13, charging the opposite P incidence to the paired union

In addition to the complete-pair exceptions, omit a recovered
paired-union event on a P incidence. This applies also when the
other residual has a representation. The actual flow retains the
full demand, including every event omitted by the table.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical FixedShares DonorTickets SharedBits Isolated DonorGeometry
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def activeP (Z : D.Family) (j k : J) (x : Mask A) (s : J → Bool) :=
  ∃ p : D.SinglePair j, ∃ i b, Z j = .single p ∧ D.Represented (row p) ∧
    D.height (D.mark p.k) < D.ht p.i ∧ live Z j k i b x s ∧ i = p.i ∧ b = (!p.b) ∧
    Isolated.pairedUnion Z p x s

def relief (Z : D.Family) : Omitted J A := fun j k x s =>
  rescue Z j k x s ∨ activeP Z j k x s

def charged (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  billed Z j x s ∨ ∃ k, Adj Z j k ∧ activeP Z j k x s

theorem not_active (hp : Z j = .single p)
    (h : ¬(D.height (D.mark p.k) < D.ht p.i ∧ D.Represented (row p))) :
    ¬activeP Z j k x s := by
  rintro ⟨r,_,_,hr,yes,hi,_⟩
  obtain rfl := Profile.single.inj (hp.symm.trans hr)
  exact h ⟨hi,yes⟩

theorem unique_slot (hp : Z j = .single p) (h : activeP Z j k x s) :
    D.mark k = D.mark j + D.value p.i (!p.b) := by
  obtain ⟨r,i,b,hr,_,_,ev,rfl,rfl,_⟩ := h
  obtain rfl := Profile.single.inj (hp.symm.trans hr)
  exact (cancel_right ev.2.1.2.2.1).symm

theorem included {a : Omitted J A} {P Q : Port}
    (h : ∀ j k x s, a j k x s → relief Z j k x s)
    (test : RemainderTest Z a p q P Q i b) : RemainderTest Z (relief Z) p q P Q i b := by
  obtain ⟨E,sub,rate⟩ := test
  exact ⟨E,fun x s hit => sub x s ⟨hit.1,mt (h _ _ x s) hit.2.1,mt (h _ _ x s) hit.2.2⟩,rate⟩

include reg hh
theorem unique_when_represented (h : Adj Z j k) (hp : Z j = .single p)
    (yes : D.Represented (row p)) (a : relief Z j k x s) :
    D.mark k = D.mark j + D.value p.i (!p.b) := by
  rcases a with a|a
  · exact (receiving reg hh h p (a.resolve_left (ineligible hp yes))).2.1
  exact unique_slot hp a

theorem relief_unique (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l)
    (a : relief Z j k x s) (d : relief Z j l x s) : False := by
  obtain ⟨p,hp⟩ := h.is_single
  by_cases yes : D.Represented (row p)
  · exact ne (hh.inj ((unique_when_represented reg hh h hp yes a).trans
      (unique_when_represented reg hh g hp yes d).symm))
  exact exclusive reg hh h g ne (a.resolve_right (not_active hp fun z => yes z.2))
    (d.resolve_right (not_active hp fun z => yes z.2))

theorem charge_paid (pre : PrimaryRecords Z raw) (rates : Prices Z raw) (h : Adj Z j k) :
    counted D j (charged Z j) ≤ localCount Z raw j := by
  obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) h.facts.1.1
  by_cases useP : D.height (D.mark p.k) < D.ht p.i ∧ D.Represented (row p)
  · rw [rates j p hp useP.1 useP.2]
    apply le_trans _ (paired_count reg hh hp off useP.1 useP.2)
    apply counted_mono
    rintro x s ((a|⟨v,hv,event⟩)|⟨_,_,q,_,_,hq,_,_,_,_,_,pay⟩)
    · exact .inl a
    · exact .inr (active reg hh hv hp (event.resolve_left (ineligible hp useP.2)))
    obtain rfl := Profile.single.inj (hp.symm.trans hq)
    exact pay
  apply le_trans _ (paid reg hh pre rates h)
  apply counted_mono
  rintro x s (pay|⟨_,_,a⟩)
  · exact pay
  exact (not_active hp useP a).elim

def relief_accounts (reg : D.Regular) (hh : D.Distinct) (pre : PrimaryRecords Z raw) :
    Envelopes Z (Isolated.revise Z raw) (relief Z) where
  cap := charged Z
  paid := charge_paid reg hh (revise_records reg hh pre) (fun _ _ hz hi rep => revise_paired raw hz hi rep)
  contains := fun _ _ _ a => .inl (.inl a)
  restore := by
    intro j k h x s a
    rcases a with a|a
    · exact ⟨(no_primary h a).1,.inl (.inr ⟨_,h,a⟩),(no_primary h a).2⟩
    have ch : charged Z j x s := .inr ⟨k,h,a⟩
    obtain ⟨_,_,_,_,_,_,ev,_⟩ := a
    exact ⟨ev.2.1.1,ch,fun t => ev.2.2.1 (.inr (.inr ⟨h.facts.1.1,t⟩))⟩
  distinct := fun h g ne _ _ => relief_unique reg hh h g ne

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.relief_accounts
