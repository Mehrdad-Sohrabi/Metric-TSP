import Reservations.DonorNextOptions

/-! # §13. One ordinary representation and its optional complete pair -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


def owned (p : D.SinglePair j) := ∃ y, D.mark y = row p

def visible (_p : D.SinglePair j) (t : J) (c : Bool) :=
  ∃ y, D.mark j = D.mark y + D.value t c

structure SingleSheet where
  record : Score.Record
  upper : Score.Pick
  lower : Score.Pick
  full : Score.Pick

def SingleSheet.chosen (r : SingleSheet) (e : Entry p) :=
  if e.i = e.t then r.full else if D.ht e.t < D.ht e.i then r.upper else r.lower

def SingleSheet.plan (r : SingleSheet) (p : D.SinglePair j) : Plan p :=
  ⟨r.record, fun e => r.chosen e⟩

structure Accepts (p : D.SinglePair j) (B : RowPair D (row p)) (r : SingleSheet) : Prop where
  upper : visible p B.u B.a →
    r.upper ∈ r.record.ports ∧ Matches p B.u B.t r.upper.side.port
  lower : visible p B.t B.b →
    r.lower ∈ r.record.ports ∧ Matches p B.t B.u r.lower.side.port
  full : owned p → ∀ y, D.mark y = row p →
    r.full ∈ r.record.ports ∧ Matches p y y r.full.side.port
  main : r.upper.group = r.lower.group → multiple p
  other : owned p → r.upper.group ≠ r.full.group ∧ r.lower.group ≠ r.full.group

namespace Entry
variable (e : Entry p) (B : RowPair D (row p))

include hh
theorem decode (one : ¬twice D (row p)) : e.i = e.t ∨
    (e.i = B.u ∧ e.t = B.t ∧ e.b = B.a ∧ e.d = B.b) ∨
    (e.i = B.t ∧ e.t = B.u ∧ e.b = B.b ∧ e.d = B.a) := by
  rcases lt_trichotomy (D.ht e.i) (D.ht e.t) with lt|eq|gt
  · have h := RowPair.unique_single (⟨e.t,e.i,e.d,e.b,lt,e.sum⟩ : RowPair D (row p)) hh one B
    exact .inr (.inr ⟨congrArg RowPair.t h,congrArg RowPair.u h,congrArg RowPair.b h,congrArg RowPair.a h⟩)
  · exact .inl (D.inj eq)
  have h := RowPair.unique_single (⟨e.i,e.t,e.b,e.d,gt,e.sum.trans (add_comm _ _)⟩ : RowPair D (row p)) hh one B
  exact .inr (.inl ⟨congrArg RowPair.u h,congrArg RowPair.t h,congrArg RowPair.a h,congrArg RowPair.b h⟩)

theorem chosen_ok {r : SingleSheet} (one : ¬twice D (row p)) (a : Accepts p B r) :
    r.chosen e ∈ r.record.ports ∧ Matches p e.i e.t (r.chosen e).side.port := by
  have ne : B.t ≠ B.u := fun f => B.lt.ne (congrArg _ f)
  have vis : visible p e.i e.b := e.seen
  rcases e.decode hh B one with c|⟨f,g,h,_⟩|⟨f,g,h,_⟩
  · rw [SingleSheet.chosen,ite_eq_left c,c]
    have t := e.complete hh c
    rw [c] at t
    exact a.full ⟨_,t⟩ _ t
  · rw [SingleSheet.chosen,f,g,ite_eq_right ne.symm,ite_eq_left B.lt]
    rw [f,h] at vis
    exact a.upper vis
  rw [SingleSheet.chosen,f,g,ite_eq_right ne,ite_eq_right B.lt.not_gt]
  rw [f,h] at vis
  exact a.lower vis

theorem classified (one : ¬twice D (row p)) (r : SingleSheet) :
    (e.i = e.t ∧ r.chosen e = r.full) ∨
    (e.slot = D.value B.u B.a ∧ r.chosen e = r.upper) ∨
    (e.slot = D.value B.t B.b ∧ r.chosen e = r.lower) := by
  have ne : B.t ≠ B.u := fun f => B.lt.ne (congrArg _ f)
  rcases e.decode hh B one with c|⟨f,g,h,_⟩|⟨f,g,h,_⟩
  · exact .inl ⟨c,ite_eq_left c⟩
  · right; left
    rw [slot,SingleSheet.chosen,f,g,h,ite_eq_right ne.symm,ite_eq_left B.lt]
    exact ⟨rfl,rfl⟩
  right; right
  rw [slot,SingleSheet.chosen,f,g,h,ite_eq_right ne,ite_eq_right B.lt.not_gt]
  exact ⟨rfl,rfl⟩
end Entry

include hh
theorem Accepts.groups {r : SingleSheet} {B : RowPair D (row p)}
    (a : Accepts p B r) (one : ¬twice D (row p)) (e f : Entry p)
    (same : (r.chosen e).group = (r.chosen f).group) :
    e.slot = f.slot ∨ (row p = e.slot + f.slot ∧ multiple p) := by
  have rep : D.Represented (row p) := ⟨_,_,_,_,B.lt,B.eq⟩
  have own (x : Entry p) (h : x.i = x.t) : owned p := ⟨_,x.complete hh h⟩
  rcases e.classified hh B one r with ⟨he,u⟩|⟨he,u⟩|⟨he,u⟩ <;>
    rcases f.classified hh B one r with ⟨hf,v⟩|⟨hf,v⟩|⟨hf,v⟩ <;>
    rw [u,v] at same
  · exact e.together f hh rep he hf
  · exact ((a.other (own e he)).1 same.symm).elim
  · exact ((a.other (own e he)).2 same.symm).elim
  · exact ((a.other (own f hf)).1 same).elim
  · exact .inl (he.trans hf.symm)
  · exact .inr ⟨by rw [he,hf]; exact B.eq,a.main same⟩
  · exact ((a.other (own f hf)).2 same).elim
  · exact .inr ⟨by rw [he,hf,add_comm]; exact B.eq,a.main same.symm⟩
  exact .inl (he.trans hf.symm)

theorem Accepts.valid {r : SingleSheet} {B : RowPair D (row p)} {n : ℕ}
    (a : Accepts p B r) (one : ¬twice D (row p))
    (member : r.record ∈ Score.actual.rows (EmptyRow.col p)) (bill : Affordable p n r.record) :
    Valid p n (r.plan p) :=
  ⟨member,bill,fun e => (e.chosen_ok hh B one a).1,fun e => (e.chosen_ok hh B one a).2,
    a.groups hh one⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Accepts.valid
