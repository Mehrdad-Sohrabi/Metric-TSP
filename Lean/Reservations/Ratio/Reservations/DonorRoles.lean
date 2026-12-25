import Reservations.DonorZeroLabels

/-! # §13, represented flag and opposite P incidence for an empty row -/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical FixedShares DonorTickets SharedBits Isolated DonorGeometry
set_option maxHeartbeats 4700000
set_option maxRecDepth 22000
set_option linter.unusedSectionVars false

def flag (P : Port) : Bool :=
  !(P.role == .P && !P.represented) || (P.cat != 2 && 1024 ≤ P.total)

theorem columns_checked (I : Bool) : ((checkedColumns.ports I).all flag) = true := by
  cases I <;> decide +kernel

theorem validP {r : Score.Record} {v : Score.Pick} {I : Bool}
    (listed : r ∈ Score.actual.rows I) (used : v ∈ r.ports)
    (role : v.side.port.role = .P) (repr : v.side.port.represented = false) :
    oppositeP v.side.port := by
  have mem : v.side.port ∈ checkedColumns.ports I := by
    rw [← Score.actual.same]
    exact List.mem_map.mpr ⟨v.side,Score.mem listed used,rfl⟩
  have h := List.all_eq_true.mp (columns_checked I) _ mem
  exact ⟨role,repr,by simpa [flag,role,repr,show (Role.P == Role.P) = true by rfl] using h⟩

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} (reg : D.Regular) (hh : D.Distinct)

include reg hh
theorem opposite_slot (h : Adj Z j k) (un : ¬D.Represented (row q)) (p : D.SinglePair j) :
    singletonRow D j k = D.value p.i (!p.b) ∧ ¬D.Represented (D.mark p.i) := by
  obtain ⟨i,b,e⟩ := linked_repr h.symm.link
  obtain ⟨eq,opp,mark⟩ := complete reg hh h.symm p un e
  rw [eq,opp,Bool.not_not,←mark,singletonRow,add_comm,cancel_left e]
  exact ⟨rfl,un⟩

theorem at_empty (h : Adj Z j k) (hp : Z j = .single p)
    (un : ¬D.Represented (row p)) (e : D.mark j = D.mark k + D.value i b)
    (q : D.SinglePair k) (P : Port) :
    RemainderTest Z (rescue Z) p q (label (col p) (sign D j k)).side.port P i b := by
  let E := remainder Z (rescue Z) j k i b
  have r := role (assigned (col p) (upper p) (sign D j k))
  refine ⟨E,fun _ _ a => a,?_⟩
  rw [r.2.2,Bool.true_or,ite_eq_left rfl,r.2.1]
  exact_mod_cast remaining_1024 reg hh h hp un e

theorem to_empty (h : Adj Z j k) (hq : Z k = .single q)
    (un : ¬D.Represented (row q)) (e : D.mark j = D.mark k + D.value i b)
    (p : D.SinglePair j) {P : Port} (m : oppositeP P) :
    RemainderTest Z (rescue Z) p q P (label (col q) (sign D k j)).side.port i b := by
  let E := remainder Z (rescue Z) k j i b
  have r := role (assigned (col q) (upper q) (sign D k j))
  refine ⟨E,fun _ _ a => a.flip,?_⟩
  rw [r.2.2,Bool.or_true,ite_eq_left rfl]
  exact (remaining_1024 reg hh h.symm hq un (cancel_right e).symm).trans
    (by exact_mod_cast m.2.2.2)

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.validP
