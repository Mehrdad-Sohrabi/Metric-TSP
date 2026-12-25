import Reservations.PortHall
/-! # The common lower bound on the two directional P,Q prices
A represented Q can need the smaller tariff only in category 5.
This test is independent of any as-yet unproved histogram match.
-/
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Classical DonorTickets
set_option maxRecDepth 25000
set_option maxHeartbeats 27000000

def roleP (p : Port) := p.role == .P && p.represented
def roleQ (p : Port) := p.role == .Q && p.cat != 5 && p.reps > 0
def checkPQ (L : List Port) : Bool :=
  let first := L.filter roleP
  let last := L.filter roleQ
  first.all fun p => last.all fun q => decide (1024 ≤ p.weight q) && decide (1024 ≤ q.weight p)

theorem paidPQ (I : Bool) : checkPQ (checkedColumns.ports I) = true := by
  cases I <;> decide +kernel

theorem tablePQ {P Q : Port} {I : Bool}
    (m : P ∈ checkedColumns.ports I) (n : Q ∈ checkedColumns.ports I)
    (a : P.role = .P) (yes : P.represented = true) (b : Q.role = .Q)
    (off : Q.cat ≠ 5) (pos : 0 < Q.reps) : 1024 ≤ P.weight Q ∧ 1024 ≤ Q.weight P := by
  have u := List.all_eq_true.mp (paidPQ I) P (List.mem_filter.mpr ⟨m,by simp [roleP,a,yes,show (Role.P == Role.P) = true by rfl]⟩)
  have t := List.all_eq_true.mp u Q (List.mem_filter.mpr ⟨n,by simp [roleQ,b,off,pos,show (Role.Q == Role.Q) = true by rfl]⟩)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using t
end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.tablePQ
