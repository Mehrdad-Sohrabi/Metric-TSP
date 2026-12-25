import Reservations.DonorNextDoubleLabels
import Reservations.QSinglePays

/-! # §13. The selected Q choice in a double record -/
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


namespace DoubleSheet
variable {B : ResidualPair D (row p)}

def Rate (p : D.SinglePair j) (m : Menu (A:=A)) (n : ℕ) : Prop :=
  ∀ {i b}, row p = D.mark i → (∃ y, D.mark j = D.mark y + D.value i b) →
    QSingle.Pays (EmptyRow.col p) (m.pick (D.value i b)).side.port n

theorem q_lookup (hh : D.Distinct) (B : ResidualPair D (row p)) (r : DoubleSheet)
    (own : row p = D.mark i) (see : ∃ y, D.mark j = D.mark y + D.value i b) :
    (r.plan B).menu.pick (D.value i b) = r.full := by
  let e : Entry p := ⟨i,i,b,!b,own.trans ((D.partner i b).symm.trans (add_comm _ _)),see⟩
  rw [show (r.plan B).menu.pick (D.value i b) = (r.plan B).atPort e from (r.plan B).pick hh e]
  exact ite_eq_left (show e.i = e.t from rfl)

theorem rated (reg : D.Regular) (hh : D.Distinct) (tw : twice D (row p))
    (B : ResidualPair D (row p)) {n : ℕ}
    (m : QSingle.Pays (which p).info.col (which p).table.full.side.port n) :
    Rate p (((which p).table.plan B).menu) n := by
  intro i b own see
  rw [q_lookup hh B _ own see,←(data reg hh tw).1]
  exact m

set_option maxHeartbeats 7000000 in
theorem pair_payment (f : Form) (mate : f.info.mate = true) :
    QSingle.Pays f.info.col f.table.full.side.port 1056 := by
  apply QSingle.pays
  cases f <;> first | contradiction | decide +kernel

theorem paired_rate (reg : D.Regular) (hh : D.Distinct) (tw : twice D (row p))
    (pr : paired p) (B : ResidualPair D (row p)) :
    Rate p (((which p).table.plan B).menu) 1056 := by
  apply rated reg hh tw B
  apply pair_payment
  rw [which,ite_eq_left (low_pair reg hh pr tw),ite_eq_left pr]
  split <;> rfl

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.paired_rate
