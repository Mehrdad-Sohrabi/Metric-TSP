import Reservations.DonorNextPaired
import Reservations.PortLowBudget

/-! # §13. Attaching the paired lookup to the actual path budgets -/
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


namespace Paired
open PartnerCharge

def current (Z : D.Family) (raw : J → ℕ) (p : D.SinglePair j) :=
  firstCount p (Isolated.revise Z (changeAt Z raw) j)

include reg hh
theorem actual_cap (hp : Z j = .single p) (rep : D.Represented (row p))
    (once : ¬twice D (row p)) (pair : paired p) (raw : J → ℕ) :
    current Z raw p = (style p).data.capacity (decide (owned p)) := by
  have info := codes reg hh rep pair 0
  rw [current,firstCount,ite_eq_left rep,Data.capacity,info.cat]
  rcases separated hh pair reg with lo|hi
  · have c := (cat_zero rep).mpr lo
    rw [change_eq reg hh hp ⟨lo,pair⟩ raw,boundAt, ite_eq_right once,c]
    by_cases a : ∃ y, D.mark y = row p <;> simp [owned,a]
  have nz : category p ≠ 0 := fun t => hi.not_gt ((cat_zero rep).mp t)
  rw [Isolated.revise_on _ hp hi rep]
  by_cases a : ∃ y, D.mark y = row p <;> simp [Isolated.pairedBudget,owned,nz,a]

theorem physical (hp : Z j = .single p) (rep : D.Represented (row p))
    (once : ¬twice D (row p)) (pair : paired p) (raw : J → ℕ) :
    Realizes p (current Z raw p) (((sheet p).plan p).menu) :=
  (valid reg hh rep once pair (actual_cap reg hh hp rep once pair raw).le).realizes hh

theorem physical_main (hp : Z j = .single p) (rep : D.Represented (row p))
    (hi : D.height (D.mark p.k) < D.ht p.i) (raw : J → ℕ) :
    Realizes p (current Z raw p) (((sheet p).plan p).menu) :=
  physical reg hh hp rep (one_main reg hh hi) (high_paired p reg hh hi rep) raw

end Paired

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.physical
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.physical_main
