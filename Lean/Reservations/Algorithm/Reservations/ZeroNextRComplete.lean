import Reservations.ZeroNextRCharge
import Reservations.QSingleCredits

/-! # §13. No ordinary incidence between two unique representations remains -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {raw : J → ℕ}

include reg hh e
theorem eligible (o : Ordinary p q i) (once : ¬twice D (row p)) (rep : D.Represented (row p)) :
    Eligible p := by
  rcases (e.regular_main reg hh o).eq_or_lt with hi|lo
  · exact ⟨rep,once,HigherOne.regular hi.symm reg hh,.inr hi.symm⟩
  exact ⟨rep,once,unpaired reg hh e o once lo,.inl lo⟩

include adj hp hq
theorem price (sel : SheetsExact Z raw M) (o : Ordinary p q i)
    (once : ¬twice D (row p)) (one : ¬twice D (row q))
    (rp : D.Represented (row p)) (rq : D.Represented (row q)) :
    adjusted Z (paid Z raw) j k ≤ (quote M j k (D.value i b) : ℝ) := by
  have yes := eligible reg hh e o once rp
  have also := eligible reg hh e.flip o.flip one rq
  have z := both_paid reg hh hp hq e o sel once one rp rq
  apply (actual_cost reg hh adj e.slot).trans
  exact (ticks_mono fun _ _ v => residual hh hp hq e o yes also v).trans z.1

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.price
