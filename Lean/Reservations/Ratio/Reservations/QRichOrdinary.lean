import Reservations.QRichFlow
/-! # §13. The same ordinary estimates hold with the high-double substitutions -/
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

variable (o : Ordinary p q i) (yes : Eligible p) (also : Eligible q)

include hp hq e o yes also hh
variable {raw : J → ℕ} (sel : SheetsRich Z raw M)

omit yes also
include reg sel
theorem rich_paid (once : ¬twice D (row p)) (one : ¬twice D (row q))
    (rep : D.Represented (row p)) (rep' : D.Represented (row q)) :
    Paid Z M p q i b := by
  rcases (e.regular_main reg hh o).eq_or_lt with hi|lo
  · have y : high p := hi.symm
    have l : low q := (e.flip.regular_main reg hh o.flip).lt_of_ne (fun g => e.not_both reg hh y g.symm)
    have no := unpaired reg hh e.flip o.flip one l
    exact And.symm (low_high reg hh hq hp e.flip o.flip one once l
      ((sel q hq rep').lowerOne l one no).2 y ((sel p hp rep).higherOne y once).1)
  have no := unpaired reg hh e o once lo
  have f := ((sel p hp rep).lowerOne lo once no).2
  rcases (e.flip.regular_main reg hh o.flip).eq_or_lt with hi'|l
  · exact low_high reg hh hp hq e o once one lo f hi'.symm ((sel q hq rep').higherOne hi'.symm one).1
  have no' := unpaired reg hh e.flip o.flip one l
  exact low_low reg hh hp hq e o once one lo f l ((sel q hq rep').lowerOne l one no').2


end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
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
include adj hp hq
theorem rich_price (sel : SheetsRich Z raw M) (o : Ordinary p q i)
    (once : ¬twice D (row p)) (one : ¬twice D (row q))
    (rp : D.Represented (row p)) (rq : D.Represented (row q)) :
    adjusted Z (paid Z raw) j k ≤ (quote M j k (D.value i b) : ℝ) := by
  have yes := eligible reg hh e o once rp
  have also := eligible reg hh e.flip o.flip one rq
  have z := rich_paid reg hh hp hq e o sel once one rp rq
  apply (actual_cost reg hh adj e.slot).trans
  exact (ticks_mono fun _ _ v => residual hh hp hq e o yes also v).trans z.1

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.rich_price
