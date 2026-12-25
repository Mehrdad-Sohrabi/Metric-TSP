import Reservations.ZeroNextRDoubleBalance
/-! # §13. One ordinary-edge correction, whichever side is low -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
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

variable {cost : J → J → ℝ} (o : Ordinary p q i)

def Correction (Z : D.Family) (cost : J → J → ℝ) (M : J → Menu (A:=A))
    (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) : Prop :=
  (low p → Balance Z cost M p q i b) ∧ (high p → Balance Z cost M q p i b)

include reg hh adj hp hq e o
theorem test (h : Correction Z cost M p q i b) :
    Due Z cost M j k i b ∧ Due Z cost M k j i b := by
  rcases (e.regular_main reg hh o).eq_or_lt with hi|lo
  · have y : high p := hi.symm
    have l : low q := (e.flip.regular_main reg hh o.flip).lt_of_ne (fun g => e.not_both reg hh y g.symm)
    exact (both reg hh adj.symm hq hp e.flip o.flip l (h.2 y)).symm
  exact both reg hh adj hp hq e o lo (h.1 lo)

theorem exact (h : Due Z cost M j k i b ∧ Due Z cost M k j i b) :
    Correction Z cost M p q i b := by
  refine ⟨fun l => necessary reg hh adj hp hq e o l h,fun y => ?_⟩
  have l : low q := (e.flip.regular_main reg hh o.flip).lt_of_ne (fun g => e.not_both reg hh y g.symm)
  exact necessary reg hh adj.symm hq hp e.flip o.flip l h.symm

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.test
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.exact
