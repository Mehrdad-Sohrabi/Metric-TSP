import Reservations.QHighOpposite
import Reservations.DonorNextExactPaid
import Reservations.QGeneralFlow
/-! # §13. Higher-side complete pairs at category five -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

variable {cost : J → J → ℝ}
include reg hh
theorem SheetsExact.large (v : SheetsExact Z raw M)
    (cover : ∀ {j k}, Adj Z j k → adjusted Z cost j k ≤ adjusted Z (credits Z raw) j k)
    (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rp : D.Represented (row p)) (rq : D.Represented (row q)) (t : q.i = i)
    (hi : high p) (one : ¬twice D (row p)) (big : D.height (D.mark p.k) < D.ht i) :
    Due Z cost M j k i b ∧ Due Z cost M k j i b := by
  have E := edge reg hh h p q e
  have sub := CompleteIncidence.high_sub reg hh h hp hq t (E.flip.p_ne hh t) hi big
  have a := paid_both (raw:=raw) hh h e (v.high_price reg hh h e hp hq rp rq t hi one sub)
  exact ⟨(cover h).trans a.1,(cover h.symm).trans a.2⟩

theorem below_if_high (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (p : D.SinglePair j) (q : D.SinglePair k) (t : q.i = i)
    (hi : high p) (small : ¬ D.height (D.mark p.k) < D.ht i) :
    lowPair q ∧ D.mark q.k + D.mark q.i = D.value p.i p.b := by
  have E := edge reg hh h p q e
  have pair := E.flip.lower hh t
  have ne : D.ht i ≠ D.height (D.mark p.k) := by
    intro eq
    exact E.flip.p_exclusive hh t (D.inj (hi.symm.trans eq.symm))
  have lt := lt_of_le_of_ne (le_of_not_gt small) ne
  exact ⟨⟨by rw [t,←E.same];exact lt,⟨_,_,pair⟩⟩,pair⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.SheetsExact.large
