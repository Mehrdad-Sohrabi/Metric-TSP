import Reservations.ZeroNextRPaid
/-! # §13. The blocked low rows cannot need the positive-sign surcharge -/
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
    (live₀ : live Z j k i b x s) (tri : Isolated.activeTriple p q.i i q.b b x s)

include live₀ hp tri
theorem open_lower (pos : s p.k = p.c) : (x (D.mark p.i) = 0 → s p.i ≠ p.b) ∧
    (x (D.mark p.i) ≠ 0 → x (D.value p.i p.b) ≠ 0) := by
  have z := live₀.2.1.1
  rw [p.pair,map_add] at z
  have top := add_left_cancel (z.trans (double_zero _).symm)
  have off : ownCover (x (D.value p.i p.b)) (x (D.mark p.i))
      (decide (s p.k = p.c)) (decide (s p.i = p.b)) ≠ true := by
    intro a
    apply live₀.2.2.1
    left
    rw [hp]
    exact owner_paid p x s top rfl tri.1 a
  constructor
  · intro d h
    exact off (by simp [ownCover,d,pos,h])
  intro d u
  exact off (by simp [ownCover,u,d,pos])

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
