import Reservations.DonorNextExactTrace

/-! # §13. Both orientations of the nonzero lower-mark high incidence -/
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


open SharedBits PartnerCharge
variable {M : J → Menu (A:=A)}
    (h : SheetsExact Z raw M)
    (adj : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (rep : D.Represented (row p)) (rq : D.Represented (row q))
    (eq : q.i = i) (hi : high p) (once : ¬twice D (row p))
include reg hh h adj e hp hq rep rq eq hi once

theorem SheetsExact.upper :
    let t := 1024 + ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)
    t ≤ (quote M j k (D.value i b) : ℝ) ∧ t ≤ (quote M k j (D.value i b) : ℝ) := by
  obtain ⟨B,f,fit,fee,_⟩ := ((h p hp rep).higherOne hi once).2
  have bound := HighExact.segment_price reg hh B adj hp hq eq e hi once f fit
  obtain ⟨m,r,y⟩ := LocalMenus.partner reg hh h.localMenus adj e hp hq rep rq eq
  have mark := (edge reg hh adj p q e).flip.owner hh eq
  rw [eq] at mark
  obtain ⟨v,u⟩ := fee (b:=b) mark ⟨k,e⟩ _ m r y
  exact ⟨bound.trans (Nat.cast_le.mpr u),bound.trans (Nat.cast_le.mpr v)⟩

theorem SheetsExact.high_price (reduced : ticks D (QSingle.excessEvent Z p k i b) ≤
    ticks D (fun x s => QSingle.excessEvent Z p k i b x s ∧ x (D.mark p.i) ≠ 0)) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  have y := h.upper reg hh adj e hp hq rep rq eq hi once
  have t := (QSingle.charge_split reg hh adj e p).trans (add_le_add_right reduced 1024)
  exact ⟨t.trans y.1,flip_price.trans (t.trans y.2)⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.SheetsExact.upper
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.SheetsExact.high_price
