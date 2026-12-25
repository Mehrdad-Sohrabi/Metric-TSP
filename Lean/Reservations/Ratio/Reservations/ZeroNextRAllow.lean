import Reservations.ZeroNextRTrigger
/-! # §13. The two exceptional forms do not require a positive-sign invoice -/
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

include e also
theorem forbidden (h : D.mark i = D.value p.i p.b + (D.value q.i q.b + D.mark q.i)) : False := by
  apply also.2.2.1
  refine ⟨i,!b,?_⟩
  have eq := e.right
  rw [row] at eq
  have g := (cancel_right eq.symm).symm
  rw [g,←D.mark_partner i b,h]
  ac_rfl

include o yes live₀ tri hp hh
theorem available (pos : s p.k = p.c) (nz : x (D.mark p.i) ≠ 0)
    (B : RowPair D (row p)) (r : LowerOne.Form) (fit : r.fits B) : r.block ≠ true := by
  intro block
  have rel := aligned hh e o yes.2.1 B
  have u := tri.2.1
  have v := tri.2.2.1
  have w := live₀.2.1.2.2.2.2.1
  have off := (open_lower hp live₀ tri pos).2 nz
  cases r <;> try contradiction
  · have g : D.mark B.u = D.mark p.i + D.mark B.t := by
      simpa [Form.fits,Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
    have r := congrArg x g
    rw [map_add] at r
    unfold Aligned at rel
    split at rel <;> obtain ⟨bu,ba,bt,bb⟩ := rel <;> rw [bu,bt,u,v,add_zero] at r <;> exact nz r.symm
  have g : D.mark B.u = D.value p.i p.b + (D.value B.t B.b + D.mark B.t) := by
    simpa [Form.fits,Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
  unfold Aligned at rel
  split at rel <;> obtain ⟨bu,ba,bt,bb⟩ := rel <;> rw [bu,bt,bb] at g
  · exact forbidden e also g
  have r := congrArg x g
  rw [map_add,map_add,u,v,w,zero_add,add_zero] at r
  exact off r.symm

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.available
