import Reservations.ZeroNextRAllow
import Reservations.DonorNextExactSelection
/-! # §13. Charging actual R/R singleton edges after the ordinary invoice -/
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
theorem excluded (hit : remainder Z (taken Z) j k i b x s) :
    ¬Isolated.activeTriple p q.i i q.b b x s := by
  intro tri
  have covered (a : extra p x s) : False :=
    hit.2.1 ⟨p,q,i,b,hp,hq,yes,also,o,hit.1,tri,a⟩
  by_cases pos : s p.k = p.c
  swap
  · exact covered (.inl pos)
  by_cases z : x (D.mark p.i) = 0
  swap
  · exact covered (.inr ⟨z,.inr (available hh hp e o yes also hit.1 tri pos z)⟩)
  have low := (open_lower hp hit.1 tri pos).1 z
  have upper : s q.k = !q.c := by rw [←e.same,←e.opposite,pos]
  have neg : s q.k ≠ q.c := by rw [upper];cases q.c <;> decide
  apply hit.2.2
  refine ⟨q,p,i,b,hq,hp,also,yes,o.flip,hit.1.swap,
    ⟨by rw [←e.same];exact tri.1,z,tri.2.2.1,?_⟩,.inl neg⟩
  rw [evenSigns,decide_eq_true upper,decide_eq_false low,decide_eq_true hit.1.2.1.2.2.2.2.2]
  decide

theorem residual (hit : remainder Z (taken Z) j k i b x s) : event Z p q i b x s :=
  ⟨hit.1,excluded hh hp hq e o yes also hit,excluded hh hq hp e.flip o.flip also yes hit.flip⟩

omit yes also in
theorem edge_adjusted (adj : Adj Z j k) (yes : Eligible p) (also : Eligible q)
    (z : Paid Z M p q i b) :
    adjusted Z (ticket D (taken Z)) j k ≤ (quote M j k (D.value i b) : ℝ) :=
  (adjusted_upper hh adj e.slot (taken Z)).trans
    ((ticks_mono fun _ _ v => residual hh hp hq e o yes also v).trans z.1)

variable {raw : J → ℕ} (sel : SheetsExact Z raw M)

omit yes also
include reg sel
theorem both_paid (once : ¬twice D (row p)) (one : ¬twice D (row q))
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
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.both_paid
