import Reservations.ZeroNextROrder
/-! # §13. Pricing ordinary edges in both directions by the same grid -/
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

def Paid (Z : D.Family) (M : J → Menu (A:=A))
    (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) :=
  ticks D (event Z p q i b) ≤ (quote M j k (D.value i b) : ℝ) ∧
  ticks D (event Z q p i b) ≤ (quote M k j (D.value i b) : ℝ)

theorem pay {n : ℕ} {P Q : Port} (bound : ticks D (event Z p q i b) ≤ (n:ℝ))
    (a : same ((M j).pick (D.value i b)).side.port P)
    (c : same ((M k).pick (D.value i b)).side.port Q) (ok : meet n P Q) : Paid Z M p q i b := by
  unfold Paid quote
  rw [a.weight c,c.weight a,ok.1,ok.2]
  exact ⟨bound,(ticks_mono fun _ _ h => swap h).trans bound⟩

variable (o : Ordinary p q i) (once : ¬twice D (row p)) (one : ¬twice D (row q))
    (lo : low p) (first : LowerOne.Exact p (M j))

include reg hh hp hq e o once one lo first

theorem low_low (peer : low q) (second : LowerOne.Exact q (M k)) : Paid Z M p q i b := by
  obtain ⟨r,u,B,a,_,m⟩ := first
  obtain ⟨t,v,C,c,_,w⟩ := second
  have lt := below reg hh lo B
  have no := unpaired reg hh e o once lo
  have up := up_low reg hh e o lo peer
  have up' := up_low reg hh e.flip o.flip peer lo
  have al := aligned hh e o once B
  have al' := aligned hh e.flip o.flip one C
  rw [up] at al
  rw [up'] at al'
  refine pay (M:=M) (P:=lowRef true r.label.form) (Q:=lowRef true t.label.form)
    (count reg hh hp hq e lt no a al) ?_ ?_ ?_
  · rw [m,portAt hh e o,up]
    exact low_profile r u true
  · rw [w,portAt hh e.flip o.flip,up']
    exact low_profile t v true
  obtain ⟨bu,_,bt,bb⟩ := al
  obtain ⟨cu,_,ct,cb⟩ := al'
  have g := from_low c
  rw [cu,←bu] at g
  apply low_meet
  apply same_relation (up:=true) (OneLow.basis_indep B hh lt no) (from_low a) g
  intro z
  rw [OneLow.basis,OneLow.basis,bt,bb,ct,cb]
  exact pair_switch D _ _ _ _ _

theorem low_high (peer : high q) (second : HighExact.Exact q (M k)) : Paid Z M p q i b := by
  obtain ⟨r,u,B,a,_,m⟩ := first
  obtain ⟨t,v,C,c,_,w⟩ := second
  have lt := below reg hh lo B
  have no := unpaired reg hh e o once lo
  have dn := down_high reg hh e o lo peer
  have al := aligned hh e o once B
  have al' := aligned hh e.flip o.flip one C
  rw [dn] at al
  let other := decide (D.ht p.i < D.ht i)
  refine pay (M:=M) (P:=lowRef false r.label.form) (Q:=highRef other t.label.form)
    (count reg hh hp hq e lt no a al) ?_ ?_ ?_
  · rw [m,portAt hh e o,dn]
    exact low_profile r u false
  · rw [w,portAt hh e.flip o.flip]
    exact high_profile t v other
  obtain ⟨bu,_,bt,bb⟩ := al
  have g := from_high c
  rw [←bu] at g
  apply high_meet
  apply same_relation (up:=other) (OneLow.basis_indep B hh lt no) (from_low a) g
  intro z
  rw [OneLow.basis,OneHigh.rows,bt,bb]
  change Aligned C p i b other at al'
  unfold Aligned at al'
  split at al' <;> rename_i d <;> obtain ⟨cu,ca,ct,cb⟩ := al' <;> rw [cu,ca,ct,cb,turn]
  · rw [ite_eq_left d]
    exact pair_switch D _ _ _ _ _
  rw [ite_eq_right d]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.low_low
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.low_high
