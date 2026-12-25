import Reservations.DonorAdvanceSkyArchive

/-! # §13. High complete-pair costs at the chosen shape

For a paired double on the other side, also tally the two orientations
of the first lower slot. This is where the extra 112 units enter the
conditional bound before division by two.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)
open HighSpread

def reflected (u : Shape) (y : F) : F :=
  u.form y y 0 y 0

def bitH (u : Shape) : F := u.form 0 0 1 0 0
def bitK (u : Shape) : F := u.form 0 0 0 0 1

theorem sameD (u : Shape) : ∀ z : PanelState,
    z none = z (some 0) → z (some 0) = z (some 2) →
    HighDouble.form (reflected u 1) (bitH u) (bitK u) z = u.read z := by
  cases u <;> decide +kernel

set_option maxHeartbeats 24000000 in
private theorem narrow : ∀ h k : F,
    HighDouble.amount 0 h k ≤ 64 ∧ SpreadTwo.amount 0 h k ≤ 112 + 64 := by
  decide +kernel

set_option maxHeartbeats 200000 in
theorem complete_grid (u : Shape) :
    HighDouble.amount (reflected u 1) (bitH u) (bitK u) ≤ (kind (some u)).extra ∧
    SpreadTwo.amount (reflected u 1) (bitH u) (bitK u) ≤ 112 + (kind (some u)).extra := by
  have key : (kind (some u)).extra = 72 ∨
      (kind (some u)).extra = 64 ∧ reflected u 1 = 0 ∨
      (kind (some u)).extra = 40 ∧ reflected u 1 = 1 ∧ bitH u = 1 ∧ bitK u = 1 := by
    cases u <;> decide +kernel
  rcases key with a|⟨a,b⟩|⟨a,b,c,d⟩
  · rw [a]
    exact ⟨HighDouble.worst _ _ _,SpreadTwo.worst _ _ _⟩
  · rw [a,b]
    exact narrow _ _
  rw [a,b,c,d]
  exact ⟨HighDouble.special.le,SpreadTwo.special.le⟩

set_option maxHeartbeats 19000000 in
theorem special_price (u : Kind) (m : Mode) (col : m.form.info.col = false) :
    let port := (sheet u m).full.side.port
    2160 + u.extra ≤ 2 * port.weight Absent.p11 ∧
    2160 + u.extra ≤ 2 * Absent.p11.weight port := by
  cases u <;> cases m <;> first | contradiction | decide +kernel

variable (a : Adj Z k j) (hq : Z k = .single q) (hp : Z j = .single p)
    (atP : p.i = i) (e : D.mark k = D.mark j + D.value i b)
    (g : Good q) (fit : Fits P t)

include reg hh a hq hp atP e g fit
theorem complete_amount :
    ticks D (HighExact.segment Z q j i b) ≤ ((kind t).extra : ℝ) ∧
    ticks D (either Z q j i b) + ticks D (nonzero Z q j i b) ≤
      112 + ((kind t).extra : ℝ) := by
  cases t with
  | none =>
    have u := HighDouble.general reg hh P a hq hp atP e g.1
    have v := SpreadTwo.general reg hh P a hq hp atP e g.1
    norm_num [kind,Kind.extra]
    exact ⟨u,v⟩
  | some u =>
    change D.mark q.i = value P u at fit
    have fr := HighDouble.independent reg hh P a atP e g.1
    let v := HighDouble.form (reflected u 1) (bitH u) (bitK u)
    have val (x : Mask A) (a : x (D.value P.k P.d) = x (D.value P.t P.e))
        (c : x (D.value P.t P.e) = x (D.value P.z P.f)) :
        v (observe P.rows x) = x (D.mark q.i) := by
      rw [fit,form_read]
      exact sameD u _ a c
    have y := complete_grid u
    constructor
    · apply le_trans _ (Nat.cast_le.mpr y.1)
      exact HighDouble.bound reg hh P a hq hp atP e fr id v
        (fun _ => rfl) (fun x _ a c => val x a c) 4 (by norm_num)
    rw [←show ((112 : ℕ) : ℝ) = 112 by norm_num,←Nat.cast_add]
    apply le_trans _ (Nat.cast_le.mpr y.2)
    exact SpreadTwo.bound reg hh P a hq hp atP e g.1 fr id v
      (fun _ => rfl) (fun x _ a c => val x a c) 4 (by norm_num)

set_option maxHeartbeats 100000 in
theorem complete_covered :
    2 * ticks D (HighSpread.covered Z q j i b) ≤ 112 + ((kind t).extra : ℝ) :=
  (HighSpread.half reg hh a hq hp atP).trans (complete_amount reg hh a hq hp atP e g fit).2

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.complete_amount
