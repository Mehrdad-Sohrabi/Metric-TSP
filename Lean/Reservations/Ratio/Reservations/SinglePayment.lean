import Reservations.SlotFloor
import Reservations.Payments

/-!
# Paying for an actual single-representation cut

All lower labels use their floors. The two slots having equal signs is
precisely the parity hypothesis on the two lower summands of this cut.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 650000

theorem positive_digit : ∀ (a h : F) (s : Bool), digit a h s ≠ 2 →
    positive (digit a h s) = decide (h ≠ 0 ∨ s = true) := by decide

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

theorem symbol_sign (hh : D.Distinct) (i : J) (b : Bool) (x : Mask A) (s : J → Bool)
    (hn : D.symbol x s i b ≠ 2) : positive (D.symbol x s i b) =
    D.preferred x s (D.value i b) := by
  rw [symbol,positive_digit _ _ _ hn]
  rw [Bool.eq_iff_iff,D.prefer_slot hh]
  simp

theorem Profile.active (p : D.Profile j) (x : Mask A) (s : J → Bool)
    (act : x (D.mark j) = 0) :
    let o := p.read x s
    let u := (encode o).1
    validActive (number p.code) (state u == 2) (rightBit u) (retrieve p.code o) = true := by
  apply active_check (p.transition x s).2.1
  have e : (p.read x s).mark = 0 := by cases p <;> exact act
  simp [state,encode,e]
  split <;> decide

theorem SinglePair.payment (h : D.SinglePair j) (hh : D.Distinct)
    (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0)
    (same : D.preferred x s (D.value h.i h.b) = D.preferred x s (D.value h.k h.c))
    (a b : Fin 3) :
    let p := Profile.single h
    let o := p.read x s
    let c := retrieve p.code o
    let n := rightBit (encode o).1
    unit ≤ Selection.debit c n false a b + Selection.debit c n true a b +
      fundedFloor (D.symbol x s h.i h.b) + fundedFloor (D.symbol x s h.k h.c) := by
  intro p o c n
  have hl : number p.code = 100 ∨ number p.code = 200 := by
    simp only [p,Profile.code]
    split <;> decide
  refine ledger_pair (p.active x s act) hl (p.transition x s).1 (digit_range _ _ _).2 ?_ a b
  intro hi hk
  rw [symbol_sign hh _ _ _ _ hi,symbol_sign hh _ _ _ _ hk]
  exact same

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.SinglePair.payment
