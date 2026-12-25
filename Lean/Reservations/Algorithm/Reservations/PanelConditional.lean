import Reservations.PanelPrice

/-!
# Conditional expectations for the payments

Each conditional price averages all lower labels, with the
own bit, the mark bit and the slot coin fixed. The averaging is exact
for both real and padded history symbols.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 800000

def scaledTotal (L : Layout) (u : Data) (r : Bool) :=
  (costTotal L r u : ℝ)/(16*(unit:ℝ)*assignmentCount (number L))

def atData (u : Data) (φ : Readout → Fin 3 → Fin 3 → ℝ) (o : Readout) (i j : Fin 3) : ℝ :=
  if (encode o).1 = u then φ o i j else 0

theorem average_at (L : Layout) (r : Bool) (u : Data) :
    average L (fun o => padding2 (atData u (entryFee L r) o)) =
    (costTotal L r u : ℝ)/(8*assignmentCount (number L)) := by
  unfold average
  rw [sum_eq_single u]
  · simp only [atData,padding2,padding,decode,encode,ite_true]
    exact congrArg (fun z : ℝ => z / (8*assignmentCount (number L) : ℝ)) (total_exact L r u)
  · intro b hb ne
    simp [atData,padding2,padding,decode,encode,ne]
  · simp

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem Profile.conditional_price (p : D.Profile j) (reg : D.Regular)
    (hh : D.Distinct) (r : Bool) (u : Data) :
    8*D.mean (fun x s => padding2 (atData u (entryFee p.code r) (p.read x s))) /
      (16*(unit:ℝ)) = scaledTotal p.code u r := by
  rw [p.average_price reg hh (fun o => padding2 (atData u (entryFee p.code r) o)),
    average_at]
  unfold scaledTotal
  ring

theorem Doubled.real_history (p : D.Doubled j) (q : D.Doubled p.i) (a : D.Doubled q.i)
    (reg : D.Regular) (hh : D.Distinct) (r : Bool) (u : Data) :
    let c := Profile.double p
    8*D.mean (fun x s => atData u (entryFee c.code r) (c.read x s)
      (p.symbol q x s) (q.symbol a x s)) / (unit:ℝ) = scaledTotal c.code u r := by
  intro c
  have h := c.conditional_price reg hh r u
  rw [c.mean_price reg hh (fun o => padding2 (atData u (entryFee c.code r) o))] at h
  rw [p.two_symbol_mean q a reg hh (atData u (entryFee c.code r)), ← h]
  unfold c Profile.price
  ring

theorem Doubled.partial_history (p : D.Doubled j) (q : D.Doubled p.i)
    (reg : D.Regular) (hh : D.Distinct) (r : Bool) (u : Data) :
    let c := Profile.double p
    8*D.mean (fun x s => padding (atData u (entryFee c.code r) (c.read x s)
      (p.symbol q x s))/4) / (unit:ℝ) = scaledTotal c.code u r := by
  intro c
  have h := c.conditional_price reg hh r u
  rw [c.mean_price reg hh (fun o => padding2 (atData u (entryFee c.code r) o))] at h
  rw [p.one_symbol_mean q reg hh (atData u (entryFee c.code r)), ← h]
  unfold c Profile.price
  ring

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.conditional_price
#print axioms Reservations.Selection.System.Doubled.real_history
#print axioms Reservations.Selection.System.Doubled.partial_history
