import Reservations.PanelQuote

/-!
# Reading comparison prices with real histories

These identities include the lookup's degree-two history increments.
The discount for a type-one positive on key 55 is the table discount
used for the comparison of means. It is not a pointwise cut rebate.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 850000

def historyQuote (L : Layout) (g : Data → Bill) (o : Readout) (i j : Fin 3) :=
  (g (encode o).1).evaluate (entryFee L false o i j/(unit : ℝ))
    (entryFee L true o i j/(unit : ℝ))

theorem padded_quote (L : Layout) (g : Data → Bill) (o : Readout) :
    padding2 (historyQuote L g o)/16 = quote L g o := by
  unfold historyQuote quote padding2 padding Bill.evaluate
  ring

def BaseComparison (L : Layout) (m : (Data → Bill) → ℝ) : Prop :=
  m markBill = 11/20 - ((averages L).own : ℝ)/10 ∧
  (∀ r good, m (slotBill r good) = 23/40 - Aprice (averages L) r good/20 +
    difference (averages L) r/40)

theorem base_of_mean (L : Layout) (m : (Data → Bill) → ℝ)
    (h : ∀ g, m g = average L (quote L g)) : BaseComparison L m :=
  ⟨(h _).trans (mark_base L),fun r good => (h _).trans (slot_base L r good)⟩

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem Profile.base (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct) :
    BaseComparison p.code (fun g => D.mean (fun x s => quote p.code g (p.read x s))) :=
  base_of_mean _ _ (fun g => p.average_price reg hh (quote p.code g))

theorem Doubled.quote_identity (p : D.Doubled j) (reg : D.Regular) (hh : D.Distinct)
    (g : Data → Bill) :
    let L := (Profile.double p).code
    tally (fun w t => padding2 (historyQuote L g (doubleRead w t)))/16384 =
    average L (quote L g) := by
  intro L
  let c := Profile.double p
  rw [← c.average_price reg hh (quote L g),c.mean_price reg hh (quote L g)]
  change _ = tally (fun w t => quote L g (doubleRead w t))/1024
  simp only [tally,← padded_quote,← sum_div]
  ring

theorem Doubled.base_two (p : D.Doubled j) (q : D.Doubled p.i) (a : D.Doubled q.i)
    (reg : D.Regular) (hh : D.Distinct) :
    let c := Profile.double p
    BaseComparison c.code (fun g => D.mean (fun x s =>
      historyQuote c.code g (c.read x s) (p.symbol q x s) (q.symbol a x s))) := by
  intro c
  refine base_of_mean _ _ fun g => ?_
  exact (p.two_symbol_mean q a reg hh (historyQuote c.code g)).trans (p.quote_identity reg hh g)

theorem Doubled.base_one (p : D.Doubled j) (q : D.Doubled p.i)
    (reg : D.Regular) (hh : D.Distinct) :
    let c := Profile.double p
    BaseComparison c.code (fun g => D.mean (fun x s =>
      padding (historyQuote c.code g (c.read x s) (p.symbol q x s))/4)) := by
  intro c
  refine base_of_mean _ _ fun g => ?_
  exact (p.one_symbol_mean q reg hh (historyQuote c.code g)).trans (p.quote_identity reg hh g)

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.base
#print axioms Reservations.Selection.System.Doubled.base_two
#print axioms Reservations.Selection.System.Doubled.base_one
