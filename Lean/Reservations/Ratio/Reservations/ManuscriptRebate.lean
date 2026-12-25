import Reservations.PaperAllocation
import Reservations.SingleShift

/-!
# Type-one increases for the selective pass of §13

Here the loss and gain bounds come from the selective trials separately.
These data describe only the transfers in the first comparison.

The raw demands and source quantities have units of one full payment.
The four conditional targets are prescribed in the manuscript's
normalization with denominator 16384.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1350000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}

structure SingleRebate (p : D.Profile j) where
  numbers : Totals
  layout : number p.code = 100
  need : Bool → Draw J A
  need_range : ∀ C x s, 0 ≤ need C x s ∧ need C x s ≤ p.eligible x s
  budget : ∀ b C, D.stageMean j b C false (need C) ≤ numbers.refill C
  excessC : Draw J A
  excessB : Draw J A
  rangeC : ∀ x s, 0 ≤ excessC x s ∧ excessC x s ≤ p.event 55 x s
  rangeB : ∀ x s, 0 ≤ excessB x s ∧ excessB x s ≤ p.event 33 x s
  sourceC : ∀ b C, numbers.takeC ≤ D.stageMean j b C (!C) excessC
  sourceB : ∀ b C, numbers.takeB ≤ D.stageMean j b C false excessB

namespace SingleRebate
variable (a : SingleRebate p)

def raise (a : SingleRebate p) (b C : Bool) :=
  D.extendFee j b C (a.need C) p.eligible (a.numbers.refill C)

def rebateC (a : SingleRebate p) (b C : Bool) :=
  D.takeFee j b C (!C) a.excessC a.numbers.takeC

def rebateB (a : SingleRebate p) (b C : Bool) :=
  D.takeFee j b C false a.excessB a.numbers.takeB

theorem raise_limits (reg : D.Regular) (hh : D.Distinct)
    (b C : Bool) (x : Mask A) (s : J → Bool) :
    a.need C x s ≤ a.raise b C x s ∧ a.raise b C x s ≤ p.eligible x s :=
  D.extend_bounds (fun x s => (a.need_range C x s).2) (a.budget b C)
    ((a.numbers.refill_bounds C).2.trans_eq (p.eligible_mean reg hh a.layout b C false).symm) _ _

theorem rebateC_limits (b C : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ a.rebateC b C x s ∧ a.rebateC b C x s ≤ a.excessC x s :=
  D.take_bounds (fun x s => (a.rangeC x s).1)
    (by unfold Totals.takeC; linarith only [a.numbers.alpha]) (a.sourceC b C) _ _

theorem rebateB_limits (b C : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ a.rebateB b C x s ∧ a.rebateB b C x s ≤ a.excessB x s :=
  D.take_bounds (fun x s => (a.rangeB x s).1)
    (by unfold Totals.takeB; linarith only [a.numbers.beta]) (a.sourceB b C) _ _

theorem raised (reg : D.Regular) (hh : D.Distinct) (b C : Bool) :
    D.stageMean j b C false (a.raise b C) = a.numbers.refill C :=
  D.extend_mean (a.budget b C)
    ((a.numbers.refill_bounds C).2.trans_eq (p.eligible_mean reg hh a.layout b C false).symm)

theorem C_mean (b C : Bool) :
    D.stageMean j b C (!C) (a.rebateC b C) = a.numbers.takeC :=
  D.take_mean (by unfold Totals.takeC; linarith only [a.numbers.alpha]) (a.sourceC b C)

theorem B_mean (b C : Bool) :
    D.stageMean j b C false (a.rebateB b C) = a.numbers.takeB :=
  D.take_mean (by unfold Totals.takeB; linarith only [a.numbers.beta]) (a.sourceB b C)

def shift (a : SingleRebate p) : Shift J A
  | b, false, false => fun x s => 5/6*(a.raise b false x s - a.rebateB b false x s)
  | b, false, true => fun x s => 5/6*((1/8)*p.event 55 x s - a.rebateC b false x s)
  | b, true, false => fun x s => 5/6*(a.raise b true x s - a.rebateB b true x s +
      (p.event 55 x s - a.rebateC b true x s))
  | _, true, true => fun x s => (-(5/6)*(7/8))*p.event 55 x s

end SingleRebate
end Reservations.Selection.System
#print axioms Reservations.Selection.System.SingleRebate.raised
#print axioms Reservations.Selection.System.SingleRebate.C_mean
