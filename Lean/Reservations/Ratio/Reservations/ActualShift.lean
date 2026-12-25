import Reservations.ReadRules
import Reservations.Settlements

/-!
# The actual pointwise change from the undiscounted entries

All three reimbursement formulas are stated relative to the physical
ledger. The reference one-eighth adjustment cancels before any pointwise
comparison.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {p : D.Profile j}
  {x : Mask A} {s : J → Bool} {b : Bool}

def SingleSources.inc (a : SingleSources p) (b C pos : Bool) (x : Mask A) (s : J → Bool) :=
  if pos then if C then -(5/6)*p.event 55 x s else -(5/6)*a.rebateC b false x s
  else 5/6*(a.raise b C x s - a.rebateB b C x s +
    (if C then p.event 55 x s - a.rebateC b true x s else 0))

def Settlement.inc : Settlement p → Shift J A
  | .zero a => a.shift
  | .single a => a.inc
  | .child a => a.shift
  | .plain _ _ => fun _ _ _ _ _ => 0

def Settlement.cost (v : Settlement p) (b : Bool) (x : Mask A) (s : J → Bool) :=
  v.inc b (decide (x (D.value j b) = 0)) (decide (s j = b)) x s

theorem Settlement.reference_change (v : Settlement p) (b C pos : Bool)
    (x : Mask A) (s : J → Bool) :
    v.shift b C pos x s = v.inc b C pos x s +
      (if number p.code = 100 ∧ (p.item x s).key = 55 ∧ pos then (5/6)/8 else 0) := by
  cases v with
  | zero a => simp [shift,inc,a.layout]
  | single a =>
    cases C <;> cases pos <;> by_cases he : (p.item x s).key = 55 <;>
      simp [shift,inc,SingleSources.shift,SingleSources.inc,Profile.event,ind,a.layout,he] <;> ring
  | child a =>
    have hn : number p.code ≠ 100 := by have h := a.layout; omega
    simp [shift,inc,hn]
  | plain hi _ => simp [shift,inc,show number p.code ≠ 100 by omega]

theorem active_settled (Z : D.Family) (v : Statements Z) (w : J → Bool → ℝ)
    (j : J) (b : Bool) (s : J → Bool) (act : x (D.mark j) = 0) :
    settled Z v w j b x s = rawPayment Z w j b x s + (v j).cost b x s := by
  rw [physical_fee]
  simp only [settled,revise,act,ite_true,Settlement.reference_change,discount,Settlement.cost,
    true_and,decide_eq_true_eq]
  ring

theorem inactive_settled (Z : D.Family) (v : Statements Z) (w : J → Bool → ℝ)
    (j : J) (b : Bool) (s : J → Bool) (act : x (D.mark j) ≠ 0) :
    settled Z v w j b x s = rawPayment Z w j b x s := by
  rw [physical_fee]
  simp [settled,revise,discount,act]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.active_settled
