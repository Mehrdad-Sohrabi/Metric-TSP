import Reservations.SettlementSize
import Reservations.PairFloor

/-!
# The actual spending requirement for exceptional rebates

In a single representation the two lower slots pay only their floors
in the certificate, and the surplus can be reused. In a double
representation the upper slot has already contributed its full ledger
entry. This is the distinction in the two reimbursement requirements.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1550000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  {j i k : J} {p : D.Profile j}

def floorCharge (D : System I J A) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  (fundedFloor (D.symbol x s i b):ℝ)/(unit:ℝ)

theorem floor_raw (Z : D.Family) {i k : J} {b c : Bool} (hh : D.Distinct)
    (rest : D.ChildRestriction) {x : Mask A} {s : J → Bool} (act : x (D.mark j) = 0)
    (hk : D.ht k < D.ht i) (eq : D.mark j = D.value i b + D.value k c)
    (same : D.preferred x s (D.value i b) = D.preferred x s (D.value k c)) :
    1 ≤ booked Z j true x s + booked Z j false x s +
      (if D.Double j then booked Z i b x s else D.floorCharge i b x s) +
      D.floorCharge k c x s := by
  have h (a : Fin 3) :
      (unit:ℝ) ≤ ((Z j).ledger Z x s a true:ℝ) + ((Z j).ledger Z x s a false:ℝ) +
      ((if D.Double j then (Z i).ledger Z x s a b else fundedFloor (D.symbol x s i b):Int):ℝ) +
      (fundedFloor (D.symbol x s k c):ℝ) := by
    exact_mod_cast (Z j).rep_floor Z hh rest x s a act hk eq same
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  by_cases hd : D.Double j <;>
    norm_num [booked,padding,unit,floorCharge,hd] at h₀ h₁ h₂ ⊢ <;>
    linarith only [h₀,h₁,h₂]

variable [Fintype J]

theorem settled_floor (Z : D.Family) (v : Statements Z) (reg : D.Regular)
    (hh : D.Distinct) (w : J → Bool → ℝ) (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    D.floorCharge j b x s ≤ settled Z v w j b x s := by
  by_cases he : x (D.mark j) = 0
  · have h := ((settlement_size Z v reg hh w).range j b x s).1
    have eq : D.floorCharge j b x s = -1/6 := by
      simp only [floorCharge,symbol,digit,he,zero_ne_one,ite_false]
      split_ifs <;> norm_num [fundedFloor,floorOf,Signed.Table.d,unit]
    exact eq.le.trans h
  · rw [inactive_settled _ _ _ _ _ _ he]
    exact floor_fee _ _ _ _ _ _

def Settlement.payment (v : Settlement p) (x : Mask A) (s : J → Bool) :=
  v.cost true x s + v.cost false x s

def Settlement.claim : Settlement p → Draw J A
  | .single a => fun x s => (5/6)*(a.excessC x s+a.excessB x s)
  | .child a => fun x s => (5/6)*a.saving x s
  | _ => fun _ _ => 0

theorem Settlement.relief (v : Settlement p) (reg : D.Regular) (hh : D.Distinct)
    (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0) :
    -(v.claim x s) ≤ v.payment x s := by
  have pair : v.payment x s = v.cost (!s j) x s + v.cost (s j) x s := by
    unfold payment
    cases s j <;> first | rfl | exact add_comm _ _
  rw [pair]
  let C := decide (x (D.value j true) = 0)
  have sign : v.payment x s =
      v.inc (!s j) C false x s + v.inc (s j) C true x s := by
    rw [pair]
    unfold cost
    rw [active_bit (!s j) true act,active_bit (s j) true act]
    simp [C]
  rw [← pair,sign]
  cases v with
  | zero a =>
    simp only [claim,inc,ZeroSources.shift]
    linarith only [a.pointwise reg hh (!s j) C x s,a.range x s]
  | plain _ _ => simp [claim,inc]
  | child a =>
    cases C <;> simp only [claim,inc,ChildSources.shift] <;>
      linarith only [a.costRange x s,a.savingRange x s]
  | single a =>
    have low (c : Bool) : 0 ≤ a.raise (!s j) c x s :=
      (a.need_range c x s).1.trans (a.raise_limits reg hh (!s j) c x s).1
    have eb := (a.rangeB x s).1
    have ec := (a.rangeC x s).1
    cases C <;> simp only [claim,inc,SingleSources.inc,Bool.false_eq_true,ite_false,ite_true]
    · linarith only [low false,(a.rebateB_limits (!s j) false x s).2,
        (a.rebateC_limits (s j) false x s).2]
    · linarith only [low true,(a.rebateB_limits (!s j) true x s).2,
        (a.rebateC_limits (!s j) true x s).2]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Settlement.relief
#print axioms Reservations.Selection.System.floor_raw
