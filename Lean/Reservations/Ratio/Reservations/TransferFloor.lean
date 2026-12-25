import Reservations.TransferIncident

/-!
# Building the slot sources without circular dependence

The reimbursements in Section 13 use only the first mask.
Estimates for the increasing selection pass are supplied separately.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1650000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

variable {n : Totals}
/-- A lower bound for the own change of a statement at a negative slot, read from the statement
alone: `E·I` at type 0, `E·(I − [key 33])` at type 1, and `0` otherwise. -/
def Reimbursement.negFloor [Fintype J] {i : J} {p : D.Profile i} :
    Reimbursement p n → Bool → Draw J A
  | .zero a, b => fun x s => 5/6 * a.raise b (decide (x (D.value i b) = 0)) x s
  | .single a _, b => fun x s =>
      5/6 * (a.raise b (decide (x (D.value i b) = 0)) x s - p.event 33 x s)
  | .child _, _ => fun _ _ => 0
  | .plain _, _ => fun _ _ => 0

theorem Reimbursement.negFloor_le [Fintype J] {i : J} {p : D.Profile i} (u : Reimbursement p n)
    {b : Bool} {x : Mask A} {s : J → Bool} (hn : s i ≠ b) :
    u.negFloor b x s ≤ u.cost b x s := by
  have hd : decide (s i = b) = false := by simp [hn]
  unfold Reimbursement.cost
  rw [hd]
  cases u with
  | zero a => simp [negFloor, Reimbursement.inc, ZeroSources.shift]
  | single a amount =>
    have hb := (a.rebateB_limits b (decide (x (D.value i b) = 0)) x s).2.trans (a.rangeB x s).2
    have hc := (a.rebateC_limits b true x s).2.trans (a.rangeC x s).2
    simp only [negFloor, Reimbursement.inc, SingleRebate.inc, Bool.false_eq_true, ite_false]
    split_ifs <;> linarith
  | child a =>
    have := (a.costRange x s).1
    simp only [negFloor, Reimbursement.inc, ChildRebate.shift]
    linarith
  | plain _ => simp [negFloor, Reimbursement.inc]

namespace Transfer
variable [Fintype J] {N : J → Totals} (Z : D.Family) (v : Reimbursements Z N)
/-- The surplus is the base excess plus the slot's own change at an active owner. -/
theorem surplus_eq (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    excessSlot v i b x s = booked Z i b x s - D.floorCharge i b x s +
      (if x (D.mark i) = 0 then (v i).cost b x s else 0) := by
  unfold excessSlot reimbursed
  by_cases h : x (D.mark i) = 0
  · rw [active_reimbursed v 0 i b s h]
    simp only [rawPayment, h, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
    ring
  · rw [inactive_revise _ _ _ h]
    simp [rawPayment, h]
/-- On its own key-33 panel an active type-one slot that is negative keeps excess at least `E`:
the table entry there is `3/2` (`Exceptions.B`) and the decrease is at most `E`. -/
theorem single_key33 (reg : D.Regular) (hh : D.Distinct) {i : J} (a : SingleRebate (Z i))
    {hnm : a.numbers = N i} (hv : v i = .single a hnm) {b : Bool} {x : Mask A} {s : J → Bool} (hn : s i ≠ b)
    (act : x (D.mark i) = 0) (hk : ((Z i).item x s).key = 33) :
    5/6 ≤ excessSlot v i b x s := by
  have hb' : b = !s i := by cases b <;> cases h : s i <;> simp_all
  have low : number (Z i).code < 330 := by rw [a.layout]; norm_num
  have ex := raw_rules Z 0 i b s act low
  have h33 : booked Z i b x s = 3/2 := by
    have h := ex.B a.layout hk
    simp only [rawPayment, act, ne_eq, not_true_eq_false, false_and, ite_false] at h
    rw [hb']
    exact h
  have hf : D.floorCharge i b x s = -1/6 := active_floor act
  have hc := (v i).negFloor_le (b := b) (x := x) hn
  rw [hv] at hc
  have hr := (a.need_range (decide (x (D.value i b) = 0)) x s).1.trans
    (a.raise_limits reg hh b (decide (x (D.value i b) = 0)) x s).1
  have he : (Z i).event 33 x s = 1 := by simp [Profile.event, hk, ind]
  have hs := surplus_eq Z v i b x s
  rw [ite_eq_left act, hv] at hs
  simp only [Reimbursement.negFloor, he] at hc
  linarith

/-- The base excess plus the guaranteed own change at a negative slot. -/
def slotFloor (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  booked Z i b x s - D.floorCharge i b x s +
    (if x (D.mark i) = 0 then (v i).negFloor b x s else 0)

theorem slotFloor_le {i : J} {b : Bool} {x : Mask A} {s : J → Bool} (hn : s i ≠ b) :
    slotFloor Z v i b x s ≤ excessSlot v i b x s := by
  unfold slotFloor
  rw [surplus_eq]
  by_cases act : x (D.mark i) = 0
  · rw [ite_eq_left act, ite_eq_left act]
    have := (v i).negFloor_le (b := b) (x := x) hn
    linarith
  · rw [ite_eq_right act, ite_eq_right act]

/-- The source at a slot, as a fraction of `E`: zero at a positive slot; at a negative slot,
one on the own key-33 panel of an active type-one owner, and otherwise the floor divided by `E`,
capped at one. -/
def slotSource (i : J) (b : Bool) : Draw J A := fun x s =>
  if s i = b then 0
  else if x (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x s).key = 33 then 1
  else min 1 (max 0 (slotFloor Z v i b x s) / (5/6))

theorem slotSource_range (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ slotSource Z v i b x s ∧ slotSource Z v i b x s ≤ 1 := by
  unfold slotSource
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) (by norm_num)), min_le_left _ _⟩

/-- The source bound: `E·X ≤ surplus` at every slot. -/
theorem slot_bound (reg : D.Regular) (hh : D.Distinct) (i : J) (b : Bool) (x : Mask A)
    (s : J → Bool) : 5/6 * slotSource Z v i b x s ≤ excessSlot v i b x s := by
  have hnn := surplus_nonneg Z v reg hh i b x s
  unfold slotSource
  by_cases hp : s i = b
  · rw [ite_eq_left hp]
    linarith
  rw [ite_eq_right hp]
  by_cases hk : x (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x s).key = 33
  · rw [ite_eq_left hk]
    obtain ⟨act, hl, key⟩ := hk
    cases hv : v i with
    | single a amount =>
      have := single_key33 Z v reg hh a hv hp act key
      linarith
    | zero a =>
      exfalso
      have h := a.layout
      rw [hl] at h
      norm_num at h
    | child a =>
      exfalso
      have h := a.layout
      rw [hl] at h
      norm_num at h
    | plain hi =>
      exfalso
      rw [hl] at hi
      norm_num at hi
  rw [ite_eq_right hk]
  have hfl := slotFloor_le Z v hp (x := x)
  have h1 : 5/6 * min 1 (max 0 (slotFloor Z v i b x s) / (5/6)) ≤
      max 0 (slotFloor Z v i b x s) := by
    calc 5/6 * min 1 (max 0 (slotFloor Z v i b x s) / (5/6))
        ≤ 5/6 * (max 0 (slotFloor Z v i b x s) / (5/6)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = max 0 (slotFloor Z v i b x s) := by ring
  have h2 : max 0 (slotFloor Z v i b x s) ≤ excessSlot v i b x s := max_le hnn hfl
  linarith

/-- The profile and its negative floor determine the guaranteed source. -/
theorem source_bound (reg : D.Regular) (hh : D.Distinct) (fl : J → Bool → Draw J A)
    (h : ∀ j, (v j).negFloor = fl j) (l i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    5/6 * freeMin l (slotSourceF Z fl i b) x s ≤ excessSlot v i b x s := by
  have he : slotSource Z v = slotSourceF Z fl := by
    funext i b x s
    simp only [slotSource,slotFloor,h,slotSourceF,slotFloorF]
  rw [← he]
  exact freeMin_bound l (fun x s => slot_bound Z v reg hh i b x s) x s

end Transfer

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Transfer.source_bound
