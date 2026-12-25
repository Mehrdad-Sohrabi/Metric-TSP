import Reservations.Coverage

/-!
# The charge that each owner can pay

When a covered panel is drawn this amount is one. Otherwise the
prescribed demand on an unrepresented or type-one owner is available
after reimbursement. This lower bound can be used in every applicable
cut at the same time.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1050000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
    {j : J} {p : D.Profile j} {x : Mask A} {s : J → Bool}

def Settlement.request : Settlement p → Draw J A
  | .zero a => a.need
  | .single a => fun x s => a.need (decide (x (D.value j true) = 0)) x s
  | _ => fun _ _ => 0

def Settlement.available (a : Settlement p) (x : Mask A) (s : J → Bool) :=
  if p.protectedAt x s then (1:ℝ) else a.request x s

theorem Settlement.available_bounds (a : Settlement p) (x : Mask A) (s : J → Bool) :
    0 ≤ a.available x s ∧ a.available x s ≤ 1 := by
  unfold available
  split
  · norm_num
  cases a with
  | zero t => exact t.range _ _
  | single t =>
    have hr := t.need_range (decide (x (D.value j true) = 0)) x s
    exact ⟨hr.1,hr.2.trans (ind_le_one _)⟩
  | child t => norm_num [request]
  | plain _ _ => norm_num [request]

theorem Settlement.obligation (a : Settlement p) (reg : D.Regular) (hh : D.Distinct)
    (act : x (D.mark j) = 0) (unpaid : ¬p.protectedAt x s)
    (early : number p.code ≤ 100) :
    (5/6)*a.request x s ≤ a.payment x s := by
  let C := decide (x (D.value j true) = 0)
  have he : a.payment x s = a.inc (!s j) C false x s + a.inc (s j) C true x s := by
    have pair : a.payment x s = a.cost (!s j) x s + a.cost (s j) x s := by
      unfold payment
      cases s j <;> first | rfl | exact add_comm _ _
    rw [pair]
    unfold cost
    rw [active_bit (!s j) true act,active_bit (s j) true act]
    simp [C]
  rw [he]
  cases a with
  | child t => have hx := t.layout; omega
  | plain hi _ => omega
  | zero t =>
    simp only [inc,request,ZeroSources.shift,add_zero]
    linarith only [(t.pointwise reg hh (!s j) C x s).1]
  | single t =>
    have ne : (p.item x s).key ≠ 33 ∧ (p.item x s).key ≠ 55 := by
      constructor <;> intro e <;> apply unpaid <;>
        unfold Profile.protectedAt <;> rw [e,t.layout] <;> left <;> decide
    have b0 (b C) : t.rebateB b C x s = 0 := by
      have h := t.rebateB_limits b C x s
      have k := t.rangeB x s
      simp [Profile.event,ind,ne.1] at k
      linarith
    have c0 (b C) : t.rebateC b C x s = 0 := by
      have h := t.rebateC_limits b C x s
      have k := t.rangeC x s
      simp [Profile.event,ind,ne.2] at k
      linarith
    change 5/6*t.need C x s ≤ _
    have h := (t.raise_limits reg hh (!s j) C x s).1
    simp [inc,SingleSources.inc,b0,c0,Profile.event,ind,ne.2]
    linarith only [h]

theorem settled_available (Z : D.Family) (v : Statements Z) (reg : D.Regular)
    (hh : D.Distinct) (j : J) (x : Mask A) (s : J → Bool) (act : x (D.mark j) = 0) :
    -1/3 + 5/6*(v j).available x s ≤ firm Z v j true x s + firm Z v j false x s := by
  unfold Settlement.available
  split
  next h => linarith only [settled_cover Z v reg hh act h]
  next h =>
    by_cases lo : number (Z j).code ≤ 100
    · rw [actual_change Z v act]
      have low (b) : -1/6 ≤ booked Z j b x s := by
        have hz := ((size_raw Z (fun _ _ => 0)).range j b x s).1
        simpa [rawPayment] using hz
      linarith only [low false,low true,(v j).obligation reg hh act h lo]
    · have he : (v j).request x s = 0 := by
        cases v j with
        | zero t => have hl := t.layout; omega
        | single t => have hl := t.layout; omega
        | child _ => rfl
        | plain _ _ => rfl
      rw [he]
      have hf := settlement_size Z v reg hh 0
      unfold firm
      linarith only [(hf.range j true x s).1,(hf.range j false x s).1]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.settled_available
