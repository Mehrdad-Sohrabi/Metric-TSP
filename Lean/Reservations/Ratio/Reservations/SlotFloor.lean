import Reservations.SlotLookup

/-!
# Pointwise bounds before the transfers

The ledger here uses the undiscounted integer entry. A history increment
attaches only to the negative slot. Retained slots in state A and absent
slots use separate lower bounds when paying for a cut.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 900000

def bump (c : Cell) (a b : Fin 3) := c.history[3*a.val+b.val]?.getD 0

def debit (c : Cell) (n r : Bool) (a b : Fin 3) :=
  if n = r then c.neg n + (bump c a b : Int) else c.pos n

theorem active_check {L i : ℕ} {n : Bool} {c : Cell}
    (ok : validCell L i n c = true) (hi : i ≠ 0) : validActive L (i == 2) n c = true := by
  simpa [validCell,hi] using (show (if i == 0 then
     4*d ≤ c.left && c.left ≤ cap && c.right == 0 && c.history.isEmpty
     else validActive L (i == 2) n c) = true from by
       rw [validCell,Bool.and_eq_true] at ok
       exact ok.2)

theorem debit_bounds {L : ℕ} {v n : Bool} {c : Cell}
    (ok : validActive L v n c = true) (a b : Fin 3) (r : Bool) :
    -d ≤ debit c n r a b ∧ debit c n r a b ≤ cap := by
  simp only [validActive,Bool.and_eq_true,decide_eq_true_eq] at ok
  have lo := ok.1.1.1.1.1.1
  have hist := ok.1.1.1.1.1.2
  unfold debit
  split
  swap
  · exact ⟨lo.1.2,lo.2⟩
  have h := lo.1.1
  constructor
  · exact h.1.trans (le_add_of_nonneg_right (by positivity))
  · unfold bump
    split at hist
    · rw [Bool.and_eq_true] at hist
      cases he : c.history[3*a.val+b.val]? with
      | none => simpa using h.2
      | some m =>
        have hy := List.all_eq_true.mp hist.2 m (List.mem_of_getElem? he)
        exact of_decide_eq_true hy
    · simp [List.isEmpty_iff.mp hist,h.2]

theorem single_check {L : ℕ} {v n : Bool} {c : Cell}
    (ok : validActive L v n c = true) (hl : L = 100 ∨ L = 200)
    (paid : paidPair (c.key/10) (c.key%10) = true) :
    unit ≤ c.neg n + c.pos n + floorOf (c.key/10) + floorOf (c.key%10) := by
  simp only [validActive,Bool.and_eq_true] at ok
  have t := ok.1.1.1.2
  have hs : (L == 100 || L == 200) = true := by simpa using hl
  simp only [hs,ite_true,Bool.and_eq_true,paid,Bool.not_true,Bool.false_or,decide_eq_true_eq] at t
  exact t.1.1.1.1

def fundedFloor (i : ℕ) : Int := if i = 2 then cap else floorOf i

theorem basic_floor (i : ℕ) : -d ≤ fundedFloor i := by
  unfold fundedFloor floorOf
  split_ifs <;> norm_num [cap,d]

theorem ledger_pair {L : ℕ} {v n : Bool} {c : Cell}
    (ok : validActive L v n c = true) (hl : L = 100 ∨ L = 200)
    {i j : ℕ} (hk : c.key = 10*i+j) (hj : j ≤ 6)
    (same : i ≠ 2 → j ≠ 2 → positive i = positive j) (a b : Fin 3) :
    unit ≤ debit c n false a b + debit c n true a b + fundedFloor i + fundedFloor j := by
  have hi := basic_floor i
  have hj' := basic_floor j
  have h0 := (debit_bounds ok a b false).1
  have h1 := (debit_bounds ok a b true).1
  by_cases ei : i = 2
  · rw [show fundedFloor i = cap from ite_eq_left ei]
    unfold unit cap
    unfold d at h0 h1 hj'
    omega
  by_cases ej : j = 2
  · rw [show fundedFloor j = cap from ite_eq_left ej]
    unfold unit cap
    unfold d at h0 h1 hi
    omega
  have eu : c.key/10 = i := by omega
  have ev : c.key%10 = j := by omega
  have h := single_check ok hl (by simp [paidPair,eu,ev,ei,ej,same ei ej])
  rw [eu,ev] at h
  simp only [fundedFloor,ei,ej,ite_false]
  cases n <;> simp only [debit,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> omega

end Reservations.Selection
#print axioms Reservations.Selection.debit_bounds
#print axioms Reservations.Selection.ledger_pair
