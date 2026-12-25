import Reservations.SlotFloor

/-!
# Interpreting the checked thresholds on the two sides of a double cut

The parent's second history symbol is forgotten in the child. The
minimum over this symbol is a lower bound for the actual increment.
The new first symbol of the child is the symbol of the unused label.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 950000

def indexOfHistory (m u f : ℕ) := if m == 3 then 3*u+f else 0

def parentValue (i : ℕ) (n r : Bool) (c : Cell) (a b : Fin 3) : Int :=
  (if i == 0 || !r then c.left else c.right) +
  (if r == n then (bump c a b : Int) else 0)

theorem min_le_actual (c : Cell) (a b : Fin 3) : minIncrement c a.val ≤ bump c a b := by
  fin_cases b
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

def oneTest (i : ℕ) (n r : Bool) (c : Cell) (l : ℕ) (req : List Int)
    (m u a : ℕ) : Bool :=
  let val := if i == 0 || !r then c.left else c.right
  let inc : Int := if r == n then minIncrement c a else 0
  match req[indexOfHistory m u a]? with
  | some t => decide (unit ≤ t + val + inc + floorOf l)
  | none => false

theorem parent_threshold {i : ℕ} {n r : Bool} {c : Cell} {l : ℕ}
    {req : List Int} {m u : ℕ}
    (empty : m ≠ 3 → c.history = []) (ok : checkPayment i n r c l req m u = true)
    (applies : paidPair (ownLabel i n r) l = true) (a b : Fin 3) :
    ∃ t, req[indexOfHistory m u a.val]? = some t ∧
      unit ≤ t + parentValue i n r c a b + floorOf l := by
  simp only [checkPayment,applies,Bool.not_true,Bool.false_eq_true,ite_false] at ok
  change (if m == 3 then oneTest i n r c l req m u 0 &&
      oneTest i n r c l req m u 1 && oneTest i n r c l req m u 2
    else oneTest i n r c l req m u 0) = true at ok
  let j := if m == 3 then a.val else 0
  have h : oneTest i n r c l req m u j = true := by
    unfold j
    split at ok
    · rename_i hm
      rw [ite_eq_left hm]
      simp only [Bool.and_eq_true] at ok
      fin_cases a
      · exact ok.1.1
      · exact ok.1.2
      · exact ok.2
    · rename_i hm
      rw [ite_eq_right hm]
      exact ok
  have eq : indexOfHistory m u j = indexOfHistory m u a.val := by
    unfold j indexOfHistory
    split_ifs <;> rfl
  simp only [oneTest,eq] at h
  cases he : req[indexOfHistory m u a.val]? with
  | none => simp [he] at h
  | some t =>
    simp only [he,decide_eq_true_eq] at h
    refine ⟨_,rfl,?_⟩
    have inc : minIncrement c j ≤ bump c a b := by
      by_cases e : m = 3
      · simp only [j,e,beq_self_eq_true,ite_true]
        exact min_le_actual _ _ _
      · simp [minIncrement,bump,empty e]
    unfold parentValue
    split_ifs at * <;> omega

theorem child_threshold {L i : ℕ} {c : Cell} (lo : 300 ≤ L) (hi : L < 340)
    (act : i ≠ 0) (ok : checkOwnSum L i c = true) (a b : Fin 3) {t : Int}
    (hit : (threshold (L/10%10) c.key)[indexOfHistory (L/10%10) a.val b.val]? = some t) :
    t ≤ c.left + c.right + (bump c a b : Int) := by
  unfold checkOwnSum at ok
  by_cases hl : L < 330
  · have hne : L/10%10 ≠ 3 := by omega
    simp [lo.not_gt,hl,act] at ok
    split at ok
    · rename_i r h
      simp only [h,indexOfHistory,beq_iff_eq,hne,ite_false] at hit
      simp at hit
      subst r
      exact (of_decide_eq_true ok).trans (le_add_of_nonneg_right (by positivity))
    · contradiction
  · have eq : L/10%10 = 3 := by omega
    simp [lo.not_gt,hl,act] at ok
    rw [show indexOfHistory (L/10%10) a.val b.val = 3*a.val+b.val by simp [indexOfHistory,eq]] at hit
    let j := 3*a.val+b.val
    have hj : j < c.history.length := by unfold j; omega
    have hv : c.history[j]? = some c.history[j] := List.getElem?_eq_getElem _
    have hm := List.mem_of_getElem? ((List.getElem?_zip_eq_some (z := (t,c.history[j]))).mpr
      (show (threshold (L/10%10) c.key)[j]? = some t ∧ c.history[j]? = some c.history[j] from ⟨hit,hv⟩))
    have h := ok.2 t c.history[j] hm
    unfold bump
    rw [hv]
    exact h

end Reservations.Selection
#print axioms Reservations.Selection.child_threshold
