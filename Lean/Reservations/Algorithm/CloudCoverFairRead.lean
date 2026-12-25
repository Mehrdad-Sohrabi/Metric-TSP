import CloudCoverFairMask
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Readout of an ordinary mask row and of a designation.  The
test list is independent of all panel prices and of their proofs. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
set_option maxHeartbeats 1350000
set_option maxRecDepth 8200
open scoped Classical

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def queryAt (k : ℕ) (a : A) :=
  (List.range k).filter fun i => decide (D.test i a = 1)

def query (i : I) := queryAt D D.n (D.raw i)

theorem hit_append (W t r : Bits) :
    hit W (t ++ r) = (hit W t ^^ hit W r) := by
  induction t with
  | nil => simp [show hit W [] = false from rfl]
  | cons i t ih =>
    rw [List.cons_append,hit_cons,hit_cons,ih]
    cases W.contains i <;> cases hit W t <;> cases hit W r <;> rfl

theorem pivot_eval (W : Bits) (a : A) (k : ℕ) (h : k ≤ D.n) :
    (pivot D (fun i => W.contains i.val) k) a = if hit W (queryAt D k a) then 1 else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : queryAt D (k+1) a =
        queryAt D k a ++ (if D.test k a = 1 then [k] else []) := by
      by_cases hs : D.test k a = 1 <;> simp [queryAt,List.range_succ,List.filter_append,List.filter_cons,hs]
    have hk : k < D.n := h
    rw [pivot,dite_eq_left hk,he,hit_append]
    have hi := ih (Nat.le_of_lt h)
    rcases Parity.binary (D.test k a) with ha|ha <;>
      cases hw : W.contains k <;> cases hh : hit W (queryAt D k a) <;>
      rw [hh] at hi <;> simp at hi hw <;> simp [ha,hi,hw,hit_cons,show hit W [] = false from rfl,
        Parity.double_zero]

theorem support_prefix (k m : ℕ) (f : ℕ → Bool) :
    support (k+m) ((List.range k).filter f) = (List.range k).filter f := by
  induction m with
  | zero =>
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_filter]
    exact and_iff_right hi
  | succ m ih =>
    have hn : k+m ∉ (List.range k).filter f := by simp
    rw [support,← Nat.add_assoc,List.range_succ,List.filter_append]
    rw [support] at ih
    rw [ih]
    simp [hn]

theorem support_single (n i : ℕ) (hi : i < n) : support n [i] = [i] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [support,List.range_succ,List.filter_append]
    by_cases e : n = i
    · subst i
      have eq : (List.range n).filter [n].contains = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        have hn : a ≠ n := Nat.ne_of_lt (List.mem_range.mp ha)
        simp [hn]
      simp [eq]
    have hl := ih (by omega)
    rw [support] at hl
    simp [hl,e]

theorem eval_query {m : ℕ} (W : Bits) (i : I) :
    mask D W (D.raw i) = if eval (D.n+m) W (query D i) then 1 else 0 := by
  have he : support (D.n+m) (query D i) = query D i := support_prefix D.n m _
  rw [eval_eq _ _ _ he]
  exact pivot_eval D W _ _ le_rfl

theorem eval_coin {m : ℕ} (e : J ≃ Fin m) (W : Bits) (j : J) :
    orientation D.n e W j = eval (D.n+m) W [D.n+(e j).val] := by
  rw [eval_eq _ _ _ (support_single _ _ (Nat.add_lt_add_left (e j).isLt D.n))]
  simp [orientation,hit_cons,show hit W [] = false from rfl]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.eval_query
#print axioms Reservations.Paper.Fair.eval_coin
