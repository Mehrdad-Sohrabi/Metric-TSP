import Reservations.IsoTodayGrid
import Reservations.LayoutPlan
import Reservations.Topup

/-!
# §13, lifting the isolated endpoint table to the actual shared event

Only the type-zero full regime and the type-one owner's coverage are used.
In particular no lower bound on the omitted primary events is needed.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical Signed.Table
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j i : J} {b : Bool} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}

/-- A superset of the live edge event, ignoring all primary omissions. -/
def eligible (q : D.SinglePair j) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  x (D.mark j) = 0 ∧ x (D.mark i) = 0 ∧ x (D.value i b) = 0 ∧ s i = b ∧
    ¬ (x (D.value q.k q.c) = 0 ∧ x (D.mark q.k) = 0) ∧
      protectedKey (D.symbol x s q.i q.b) (D.symbol x s q.k q.c) = false

def charge (q : D.SinglePair j) (i : J) (b : Bool) :=
  2 * D.mean (fun x s => ind (eligible q i b x s))

theorem mass_table {R U : Type} [Fintype R] [Fintype U] [DecidableEq R] [DecidableEq U]
    (reg : D.Coordinates) {r : R → A} (fr : D.Fresh r)
    (ids : U → J) (inj : Function.Injective ids) (signs : U → Bool)
    (g : (R → F) → (U → Bool) → ℕ) (k M : ℕ)
    (cal : (16384:ℝ) / 2^(Fintype.card R + Fintype.card U) = k)
    (cap : k * (∑ w, ∑ t, g w t) ≤ M)
    (bound : ∀ x s, eligible q i b x s →
      g (observe r x) (fun t => decide (s (ids t) = signs t)) = 1) :
    16384 * charge q i b ≤ 2 * (M:ℝ) := by
  let f := fun w t => (g w t : ℝ)
  have h := D.oriented_table reg fr ids inj signs f
  have test : D.mean (fun x s => ind (eligible q i b x s)) ≤
      tally f / (2:ℝ)^(Fintype.card R + Fintype.card U) := by
    rw [← h]
    apply D.mean_mono
    intro x s
    by_cases ev : eligible q i b x s
    · simp [ind,ev,f,bound x s ev]
    rw [ind,ite_eq_right ev]
    exact Nat.cast_nonneg _
  have est : (16384:ℝ) * (tally f / 2^(Fintype.card R + Fintype.card U)) ≤ M := by
    rw [← mul_div_assoc,mul_div_right_comm,cal]
    simp only [f,tally,← Nat.cast_sum,← Nat.cast_mul]
    refine (le_of_eq ?_).trans (Nat.cast_le.mpr cap)
    apply congrArg (fun z : ℕ => ((k * z : ℕ) : ℝ))
    refine sum_congr (by ext t; simp) fun z _ => ?_
    exact sum_congr (by ext t; simp) (fun _ _ => rfl)
  unfold charge
  linarith only [test,est]

theorem top_owner (q : D.SinglePair j) :
    D.Top (D.ht q.k) (D.mark j) :=
  D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))

theorem slot_equal (q : D.SinglePair j) (ev : eligible q i b x s) :
    x (D.value q.k q.c) = x (D.value q.i q.b) := by
  have eq := ev.1
  rw [q.pair,map_add] at eq
  exact (add_left_cancel (eq.trans (double_zero _).symm))

def ids (q : D.SinglePair j) (i : J) := ![q.k,q.i,i]
def tags (q : D.SinglePair j) (b : Bool) := ![q.c,q.b,b]

theorem live_hit (ev : eligible q i b x s) :
    indicator (x (D.value q.k q.c)) (x (D.mark q.k))
      (observe (D.pairRows q.i i q.b b) x)
      (fun t => decide (s (ids q i t) = tags q b t)) = 1 := by
  have miss := ev.2.2.2.2.1
  have empty : (decide (x (D.value q.k q.c) = 0) && decide (x (D.mark q.k) = 0)) = false := by
    simpa using miss
  have h := ev.2.2.2.2.2
  unfold indicator
  change (if decide (x (D.value i b) = 0) && decide (x (D.mark i) = 0) &&
    decide (s i = b) && decide (x (D.value q.k q.c) = x (D.value q.i q.b)) &&
    !(decide (x (D.value q.k q.c) = 0) && decide (x (D.mark q.k) = 0)) &&
    !protectedKey (D.symbol x s q.i q.b) (D.symbol x s q.k q.c) then 1 else 0) = 1
  rw [empty,h,slot_equal q ev,ev.2.1,ev.2.2.1,ev.2.2.2.1]
  simp

theorem same_slot (reg : D.Coordinates) (hh : D.Distinct) (q : D.SinglePair j)
    (b : Bool) :
    16384 * charge q q.i b ≤ 2 * (640:ℝ) := by
  have fr := D.pair_fresh hh (show q.i ≠ q.k from fun e => q.earlier.ne (congrArg D.ht e)) b q.c
  refine mass_table reg fr (fun _ : Fin 1 => q.i) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ => b) sameGrid 512 640 (by norm_num) same_sum ?_
  intro x s ev
  have sn := ev.2
  have ha : x (D.value q.i q.b) = 0 := by
    by_cases a : q.b = b
    · rw [a,sn.2.1]
    have neq : q.b = !b := by cases b <;> cases m : q.b <;> simp_all
    rw [neq,← D.mark_partner,map_add,sn.1,sn.2.1,add_zero]
  have xp := (slot_equal q ev).trans ha
  have hk : x (D.mark q.k) ≠ 0 := fun eq => ev.2.2.2.2.1 ⟨xp,eq⟩
  simp [sameGrid,observe,pairRows,sn.1,sn.2.1,sn.2.2.1,hk,xp]

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.same_slot
