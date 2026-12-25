import Reservations.TransferStrictOwner

/-!
# The seven independent bits of the paired single residual

The lower slot and its partner have opposite designations. The
two slot planes give four independent mask bits, and the three
designation coins are independent of them. An additional row
conditions on the owner's mark. Exactly fourteen of the 128
conditional inputs survive both coverage tests and the parity test.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table UpperPanel Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y M : J} {d : Bool} {Z : D.Family} {q : D.SinglePair j}

namespace OnePaired

abbrev Trace := Option (Fin 4) → F
abbrev Flips := Fin 3 → Bool

def hit (x : Trace) (s : Flips) : ℕ :=
  let a := x (some 0)
  let h := x (some 1)
  let b := x (some 2)
  let t := x (some 3)
  if x none = 0 ∧ b = h ∧ ownCover a h (s 0) (s 1) ≠ true ∧
      ((a = 0 ∧ s 0 = false ∧ strictCover (a+h) h t (!(s 1)) (s 2) ≠ true) ∨
       (h = 0 ∧ t = 0 ∧ (!(s 0)) = ((!(s 1)) != s 2))) then 1 else 0

theorem recorded : (∑ x : Trace, ∑ s : Flips, hit x s) = 14 := by
  decide +kernel

def rows (q : D.SinglePair j) (M : J) (d : Bool) :=
  adjoin (D.mark j) (D.pairRows q.i M q.b d)

def ids (q : D.SinglePair j) (M : J) := ![q.k,q.i,M]
def flags (q : D.SinglePair j) (d : Bool) := ![q.c,q.b,d]
def signs (q : D.SinglePair j) (M : J) (d : Bool) (s : J → Bool) : Flips :=
  fun i => decide (s (ids q M i) = flags q d i)

variable (hh : D.Distinct) (low : D.ht M < D.ht q.i)

include low hh in
theorem fresh (d : Bool) : D.Fresh (rows q M d) := by
  apply D.adjoin_fresh (D.pair_fresh hh (show q.i ≠ M from fun h => low.ne (congrArg D.ht h.symm)) q.b d)
    (D.repr_top _ _ q.earlier (q.pair.trans (add_comm _ _))) (D.bound q.k)
  intro i
  fin_cases i
  · exact value_below_of_lt _ q.earlier
  · exact fun _ t => D.mark_lower _ _ (q.earlier.le.trans t)
  · exact value_below_of_lt _ (low.trans q.earlier)
  exact fun _ t => D.mark_lower _ _ ((low.trans q.earlier).le.trans t)

include low in
theorem distinct : Function.Injective (ids q M) := by
  intro i k h
  have a := congrArg D.ht h
  have b := q.earlier
  fin_cases i <;> fin_cases k <;> simp [ids] at a ⊢ <;> omega

include low hh in
theorem mean (reg : D.Regular) (d : Bool) :
    D.mean (fun x s => (hit (observe (rows q M d) x) (signs q M d s) : ℝ)) = 14/256 := by
  let f : Trace → Flips → ℝ := fun x s => hit x s
  have eq := D.oriented_table reg.complete (fresh hh low d) (ids q M) (distinct low) (flags q d) f
  have tally_eq : tally f = 14 := by
    rw [show tally f = ((∑ x : Trace, ∑ s : Flips, hit x s : ℕ) : ℝ) from by
      simp only [tally,f,Nat.cast_sum]
      refine sum_congr (by ext i; simp) fun x _ => ?_
      exact sum_congr (by ext i; simp) (fun _ _ => rfl),recorded]
    norm_num
  rw [tally_eq] at eq
  norm_num at eq ⊢
  exact eq

end OnePaired
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.OnePaired.mean
