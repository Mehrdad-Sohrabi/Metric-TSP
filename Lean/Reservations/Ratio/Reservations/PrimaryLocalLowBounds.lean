import Reservations.PrimaryLocalLowFrequency
/-!
# The four low count formulas on the physical panel
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q) (hz : Z j = .single q)

include lt in
theorem mark_low : ∀ i, D.Below (D.ht P.k) (adjoin (D.mark q.i) (base P) i) := by
  rintro (_|i)
  · exact fun l h => D.mark_lower q.i l (lt.le.trans h)
  exact below_base P i

theorem total_eq {R : Type} [Fintype R] [DecidableEq R] (z : (R → F) → Base) (a d : (R → F) → F)
    (n : ℕ) (c : 16384 * 2 / ((2:ℝ)^(Fintype.card R + 7)) = (n:ℝ)) :
    total z a d = ((n * ∑ w : R → F, ∑ s : Coins, hit (z w) (a w) (d w) s : ℕ) : ℝ) := by
  simp only [total,tally,Nat.cast_mul,Nat.cast_sum]
  rw [←mul_div_assoc,mul_div_right_comm,c]
  apply congrArg (fun v : ℝ => (n:ℝ) * v)
  refine sum_congr (by ext i; simp) fun w _ => ?_
  exact sum_congr (by ext i; simp) (fun _ _ => rfl)

include reg hh lt no hz
theorem bound_aligned (a b : Slot)
    (e : D.value q.i q.b = X P a) (e' : D.value q.i (!q.b) = X P b) :
    remainingCount Z q ≤ (aligned a b : ℝ) := by
  have h := frequency P reg hh lt no hz (fresh_base P hh) (below_base P) id a.read
    (fun z => a.read z + b.read z) (fun _ => rfl)
    (fun x => by rw [e,read_X]) (fun x => by rw [←D.partner q.i q.b,map_add,e,e',read_X,read_X])
  refine h.trans_eq ?_
  exact total_eq _ _ _ 16 (by norm_num)

theorem bound_one (a : Slot) (opp : Bool)
    (e : D.value q.i (if opp then !q.b else q.b) = X P a)
    (fr : D.Fresh (adjoin (D.mark q.i) (base P))) :
    remainingCount Z q ≤ (one a opp : ℝ) := by
  have h := frequency P reg hh lt no hz fr (mark_low P lt) (fun z => z ∘ some)
    (fun z => a.read (z ∘ some) + if opp then z none else 0) (fun z => z none)
    (fun _ => rfl) (fun x => by
      change a.read (observe (base P) x) + (if opp then x (D.mark q.i) else 0) = _
      rw [←read_X,←e]
      cases opp
      · simp
      simp only [ite_true,←map_add,D.mark_partner,Bool.not_not]) (fun _ => rfl)
  refine h.trans_eq ?_
  exact total_eq _ _ _ 8 (by norm_num)

theorem bound_marked (m : Mark) (e : D.mark q.i = M P m)
    (fr : D.Fresh (adjoin (D.value q.i q.b) (base P))) :
    remainingCount Z q ≤ (marked m : ℝ) := by
  have h := frequency P reg hh lt no hz fr (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact below_base P i)
    (fun z => z ∘ some) (fun z => z none) (fun z => m.read (z ∘ some))
    (fun _ => rfl) (fun _ => rfl) (fun x => by rw [e,read_M]; rfl)
  refine h.trans_eq ?_
  exact total_eq _ _ _ 8 (by norm_num)

theorem bound_both (fr : D.Fresh (adjoin (D.value q.i q.b) (adjoin (D.mark q.i) (base P)))) :
    remainingCount Z q ≤ (both : ℝ) := by
  have h := frequency P reg hh lt no hz fr (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact mark_low P lt i)
    (fun z => z ∘ some ∘ some) (fun z => z none) (fun z => z (some none))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine h.trans_eq ?_
  exact total_eq _ _ _ 4 (by norm_num)

#print axioms bound_one
#print axioms bound_both
end Reservations.Selection.System.Transfer.LowerPanel
