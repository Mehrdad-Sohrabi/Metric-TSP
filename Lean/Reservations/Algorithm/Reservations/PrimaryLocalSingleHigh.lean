import Reservations.PrimaryLocalSingleFrequency
import Reservations.PrimaryLocalOnce
/-!
# Upper single-representation records in §13

The tally is 1600 for an independent lower mark. The dependent
cases cost at most 1856, falling to 1792 with a represented upper
mark. Both bounds include the possible strict cut.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.OneHigh
open Finset Parity Classical LocalBits UpperPanel TwoFlows
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (reg : D.Regular) (hh : D.Distinct)
    (once : ¬twice D (row q)) (hz : Z j = .single q)
include reg hh once hz

theorem single_high (rep : D.Represented (row q)) (hi : D.height (D.mark q.k) = D.ht q.i) :
    OneRecord Z q := by
  obtain ⟨k,t,a,b,l,e⟩ := rep
  let B : RowPair D (row q) := ⟨k,t,a,b,l,e⟩
  have lt := lower B reg hh hi
  intro _
  refine ⟨?_,fun lo => (lo.ne hi.symm).elim⟩
  rcases span_or_fresh (independent B hh) (D.mark_below q.i) with ⟨w,eq⟩|fr
  · let d := lin (w 0) (w 1) (w 2) (w 3)
    have h : remainingCount Z q ≤ (census (w 0) (w 1) (w 2) (w 3) : ℝ) :=
      count_bound B reg hh lt once hz (independent B hh) (below_rows B lt) id d
        (fun _ => rfl) (fun x => by rw [eq,observe_lin]) 32 (by norm_num)
    apply h.trans
    apply Nat.cast_le.mpr
    by_cases yes : D.Represented (D.mark q.k)
    · simpa [threshold,hi,yes] using allowed B reg hh hi yes w eq
    simpa [threshold,hi,yes] using (checked (w 0) (w 1) (w 2) (w 3)).1
  have h : remainingCount Z q ≤ (free : ℝ) :=
    count_bound B reg hh lt once hz fr (by
      rintro (_|i)
      · exact D.mark_lower _
      exact below_rows B lt i)
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  apply h.trans
  apply Nat.cast_le.mpr
  rw [fresh]
  unfold threshold
  split_ifs <;> decide

#print axioms single_high
end Reservations.Selection.System.Transfer.OneHigh
