import Reservations.DonorNextExactSelect

/-! # §13. High primary charge bounded by the corresponding form -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighExact
open LocalBits OneHigh UpperPanel
variable {B : RowPair D (row p)} {r : Form} (hi : high p)

include reg hh hi
theorem actual_cap (hz : Z j = .single p) (once : ¬twice D (row p)) (rel : r.fits B)
    (pick : Pick Z p (raw j)) : raw j ≤ r.cap (decide (owned p)) := by
  have lt := OneHigh.lower B reg hh hi
  rw [pick.tight (.inl once),Nat.ceil_le]
  unfold Form.fits at rel
  split at rel
  next e =>
    subst r
    have hl : ∀ i, D.Below (D.ht p.i) (adjoin (D.mark p.i) (OneHigh.rows B) i) := by
      rintro (_|i)
      · exact D.mark_lower _
      exact below_rows B lt i
    by_cases own : owned p
    · have h : remainingCount Z p ≤ (OneHigh.free : ℝ) :=
        count_bound B reg hh lt once hz rel hl
          (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
      rw [decide_eq_true own]
      rw [OneHigh.fresh] at h
      exact_mod_cast h
    have h := triple_count B reg hh lt once hz own rel hl
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
    rw [decide_eq_false own]
    exact h.trans (by exact_mod_cast free_triple.le)
  next e =>
    obtain ⟨u,v⟩ := r.finite_count e
    let w := r.bits
    let d := lin (w 0) (w 1) (w 2) (w 3)
    by_cases own : owned p
    · have h : remainingCount Z p ≤ (census (w 0) (w 1) (w 2) (w 3) : ℝ) :=
        count_bound B reg hh lt once hz (independent B hh) (below_rows B lt) id d
          (fun _ => rfl) (fun x => by rw [rel,observe_lin]) 32 (by norm_num)
      rw [decide_eq_true own,←u]
      exact h
    have h := triple_count B reg hh lt once hz own (independent B hh) (below_rows B lt) id d
      (fun _ => rfl) (fun x => by rw [rel,observe_lin]) 32 (by norm_num)
    rw [decide_eq_false own]
    exact h.trans (by exact_mod_cast v.le)

end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.actual_cap
