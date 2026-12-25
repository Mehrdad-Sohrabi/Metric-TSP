import Reservations.MeanLower

/-!
# The case split of the source estimates (donor:means)

Manuscript Draft 7548–7568 and the type-one setup 6983–7008. For a type-one owner `j` with single
pair `q` (lower donor slot `a = value q.i q.b` at index `l = ht q.i`, upper donor `q.k` with mark
`h_i = mark q.k` of top `m`), the important row is `r = h_i + a` (`rowR`). The manuscript splits
by the number `n` of representations of `r` and, for `n > 0`, by whether `h_i + h_a` is a slot
(*paired*); "in the remaining cases `l ≠ k`" with `k = top(r)`.

* `unpaired_top_ne`: if `h_i + h_a` is not a slot, no representation `r = u + c` has its upper
  slot at the lower donor's index (the manuscript's `l ≠ k`).
* `donor_cases`: every type-one owner falls in one of the four cases
  (1) `l < m`, where the lower donor is free (`meanC_lower_free`);
  (2) `m ≤ l`, `r` unrepresented (`n = 0`);
  (3) `m ≤ l`, paired;
  (4) `m ≤ l`, `r` represented and unpaired, with `k ≠ l` for every representation.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The row `r = h_i + a` of a type-one owner. -/
def rowR {j : J} (q : D.SinglePair j) : A := D.mark q.k + D.value q.i q.b

/-- Paired: `h_i + h_a` is a slot. -/
def Paired {j : J} (q : D.SinglePair j) : Prop := ∃ v d, D.mark q.k + D.mark q.i = D.value v d

/-- Unpaired owners have no representation of `r` with upper slot at the lower donor's index. -/
theorem unpaired_top_ne (hh : D.Distinct) {j : J} (q : D.SinglePair j) (np : ¬ Paired q)
    {u v : J} {c d : Bool} (_hlt : D.ht v < D.ht u) (he : rowR q = D.value u c + D.value v d) :
    D.ht u ≠ D.ht q.i := by
  intro hu
  have e : u = q.i := D.inj hu
  rw [e] at he
  unfold rowR at he
  by_cases hc : c = q.b
  · rw [hc] at he
    have h1 : D.mark q.k = D.value v d := by
      have h2 : D.mark q.k + D.value q.i q.b = D.value v d + D.value q.i q.b := by
        rw [he, add_comm]
      exact add_right_cancel h2
    exact hh.sep q.k v d h1
  · have hc' : c = !q.b := by cases c <;> cases h : q.b <;> simp_all
    rw [hc'] at he
    have hp : D.value q.i (!q.b) = D.value q.i q.b + D.mark q.i := by
      rw [← D.partner q.i q.b, ← add_assoc, double_zero, zero_add]
    rw [hp] at he
    apply np
    refine ⟨v, d, ?_⟩
    have h2 : D.mark q.k + D.value q.i q.b = (D.mark q.i + D.value v d) + D.value q.i q.b := by
      rw [he]
      abel
    have h3 : D.mark q.k = D.mark q.i + D.value v d := add_right_cancel h2
    rw [h3]
    have h4 : D.mark q.i + D.value v d + D.mark q.i = D.value v d + (D.mark q.i + D.mark q.i) := by
      abel
    rw [h4, double_zero, add_zero]

/-- Every type-one owner falls in one of the four cases of the source estimates. -/
theorem donor_cases (complete : D.Coordinates) (hh : D.Distinct) {j : J} (q : D.SinglePair j) :
    ∃ m, D.Top m (D.mark q.k) ∧
      (D.ht q.i < m ∨
       (m ≤ D.ht q.i ∧ ¬ D.Represented (rowR q)) ∨
       (m ≤ D.ht q.i ∧ Paired q) ∨
       (m ≤ D.ht q.i ∧ D.Represented (rowR q) ∧ ¬ Paired q ∧
         ∀ u v c d, D.ht v < D.ht u → rowR q = D.value u c + D.value v d → D.ht u ≠ D.ht q.i)) := by
  obtain ⟨m, hm⟩ := complete _ (hh.nz q.k)
  refine ⟨m, hm, ?_⟩
  rcases lt_or_ge (D.ht q.i) m with h | h
  · exact .inl h
  · by_cases hr : D.Represented (rowR q)
    · by_cases hp : Paired q
      · exact .inr (.inr (.inl ⟨h, hp⟩))
      · exact .inr (.inr (.inr ⟨h, hr, hp, fun u v c d hlt he => unpaired_top_ne hh q hp hlt he⟩))
    · exact .inr (.inl ⟨h, hr⟩)

end Reservations.Selection.System
