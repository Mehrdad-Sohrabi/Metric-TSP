import Reservations.TransferPathSparse
import Reservations.PaperZeroCount

/-!
# From the cographic sparsity inequality to the local Hall inputs
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {M j k i : J} {b : Bool} {K : Finset J} {Z : D.Family}

theorem adj_link (same : level D j = level D k) : adj D j k ↔ linked D j k := by
  constructor
  · rintro ⟨r,_,eq⟩
    exact linked_of eq
  intro e
  obtain ⟨i,b,a⟩ := linked_repr e
  exact ⟨(i,b),same.symm,a⟩

theorem incidence_rows (top : atTop D M K) :
    incidences D K = (((K ×ˢ K).filter (fun r => linked D r.1 r.2)).card : ℝ) := by
  rw [card_filter,Finset.sum_product]
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [adj_link ((top _ hj).trans (top _ hk).symm)]
  by_cases h : linked D j k <;> simp [ind,h]

theorem pivot_rows (D : System I J A) (M : J) (K : Finset J) :
    (∑ j ∈ K, links D M j) =
      (((K ×ˢ (univ : Finset Bool)).filter
        (fun r => D.slotRow (D.mark r.1 + D.value M r.2))).card : ℝ) := by
  rw [card_filter,Finset.sum_product]
  simp only [Nat.cast_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  by_cases h : D.slotRow (D.mark j + D.value M b) <;> simp [ind,h]

variable [Fintype I] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ)
include reg hh hg

theorem sparse_marked : SparseMarked D := by
  intro M K top n
  rw [incidence_rows top]
  exact_mod_cast sparse_marks reg hh hg M K top n

theorem sparse_pivots : SparsePivots D := by
  intro M K top
  rw [incidence_rows top,pivot_rows]
  exact_mod_cast Paths.sparse_pivots reg hh hg M K top


end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.sparse_marked
#print axioms Reservations.Selection.System.Transfer.ZeroData.sparse_pivots
