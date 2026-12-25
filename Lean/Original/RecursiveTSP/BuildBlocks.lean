import RecursiveTSP.CollectPairs
import RecursiveTSP.TwoPayment

/-!
# Building the surviving block certificate

The only input to the constructor besides an LP, a block decomposition
and a root is the terminal bound (23) at that decomposition.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) (D : Decomposition R.graph q.survive)

theorem blocks_of_terminals (hx : x ∈ subtourLP n) (r : Fin n)
    (hterm : 0 < q.tr D → 0.8 * ((q.tr D : ℝ) + 2) ≤
      2 + q.D + 6*q.E₁ + q.exposed.card + (1000/13)*q.QX q.Y) :
    Nonempty (Blocks q r) := by
  obtain ⟨a,ha⟩ := q.candidates_data D hx
  have hs : ∀ U ∈ q.Y, q.Safe U := fun _ hu => q.unexposed_safe hu
  refine ⟨{
    Y := q.Y
    safe := hs
    keep := a.keep r
    chosen := a.chosen r
    cc := max ((q.pieces.card : ℝ) - 1) 0
    bridge := q.bridge
    hc := le_max_right _ _
    parts := q.parts hx
    exposed := q.exposed.card
    forest := q.exposed_bound hx
    tr := q.tr D
    h := q.h D
    two_terminals := q.two_terminals D hx r
    leafY := if 0 < q.tr D then (q.tr D : ℝ) + 2 else 0
    block_tree := fun hc => (ite_eq_left hc).ge
    incidence := ?_
    bridge_nonneg := q.bridge_nonneg
    rank_count := a.rank_count hx r hs ha
  }⟩
  split
  · exact hterm ‹_›
  · have he : 0 ≤ q.E₁ :=
      sum_nonneg fun _ h => R.child_excess hx (q.survive_sub (mem_filter.mp h).1)
    have hd : 0 ≤ q.D := le_max_right _ _
    have hx' : 0 ≤ q.QX q.Y :=
      sum_nonneg fun _ h => le_min (q.loss_nn hx (hs _ (mem_filter.mp h).1).1) (by norm_num)
    rw [mul_zero]
    positivity

end RecursiveTSP.Price.Grid.Region.Schedule
