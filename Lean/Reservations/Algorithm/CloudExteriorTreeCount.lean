import CloudExteriorMatrix
import MetricTSP.Basic.SpanningTrees

/-! Identification of the two off-diagonal spanning-tree families. The
first uses connectivity and cardinality, the second connectivity and
acyclicity. This transfers the weighted Matrix–Tree count without fitting
a different distribution. -/
namespace Reservations.Exterior.Code
open TSPGap Finset Trees
open MetricTSP (edgePairs edgeVec completeEdges spanningTrees)
set_option maxHeartbeats 1800000

theorem family_eq (n : ℕ) : spanningTrees (completeEdges (Fin n)) = treeFamily n := by
  classical
  ext T
  simp only [spanningTrees,mem_filter,mem_powerset,MetricTSP.IsSpanningTree,mem_treeFamily,
    SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · rintro ⟨sub,_,con,cnt⟩
    have loop : ∀ e ∈ T, ¬ e.IsDiag := fun e he => (mem_filter.mp (sub he)).2
    have eq : (SimpleGraph.fromEdgeSet (↑T : Set (Edge n))).edgeSet = (↑T : Set (Edge n)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext x
      simp only [Set.mem_sdiff,mem_coe,Sym2.mem_diagSet,and_iff_left_iff_imp]
      exact loop x
    simp [eq] at cnt
    exact ⟨loop,by omega,con⟩
  · rintro ⟨loop,cnt,con⟩
    have sub : T ⊆ completeEdges (Fin n) := fun e he => mem_filter.mpr ⟨mem_univ _,loop e he⟩
    refine ⟨sub,sub,con,?_⟩
    have hn : 0 < n := Fin.pos_iff_nonempty.mpr con.nonempty
    have eq : (SimpleGraph.fromEdgeSet (↑T : Set (Edge n))).edgeSet = (↑T : Set (Edge n)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext x
      simp only [Set.mem_sdiff,mem_coe,Sym2.mem_diagSet,and_iff_left_iff_imp]
      exact loop x
    simp [eq]
    omega

theorem counts_of_trees {counter : Counter}
    (ht : ∀ (n : ℕ) (ws : List ℕ), ws.length = (edgePairs n).length →
      (counter (n,ws):ℝ) =
        ∑ T ∈ spanningTrees (completeEdges (Fin n)),
          MetricTSP.treeWeight (edgeVec n (ws.map (Nat.cast : ℕ → ℚ))) T) :
    Counts counter := by
  intro n f
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  rw [ht n _ (by simp),family_eq,List.map_map]
  rw [sum_coe_sort (treeFamily n) (fun T => ∏ e ∈ T, (f (code e):ℝ))]
  refine sum_congr rfl fun T hT => prod_congr rfl fun e he => ?_
  have off := (mem_treeFamily.mp hT).1 e he
  induction e using Sym2.ind with
  | _ i j =>
    have ne : i ≠ j := by simpa using off
    rw [MetricTSP.edgeVec_map n _ ne]
    simp

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.counts_of_trees
