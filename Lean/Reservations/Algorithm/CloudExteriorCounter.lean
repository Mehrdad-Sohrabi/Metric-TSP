import CloudExteriorTreeCount
import CloudExteriorCountTime
import MetricTSP.Algorithm.MatrixTreeBridge

namespace Reservations.Exterior.Code
open Turing Turing.MultiTapeTM
open MetricTSP

noncomputable def matrix : Counter := fun p => (wgOfWeights p.1 p.2).weightedSpanningTreeCount

theorem matrix_counts : Counts matrix := by
  apply counts_of_trees
  intro n ws h
  refine wgOfWeights_spanningTreeCount_eq h (E:=completeEdges (Fin n)) (Finset.Subset.refl _) ?_
  intro e he
  apply edgeVec_of_isDiag
  exact Classical.byContradiction fun hn => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)

theorem matrix_time : ComputableInPolyTime matrix counterEnc encIntBin :=
  computableInPolyTime_treeCount

theorem full_fit_time : ComputableInPolyTime (updates matrix) inputEnc bookEnc :=
  updates_time matrix_time

theorem full_fit {n : ℕ} (hn : 2 ≤ n) (xs : List ℚ)
    (μ : TSPGap.TreeDist n (Trees.internal (edgeVec (n+1) xs))) (hμ : TSPGap.IsMaxEntropyLimit μ) :
    updates matrix (n,xs) = (Trees.history (search matrix n xs)).map code ∧
    (Trees.fitted hn (search matrix n xs)).tv (Trees.asLaw μ) ≤ 1/(10^14*((n:ℝ)+1)) :=
  ⟨updates_eq _ _ _, (Trees.fit_spec hn μ hμ (search_valid matrix_counts hn xs μ)).2⟩

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.full_fit
#print axioms Reservations.Exterior.Code.full_fit_time
