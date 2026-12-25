import RecursiveTSP.Main

#print TSPGap.edgeFinset
#print TSPGap.cutEdges
#print TSPGap.cutSum
#print TSPGap.subtourLP
#print TSPGap.IsMetric
#print TSPGap.lpCost
#print TSPGap.tourCost
#print RecursiveTSP.lpValues
#print RecursiveTSP.tourValues
#print RecursiveTSP.lpOpt
#print RecursiveTSP.tourOpt
#print RecursiveTSP.ratios
#print RecursiveTSP.integralityRatio

#check @RecursiveTSP.subtour_polytope_rounding
#print axioms RecursiveTSP.subtour_polytope_rounding
#check @RecursiveTSP.metric_tsp_tour_bound
#print axioms RecursiveTSP.metric_tsp_tour_bound
#check @RecursiveTSP.metric_tsp_opt_bound
#print axioms RecursiveTSP.metric_tsp_opt_bound
#check @RecursiveTSP.metric_tsp_ratio_bound
#print axioms RecursiveTSP.metric_tsp_ratio_bound
#check @RecursiveTSP.subtour_integrality_ratio
#print axioms RecursiveTSP.subtour_integrality_ratio

open TSPGap RecursiveTSP

example : integralityRatio Set.univ ≤ (14999999 : ℝ) / 10000000 := by
  convert subtour_integrality_ratio using 1
  norm_num

example {n : ℕ} (hn : 3 ≤ n) (c x : Sym2 (Fin n) → ℝ)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (i : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk i i),
      w.IsHamiltonianCycle ∧ (w.edges.map c).sum ≤
        ((3 : ℝ) / 2 - 10 ^ (-7 : ℤ)) * ∑ e ∈ edgeFinset n, c e * x e := by
  rw [zpow_neg, zpow_ofNat, ← one_div]
  exact metric_tsp_tour_bound hn hc hx
