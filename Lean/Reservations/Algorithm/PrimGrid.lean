import ChristofidesBounds
import RecursiveTSP.Threshold

/-!
# The executable minimum tree and the hierarchy of price components

The tree returned by Prim satisfies exactly the level-set reachability
predicate used by the Kruskal arguments in RecursiveTSP. For each level
the output tree therefore gives the component count and the LP defect.
-/

namespace Reservations.Prim
open SimpleGraph Finset TSPGap

variable {n : ℕ} {d : Cost n} {F : Links n}

lemma cheaper_path (hconn : (graph F).Connected)
    (hmin : ∀ T, (graph T).Connected → ∑ e ∈ F, d e ≤ ∑ e ∈ T, d e)
    {u v : Fin n} (huv : u ≠ v) (he : s(u,v) ∉ F)
    (p : (graph F).Walk v u) (hp : p.IsPath)
    {i j : Fin n} (hij : s(i,j) ∈ p.edges) : d s(i,j) ≤ d s(u,v) := by
  let U : Links n := insert s(u,v) F
  have hsub : graph F ≤ graph U := graph_mono (subset_insert _ _)
  have hadj : (graph U).Adj u v := adj_iff.mpr ⟨mem_insert_self _ _,huv⟩
  have hne : s(u,v) ∉ (p.mapLe hsub).edges := by
    rw [Walk.edges_mapLe_eq_edges]
    exact fun h => he (adj_iff.mp (p.adj_of_mem_edges h)).1
  let C := Walk.cons hadj (p.mapLe hsub)
  have hc : C.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hp.mapLe hsub,hne⟩
  have hmem : s(i,j) ∈ F := (adj_iff.mp (p.adj_of_mem_edges hij)).1
  have hcie : s(i,j) ∈ C.edges := by
    unfold C
    rw [Walk.edges_cons,Walk.edges_mapLe_eq_edges]
    exact List.mem_cons_of_mem _ hij
  have hnb : ¬ (graph U).IsBridge s(i,j) :=
    fun h => h.notMem_edges_of_isCycle hc hcie
  have hdel := (hconn.mono hsub).preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hmono : (graph U).deleteEdges {s(i,j)} ≤ graph (U.erase s(i,j)) := by
    intro a b hab
    obtain ⟨had,hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
    obtain ⟨hm,hnab⟩ := adj_iff.mp had
    exact adj_iff.mpr ⟨mem_erase.mpr ⟨hn,hm⟩,hnab⟩
  have hle := hmin _ (hdel.mono hmono)
  have hr := sum_erase_add U d (mem_insert_of_mem hmem : s(i,j) ∈ U)
  have hadd : ∑ e ∈ U, d e = d s(u,v) + ∑ e ∈ F, d e := sum_insert he
  linarith only [hle,hr,hadd]

/-- Restrict any minimum tree to any set of edges closed under cheaper
or equal prices. This covers strict thresholds and inclusive ties. -/
lemma restrict_reach (hF : IsSpanningTree n F)
    (hmin : ∀ T, (graph T).Connected → ∑ e ∈ F, d e ≤ ∑ e ∈ T, d e)
    (L : Links n) (hL : ∀ e ∈ L, ∀ f ∈ F, d f ≤ d e → f ∈ L) :
    (edgeGraph (F ∩ L)).Reachable = (edgeGraph L).Reachable := by
  have hedge {u v : Fin n} (ha : (edgeGraph L).Adj u v) :
      (edgeGraph (F ∩ L)).Reachable u v := by
    obtain ⟨hm,hne⟩ := adj_iff.mp ha
    by_cases he : s(u,v) ∈ F
    · exact (adj_iff.mpr ⟨mem_inter.mpr ⟨he,hm⟩,hne⟩).reachable
    obtain ⟨p,hp⟩ := (hF.2.2.preconnected v u).exists_isPath
    have hall : ∀ e ∈ p.edges, e ∈ (edgeGraph (F ∩ L)).edgeSet := by
      intro e h
      induction e using Sym2.ind with
      | _ i j =>
        have ha' := p.adj_of_mem_edges h
        have hmem := (adj_iff.mp ha').1
        have hle := cheaper_path hF.2.2 hmin hne he p hp h
        exact adj_iff.mpr ⟨mem_inter.mpr ⟨hmem,hL _ hm _ hmem hle⟩,ha'.ne⟩
    exact (p.transfer _ hall).reachable.symm
  funext u v
  apply propext
  refine ⟨fun h => h.mono (edgeGraph_mono inter_subset_right),?_⟩
  rintro ⟨w⟩
  induction w with
  | nil => exact Reachable.rfl
  | cons h _ ih => exact (hedge h).trans ih

theorem minimum_isKruskal (hF : IsSpanningTree n F)
    (hmin : ∀ T, (graph T).Connected → ∑ e ∈ F, d e ≤ ∑ e ∈ T, d e) :
    IsKruskal (-d) F := by
  refine ⟨hF,fun t => restrict_reach hF hmin (levelSet (-d) t) ?_⟩
  intro e he f hf hle
  exact mem_levelSet.mpr ⟨subset_edgeFinset_of_isSpanningTree hF hf,
    (mem_levelSet.mp he).2.trans (neg_le_neg hle)⟩

theorem rationalTree_grid (hn : 1 ≤ n) {c : Prices n} (hc : Metric c) :
    ∃ T, Optimal c (rationalTree (input c)) T ∧ IsKruskal (-(realCost c)) T ∧
      (∀ t, (edgeGraph (T ∩ RecursiveTSP.Price.low (realCost c) t)).Reachable =
        (edgeGraph (RecursiveTSP.Price.low (realCost c) t)).Reachable) ∧
      (∀ t : ℝ, ((T.filter (fun e => t ≤ realCost c e)).card : ℝ) =
        (numComp (RecursiveTSP.Price.low (realCost c) t) : ℝ) - 1) ∧
      (∀ x ∈ subtourLP n, ∀ e ∈ T,
        (∑ f ∈ T, realCost c f) + realCost c e ≤ lpCost (realCost c) x) := by
  obtain ⟨T,hT⟩ := tree_spec (intMatrix_metric hc) hn
  have ht : IsSpanningTree n T := ⟨hT.offdiag,hT.card,hT.connected⟩
  have hmin (U : Links n) (hU : (graph U).Connected) :
      ∑ e ∈ T, realCost c e ≤ ∑ e ∈ U, realCost c e := unscale_sum hc (hT.minimal U hU)
  have hk := minimum_isKruskal ht hmin
  rw [rationalTree,normalize_input]
  refine ⟨T,⟨hT.repr,hT.spanning hn,hmin⟩,hk,fun t => restrict_reach ht hmin _ ?_,
    RecursiveTSP.Price.high_rank hn hk, fun _ hx _ he =>
      RecursiveTSP.Price.mst_edge_bound hk (real_metric hc).1 hx he⟩
  intro e he f hf hle
  exact mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree ht hf,
    hle.trans_lt (mem_filter.mp he).2⟩

end Reservations.Prim
