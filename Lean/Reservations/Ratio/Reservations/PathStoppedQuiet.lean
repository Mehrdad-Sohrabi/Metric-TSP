import Reservations.PathSelectedEdits

/-!
# Section 6.4, no stopped adjacency can touch a blocked witness

A full witness uses two core adjacencies. Each is already contracted
by the prescribed heavy basis, so neither can be a completion, even
if the search was allowed arbitrary tie-breaking at the stop.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
  {J : Finset (Piece n)} {i j : Fin q.final.card}

theorem prescribed_in_pool (hj : J ∈ q.blocks.blocks)
    (he : s(i,j) ∈ P.tree) (hp : s(i,j) ∈ q.heavyPool J) : s(i,j) ∈ B.prescribed := by
  have hn : i ≠ j := fun h => (q.mem_F.mp (P.search.sub he)).ne (congrArg q.U h)
  have hr : (edgeGraph (B.heavy J)).Reachable i j := by
    rw [(B.basis J hj).reach]
    exact (edgeGraph_adj.mpr ⟨hp,hn⟩).reachable
  have hs : B.heavy J ⊆ B.prescribed :=
    fun _ hm => mem_union.mpr (.inl (mem_biUnion.mpr ⟨J,hj,hm⟩))
  by_contra hm
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp P.search.forest
    (edgeGraph_adj.mpr ⟨he,hn⟩))
  refine hr.mono ?_
  intro u v hv
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono (hs.trans P.contains) hv,?_⟩
  intro hh
  exact hm ((Set.mem_singleton_iff.mp hh) ▸ hs (edgeGraph_adj.mp hv).1)

theorem full_prescribed (hu : q.U i ∈ A.blockedSites G) (he : s(i,j) ∈ P.tree) :
    s(i,j) ∈ B.prescribed := by
  obtain ⟨J,hj,hu⟩ := mem_biUnion.mp hu
  rw [RegionalDirections.blockedIn] at hu
  split at hu
  next hc =>
    obtain ⟨hu,_,V,hv⟩ := mem_filter.mp hu
    obtain ⟨_,ho,t,a,_⟩ := q.options_mem.mp ((A.blocks J hc).dirs.tests_sub _ hv)
    have hf := P.search.sub he
    have hvj := q.witness_neighbors hj a.inside ho
      (mem_filter.mpr ⟨q.U_mem j,q.mem_F.mp hf⟩)
    have hb := q.block_mem.mpr ⟨hf,a.inside,hvj⟩
    have ht : s(i,j) ∈ q.portion P.tree J := mem_inter.mpr ⟨he,hb⟩
    have hm : q.U j ∈ usable R.graph J (q.U i) := by
      rw [a.full,mem_insert,mem_singleton]
      exact a.limited _ hvj (q.adj_of_mem
        (show q.portion P.tree J ⊆ q.F from inter_subset_left.trans P.search.sub) ht)
    exact P.prescribed_in_pool hj he (mem_inter.mpr ⟨mem_filter.mpr
      ⟨hf,i,j,rfl,ho,J,hj,(mem_filter.mp hc).2,a.inside,hm⟩,hb⟩)
  simp at hu

theorem quiet {U e b} (hu : U ∈ A.blockedSites G) (he : e ∈ P.stopped)
    (hb : b ∈ Paths.Search.labels q.U e) : b ∉ cutEdges U := by
  have hU := q.final_sub (q.ordinary_final (A.blocked_info G hu).1)
  obtain ⟨ht,hn⟩ := mem_sdiff.mp (mem_filter.mp he).1
  induction e using Sym2.ind with
  | _ i j =>
    have h₁ : U ≠ q.U i := fun h => hn (P.full_prescribed A G (h ▸ hu) ht)
    have h₂ : U ≠ q.U j := by
      intro h
      rw [Sym2.eq_swap] at ht hn
      exact hn (P.full_prescribed A G (h ▸ hu) ht)
    exact absent (R.children_disjoint hU (q.final_sub (q.U_mem i)) h₁)
      (R.children_disjoint hU (q.final_sub (q.U_mem j)) h₂) hb

end Reservations.Bands.Region.Schedule.PriceRun
