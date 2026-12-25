import Reservations.SoftNextDirect

/-! # All trials succeed on four marked ends with two simple strings -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

namespace PairBlock
variable (g : q.PairBlock H J)
include g

theorem outside_link (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    {i j : Fin q.final.card} (h : s(i,j) ∈ T \ H) :
    q.U j ∉ cluster (q.indexed H) J (q.U i) := by
  have hJ := q.blocks.sub J (mem_filter.mp g.rel.1).1
  obtain ⟨ht,hn⟩ := mem_sdiff.mp h
  intro h
  have hr : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr ((mem_cluster.mp h).2.mono (remaining_mono _ hJ))
  have adj : (edgeGraph T).Adj i j :=
    q.indexed_adj.mp (q.adj_of_mem (t.sub.trans (q.block_sub _)) ht)
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.acyclic adj)
  refine hr.mono ?_
  intro x y e
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono keep e,?_⟩
  intro he
  exact hn ((Set.mem_singleton_iff.mp he) ▸ (edgeGraph_adj.mp e).1)

theorem four_three_test (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hz : q.cycles J = 0) (four : (q.terminals J).card = 4)
    (hm : 3 ≤ (q.marked J).card) : (H \ q.trialEdges T J).card ≤ 3 := by
  have hr : ∀ e ∈ T \ H, 1 ≤ q.touchesIn (q.terminals J) e := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      obtain ⟨hF,hi,hj⟩ := q.block_mem.mp (t.sub (mem_sdiff.mp he).1)
      rw [q.touches_pair (q.mem_F.mp hF).ne]
      by_cases h : q.U i ∈ q.terminals J
      · rw [ite_eq_left h];omega
      have ord : q.U i ∈ q.ordinary := by_contra fun h' => h (mem_sdiff.mpr ⟨hi,h'⟩)
      have := g.simple_four t keep hz four hm (g.at_point hi) (cluster_self _ hi)
        ord hj (g.outside_link t keep he) (q.mem_F.mp hF)
      rw [ite_eq_left this.1];omega
  have := g.miss_if_terminal t keep hr
  have := g.pairs
  omega

variable (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hz : q.cycles J = 0) (four : (q.terminals J).card = 4)
    (hm : (q.marked J).card = 4)
include t keep hz four hm

theorem four_closed (hu : u ∈ J) (ho : u ∈ q.ordinary)
    (hw : w ∈ J) (edge : R.graph.Adj u w) :
    (remaining (q.indexed H) J).Reachable u w := by
  by_contra hn
  have no : w ∉ cluster (q.indexed H) J u := fun e => hn (mem_cluster.mp e).2
  have h := g.simple_four t keep hz four (by omega) (g.at_point hu)
    (cluster_self _ hu) ho hw no edge
  omega

theorem four_ready (hu : u ∈ J) (ho : u ∈ q.ordinary) : q.Ready T J u := by
  refine ⟨ho,hu,q.ordinary_degree (mem_filter.mp g.rel.1).1 hu ho,fun v hv => ⟨?_,?_⟩⟩
  · intro a
    have reach := g.four_closed t keep hz four hm hu ho hv
      (q.indexed_le (t.sub.trans (q.block_sub _)) a)
    apply q.basis_core g.rel.1 g.hh.1
    obtain ⟨i,j,rfl,rfl,adj⟩ := a
    have edge : s(i,j) ∈ H := by
      by_contra hn
      exact g.outside_link t keep (mem_sdiff.mpr ⟨(edgeGraph_adj.mp adj).1,hn⟩)
        (mem_cluster.mpr ⟨hv,reach⟩)
    exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨edge,adj.ne⟩)
  intro he
  apply q.indexed_mono keep
  have eq : H = q.heavyPool J := eq_of_subset_of_card_le g.hh.1.sub (by
    have := q.cycles_eq g.rel g.hh.1
    omega)
  rw [eq]
  exact q.ordinary_link g.rel.1 hu ho he

theorem four_end (hu : u ∈ J) (ho : u ∈ q.ordinary) (hp : p ∈ q.terminals J)
    (adj : (q.indexed H).Adj u p) : p ∈ q.options T J u := by
  have hpj := (mem_sdiff.mp hp).1
  have leaf : Residual.LeafAt (q.indexed H) J p u := by
    have h := g.terminal_degrees t keep hz _ hp
    rw [q.neighbor_valence (g.hh.1.sub.trans inter_subset_right)] at h
    exact fun _ hv edge => card_le_one.mp h.le _ (mem_filter.mpr ⟨hv,edge⟩)
      _ (mem_filter.mpr ⟨hu,adj.symm⟩)
  obtain ⟨y,b,_⟩ := (g.four_ready t keep hz four hm hu ho).2.has_other
    (q.indexed_forest t.acyclic) hpj (q.indexed_mono keep adj)
  refine q.options_mem.mpr ⟨hpj,ho,y,b,?_⟩
  intro v hv edge hvp
  have hr := g.four_closed t keep hz four hm hu ho hv edge
  obtain ⟨z,hz',uz,zv⟩ := neighbor_of_reachable (q.indexed H) J
    (mem_erase.mpr ⟨edge.ne.symm,hv⟩) hr.symm
  rcases b.limited z (mem_erase.mp hz').2 (q.indexed_mono keep uz) with rfl|rfl
  · obtain ⟨w,hw,zw,_⟩ := neighbor_of_reachable (q.indexed H) (J.erase u)
      (mem_erase.mpr ⟨hvp,mem_erase.mpr ⟨edge.ne.symm,hv⟩⟩) zv
    exact ((mem_erase.mp (mem_erase.mp hw).2).1 (leaf (w) (mem_erase.mp
      (mem_erase.mp hw).2).2 zw)).elim
  exact zv.symm.mono (remaining_le (q.indexed_mono keep) _)

theorem four_trials : H ⊆ q.trialEdges T J := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have adj := q.adj_of_mem (g.hh.1.sub.trans (inter_subset_right.trans (q.block_sub _))) he
    obtain ⟨_,hi,hj⟩ := q.block_mem.mp (t.sub (keep he))
    by_cases ho : q.U i ∈ q.ordinary
    · by_cases ho' : q.U j ∈ q.ordinary
      · exact q.pair_test g.rel.1 t (keep he) (g.four_ready t keep hz four hm hi ho)
          (g.four_ready t keep hz four hm hj ho')
      exact mem_filter.mpr ⟨keep he,_,_,g.four_end t keep hz four hm hi ho
        (mem_sdiff.mpr ⟨hj,ho'⟩) adj,rfl⟩
    have ho' := (q.basis_touches g.hh.1 adj).resolve_left ho
    exact mem_filter.mpr ⟨keep he,_,_,g.four_end t keep hz four hm hj ho'
        (mem_sdiff.mpr ⟨hi,ho⟩) adj.symm,Sym2.eq_swap⟩

end PairBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PairBlock.four_trials
