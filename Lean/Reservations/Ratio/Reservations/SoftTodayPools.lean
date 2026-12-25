import Reservations.SoftTodayDispatch
import Reservations.PathPriority

/-!
# Chords and retained predecessors on the underlying block tree

Both neighbors of a witness are in the heavy tree, because the witness
is ordinary and the basis spans all usable pairs. Any extra adjacency
between two witnesses lies outside the entire prescribed pool.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Indexing
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3100000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)} {U V : Piece n}
  {T : Labels q.final.card} {l : Label q.final.card → Label n}
  {B : q.BlockTrees} {p t : Piece n → Piece n}
  (I : q.Indexing) (a : Candidates R.graph (q.indexed T) J W p t)
  (tree : q.OnTree T J l) (hj : J ∈ q.cyclic)
  (ord : ∀ i ∈ W, i ∈ q.ordinary)
  (keeps : B.heavy J ⊆ T)

include tree keeps in
theorem included {i j} (e : s(i,j) ∈ T) (pool : s(i,j) ∈ q.heavyPool J) :
    s(i,j) ∈ B.heavy J := by
  have hn : i ≠ j := fun h => (q.mem_F.mp (tree.sub e)).ne (congrArg q.U h)
  have hr : (edgeGraph (B.heavy J)).Reachable i j := by
    rw [(B.basis J tree.member).reach]
    exact (edgeGraph_adj.mpr ⟨pool,hn⟩).reachable
  by_contra hm
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.forest.acyclic
    (edgeGraph_adj.mpr ⟨e,hn⟩))
  refine hr.mono ?_
  intro u v hv
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono keeps hv,?_⟩
  intro hh
  exact hm ((Set.mem_singleton_iff.mp hh) ▸ (edgeGraph_adj.mp hv).1)

include tree in
theorem off_bridge {i j} (hb : s(i,j) ∈ q.blockEdges J)
    (off : s(i,j) ∉ T) : s(i,j) ∉ q.largeBridges := by
  intro h
  obtain ⟨hf,br,_⟩ := mem_filter.mp h
  have ne : i ≠ j := fun eq => (q.mem_F.mp hf).ne (congrArg q.U eq)
  have hr : (edgeGraph T).Reachable i j := by
    rw [tree.forest.reach]
    exact (edgeGraph_adj.mpr ⟨hb,ne⟩).reachable
  apply isBridge_iff.mp br
  refine hr.mono ?_
  intro u v edge
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono tree.sub edge,?_⟩
  intro eq
  exact off ((Set.mem_singleton_iff.mp eq) ▸ (edgeGraph_adj.mp edge).1)

include a tree hj
theorem light (hu : U ∈ W) (hv : V ∈ W) (adj : R.graph.Adj U V)
    (free : ¬ (q.indexed T).Adj U V) :
    I.key U V ∈ q.portion (q.F \ q.prescribedPool) J := by
  have fu := q.blocks.sub _ tree.member (a.sub hu)
  have fv := q.blocks.sub _ tree.member (a.sub hv)
  have e := I.at_block tree.member (a.sub hu) (a.sub hv) adj
  have off : I.key U V ∉ T := by
    intro h
    have he := q.adj_of_mem tree.sub (show s(I.pick U,I.pick V) ∈ T from h)
    rw [I.loc _ fu,I.loc _ fv] at he
    exact free he
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨I.mem fu fv adj,?_⟩,e⟩
  intro fee
  rcases mem_union.mp fee with heavy|bridge
  · have he := q.adj_of_mem (inter_subset_right.trans (q.block_sub J))
      (show s(I.pick U,I.pick V) ∈ q.heavyPool J from mem_inter.mpr ⟨heavy,e⟩)
    rw [I.loc _ fu,I.loc _ fv] at he
    have usable := q.indexed_pool_core hj he
    rw [(a.interior _ hu).full,mem_insert,mem_singleton] at usable
    rcases usable with rfl|rfl
    · exact free (a.adj_before hu tree.connect)
    exact free (a.adj_later hu tree.connect)
  exact off_bridge tree e off bridge

include ord keeps
theorem fixed (hu : U ∈ W) (hv : V ∈ J) (adj : (q.indexed T).Adj U V) :
    I.key U V ∈ B.heavy J := by
  have usable : V ∈ usable R.graph J U := by
    rw [(a.interior _ hu).full,mem_insert,mem_singleton]
    exact (a.interior _ hu).limited _ hv adj
  have fu := q.blocks.sub _ tree.member (a.sub hu)
  have fv := q.blocks.sub _ tree.member hv
  have he := q.ordinary_link hj (a.sub hu) (ord _ hu) usable
  exact included tree keeps (I.on_tree fu fv adj) (I.on_tree fu fv he)

theorem retained (hu : U ∈ W) (hv : p U ∈ W) :
    I.key U (p U) ∈ B.heavy J ∩ q.insideLinks J := by
  have he := I.fixed a tree hj ord keeps hu (a.sub hv) (a.adj_before hu tree.connect)
  refine mem_inter.mpr ⟨he,mem_filter.mpr ⟨(B.basis _ tree.member).sub he,?_⟩⟩
  intro i hi
  rcases Sym2.mem_iff.mp hi with rfl|rfl
  · rw [I.loc _ (q.blocks.sub _ tree.member (a.sub hu))]
    exact ord _ hu
  rw [I.loc _ (q.blocks.sub _ tree.member (a.sub hv))]
  exact ord _ hv

end Reservations.Bands.Region.Schedule.Indexing
#print axioms Reservations.Bands.Region.Schedule.Indexing.light
#print axioms Reservations.Bands.Region.Schedule.Indexing.retained
