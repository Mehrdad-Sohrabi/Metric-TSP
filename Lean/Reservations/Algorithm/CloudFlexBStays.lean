import Reservations.PathRestrict

/-!
# Testing block connectivity without constructing the blocks

An arbitrary vertex-deleted walk joining two vertices of the same
block may be replaced by a walk staying inside that block. First take
a spanning forest prioritizing the surviving vertices. Its restriction
to the given block is also spanning, so the unique path between the
two endpoints has both properties.
-/
noncomputable section
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
open Exposure Bands Residual
set_option maxHeartbeats 1900000
set_option maxRecDepth 8400

lemma meet_reach {m : ℕ} {A B T : Labels m} {i j : Fin m}
    (tree : (edgeGraph T).IsAcyclic) (a : A ⊆ T) (b : B ⊆ T)
    (ha : (edgeGraph A).Reachable i j) (hb : (edgeGraph B).Reachable i j) :
    (edgeGraph (A ∩ B)).Reachable i j := by
  obtain ⟨p,hp⟩ := ha.exists_isPath
  obtain ⟨q,hq⟩ := hb.exists_isPath
  have l : ∀ e ∈ p.edges, e ∈ (edgeGraph T).edgeSet :=
    fun _ h => edgeSet_mono (edgeGraph_mono a) (p.edges_subset_edgeSet h)
  have r : ∀ e ∈ q.edges, e ∈ (edgeGraph T).edgeSet :=
    fun _ h => edgeSet_mono (edgeGraph_mono b) (q.edges_subset_edgeSet h)
  have eq := (tree.subsingleton_path i j).elim
    ⟨p.transfer (edgeGraph T) l,hp.transfer _⟩ ⟨q.transfer (edgeGraph T) r,hq.transfer _⟩
  have edges := congrArg (fun z : (edgeGraph T).Path i j => z.val.edges) eq
  simp only [Walk.edges_transfer] at edges
  refine ⟨p.transfer (edgeGraph (A ∩ B)) ?_⟩
  intro e he
  have le := p.edges_subset_edgeSet he
  have re := q.edges_subset_edgeSet (edges ▸ he)
  induction e using Sym2.ind
  exact edgeGraph_adj.mpr ⟨mem_inter.mpr ⟨(edgeGraph_adj.mp le).1,(edgeGraph_adj.mp re).1⟩,
    (edgeGraph_adj.mp le).2⟩

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    (q : Region.Schedule R R.children) {J W : Finset (Piece n)} {a b : Piece n}

theorem walk_in (hs : W ⊆ q.final) {i j : Fin q.final.card} :
    (edgeGraph (q.blockEdges W)).Reachable i j ↔
      (remaining R.graph W).Reachable (q.U i) (q.U j) := by
  rw [q.indexed_reach]
  constructor
  · intro h
    refine h.mono ?_
    rintro _ _ ⟨⟨s,t,rfl,rfl,he⟩,_,_⟩
    obtain ⟨hf,hu,hv⟩ := q.block_mem.mp (edgeGraph_adj.mp he).1
    exact ⟨q.mem_F.mp hf,hu,hv⟩
  intro h
  refine h.mono ?_
  rintro u v ⟨h,hu,hv⟩
  obtain ⟨s,rfl⟩ := q.U_onto (hs hu)
  obtain ⟨t,rfl⟩ := q.U_onto (hs hv)
  exact ⟨q.adj_of_mem (q.block_sub W) (q.block_mem.mpr ⟨q.mem_F.mpr h,hu,hv⟩),hs hu,hs hv⟩

theorem stays (hj : J ∈ q.blocks.blocks) (hs : W ⊆ q.final) (ha : a ∈ J) (hb : b ∈ J)
    (h : (remaining R.graph W).Reachable a b) :
    (remaining R.graph (J ∩ W)).Reachable a b := by
  have sub := q.blocks.sub _ hj
  obtain ⟨i,rfl⟩ := q.U_onto (sub ha)
  obtain ⟨j,rfl⟩ := q.U_onto (sub hb)
  have hc := (q.blocks.cases _ hj).elim And.right Biconnected.connected
  have r₁ := (walk_in q sub (i:=i) (j:=j)).mpr (hc _ ha _ hb)
  have r₂ := (walk_in q hs (i:=i) (j:=j)).mpr h
  obtain ⟨T,hT,span⟩ := Paths.Graphic.chain (C:={q.F,q.blockEdges W}) q.F_sub
    (mem_insert_self ..) (by simp [q.block_sub]) (by simp [q.block_sub])
  rw [← (q.portion_forest hT hj).reach] at r₁
  have hv := hT.restrict (span _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [← hv.reach] at r₂
  have meet := meet_reach hT.acyclic (show q.portion T J ⊆ T from inter_subset_left)
    inter_subset_left r₁ r₂
  apply (walk_in q (inter_subset_left.trans sub)).mp
  refine meet.mono (edgeGraph_mono ?_)
  intro e he
  induction e using Sym2.ind
  obtain ⟨l,r⟩ := mem_inter.mp he
  obtain ⟨h₁,h₂,h₃⟩ := q.block_mem.mp (mem_inter.mp l).2
  obtain ⟨_,h₄,h₅⟩ := q.block_mem.mp (mem_inter.mp r).2
  exact q.block_mem.mpr ⟨h₁,mem_inter.mpr ⟨h₂,h₄⟩,mem_inter.mpr ⟨h₃,h₅⟩⟩

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.stays

