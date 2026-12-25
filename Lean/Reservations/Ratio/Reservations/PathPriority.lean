import Reservations.PathShortfall

/-! # Spanning the interiors of ordinary strings first -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def insideLinks (J : Finset (Piece n)) :=
  (q.heavyPool J).filter fun e => ∀ i ∈ e, q.U i ∈ q.ordinary

def First (H : Labels q.final.card) (J : Finset (Piece n)) :=
  Forest H (q.heavyPool J) ∧ Paths.Graphic.spans H (q.insideLinks J)

theorem first_basis (J) : ∃ H, q.First H J := by
  have sub : q.insideLinks J ⊆ q.heavyPool J := filter_subset _ _
  have ok : q.heavyPool J ⊆ TSPGap.edgeFinset q.final.card :=
    inter_subset_right.trans ((q.block_sub _).trans q.F_sub)
  obtain ⟨H,hh,h⟩ := Paths.Graphic.chain (C := {q.heavyPool J,q.insideLinks J}) ok
    (mem_insert_self ..)
    (by simp [sub])
    (by simp [sub])
  exact ⟨H,hh,h _ (mem_insert_of_mem (mem_singleton_self _))⟩

theorem first_trees : ∃ B : q.BlockTrees, ∀ J ∈ q.blocks.blocks, q.First (B.heavy J) J := by
  choose H h using q.first_basis
  obtain ⟨B,hB⟩ := q.extend_bases H (fun J _ => (h J).1)
  rw [← hB] at h
  exact ⟨B,fun J _ => h J⟩

theorem ordinary_link (hj : J ∈ q.cyclic) (hu : U ∈ J) (ho : U ∈ q.ordinary)
    (hv : V ∈ usable R.graph J U) :
    (q.indexed (q.heavyPool J)).Adj U V := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨hvJ,ha,_⟩ := mem_usable.mp hv
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hj hu)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ hj hvJ)
  have hf := q.mem_F.mpr ha
  exact q.adj_of_mem (inter_subset_right.trans (q.block_sub _))
    (mem_inter.mpr ⟨mem_filter.mpr ⟨hf,i,j,rfl,ho,J,hj,hb,hu,hv⟩,
      q.block_mem.mpr ⟨hf,hu,hvJ⟩⟩)

theorem indexed_pool_core (hj : J ∈ q.cyclic) (h : (q.indexed (q.heavyPool J)).Adj U V) :
    V ∈ usable R.graph J U := by
  obtain ⟨hu,hv⟩ := q.indexed_local inter_subset_right h
  obtain ⟨i,j,rfl,rfl,he⟩ := h
  obtain ⟨_,u,v,h',ho,K,hK,hb,hu',hv'⟩ := mem_filter.mp
    (mem_inter.mp (edgeGraph_adj.mp he).1).1
  have hc := (mem_filter.mp ho).1
  have hk : K ∈ q.cyclic := mem_filter.mpr ⟨hK,hb⟩
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · subst u v
    rw [q.only_block (mem_filter.mp hj).1 hk hu hu' hc]
    exact hv'
  subst u v
  rw [q.only_block (mem_filter.mp hj).1 hk hv hu' hc]
  exact usable_symm hu' hv'

theorem inside_end (h : s(i,j) ∈ q.insideLinks J) :
    q.U i ∈ J ∩ q.ordinary ∧ q.U j ∈ J ∩ q.ordinary := by
  obtain ⟨hp,hh⟩ := mem_filter.mp h
  have hu := (q.block_mem.mp (mem_inter.mp hp).2).2
  exact ⟨mem_inter.mpr ⟨hu.1,hh _ (Sym2.mem_iff.mpr (.inl rfl))⟩,
    mem_inter.mpr ⟨hu.2,hh _ (Sym2.mem_iff.mpr (.inr rfl))⟩⟩

theorem inside_graph (hj : J ∈ q.cyclic) :
    Exposure.remaining (q.indexed (q.insideLinks J)) (J ∩ q.ordinary) =
    Exposure.remaining (core R.graph J) (J ∩ q.ordinary) := by
  ext U V
  constructor
  · rintro ⟨h,hu,hv⟩
    exact ⟨(mem_usable.mp (q.indexed_pool_core hj (q.indexed_mono (filter_subset _ _) h))).2,hu,hv⟩
  rintro ⟨h,hu,hv⟩
  have he := q.ordinary_link hj (mem_inter.mp hu).1 (mem_inter.mp hu).2
    (mem_usable.mpr ⟨(mem_inter.mp hv).1,h⟩)
  obtain ⟨i,j,rfl,rfl,hij⟩ := he
  refine ⟨q.indexed_adj.mpr (edgeGraph_adj.mpr
    ⟨mem_filter.mpr ⟨(edgeGraph_adj.mp hij).1,?_⟩,hij.ne⟩),hu,hv⟩
  intro k hk
  rcases Sym2.mem_iff.mp hk with rfl|rfl
  · exact (mem_inter.mp hu).2
  exact (mem_inter.mp hv).2

theorem local_graph_count (hs : J ⊆ q.final) (hh : Forest H B)
    (he : ∀ i j, s(i,j) ∈ B → q.U i ∈ J ∧ q.U j ∈ J) (hb : B ⊆ q.F) :
    H.card + (clusters (q.indexed B) J).card = J.card := by
  have sub : B ⊆ q.blockEdges J := by
    intro e hi
    induction e using Sym2.ind with
    | _ i j => exact q.block_mem.mpr ⟨hb hi,he i j hi⟩
  have h := card_add_numComp_of_isAcyclic ((hh.sub.trans hb).trans q.F_sub) hh.acyclic
  rw [numComp_eq_of_reachable_eq hh.reach,q.local_numComp hs sub,card_sdiff_of_subset hs] at h
  have := card_le_card hs
  omega

theorem inside_count (hj : J ∈ q.cyclic) (h : q.First H J) :
    (H ∩ q.insideLinks J).card + (q.strings J).card = (J ∩ q.ordinary).card := by
  have hb : q.insideLinks J ⊆ q.F :=
    (filter_subset _ _).trans (inter_subset_right.trans (q.block_sub _))
  have count := q.local_graph_count (inter_subset_left.trans (q.blocks.sub _ (mem_filter.mp hj).1))
    (h.1.restrict h.2) (fun _ _ h => q.inside_end h) hb
  have eq : cluster (q.indexed (q.insideLinks J)) (J ∩ q.ordinary) =
      cluster (core R.graph J) (J ∩ q.ordinary) := by
    funext a
    unfold cluster
    rw [q.inside_graph hj]
  simpa only [clusters,eq,strings] using count

end Reservations.Bands.Region.Schedule
