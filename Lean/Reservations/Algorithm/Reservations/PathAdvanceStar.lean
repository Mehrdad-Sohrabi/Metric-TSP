import Reservations.PathAdvanceTwo
import Reservations.PathAdvanceLeaf

/-!
# Two distinct direct edges at a mark of a single string

At a marked pole there are two direct neighbors, both isolates. At a
marked isolate there are three direct neighbors, at least one of them
an isolate. In either case two prescribed values can be added to the
heavy tree without creating a cycle.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T : Labels q.final.card} {B : q.BlockTrees}

theorem Straight.direct_pair (b : q.Straight H T J) (hu : U ∈ q.marked J) :
    ∃ V ∈ usable R.graph J U, ∃ W ∈ usable R.graph J U, V ≠ W ∧
      V ∈ q.isolates J ∧ (U ∈ q.isolates J ∨ W ∈ q.isolates J) := by
  have ut := q.mark_terminal_base J hu
  have count := (mem_filter.mp hu).2.2.2.1
  by_cases ui : U ∈ q.isolates J
  · obtain ⟨V,hv,vi⟩ : ∃ V ∈ usable R.graph J U, V ∈ q.isolates J := by
      by_contra! none
      have sub : usable R.graph J U ⊆ q.twoTerminals J :=
        fun V hv => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_usable.mp hv).1,
          disjoint_left.mp (mem_filter.mp ui).2 hv⟩,none V hv⟩
      have h := card_le_card sub
      rw [count,b.g.two] at h
      omega
    obtain ⟨W,hw⟩ := card_pos.mp (show 0 < ((usable R.graph J U).erase V).card by
      rw [card_erase_of_mem hv,count];decide)
    exact ⟨V,hv,W,(mem_erase.mp hw).2,(mem_erase.mp hw).1.symm,vi,.inl ui⟩
  have up : U ∈ q.twoTerminals J := mem_sdiff.mpr ⟨ut,ui⟩
  have uk : U ∈ J \ q.isolates J := mem_sdiff.mpr ⟨q.terminal_sub J ut,ui⟩
  have cnt := b.only_pair.incidence_eq (mem_inter.mpr ⟨uk,ut⟩)
  rw [count] at cnt
  have le : (q.inClassStrings J (J \ q.isolates J)).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans_eq b.single
  obtain ⟨V,hv,W,hw,ne⟩ := one_lt_card.mp (show 1 < (q.directList J U).card by omega)
  exact ⟨V,(mem_inter.mp hv).1,W,(mem_inter.mp hw).1,ne,b.direct_isolate up hv,
    .inr (b.direct_isolate up hw)⟩

theorem add_fresh_end (hj : J ∈ q.blocks.blocks) (sub : H ⊆ q.blockEdges J)
    (forest : (edgeGraph H).IsAcyclic)
    (hu : U ∈ J) (hv : V ∈ J) (edge : R.graph.Adj U V)
    (free : (∀ D, ¬(q.indexed H).Adj U D) ∨ (∀ D, ¬(q.indexed H).Adj V D)) :
    q.strand U V ∉ H ∧ q.strand U V ∈ q.blockEdges J ∧
    (edgeGraph (insert (q.strand U V) H)).IsAcyclic := by
  obtain ⟨i,rfl⟩ := q.U_onto (q.blocks.sub _ hj hu)
  obtain ⟨j,rfl⟩ := q.U_onto (q.blocks.sub _ hj hv)
  rw [q.strand_eq]
  have ne : i ≠ j := fun h => edge.ne (congrArg q.U h)
  have entry := q.block_mem.mpr ⟨q.mem_F.mpr edge,hu,hv⟩
  have separate : ¬(edgeGraph H).Reachable i j := by
    intro hr
    have sep {u v} (r : (edgeGraph H).Reachable u v)
        (no : ∀ D, ¬(q.indexed H).Adj (q.U u) D) : u = v := by
      refine propagate_reachable r (fun k => u = k) rfl ?_
      intro a b ha he
      subst a
      exact (no _ (q.indexed_adj.mpr he)).elim
    exact ne (free.elim (sep hr) fun f => (sep hr.symm f).symm)
  refine ⟨fun h => separate (edgeGraph_adj.mpr ⟨h,ne⟩).reachable,entry,?_⟩
  have hs := insert_subset entry sub
  have hf := (q.block_sub J).trans q.F_sub
  obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend (hs.trans hf) (subset_insert _ H) forest
  have keep : s(i,j) ∈ Y := by
    by_contra miss
    have smaller : Y ⊆ H :=
      fun a hh => (mem_insert.mp (hy.sub hh)).resolve_left (fun eq => miss (eq ▸ hh))
    have hr : (edgeGraph Y).Reachable i j := by
      rw [hy.reach]
      exact (edgeGraph_adj.mpr ⟨mem_insert_self _ H,ne⟩).reachable
    exact separate (hr.mono (edgeGraph_mono smaller))
  exact isAcyclic_of_subset (insert_subset keep hk) hy.acyclic

theorem direct_pair_cover (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J) (hv : V ∈ usable R.graph J U) (hw : W ∈ usable R.graph J U)
    (diff : V ≠ W) (vi : V ∈ q.isolates J)
    (other : U ∈ q.isolates J ∨ W ∈ q.isolates J) :
    min 1 (pairSum x U V) + min 1 (pairSum x U W) ≤ B.completionCap J := by
  have hb := (mem_filter.mp hj).1
  have h := B.basis J hb
  have sub := h.sub.trans inter_subset_right
  obtain ⟨vj,ve⟩ := mem_usable.mp hv
  obtain ⟨wj,we⟩ := mem_usable.mp hw
  have hh (D) (hd : D ∈ q.isolates J) : ∀ Z, ¬(q.indexed (B.heavy J)).Adj D Z :=
    fun _ => q.isolate_no_heavy hj h hd
  obtain ⟨nw,ew,forest⟩ := add_fresh_end hb sub h.acyclic hu wj we.1
    (other.imp (hh U) (hh W))
  have uv := q.strand_at (q.blocks.sub _ hb hu) (q.blocks.sub _ hb vj)
  have uw := q.strand_at (q.blocks.sub _ hb hu) (q.blocks.sub _ hb wj)
  have free : ∀ Z, ¬(q.indexed (insert (q.strand U W) (B.heavy J))).Adj V Z := by
    intro Z adj
    obtain ⟨a,b,rfl,rfl,ha⟩ := adj
    rcases mem_insert.mp (edgeGraph_adj.mp ha).1 with e|e
    · have eq := congrArg (Sym2.map q.U) e
      rw [uw,Sym2.map_mk] at eq
      rcases Sym2.eq_iff.mp eq with h|h
      · exact ve.1.ne h.1.symm
      exact diff h.1
    exact hh _ vi _ (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨e,ha.ne⟩))
  obtain ⟨nv,ev,forest⟩ := add_fresh_end hb (insert_subset ew sub) forest hu vj ve.1 (.inr free)
  have ne : q.strand U V ≠ q.strand U W := (not_or.mp (mt mem_insert.mpr nv)).1
  obtain ⟨Y,hy,hk⟩ := Paths.Graphic.extend ((q.block_sub J).trans q.F_sub)
    (insert_subset ev (insert_subset ew sub)) forest
  have kept : {q.strand U V,q.strand U W} ⊆ Y \ B.heavy J :=
    insert_subset (mem_sdiff.mpr ⟨hk (mem_insert_self _ _),fun m => nv (mem_insert_of_mem m)⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr
        ⟨hk (mem_insert_of_mem (mem_insert_self _ _)),nw⟩))
  have cap := (sum_le_sum_of_subset_of_nonneg kept (fun _ _ _ => q.cap_nn hx _)).trans
    ((B.best _ hb).best Y hy (fun _ h => hk (mem_insert_of_mem (mem_insert_of_mem h))))
  rwa [sum_pair ne,Schedule.cap,Schedule.cap,q.oriented_mass uv,q.oriented_mass uw] at cap

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.direct_pair_cover
