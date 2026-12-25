import Reservations.RouteFlat

/-! # Interpreting a labeled tree on a block -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

structure OnTree (q : Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) (l : Label q.final.card → Label n) : Prop where
  member : J ∈ q.blocks.blocks
  forest : Forest H (q.blockEdges J)
  label : ∀ e ∈ H, l e ∈ labels q.U e

namespace OnTree
variable {q} (a : q.OnTree H J l)
include a

theorem sub : H ⊆ q.F := a.forest.sub.trans (q.block_sub J)
theorem connect : connectedOn (q.indexed H) J := q.block_spanning a.member a.forest
theorem valid (he : e ∈ H) : R.price ≤ c (l e) := q.label_lower (a.sub he) (a.label _ he)
theorem safe (he : e ∈ H) : ¬ (l e).IsDiag := by
  induction e using Sym2.ind with
  | _ i j => exact apart_edge (q.adjacency_apart i j (a.sub he)) (a.label _ he)

theorem label_pair (he : e ∈ H) (hm : Sym2.map q.U e = s(U,V)) :
    l e ∈ betweenEdges U V := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk] at hm
    rcases Sym2.eq_iff.mp hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a.label _ he
    rw [Bands.Region.swap_between]
    exact a.label _ he

theorem end_mem (he : e ∈ H) (hu : U ∈ Sym2.map q.U e) : U ∈ J := by
  obtain ⟨i,hi,rfl⟩ := Sym2.mem_map.mp hu
  exact (mem_filter.mp (a.forest.sub he)).2 _ hi

theorem occurrence (he : e ∈ H) : ∃ U ∈ J, ∃ V ∈ J, (q.indexed H).Adj U V ∧
    Sym2.map q.U e = s(U,V) ∧ l e ∈ betweenEdges U V := by
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨_,hi,hj⟩ := q.block_mem.mp (a.forest.sub he)
    exact ⟨q.U i,hi,q.U j,hj,q.adj_of_mem a.sub he,rfl,a.label _ he⟩

omit a in
theorem realizes (he : (q.indexed H).Adj U V) : ∃ e ∈ H, Sym2.map q.U e = s(U,V) := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  exact ⟨s(i,j),(edgeGraph_adj.mp h).1,rfl⟩

theorem touches (he : e ∈ H) (hu : U ∈ R.children) :
    l e ∈ cutEdges U ↔ U ∈ Sym2.map q.U e := by
  obtain ⟨V,hv,W,hw,adj,eq,hl⟩ := a.occurrence he
  have hv' := q.final_sub (q.blocks.sub J a.member hv)
  have hw' := q.final_sub (q.blocks.sub J a.member hw)
  rw [eq,Sym2.mem_iff]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_contra! hn
    exact absent (R.children_disjoint hu hv' hn.1) (R.children_disjoint hu hw' hn.2) hl h
  rcases h with rfl|rfl
  · exact incident (R.children_disjoint hv' hw' adj.ne) hl
  rw [Bands.Region.swap_between] at hl
  exact incident (R.children_disjoint hw' hv' adj.ne.symm) hl

theorem stays (he : e ∈ H) : ∀ i ∈ l e, i ∈ R.P := by
  obtain ⟨U,hu,V,hv,_,_,hl⟩ := a.occurrence he
  intro i hi
  have hm (W) (hw : W ∈ J) := (R.mem_children.mp (q.final_sub (q.blocks.sub _ a.member hw))).2
  exact (endpoints hl hi).elim (fun h => hm _ hu h) (fun h => hm _ hv h)

theorem agree (ha : Whole A J) (e : Label q.final.card) (he : e ∈ H)
    (hm : Sym2.map q.U e = s(U,V)) (hn : l e ∉ cutEdges A) : See A U = See A V := by
  have hu := a.end_mem he (show U ∈ Sym2.map q.U e from by rw [hm]; simp)
  have hv := a.end_mem he (show V ∈ Sym2.map q.U e from by rw [hm]; simp)
  exact (ha _ hu).equal (ha _ hv) (a.label_pair he hm) hn

theorem regular (ha : Whole A J) (h : ∀ e ∈ H, l e ∉ cutEdges A) :
    ∀ U ∈ J, ∀ V ∈ J, See A U = See A V := by
  intro U hu V hv
  refine propagate_reachable (a.connect _ hu _ hv) (fun V => See A U = See A V) rfl ?_
  intro Z W hz h'
  obtain ⟨e,he,hm⟩ := realizes h'.1
  exact hz.trans (a.agree ha e he hm (h _ he))

end OnTree

end Reservations.Bands.Region.Schedule
