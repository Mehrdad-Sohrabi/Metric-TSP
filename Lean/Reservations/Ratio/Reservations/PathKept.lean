import Reservations.PathCoreForest

/-!
# The direct-edge height filtration retains every counted incidence
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Orientation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V : Piece n} {i j : Fin q.final.card} {e : Label q.final.card}
  (o : q.Orientation H J)

def edges (t : ℝ) := Paths.Graphic.above (q.directEdges H J) o.price t

theorem edge_sub (t : ℝ) : o.edges t ⊆ q.blockEdges J :=
  (filter_subset _ _).trans (q.direct_sub _ _)

theorem price_ge (he : e ∈ q.directEdges H J) (hu : U ∈ Sym2.map q.U e) :
    q.height J U ≤ o.price e := by
  obtain ⟨_,_,_,hs,h⟩ := o.valid _ he
  rw [hs,Sym2.mem_iff] at hu
  rcases hu with rfl|rfl
  · exact le_rfl
  exact h

theorem high_end {t : ℝ} (he : (q.indexed (o.edges t)).Adj U V) :
    U ∈ q.counted J t ∨ V ∈ q.counted J t := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  obtain ⟨he,ht⟩ := mem_filter.mp (edgeGraph_adj.mp h).1
  obtain ⟨hu,_,_,hs,_⟩ := o.valid _ he
  have hm : o.fromMark s(i,j) ∈ q.counted J t := mem_filter.mpr ⟨hu,ht⟩
  have h : o.fromMark s(i,j) ∈ Sym2.map q.U s(i,j) := by
    rw [hs,Sym2.mem_iff]; exact .inl rfl
  change o.fromMark s(i,j) ∈ s(q.U i,q.U j) at h
  rcases Sym2.mem_iff.mp h with h|h
  · exact .inl (h ▸ hm)
  exact .inr (h ▸ hm)

theorem retained (hh : Forest H (q.heavyPool J)) (hj : J ∈ q.cyclic) (t : ℝ) :
    Retains (core R.graph J) (q.indexed (H ∪ o.edges t)) J (q.uncounted J t) := by
  intro U hu hn V hv he
  have hh' : Exposure.remaining (q.indexed H) J ≤
      Exposure.remaining (q.indexed (H ∪ o.edges t)) J :=
    remaining_le (q.indexed_mono subset_union_left) J
  have hv' : V ∈ usable R.graph J U := mem_usable.mpr ⟨hv,he.1,he.2⟩
  by_cases ho : U ∈ q.ordinary
  · exact (q.basis_join hh hj hu ho hv').mono hh'
  by_cases hvO : V ∈ q.ordinary
  · exact (q.basis_join hh hj hv hvO (usable_symm hu hv')).symm.mono hh'
  have hc : U ∈ q.counted J t := by_contra fun h =>
    hn (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,ho⟩,h⟩)
  have hs := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨i,rfl⟩ := q.U_onto (hs hu)
  obtain ⟨j,rfl⟩ := q.U_onto (hs hv)
  by_cases hr : Paths.Search.joined H s(i,j)
  · exact (q.block_reach (hh.sub.trans inter_subset_right)
      (show (edgeGraph H).Reachable i j from hr)).mono hh'
  have hf := q.mem_F.mpr he.1
  have hd : s(i,j) ∈ q.directEdges H J :=
    mem_filter.mpr ⟨hf,hr,_,(mem_filter.mp hc).1,_,hv',hvO,rfl⟩
  have hp : q.height J (q.U i) ≤ o.price s(i,j) :=
    o.price_ge hd (show q.U i ∈ s(q.U i,q.U j) from Sym2.mem_iff.mpr (.inl rfl))
  have ha : (q.indexed (o.edges t)).Adj (q.U i) (q.U j) :=
    q.indexed_adj.mpr (edgeGraph_adj.mpr
      ⟨mem_filter.mpr ⟨hd,(mem_filter.mp hc).2.trans hp⟩,fun h => he.ne (congrArg q.U h)⟩)
  exact Adj.reachable (show (Exposure.remaining (q.indexed (H ∪ o.edges t)) J).Adj _ _ from
    ⟨q.indexed_mono subset_union_right ha,hu,hv⟩)

theorem initial_simple (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    SimpleOutside (q.indexed H) J (q.uncounted J t) := by
  apply outside_independent
  intro U hu V hv he
  exact (q.basis_touches hh he).elim
    (fun h => q.ordinary_out _ _ h hu) (fun h => q.ordinary_out _ _ h hv)

theorem retained_simple (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    SimpleOutside (q.indexed (H ∪ o.edges t)) J (q.uncounted J t) := by
  apply outside_independent
  intro U hu V hv he
  rcases q.indexed_union he with hh'|hh'
  · exact (q.basis_touches hh hh').elim
      (fun h => q.ordinary_out _ _ h hu) (fun h => q.ordinary_out _ _ h hv)
  exact (o.high_end hh').elim (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2

end Reservations.Bands.Region.Schedule.Orientation
