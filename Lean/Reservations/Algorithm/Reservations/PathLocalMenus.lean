import Reservations.PathBlockLabels

/-! # The full original menu of a path or a bypass -/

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


def offers (U : Piece n) (S : Finset (Piece n)) := betweenEdges U (S.biUnion id)

theorem mem_offers {L : Finset (Piece n)} {i : Label n} :
    i ∈ offers U L ↔ ∃ V ∈ L, i ∈ betweenEdges U V := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp h).2
    obtain ⟨V,hV,hv⟩ := mem_biUnion.mp hv
    exact ⟨V,hV,mem_betweenEdges_pair.mpr (.inl ⟨hu,hv⟩)⟩
  rintro ⟨V,hv,h⟩
  obtain ⟨u,hu,v,hv',rfl⟩ := (mem_filter.mp h).2
  exact mem_betweenEdges_pair.mpr (.inl ⟨hu,mem_biUnion.mpr ⟨V,hv,hv'⟩⟩)

theorem offers_value (hu : U ∈ q.final) (sub : J ⊆ q.neighbors U) :
    (∑ e ∈ cutEdges U \ offers U J, x e) =
      q.loss U + ∑ V ∈ q.neighbors U \ J, pairSum x U V := by
  have hs : J ⊆ R.children := sub.trans ((filter_subset _ _).trans q.final_sub)
  have sep : Disjoint U (J.biUnion id) := by
    refine disjoint_left.mpr fun i hi hm => ?_
    obtain ⟨V,hv,hi'⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (R.children_disjoint (q.final_sub hu) (hs hv)
      (q.neighbors_mem (sub hv)).2.ne) hi hi'
  have he : offers U J ⊆ cutEdges U := fun _ hm => incident sep hm
  rw [sum_sdiff_eq_sub he,offers,sum_betweenEdges x sep,← R.union_mass _ hs,sum_sdiff_eq_sub sub]
  unfold loss neighbors cutSum
  ring

theorem test_fee (hu : U ∈ q.final) (hv : V ∈ q.neighbors U) :
    (∑ e ∈ cutEdges U \ offers U ((q.neighbors U).erase V), x e) = 1-q.testCredit U V := by
  have hs : q.neighbors U \ (q.neighbors U).erase V = {V} := by
    ext W
    rw [mem_sdiff,mem_erase,mem_singleton]
    by_cases he : W = V
    · subst W
      simp [hv]
    tauto
  rw [q.offers_value hu (erase_subset _ _),hs,sum_singleton,testCredit]
  ring

theorem all_fee (hu : U ∈ q.final) :
    (∑ e ∈ cutEdges U \ offers U (q.neighbors U), x e) = q.loss U := by
  rw [q.offers_value hu Subset.rfl,sdiff_self,bot_eq_empty,sum_empty,add_zero]

theorem see_offer (hj : J ∈ q.blocks.blocks) (hu : U ∈ J)
    (ho : U ∈ q.ordinary) (ha : Whole A J)
    (S : Finset (Piece n)) (sub : S ⊆ q.neighbors U) {i : Label n}
    (he : i ∈ offers U S) (hn : i ∉ cutEdges A) :
    ∃ V ∈ S, V ∈ J ∧ R.graph.Adj U V ∧ See A U = See A V := by
  obtain ⟨V,hv,h⟩ := mem_offers.mp he
  have hv' := q.witness_neighbors hj hu ho (sub hv)
  exact ⟨V,hv,hv',(q.neighbors_mem (sub hv)).2,(ha _ hu).equal (ha _ hv') h hn⟩

end Reservations.Bands.Region.Schedule
