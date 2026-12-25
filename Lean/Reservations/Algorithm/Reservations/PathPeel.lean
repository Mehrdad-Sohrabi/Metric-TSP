import Reservations.PathCountLedger

/-! # Deleting bridges while preserving the number of independent cycles -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

open Exposure

def Solid (H : Labels q.final.card) := ∀ e ∈ H, ¬(edgeGraph H).IsBridge e

theorem reduce_pool (h : H ⊆ q.blockEdges J) :
    ∃ B ⊆ H, q.Solid B ∧ H.card + numComp H ≤ B.card + numComp B := by
  let L := H.powerset.filter fun B => H.card + numComp H ≤ B.card + numComp B
  have hh : H ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,le_rfl⟩
  obtain ⟨B,hb,small⟩ := exists_min_image L card ⟨_,hh⟩
  have sub := mem_powerset.mp (mem_filter.mp hb).1
  refine ⟨B,sub,?_,(mem_filter.mp hb).2⟩
  intro e he hbr
  have s : {e} ⊆ B := singleton_subset_iff.mpr he
  have ht := bridge_drop (sub.trans (h.trans ((q.block_sub J).trans q.F_sub))) s
    (fun i hi => (mem_singleton.mp hi).symm ▸ hbr)
  have hc := card_sdiff_add_card_eq_card s
  rw [card_singleton] at ht hc
  have m := (mem_filter.mp hb).2
  have h' : B \ {e} ∈ L := mem_filter.mpr ⟨mem_powerset.mpr
    (sdiff_subset.trans sub),by omega⟩
  have := small _ h'
  omega

theorem avoid_label (hs : H ⊆ q.blockEdges J) (hh : q.Solid H) (he : s(i,j) ∈ H) :
    ∃ W ∈ J.erase (q.U i), (q.indexed H).Adj (q.U i) W ∧ W ≠ q.U j ∧
      (remaining (q.indexed H) (J.erase (q.U i))).Reachable (q.U j) W := by
  have hb : ((edgeGraph H).deleteEdges {s(i,j)}).Reachable i j :=
    by_contra (fun hn => hh _ he (isBridge_iff.mpr hn))
  let D := H \ {s(i,j)}
  have hr : (edgeGraph D).Reachable j i := by
    refine hb.symm.mono ?_
    intro a b ha
    obtain ⟨h₁,h₂⟩ := deleteEdges_adj.mp ha
    obtain ⟨h₃,h₄⟩ := edgeGraph_adj.mp h₁
    exact edgeGraph_adj.mpr ⟨mem_sdiff.mpr ⟨h₃,fun h => h₂ (Set.mem_singleton_iff.mpr
      (mem_singleton.mp h))⟩,h₄⟩
  obtain ⟨hf,_,hu⟩ := q.block_mem.mp (hs he)
  have hv := mem_erase.mpr ⟨(q.mem_F.mp hf).ne.symm,hu⟩
  obtain ⟨W,hw,h',p⟩ := neighbor_of_reachable (q.indexed D) J hv
    (q.block_reach (sdiff_subset.trans hs) hr)
  have sub : q.indexed D ≤ q.indexed H := q.indexed_mono sdiff_subset
  refine ⟨W,hw,sub h',?_,p.mono (remaining_le sub _)⟩
  rintro rfl
  exact (mem_sdiff.mp (edgeGraph_adj.mp (q.indexed_adj.mp h')).1).2 (mem_singleton_self _)

theorem exposed_side (hj : J ∈ q.cyclic) (hs : H ⊆ q.heavyPool J) (hh : q.Solid H)
    (he : (q.indexed H).Adj U V) (ho : U ∈ q.ordinary) :
    ∃ W, usable R.graph J U = {V,W} ∧ (q.indexed H).Adj U W ∧ V ≠ W ∧
      (remaining (q.indexed H) (J.erase U)).Reachable V W := by
  have hu := (q.indexed_local (hs.trans inter_subset_right) he).1
  have ha := q.indexed_pool_core hj (q.indexed_mono hs he)
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  obtain ⟨W,hw,hW,ne,hr⟩ := q.avoid_label (hs.trans inter_subset_right) hh (edgeGraph_adj.mp h).1
  have hb := q.indexed_pool_core hj (q.indexed_mono hs hW)
  refine ⟨W,(eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    ?_).symm,hW,ne.symm,hr⟩
  rw [q.ordinary_degree (mem_filter.mp hj).1 hu ho,card_pair ne.symm]

theorem exposed_full (hj : J ∈ q.cyclic) (hs : H ⊆ q.heavyPool J) (hh : q.Solid H)
    (he : (q.indexed H).Adj U V) (ho : U ∈ q.ordinary) :
    J.filter ((q.indexed H).Adj U) = usable R.graph J U := by
  obtain ⟨W,h,hW,_⟩ := q.exposed_side hj hs hh he ho
  ext v
  rw [mem_filter]
  refine ⟨fun h => q.indexed_pool_core hj (q.indexed_mono hs h.2),fun hv =>
    ⟨(mem_usable.mp hv).1,?_⟩⟩
  rw [h,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact he
  exact hW

end Reservations.Bands.Region.Schedule
