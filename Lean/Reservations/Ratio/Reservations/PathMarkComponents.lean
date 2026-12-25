import Reservations.PathFullCharges

/-!
# Section 6.5, component count for direct edges at marks

The component estimates of PathFixedPrice and PathFixedRank only
require the residual core and its heavy basis. They are included here
to keep the manuscript route independent of the legacy global bound.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Reservations.Bands.Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}


theorem mark_terminal_base (J : Finset (Piece n)) : q.marked J ⊆ q.terminals J := by
  intro U hu
  obtain ⟨hu,ho,_⟩ := mem_filter.mp hu
  exact mem_sdiff.mpr ⟨hu,(mem_sdiff.mp ho).2⟩

theorem mark_layer_zero (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    q.counted J 0 = q.marked J := by
  exact filter_true_of_mem (fun i _ => (q.height_range hx hq hj i).1)

open Exposure

theorem component_limit_base {G A : SimpleGraph (Piece n)} {X : Finset (Piece n)}
    (hc : Biconnected G J) (hn : (J \ X).Nonempty) (hs : X ⊆ J)
    (hg : Retains G A J X) (ho : SimpleOutside A J X) :
    (clusters A J).card + 1 ≤ max 2 X.card := by
  obtain ⟨U,hu⟩ := hn
  have hU := (mem_sdiff.mp hu).1
  rcases le_or_gt 2 X.card with hh|hh
  · have h := two_exits hc hg hs hh
    have h₀ : 0 < (Residual.selected A J X).card := by
      rw [selected_image]
      exact card_pos.mpr ⟨_,mem_image_of_mem _ hu⟩
    rw [selected_card hs ho]
    omega
  have h : connectedOn A J := by
    intro a ha b hb
    refine propagate_reachable (hc.connected _ ha _ hb)
      (fun i => (remaining A J).Reachable a i) (.refl _) ?_
    intro u v hu hv
    apply hu.trans
    by_cases h : u ∈ X
    · have hv' : v ∉ X := fun h' => hv.1.ne (card_le_one.mp (show X.card ≤ 1 by omega) _ h _ h')
      exact (hg v hv.2.2 hv' u hv.2.1 hv.1.symm).symm
    exact hg u hv.2.1 h v hv.2.2 hv.1
  have he : cluster A J U = J := Subset.antisymm (fun _ hv => (mem_cluster.mp hv).1)
    (fun v hv => mem_cluster.mpr ⟨hv,h _ hU _ hv⟩)
  have hz : (clusters A J).card = 1 :=
    card_eq_one.mpr ⟨J,component_single (mem_image.mpr ⟨U,hU,he⟩)⟩
  omega

theorem mark_component_cap (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (o : q.Orientation H J)
    (hm : (q.marked J).Nonempty) :
    (clusters (q.indexed (H ∪ o.edges 0)) J).card + 1 ≤
      max 2 ((q.terminals J).card-(q.marked J).card) := by
  have h : (J \ q.uncounted J 0).Nonempty := by
    obtain ⟨u,hu⟩ := hm
    refine ⟨u,mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun h => (mem_sdiff.mp h).2 ?_⟩⟩
    rw [q.mark_layer_zero hx hq hj]
    exact hu
  have he : (q.uncounted J 0).card = (q.terminals J).card-(q.marked J).card := by
    rw [uncounted,q.mark_layer_zero hx hq hj,card_sdiff_of_subset (q.mark_terminal_base J)]
  rw [← he]
  exact component_limit_base (mem_filter.mp hj).2.core_biconnected h (q.uncounted_sub _ _)
    (o.retained hh hj _) (o.retained_simple hh _)

end Reservations.Bands.Region.Schedule
