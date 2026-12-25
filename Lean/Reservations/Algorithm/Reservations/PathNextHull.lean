import Reservations.PathNextStakeExact

/-!
# §6.7. A minimal ordinary interval and its two exposed ends

For ordinary vertices sharing a neighbour, each with a separate
isolated chord, only the two ends of the minimal interval can occur.
This also handles intervals reaching a common ordinary vertex.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

variable {K L : Finset (Piece n)}

theorem connected_insert_at {G : SimpleGraph (Piece n)}
    (hc : connectedOn G K) (hX : X ∈ K) (he : G.Adj U X) :
    connectedOn G (insert U K) := by
  have h (Y) (hy : Y ∈ insert U K) :
      (remaining G (insert U K)).Reachable U Y := by
    rcases mem_insert.mp hy with rfl|h
    · exact Reachable.refl _
    have a : (remaining G (insert U K)).Adj U X :=
      ⟨he,mem_insert_self _ _,mem_insert_of_mem hX⟩
    exact a.reachable.trans ((hc _ hX _ h).mono (remaining_mono _ (subset_insert _ _)))
  exact fun _ hv _ hw => (h _ hv).symm.trans (h _ hw)

structure OrdinaryHull (q : Schedule R R.children) (J L K : Finset (Piece n)) : Prop where
  sub : K ⊆ J ∩ q.ordinary
  inside : L ⊆ K
  conn : connectedOn (core R.graph J) K
  minimal : ∀ D ⊂ K, connectedOn (core R.graph J) D → ¬ L ⊆ D

theorem Straight.has_hull (b : q.Straight H T J) (h : L ⊆ J ∩ q.ordinary) :
    ∃ K, q.OrdinaryHull J L K := by
  let O := J ∩ q.ordinary
  let P := O.powerset.filter (fun D => L ⊆ D ∧ connectedOn (core R.graph J) D)
  have ho : O ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h,
    component_connected b.ordinary_string⟩
  obtain ⟨K,hK,hh⟩ := exists_min_image P card ⟨O,ho⟩
  obtain ⟨hk,hl,hc⟩ := mem_filter.mp hK
  have sub := mem_powerset.mp hk
  refine ⟨K,sub,hl,hc,?_⟩
  intro D hD hc' hL
  exact (card_lt_card hD).not_ge (hh D (mem_filter.mpr
    ⟨mem_powerset.mpr (hD.1.trans sub),hL,hc'⟩))

namespace OrdinaryHull
variable (k : q.OrdinaryHull J L K)
include k

theorem side (hu : U ∈ K) (pair : usable R.graph J U = {X,Y})
    (hx : X ∈ K) (hy : Y ∈ K)
    (hne : ¬(remaining (core R.graph J) (K.erase U)).Reachable X Y) :
    ∃ V ∈ L.erase U, (remaining (core R.graph J) (K.erase U)).Reachable Y V := by
  have he : X ∈ usable R.graph J U := by rw [pair];simp
  have he' : Y ∈ usable R.graph J U := by rw [pair];simp
  have ha : (core R.graph J).Adj U X := (mem_usable.mp he).2
  have hb : (core R.graph J).Adj U Y := (mem_usable.mp he').2
  have hx' := mem_erase.mpr ⟨ha.ne.symm,hx⟩
  let D := cluster (core R.graph J) (K.erase U) X
  have sub : insert U D ⊂ K := by
    refine ⟨insert_subset hu fun _ h => (mem_erase.mp (mem_cluster.mp h).1).2,?_⟩
    intro h
    exact hne (mem_cluster.mp ((mem_insert.mp (h hy)).resolve_left hb.ne.symm)).2
  have hs := k.minimal _ sub (connected_insert_at
    (cluster_connected (core R.graph J) hx') (cluster_self _ hx') ha)
  obtain ⟨V,hv,hn⟩ := not_subset.mp hs
  have hne' : V ≠ U := fun e => hn (mem_insert.mpr (.inl e))
  have hv' := mem_erase.mpr ⟨hne',k.inside hv⟩
  obtain ⟨A,ha',hadj,hr⟩ := neighbor_of_reachable (core R.graph J) K hv'
    (k.conn _ (k.inside hv) _ hu)
  have hA : A ∈ usable R.graph J U := mem_usable.mpr ⟨(mem_inter.mp (k.sub (mem_erase.mp ha').2)).1,hadj⟩
  rw [pair,mem_insert,mem_singleton] at hA
  rcases hA with rfl|rfl
  · exact (hn (mem_insert_of_mem (mem_cluster.mpr ⟨hv',hr.symm⟩))).elim
  exact ⟨V,mem_erase.mpr ⟨hne',hv⟩,hr.symm⟩

end OrdinaryHull
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.OrdinaryHull.side
