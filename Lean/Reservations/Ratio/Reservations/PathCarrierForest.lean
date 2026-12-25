import Reservations.PathTouched

/-!
# Claim (path:token), completing a final component

The retained completions and bypasses form a forest on final children.
Their distinct ends supply the required number of carriers even in
a component with parallel paths. The rank argument also counts the
active components with no such edge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph
set_option maxHeartbeats 3300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {X Z : Finset (Piece n)} {H : Labels q.final.card}

theorem hits_le_local (hs : H ⊆ q.F) (hz : Z ⊆ q.final) :
    (hits R q.final Z).card ≤ (clusters (q.indexed H) Z).card := by
  have mono : Exposure.remaining (q.indexed H) Z ≤ Exposure.remaining R.graph q.final :=
    fun _ _ h => ⟨q.indexed_le hs h.1,hz h.2.1,hz h.2.2⟩
  have rel : (Finset.image (cluster R.graph q.final) Z).card ≤
      (Finset.image (cluster (q.indexed H) Z) Z).card := by
    have ex (Y) (h : Y ∈ Z.image (cluster (q.indexed H) Z)) :
        ∃ U ∈ Z, cluster (q.indexed H) Z U = Y := mem_image.mp h
    choose! pick hm hp using ex
    have sub : Z.image (cluster R.graph q.final) ⊆
        (Z.image (cluster (q.indexed H) Z)).image (fun Y => cluster R.graph q.final (pick Y)) := by
      intro D hd
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
      have hh := mem_image_of_mem (cluster (q.indexed H) Z) hu
      have hi := cluster_self (q.indexed H) hu
      rw [← hp _ hh] at hi
      exact mem_image.mpr ⟨_,hh,cluster_eq
        (mem_cluster.mpr ⟨hz hu,(mem_cluster.mp hi).2.mono mono⟩)⟩
    exact (card_le_card sub).trans card_image_le
  rw [hits,inter_eq_right.mpr hz]
  exact rel

theorem rank_at_ends (hs : H ⊆ q.F) (ha : (edgeGraph H).IsAcyclic) (hz : Z ⊆ q.final)
    (ends : ∀ i j, s(i,j) ∈ H → q.U i ∈ Z ∧ q.U j ∈ Z)
    (hc : hits R q.final X ⊆ hits R q.final Z) :
    H.card + (hits R q.final X).card ≤ Z.card := by
  have ht := card_add_numComp_of_isAcyclic (hs.trans q.F_sub) ha
  have hh : ∀ U V, (q.indexed H).Adj U V → U ∈ Z ∧ V ∈ Z := by
    rintro _ _ ⟨i,j,rfl,rfl,he⟩
    exact ends i j (edgeGraph_adj.mp he).1
  rw [← q.indexed_card,local_card hz hh] at ht
  have he := card_sdiff_add_card_eq_card hz
  have h := (card_le_card hc).trans (q.hits_le_local hs hz)
  omega

end Reservations.Bands.Region.Schedule
