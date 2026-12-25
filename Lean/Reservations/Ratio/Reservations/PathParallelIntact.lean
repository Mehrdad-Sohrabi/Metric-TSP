import Reservations.PathParallelBypass

/-!
# Section 6.7, the end of an intact parallel string

A test directed inward at a terminal end makes all chords point to
the terminal side in the path tree. The opposite terminal lies on the
other side, so a third string rules out every such chord.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A : Finset (Piece n)} {H : Labels q.final.card}
  {U V S X Z : Piece n}

theorem intact_adj (hj : J ∈ q.cyclic) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (hu : U ∈ A) (hv : V ∈ J) (he : (core R.graph J).Adj U V) :
    (q.indexed H).Adj U V := by
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have h := q.ordinary_link hj hu' ho (mem_usable.mpr ⟨hv,he⟩)
  obtain ⟨i,j,rfl,rfl,h⟩ := h
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hi (mem_filter.mpr
    ⟨(edgeGraph_adj.mp h).1,i,Sym2.mem_iff.mpr (.inl rfl),hu⟩),h.ne⟩)

theorem far_terminal (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (hu : U ∈ A) (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J) (hne : Z ≠ V)
    (a : Interior R.graph (q.indexed H) J U S V) :
    (remaining (q.indexed H) (J.erase U)).Reachable S Z := by
  have hb := (mem_filter.mp hj).1
  have ho := (mem_inter.mp (component_sub ha hu)).2
  have hs := a.flip.right.1
  by_cases hs' : S ∈ q.terminals J
  · rw [q.two_other ht hv hs' hz a.different hne]
  have hs₀ : S ∈ J ∩ q.ordinary :=
    mem_inter.mpr ⟨(mem_erase.mp hs).2,by_contra fun h => hs'
      (mem_sdiff.mpr ⟨(mem_erase.mp hs).2,h⟩)⟩
  have hl : S ∈ usable R.graph J U := by rw [a.full];simp
  have ha' : S ∈ A.erase U := mem_erase.mpr
    ⟨(mem_erase.mp hs).1,component_adj ha hu hs₀ (mem_usable.mp hl).2⟩
  have only_s (Y) (hy : Y ∈ A) (hey : (core R.graph J).Adj U Y) : Y = S := by
    obtain ⟨hy',hy''⟩ := mem_inter.mp (component_sub ha hy)
    have hm : Y ∈ usable R.graph J U := mem_usable.mpr ⟨hy',hey⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    exact hm.resolve_right (fun eq => (mem_sdiff.mp hv).2 (eq ▸ hy''))
  have hc : connectedOn (core R.graph J) (A.erase U) := by
    refine suppress le_rfl (component_connected ha) ha' ?_
    intro Y hy hey
    rw [only_s _ (mem_erase.mp hy).2 hey]
  obtain ⟨W,hw,hw'⟩ := q.touches_terminal hj ht ha hz
  have hwne : W ≠ U := by
    rintro rfl
    have hm : Z ∈ usable R.graph J W := mem_usable.mpr ⟨(mem_sdiff.mp hz).1,hw'⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    exact (mem_sdiff.mp hz).2 ((hm.resolve_right hne).symm ▸ (mem_inter.mp hs₀).2)
  have sub : A.erase U ⊆ J.erase U := erase_subset_erase _ ((component_sub ha).trans inter_subset_left)
  have hr := hc S ha' _ (mem_erase.mpr ⟨hwne,hw⟩)
  have hz' : Z ∈ J.erase U := mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hz).2
    (eq.symm ▸ ho),(mem_sdiff.mp hz).1⟩
  have hadj : (remaining (q.indexed H) (J.erase U)).Adj W Z :=
    ⟨q.intact_adj hj ha hi hw (mem_sdiff.mp hz).1 hw',sub (mem_erase.mpr ⟨hwne,hw⟩),hz'⟩
  refine Reachable.trans (hr.mono ?_) hadj.reachable
  intro X Y he
  exact ⟨q.intact_adj hj ha hi (mem_erase.mp he.2.1).2 (mem_erase.mp (sub he.2.2)).2 he.1,
    sub he.2.1,sub he.2.2⟩

theorem intact_chordless (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (h : H ⊆ q.heavyPool J) (hu : U ∈ A) (hv : V ∈ q.terminals J)
    (a : Interior R.graph (q.indexed H) J U S V) (ta : Testable R.graph (q.indexed H) J U S V) :
    q.neighbors U = usable R.graph J U := by
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hz : ∃ Z ∈ q.terminals J, Z ≠ V := by
    obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < ((q.terminals J).erase V).card by rw [card_erase_of_mem hv,ht]; decide)
    exact ⟨_,(mem_erase.mp hz).2,(mem_erase.mp hz).1⟩
  obtain ⟨Z,hz,hzv⟩ := hz
  have hf := q.far_terminal hj ht ha hi hu hv hz hzv a
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb hu' ho hx
  have adj := (q.neighbors_mem hx).2
  by_contra hn
  have hh := ta X hx' adj (fun eq => hn (by rw [a.full,eq];simp))
  let C := cluster (q.indexed H) (J.erase U) S
  have hc : C ⊆ (J.erase U).erase X := by
    intro Y hy
    obtain ⟨hy,hy'⟩ := mem_cluster.mp hy
    exact mem_erase.mpr ⟨fun eq => a.separated ((eq ▸ hy').trans hh.symm),hy⟩
  have hz' : Z ∈ C := mem_cluster.mpr ⟨mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp hz).2 (eq.symm ▸ ho),(mem_sdiff.mp hz).1⟩,hf⟩
  have hv' : V ∈ (J.erase U).erase X :=
    mem_erase.mpr ⟨fun eq => hn (by rw [a.full,← eq];simp),a.right.1⟩
  apply chord_separates (mem_filter.mp hj).2 hu' a.full hx' adj hn
  refine Reachable.trans ?_ (q.parallel_reach hj ht hm hz hv (hc hz') hv')
  exact (cluster_connected (q.indexed H) a.flip.right.1 _ (cluster_self _ a.flip.right.1)
    _ hz').mono ((remaining_le (q.indexed_le ((h.trans inter_subset_right).trans (q.block_sub J))) C).trans
      (remaining_mono _ hc))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.intact_chordless
