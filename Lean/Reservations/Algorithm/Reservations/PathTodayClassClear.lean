import Reservations.PathTodayClassBypass

/-!
# §6.7. Free second incidence in two-terminal components

A single ordinary vertex on a surviving string cannot have a chord.
For a longer intact string, an inward test plus an untested terminal
direction forces the same conclusion at the terminal end.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.LocalPair
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A K : Finset (Piece n)}
  {U V W X Y Z S : Piece n} {H T : Labels q.final.card} {D : q.CycleSet J}

variable (g : q.LocalPair H J K)
include g

theorem far_terminal (hK : A ⊆ K)
    (ha : A ∈ q.strings J) (hi : q.StringIntact T J A)
    (hu : U ∈ A) (hv : V ∈ K ∩ q.terminals J) (hz : Z ∈ K ∩ q.terminals J) (hne : Z ≠ V)
    (a : Interior R.graph (q.indexed T) J U S V) :
    (remaining (q.indexed T) (J.erase U)).Reachable S Z := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  have ho := (mem_inter.mp (component_sub ha hu)).2
  have hs := a.flip.right.1
  by_cases hs' : S ∈ q.terminals J
  · have hl : S ∈ usable R.graph J U := by rw [a.full];simp
    rw [g.distinct hv (mem_inter.mpr ⟨g.adj_in (hK hu) (mem_sdiff.mp hs').1 (.inl ho) (mem_usable.mp hl).2,hs'⟩) hz a.different hne]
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
    exact hm.resolve_right (fun eq => (mem_sdiff.mp (mem_inter.mp hv).2).2 (eq ▸ hy''))
  have hc : connectedOn (core R.graph J) (A.erase U) := by
    refine suppress le_rfl (component_connected ha) ha' ?_
    intro Y hy hey
    rw [only_s _ (mem_erase.mp hy).2 hey]
  obtain ⟨W,hw,hw'⟩ := g.hits ha hK hz
  have hwne : W ≠ U := by
    rintro rfl
    have hm : Z ∈ usable R.graph J W := mem_usable.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).2).1,hw'⟩
    rw [a.full,mem_insert,mem_singleton] at hm
    exact (mem_sdiff.mp (mem_inter.mp hz).2).2 ((hm.resolve_right hne).symm ▸ (mem_inter.mp hs₀).2)
  have sub : A.erase U ⊆ J.erase U := erase_subset_erase _ ((component_sub ha).trans inter_subset_left)
  have hr := hc S ha' _ (mem_erase.mpr ⟨hwne,hw⟩)
  have hz' : Z ∈ J.erase U := mem_erase.mpr ⟨fun eq => (mem_sdiff.mp (mem_inter.mp hz).2).2
    (eq.symm ▸ ho),(mem_sdiff.mp (mem_inter.mp hz).2).1⟩
  have hadj : (remaining (q.indexed T) (J.erase U)).Adj W Z :=
    ⟨q.pole_intact_adj hj ha hi hw (mem_sdiff.mp (mem_inter.mp hz).2).1 hw',sub (mem_erase.mpr ⟨hwne,hw⟩),hz'⟩
  refine Reachable.trans (hr.mono ?_) hadj.reachable
  intro X Y he
  exact ⟨q.pole_intact_adj hj ha hi (mem_erase.mp he.2.1).2 (mem_erase.mp (sub he.2.2)).2 he.1,
    sub he.2.1,sub he.2.2⟩

theorem intact_chordless (hK : A ⊆ K)
    (hC : U ∈ D.interior) (ha : A ∈ q.strings J) (hi : q.StringIntact T J A)
    (h : T ⊆ q.blockEdges J) (hu : U ∈ A) (hv : V ∈ q.terminals J)
    (a : Interior R.graph (q.indexed T) J U S V) (ta : Testable R.graph (q.indexed T) J U S V) :
    q.neighbors U = usable R.graph J U := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hadj : (core R.graph J).Adj U V :=
    (mem_usable.mp (show V ∈ usable R.graph J U by rw [a.full];simp)).2
  have hv : V ∈ K ∩ q.terminals J :=
    mem_inter.mpr ⟨g.adj_in (hK hu) (mem_sdiff.mp hv).1 (.inl ho) hadj,hv⟩
  have hz : ∃ Z ∈ K ∩ q.terminals J, Z ≠ V := by
    obtain ⟨Z,hz⟩ := card_pos.mp (show 0 < ((K ∩ q.terminals J).erase V).card by rw [card_erase_of_mem hv,g.two]; decide)
    exact ⟨_,(mem_erase.mp hz).2,(mem_erase.mp hz).1⟩
  obtain ⟨Z,hz,hzv⟩ := hz
  have hf := g.far_terminal hK ha hi hu hv hz hzv a
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb hu' ho hx
  have adj := (q.neighbors_mem hx).2
  by_contra hn
  have hh := ta X hx' adj (fun eq => hn (by rw [a.full,eq];simp))
  let C := cluster (q.indexed T) (J.erase U) S
  have hc : C ⊆ (J.erase U).erase X := by
    intro Y hy
    obtain ⟨hy,hy'⟩ := mem_cluster.mp hy
    exact mem_erase.mpr ⟨fun eq => a.separated ((eq ▸ hy').trans hh.symm),hy⟩
  have hz' : Z ∈ C := mem_cluster.mpr ⟨mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp (mem_inter.mp hz).2).2 (eq.symm ▸ ho),(mem_sdiff.mp (mem_inter.mp hz).2).1⟩,hf⟩
  have hv' : V ∈ (J.erase U).erase X :=
    mem_erase.mpr ⟨fun eq => hn (by rw [a.full,← eq];simp),a.right.1⟩
  apply chord_separates (mem_filter.mp hj).2 hu' a.full hx' adj hn
  refine Reachable.trans ?_ (g.bypass hC (hK hu) hv hz hadj hv' (hc hz')).symm
  exact (cluster_connected (q.indexed T) a.flip.right.1 _ (cluster_self _ a.flip.right.1)
    _ hz').mono ((remaining_le (q.indexed_le (h.trans (q.block_sub J))) C).trans
      (remaining_mono _ hc))


theorem sole (hC : U ∈ D.interior) (huk : U ∈ K) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J)
    (he : usable R.graph J U = {V,Z}) :
    q.neighbors U = usable R.graph J U := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb (mem_inter.mp hu).1 (mem_inter.mp hu).2 hx
  by_contra hn
  have hsub (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ (J.erase U).erase X := by
    obtain ⟨h₁,h₂,_⟩ := mem_usable.mp hy
    exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),mem_erase.mpr ⟨h₂.ne.symm,h₁⟩⟩
  have hv' : V ∈ usable R.graph J U := by rw [he];simp
  have hz' : Z ∈ usable R.graph J U := by rw [he];simp
  apply chord_separates (mem_filter.mp hj).2 (mem_inter.mp hu).1 he hx'
    (q.neighbors_mem hx).2 hn
  have ho := (mem_inter.mp hu).2
  exact g.bypass hC huk
    (mem_inter.mpr ⟨g.adj_in huk (mem_sdiff.mp hv).1 (.inl ho) (mem_usable.mp hv').2,hv⟩)
    (mem_inter.mpr ⟨g.adj_in huk (mem_sdiff.mp hz).1 (.inl ho) (mem_usable.mp hz').2,hz⟩)
    (mem_usable.mp hv').2 (hsub V hv') (hsub Z hz')

end Reservations.Bands.Region.Schedule.LocalPair
#print axioms Reservations.Bands.Region.Schedule.LocalPair.intact_chordless
#print axioms Reservations.Bands.Region.Schedule.LocalPair.sole
