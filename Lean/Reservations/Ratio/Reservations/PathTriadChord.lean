import Reservations.PathTriadAttach

/-!
# The two failed directions exclude every other chord
A chord from the attachment in the direction of a missed edge would
force a test at its other end. Thus with two failures only the chord
to the isolated terminal is possible.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.SingleLink
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

variable (L : q.SingleLink H T J U W)
include L

theorem heavy_connected (hu : U ∈ J ∩ q.ordinary) (hx : X ∈ J) (hne : X ≠ W) :
    (remaining (q.indexed H) J).Reachable U X := by
  have ha := L.ordinary_string
  by_cases ho : X ∈ q.ordinary
  · exact L.triad.within L.base ha hu (mem_inter.mpr ⟨hx,ho⟩)
  have ht : X ∈ q.poles J := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,ho⟩,
    fun h => hne (card_le_one.mp L.triad.one.le _ h _ L.iso)⟩
  obtain ⟨Y,hy,h₀⟩ := L.triad.hits ha ht
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
  exact (L.triad.within L.base ha hu hy).trans
    (q.basis_join L.base L.triad.rel.1 h₁ h₂ (mem_usable.mpr ⟨hx,h₀⟩))

theorem forces_test (hz : Z ∈ J.erase U) (hu : U ∈ J)
    (hzu : (q.indexed H).Adj Z U) (hy : Y ∈ (J.erase U).erase Z)
    (hzy : (q.indexed H).Adj Z Y) (hx : X ∈ J.erase Z) (hx' : R.graph.Adj U X)
    (hr : (remaining (q.indexed H) ((J.erase U).erase Z)).Reachable X Y) :
    ∃ e ∈ q.linksAt H U, e ∈ q.trialEdges T J := by
  have hj := L.triad.rel.1
  have hm := q.indexed_mono L.keeps
  have hne := (mem_erase.mp hz).1
  have hn := (mem_erase.mp (mem_erase.mp hy).2).1
  have h₀ := (mem_erase.mp (mem_erase.mp hy).2).2
  obtain ⟨i,j,rfl,rfl,ha⟩ := hzu
  have he := (edgeGraph_adj.mp ha).1
  have hf : s(i,j) ∉ q.flags H T (q.U i) :=
    fun h => hne (L.only_flag (mem_erase.mp hz).2 h)
  rcases q.flag_alternative hj L.base L.tree L.keeps he hf with h|h
  · obtain ⟨P,a,_⟩ := h.2.has_other (q.indexed_forest L.tree.acyclic) hu
      (hm (q.indexed_adj.mpr ha))
    have eq : Y = P := (a.limited _ h₀ (hm hzy)).resolve_left hn
    subst Y
    have hq : Testable R.graph (q.indexed T) J (q.U i) (q.U j) P := by
      by_contra hn
      have hh := a.exclusion (mem_filter.mp hj).2
        (q.indexed_le (L.tree.sub.trans (q.block_sub J)))
        (q.block_spanning (mem_filter.mp hj).1 L.tree) hn hx hx'
      exact hh (hr.symm.mono ((remaining_le hm _).trans
        (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))
    exact ⟨_,mem_filter.mpr ⟨he,by simp⟩,mem_filter.mpr ⟨L.keeps he,_,_,
      q.options_mem.mpr ⟨hu,h.1,P,a,hq⟩,rfl⟩⟩
  exact (hn (h _ h₀ (hm hzy))).elim

theorem pair_confined (hd : 2 ≤ (H \ q.trialEdges T J).card) :
    q.neighbors U ⊆ insert W (usable R.graph J U) := by
  obtain ⟨hu,he⟩ := L.double hd
  intro X hx
  by_contra hn
  obtain ⟨hne,hx₀⟩ := not_or.mp (fun h => hn (mem_insert.mpr h))
  have ht := q.witness_neighbors (mem_filter.mp L.triad.rel.1).1 L.hu (mem_inter.mp hu).2 hx
  have ha := (q.neighbors_mem hx).2
  have hv := mem_erase.mpr ⟨ha.ne.symm,ht⟩
  obtain ⟨Z,hz,hzu,hr⟩ := neighbor_of_reachable (q.indexed H) J hv
    (L.heavy_connected hu ht hne).symm
  have hn' : X ≠ Z := fun h => hx₀ (h.symm ▸ q.basis_core L.triad.rel.1 L.base hzu)
  obtain ⟨Y,hy,hzy,hr'⟩ := neighbor_of_reachable (q.indexed H) (J.erase U)
    (mem_erase.mpr ⟨hn',hv⟩) hr
  obtain ⟨e,hm,he'⟩ := L.forces_test hz L.hu hzu.symm hy hzy (mem_erase.mpr ⟨hn',ht⟩) ha hr'
  rw [← he] at hm
  exact (mem_sdiff.mp hm).2 he'

end Reservations.Bands.Region.Schedule.SingleLink
#print axioms Reservations.Bands.Region.Schedule.SingleLink.pair_confined
