import Reservations.PathLastExposure

/-! # A unique neighbor in the component created at the witness step -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

structure ExposureAt (s : Step n) (U : Piece n) : Prop where
  inFinal : U ∈ q.final
  contact : ∃ V ∈ s.ends, R.graph.Adj V U
  only : ∀ W ∈ cluster R.graph s.rest U, ∀ V ∈ s.ends, R.graph.Adj V W → W = U

theorem only_exposure (hu : U ∈ q.final) (hs : s ∈ q.steps)
    (h : ¬accessible R s U S)
    (hb : ∀ W ∈ s.rest, R.graph.Adj U W →
      (remaining R.graph (s.rest.erase U)).Reachable S W)
    (hw : W ∈ cluster R.graph s.rest U) (hv : V ∈ s.ends)
    (ha : R.graph.Adj V W) : W = U := by
  by_contra hn
  obtain ⟨hw,hr⟩ := mem_cluster.mp hw
  obtain ⟨B,hB,he,hW⟩ := neighbor_of_reachable R.graph s.rest (mem_erase.mpr ⟨hn,hw⟩) hr.symm
  have hx := (hb B (mem_erase.mp hB).2 he).trans hW.symm
  have g := hx.mono (remaining_mono R.graph (erase_subset_erase U s.rest_sub))
  have hv' : V ∈ s.live.erase U := mem_erase.mpr ⟨fun hh =>
    q.end_not_final hs hv (hh.symm ▸ hu),Step.ends_sub (q.selected _ hs).toAvailable hv⟩
  have hl : (remaining R.graph (s.live.erase U)).Adj W V :=
    ⟨ha.symm,mem_erase.mpr ⟨hn,s.rest_sub hw⟩,hv'⟩
  exact h fun A hA _ => (g.trans hl.reachable).trans (q.ends_reach hu hs hv hA)

theorem witness_found (hu : q.isolatedByRemoval U) :
    ∃ s ∈ q.steps, q.ExposureAt s U := by
  obtain ⟨S,ha⟩ := q.find_anchor hu
  obtain ⟨s,hs,h,hb⟩ := q.last_exposure ha hu.2
  refine ⟨s,hs,ha.final,?_,fun _ hw _ hv hr => q.only_exposure ha.final hs h hb hw hv hr⟩
  by_contra hn
  exact h fun V hv h => (hn ⟨V,hv,h.symm⟩).elim

def witnesses (s : Step n) := q.final.filter (q.ExposureAt s)

theorem witnesses_mem : U ∈ q.witnesses s ↔ q.ExposureAt s U :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.inFinal,h⟩⟩

theorem witnesses_injective (hs : s ∈ q.steps) :
    Set.InjOn (cluster R.graph s.rest) (q.witnesses s) := by
  intro U hu V hv he
  have hx := q.witnesses_mem.mp hu
  have hy := q.witnesses_mem.mp hv
  obtain ⟨W,hw,hW⟩ := hx.contact
  exact hy.only U (he ▸ cluster_self R.graph (q.after _ hs hx.inFinal)) _ hw hW

theorem secondary_image (hs : s ∈ q.steps) :
    (q.witnesses s \ s.C).image (cluster R.graph s.rest) ⊆ s.sides R := by
  intro D hd
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have h := q.witnesses_mem.mp hu
  obtain ⟨V,hv,ha⟩ := h.contact
  have hr := q.after _ hs h.inFinal
  exact Step.side_iff.mpr ⟨fun he => hn (he ▸ cluster_self _ hr),
    mem_image_of_mem _ hr,V,hv,U,cluster_self _ hr,ha⟩

theorem secondary_count (hs : s ∈ q.steps) :
    (q.witnesses s \ s.C).card ≤ s.increase R := by
  have hh := card_le_card (q.secondary_image hs)
  have hi : Set.InjOn (cluster R.graph s.rest) (q.witnesses s \ s.C : Finset _) :=
    fun _ h _ h' => q.witnesses_injective hs (mem_sdiff.mp h).1 (mem_sdiff.mp h').1
  rw [card_image_iff.mpr hi] at hh
  exact hh.trans (q.selected s hs).toAvailable.side_count

end Reservations.Bands.Region.Schedule
