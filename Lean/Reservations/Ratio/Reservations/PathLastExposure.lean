import Reservations.PathTerminalCharges

/-! # Choosing the last neighbor lost behind a private articulation -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def accessible (R : Region d) (s : Step n) (U V : Piece n) :=
  ∀ W ∈ s.ends, R.graph.Adj U W → (remaining R.graph (s.live.erase U)).Reachable V W

structure Anchor (U V : Piece n) : Prop where
  final : U ∈ q.final
  member : V ∈ q.final
  adj : R.graph.Adj U V
  stable : ∀ W ∈ q.final, R.graph.Adj U W →
    (remaining R.graph (q.final.erase U)).Reachable V W

theorem find_anchor (hu : q.isolatedByRemoval U) : ∃ V, q.Anchor U V := by
  obtain ⟨⟨J,hj,hu⟩,_⟩ := hu
  have hf := q.blocks.sub _ (mem_filter.mp hj).1
  have hm := (mem_sdiff.mp hu).1
  have hb := (mem_filter.mp hj).2
  obtain ⟨V,hv⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (hb.two hm))
  obtain ⟨hv,ha,_⟩ := mem_usable.mp hv
  refine ⟨V,hf hm,hf hv,ha,?_⟩
  intro W hw he
  have hW := q.private_neighbors (mem_filter.mp hj).1 hu (mem_filter.mpr ⟨hw,he⟩)
  exact (hb.erase U hm V (mem_erase.mpr ⟨ha.ne.symm,hv⟩) W
    (mem_erase.mpr ⟨he.ne.symm,hW⟩)).mono (remaining_mono _ (erase_subset_erase _ hf))

theorem anchor_or_failure (ha : q.Anchor U V) (hn : ¬∃a, q.Safe U a) :
    (q.steps.filter fun t => ¬accessible R t U V).Nonempty := by
  by_contra h
  apply hn
  refine ⟨V,ha.final,ha.member,ha.adj,ha.stable,?_⟩
  intro t ht
  exact by_contra fun he => h ⟨t,mem_filter.mpr ⟨ht,he⟩⟩

theorem last_exposure (ha : q.Anchor U V) (hn : ¬∃a, q.Safe U a) :
    ∃ s ∈ q.steps, ¬accessible R s U V ∧
      ∀ W ∈ s.rest, R.graph.Adj U W →
         (remaining R.graph (s.rest.erase U)).Reachable V W := by
  obtain ⟨s,hh,hmin⟩ := exists_min_image _ (fun t => t.live.card) (q.anchor_or_failure ha hn)
  obtain ⟨hs,hn⟩ := mem_filter.mp hh
  refine ⟨s,hs,hn,?_⟩
  intro W hw hadj
  rcases q.cover W (q.initial s hs (s.rest_sub hw)) with hf|⟨t,ht,he⟩
  · exact (ha.stable W hf hadj).mono (remaining_mono _ (erase_subset_erase _ (q.after _ hs)))
  have hst : s ≠ t := fun heq => (Step.rest_iff.mp hw).2 (heq.symm ▸ he)
  have sub := (q.order _ hs _ ht hst).resolve_right fun h =>
    (Step.rest_iff.mp (h (s.rest_sub hw))).2 he
  have hc : accessible R t U V := by
    by_contra h
    have h₁ := hmin t (mem_filter.mpr ⟨ht,h⟩)
    have h₂ := card_lt_card (Step.rest_strict (q.selected _ hs).toAvailable)
    exact h₂.not_ge ((h₁.trans (card_le_card sub)))
  exact (hc W he hadj).mono (remaining_mono _ (erase_subset_erase _ sub))

theorem ends_reach (hu : U ∈ q.final) (hs : s ∈ q.steps)
    (hv : V ∈ s.ends) (hw : W ∈ s.ends) :
    (remaining R.graph (s.live.erase U)).Reachable V W := by
  have a := (q.selected s hs).toAvailable
  have h (K) (hk : K ∈ s.ends) : K ∈ s.live.erase U :=
    mem_erase.mpr ⟨fun h => q.end_not_final hs hk (h.symm ▸ hu),Step.ends_sub a hk⟩
  by_cases hn : V = W
  · rw [hn]
  refine SimpleGraph.Adj.reachable ⟨?_,h V hv,h W hw⟩
  simp only [Step.ends,mem_insert,mem_singleton] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
  · exact (hn rfl).elim
  · exact a.adj
  · exact a.adj.symm
  exact (hn rfl).elim

end Reservations.Bands.Region.Schedule
