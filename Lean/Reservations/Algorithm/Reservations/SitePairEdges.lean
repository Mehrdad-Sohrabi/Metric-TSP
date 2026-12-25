import Reservations.SiteChronologicalCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A nested graph level reserving a mate link

At a step with at most one outward prescription we can also prescribe
the mate link. Insert an intermediate graph between the deletion of
the pair and the preceding step. Its two new vertices form an isolated
component. Spanning the graph forces precisely their mate edge.
-/
noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d)

def withMate (s : Step n) := R.afterEdges s ∪
  R.fullEdges.filter fun e => ∀ u ∈ e, R.childAt u ∈ s.ends

theorem withMate_sub (s : Step n) : R.withMate s ⊆ R.fullEdges :=
  union_subset (filter_subset ..) (filter_subset ..)

theorem after_withMate (s : Step n) : R.afterEdges s ⊆ R.withMate s := subset_union_left

theorem withMate_before {s t : Step n} (hs : s.Available R) (h : s.live ⊆ t.rest) :
    R.withMate s ⊆ R.afterEdges t := by
  intro e he
  rcases mem_union.mp he with he|he
  · exact R.afterEdges_mono (s.rest_sub.trans h) he
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨ha,fun i hi => h (Step.ends_sub hs (hb i hi))⟩

theorem withMate_side {s : Step n} {u v : Fin R.children.card} (he : s(u,v) ∈ R.withMate s) :
    R.childAt u ∈ s.ends ↔ R.childAt v ∈ s.ends := by
  rcases mem_union.mp he with he|he
  · obtain ⟨_,hu,hv⟩ := R.afterEdges_mk.mp he
    exact iff_of_false (fun h => disjoint_left.mp s.disjoint_ends h hu)
      (fun h => disjoint_left.mp s.disjoint_ends h hv)
  obtain ⟨_,h⟩ := mem_filter.mp he
  exact iff_of_true (h u (Sym2.mem_mk_left ..)) (h v (Sym2.mem_mk_right ..))

theorem withMate_has {s : Step n} (hs : s.Available R) {T : Labels R.children.card}
    (ht : spans T (R.withMate s)) :
    ∃ e ∈ T, Sym2.map R.childAt e = s(s.U,s.V) := by
  obtain ⟨u,hu⟩ := R.childAt_onto (hs.sub hs.left)
  obtain ⟨v,hv⟩ := R.childAt_onto (hs.sub hs.right)
  have hmem : s(u,v) ∈ R.withMate s := by
    refine mem_union_right _ (mem_filter.mpr ⟨R.mem_fullEdges.mpr ?_,?_⟩)
    · rw [hu,hv]; exact hs.adj
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl|rfl
    · rw [hu]; exact mem_insert_self _ _
    rw [hv]; exact mem_insert_of_mem (mem_singleton_self _)
  have hr : (edgeGraph (T ∩ R.withMate s)).Reachable u v := by
    rw [ht]
    have hn : u ≠ v := fun h => hs.adj.ne (hu.symm.trans ((congrArg R.childAt h).trans hv))
    exact (edgeGraph_adj.mpr ⟨hmem,hn⟩).reachable
  by_contra! hn
  have hv' := Bands.propagate_reachable hr (fun a => R.childAt a = s.U) hu
    (fun a b ha hb => by
      obtain ⟨hmem,hne⟩ := edgeGraph_adj.mp hb
      obtain ⟨he,hf⟩ := mem_inter.mp hmem
      have h := (R.withMate_side hf).mp (ha.symm ▸ (show s.U ∈ s.ends from mem_insert_self ..))
      rcases mem_insert.mp h with h|h
      · exact h
      exact (hn s(a,b) he (by rw [Sym2.map_mk,ha,mem_singleton.mp h])).elim)
  exact hs.adj.ne (hv'.symm.trans hv)

end Reservations.Bands.Region
