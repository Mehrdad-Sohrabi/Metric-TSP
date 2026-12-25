import Reservations.PathAdvanceTraceTips

/-!
# The number of traces in one direction

Delete the target vertex. Each contributing source approaches the
target through a different retained edge. This works with multiple
heavy components and also applies to interior vertices.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem approach_bound (h : ∀ U ∈ I, M.OpenTrace U Z ∧ U ≠ Z ∧ ¬q.barrier H T J Z) :
    I.card ≤ q.valence H Z := by
  have via (U) (hu : U ∈ I) :
      ∃ V ∈ J, (q.indexed H).Adj Z V ∧
        (remaining (q.indexed T) (J.erase Z)).Reachable U V := by
    obtain ⟨s,ne,bar⟩ := h U hu
    have ue := M.claimant_away s.1
    have uj := (mem_sdiff.mp ue).1
    obtain ⟨V,hv,zv,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨ne,uj⟩)
      (M.path.tree_connected U uj Z (mem_sdiff.mp s.2.1).1)
    exact ⟨V,(mem_erase.mp hv).2,M.path.nonisolate_link s.2.1 (fun m => bar (.inl m)) zv
      (mem_sdiff.mp ue).2 r,r⟩
  choose! f mem link reach using via
  rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right)]
  refine card_le_card_of_injOn f (fun U hu => mem_filter.mpr ⟨mem U hu,link U hu⟩) ?_
  intro U hu V hv eq
  have rv := reach V hv
  rw [← eq] at rv
  exact (h U hu).1.unique (h V hv).1 (h U hu).2.1 (h V hv).2.1
    ((reach U hu).trans rv.symm)

theorem approach_two (h : ∀ U ∈ I, M.OpenTrace U Z ∧ U ≠ Z ∧ ¬q.barrier H T J Z) :
    I.card ≤ 2 := by
  rcases eq_empty_or_nonempty I with hi | ⟨U,hu⟩
  · simp [hi]
  obtain ⟨s,_,good⟩ := h U hu
  have zj := (mem_sdiff.mp s.2.1).1
  refine (M.approach_bound h).trans ?_
  by_cases zo : Z ∈ q.ordinary
  · rw [q.neighbor_valence (M.path.base.sub.trans inter_subset_right),
      ← q.ordinary_degree (mem_filter.mp M.path.rel.1).1 zj zo]
    exact card_le_card fun _ hv => q.basis_core M.path.rel.1 M.path.base (mem_filter.mp hv).2
  have low : q.valence H Z ≤ 1 :=
    Nat.le_of_not_gt fun hh => good (.inr ⟨mem_sdiff.mpr ⟨zj,zo⟩,hh⟩)
  exact low.trans (by decide)

theorem open_neighbor (uc : U ∈ M.claimants) (free : U ∉ M.boundaryStops)
    (hz : Z ∈ J \ q.isolates J) (uz : R.graph.Adj U Z) : M.OpenTrace U Z := by
  refine ⟨uc,hz,fun V v => ⟨?_,?_,M.no_interior (M.claimant_away uc) hz uz v⟩⟩
  · by_contra no
    exact free (mem_union_left _ (mem_filter.mpr ⟨uc,Z,hz,uz,V,v,.inl no⟩))
  exact fun main => free (mem_union_left _ (mem_filter.mpr ⟨uc,Z,hz,uz,V,v,.inr main⟩))

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.approach_two
