import Reservations.SiteRelativeChain
import Reservations.SiteTimelineEdges

/-!
# Reverse chronological completion preserving every remaining component

All the residual graphs of the deletion schedule form a nested family.
The relative forest extension keeps the prescribed regular and additional
links while spanning every one of those graphs internally.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {I : Type} [Fintype I]

def respectsDeletion (T : Labels R.children.card) : Prop :=
  ∀ s ∈ q.steps, spans T (R.afterEdges s)

theorem rest_comparable {s t : Step n} (hs : s ∈ q.steps) (ht : t ∈ q.steps) :
    R.afterEdges s ⊆ R.afterEdges t ∨ R.afterEdges t ⊆ R.afterEdges s := by
  by_cases he : s = t
  · exact Or.inl (he ▸ Subset.refl _)
  rcases q.order s hs t ht he with h|h
  · exact .inr (R.afterEdges_mono (t.rest_sub.trans h))
  exact .inl (R.afterEdges_mono (s.rest_sub.trans h))

namespace TimedContacts
variable {q} (P : q.TimedContacts I)

theorem chronological (B : q.BlockTrees) :
    ∃ E : Completion B, q.respectsDeletion E.edges ∧ ∀ i, P.link i ∈ E.added := by
  let C := q.steps.image R.afterEdges
  have hs : ∀ A ∈ C, A ⊆ R.fullEdges := by
    intro A hA
    obtain ⟨s,_,rfl⟩ := mem_image.mp hA
    exact filter_subset _ _
  have hc : ∀ A ∈ C, ∀ F ∈ C, A ⊆ F ∨ F ⊆ A := by
    intro A hA F hF
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hA
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hF
    exact q.rest_comparable hs ht
  have sub : P.required B ⊆ R.fullEdges :=
    union_subset (q.lift_sub B.sub) (image_subset_iff.mpr fun i _ => P.edge i)
  have hcomp : ∀ A ∈ C, ∀ W ⊆ A, (edgeGraph W).IsAcyclic → P.required B ∩ A ⊆ W →
      (edgeGraph (P.required B ∪ W)).IsAcyclic := by
    intro A hA
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hA
    exact P.compatible B hs
  obtain ⟨T,hT,hP,hS⟩ := prescribed_chain C R.fullEdges_sub sub (P.acyclic B univ) hs hc hcomp
  refine ⟨⟨T,hT,subset_union_left.trans hP⟩,fun s hs => hS _ (mem_image_of_mem _ hs),
    fun i => mem_sdiff.mpr ⟨hP (mem_union_right _ (mem_image_of_mem P.link (mem_univ i))),?_⟩⟩
  exact fun he => P.source_out i (P.base B i he).2.1

end TimedContacts

/-- The remaining graph is connected on each original component by
retained tree edges with both endpoints inside that component. -/
theorem internal_reach {T : Labels R.children.card} (ht : q.respectsDeletion T)
    {s : Step n} (hs : s ∈ q.steps) {i j : Fin R.children.card}
    (hr : (remaining R.graph s.rest).Reachable (R.childAt i) (R.childAt j)) :
    (edgeGraph (T ∩ R.afterEdges s)).Reachable i j := by
  rw [ht s hs]
  have h : ∀ V, (remaining R.graph s.rest).Reachable (R.childAt i) V →
      ∀ j, R.childAt j = V → (edgeGraph (R.afterEdges s)).Reachable i j := by
    intro V hV
    refine Bands.propagate_reachable hV (fun V =>
      ∀ j, R.childAt j = V → (edgeGraph (R.afterEdges s)).Reachable i j) ?_ ?_
    · intro k hk
      rw [R.childAt_inj hk]
    intro U V hu hadj k hk
    have hU := (q.selected s hs).sub (s.rest_sub hadj.2.1)
    obtain ⟨u,he⟩ := R.childAt_onto hU
    have ha : (edgeGraph (R.afterEdges s)).Adj u k := by
      rw [edgeGraph_adj,R.afterEdges_mk,he,hk]
      exact ⟨hadj,fun hun => hadj.1.ne (he.symm.trans ((congrArg R.childAt hun).trans hk))⟩
    exact (hu u he).trans ha.reachable
  exact h _ hr _ rfl

end Reservations.Bands.Region.Schedule
