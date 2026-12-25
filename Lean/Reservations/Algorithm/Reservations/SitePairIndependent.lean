import Reservations.SitePairEdges
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Compatibility with a prescribed mate direction

When there is at most one outgoing edge at this step, the pair
is a possible side of a separating cut. Earlier contacts keep the
same separating cuts as in the usual completion.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.TimedContacts
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2550000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {I : Type} (P : q.TimedContacts I) {s : Step n}

def oneAt (s : Step n) := ∀ i j, P.whenAt i = s → P.whenAt j = s → i = j

theorem separate_mate (hs : s ∈ q.steps) (hone : P.oneAt s) (S : Finset I)
    (hn : S.Nonempty) (hon : ∀ i ∈ S, P.link i ∉ R.withMate s) :
    ∃ i ∈ S, ∃ D : Fin R.children.card → Prop,
      ¬(D (P.source i) ↔ D (P.target i)) ∧
      (∀ u v, s(u,v) ∈ R.withMate s → (D u ↔ D v)) ∧
      ∀ j ∈ S.erase i, D (P.source j) ↔ D (P.target j) := by
  let T := S.filter fun j => P.whenAt j ≠ s
  by_cases h : T.Nonempty
  · obtain ⟨i,hi,hsep⟩ := P.earliest T h
    obtain ⟨hS,hne⟩ := mem_filter.mp hi
    have hl : s.live ⊆ (P.whenAt i).rest := by
      refine (q.order _ hs _ (P.scheduled i) hne.symm).resolve_left fun hf => ?_
      exact hon i hS (R.after_withMate s (R.afterEdges_mk.mpr
        ⟨R.mem_fullEdges.mp (P.edge i),
          hf (Step.ends_sub (q.selected _ (P.scheduled i)).toAvailable (P.starts i)),
          hf ((P.whenAt i).rest_sub (P.ends i))⟩))
    have hm := R.withMate_before (q.selected _ hs).toAvailable hl
    refine ⟨i,hS,P.side i,P.side_ne i,fun _ _ he =>
      P.rest_side i (R.afterEdges_mk.mp (hm he)),fun j hj => ?_⟩
    obtain ⟨hj,hj'⟩ := mem_erase.mp hj
    by_cases he : P.whenAt j = s
    · have hu := Step.ends_sub (q.selected _ (P.scheduled j)).toAvailable (P.starts j)
      have hv := (P.whenAt j).rest_sub (P.ends j)
      rw [he] at hu hv
      exact P.rest_side i ⟨R.mem_fullEdges.mp (P.edge j),hl hu,hl hv⟩
    exact hsep j (mem_erase.mpr ⟨hj,mem_filter.mpr ⟨hj',he⟩⟩)
  have hall (i) (hi : i ∈ S) : P.whenAt i = s :=
    by_contra fun hh => h ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
  obtain ⟨i,hi⟩ := hn
  have he := hall i hi
  have hu := P.starts i
  have hv := P.ends i
  rw [he] at hu hv
  refine ⟨i,hi,(fun u => R.childAt u ∈ s.ends),
    fun h => disjoint_left.mp s.disjoint_ends (h.mp hu) hv,fun _ _ => R.withMate_side,?_⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_erase.mp hj
  exact (hj (hone _ _ (hall j hj') he)).elim

theorem mate_independent {s : Step n} (hs : s ∈ q.steps) (hone : P.oneAt s)
    {W : Labels R.children.card} (hw : W ⊆ R.withMate s)
    (hac : (edgeGraph W).IsAcyclic) (S : Finset I)
    (hon : ∀ i ∈ S, P.link i ∉ R.withMate s) :
    (edgeGraph (W ∪ S.image P.link)).IsAcyclic := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · rwa [image_empty,union_empty]
    obtain ⟨i,hi,D,hne,hb,hsep⟩ := P.separate_mate hs hone S h hon
    have hprev := ih _ (erase_ssubset hi) (fun j hj => hon j (mem_erase.mp hj).2)
    let H := edgeGraph (W ∪ (S.erase i).image P.link)
    have hstep {u v} (ha : H.Adj u v) : D u ↔ D v := by
      rcases mem_union.mp (edgeGraph_adj.mp ha).1 with he|he
      · exact hb u v (hw he)
      obtain ⟨j,hj,he⟩ := mem_image.mp he
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [← h₁,← h₂]
        exact hsep j hj
      rw [← h₁,← h₂]
      exact (hsep j hj).symm
    have hn : ¬ H.Reachable (P.source i) (P.target i) := fun hr => hne
      (Bands.propagate_reachable hr (fun u => D (P.source i) ↔ D u)
        Iff.rfl (fun _ _ ha he => ha.trans (hstep he)))
    refine IsAcyclic.anti ?_ (hprev.sup_edge_of_not_reachable hn)
    intro u v ha
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp ha
    rw [sup_adj,edge_adj]
    rcases mem_union.mp he with he|he
    · exact Or.inl (edgeGraph_adj.mpr ⟨mem_union_left _ he,hne⟩)
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    by_cases hj' : j = i
    · subst j
      exact Or.inr ⟨Sym2.eq_iff.mp he.symm,hne⟩
    exact Or.inl (edgeGraph_adj.mpr ⟨mem_union_right _
      (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj',hj⟩,he⟩),hne⟩)

variable [Fintype I]

theorem mate_compatible (B : q.BlockTrees) {s : Step n} (hs : s ∈ q.steps) (hone : P.oneAt s)
    (W : Labels R.children.card) (hw : W ⊆ R.withMate s)
    (hac : (edgeGraph W).IsAcyclic) (hkeep : P.required B ∩ R.withMate s ⊆ W) :
    (edgeGraph (P.required B ∪ W)).IsAcyclic := by
  let S := univ.filter fun i => P.link i ∉ R.withMate s
  have hh : P.required B ∪ W ⊆ W ∪ S.image P.link := by
    intro e he
    rcases mem_union.mp he with he|he
    · by_cases ht : e ∈ R.withMate s
      · exact mem_union_left _ (hkeep (mem_inter.mpr ⟨he,ht⟩))
      rcases mem_union.mp he with he|he
      · exact (ht (R.after_withMate s (forest_after B hs he))).elim
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_image_of_mem P.link (mem_filter.mpr ⟨hi,ht⟩))
    exact mem_union_left _ he
  exact isAcyclic_of_subset hh (P.mate_independent hs hone hw hac S (fun _ h => (mem_filter.mp h).2))

end Reservations.Bands.Region.Schedule.TimedContacts
