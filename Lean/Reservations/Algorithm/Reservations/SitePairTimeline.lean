import Reservations.SitePairIndependent
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Reverse completion keeping all admissible mate links

The intermediate mate graph at a site with at most one prescription
fits in the same chain of residual graphs as all deletion levels.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.TimedContacts
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {I : Type} [Fintype I] (P : q.TimedContacts I)

def levels := q.steps.image R.afterEdges ∪ (q.steps.filter P.oneAt).image R.withMate

theorem level_cases {A : Labels R.children.card} (ha : A ∈ P.levels) :
    ∃ s ∈ q.steps, A = R.afterEdges s ∨ (P.oneAt s ∧ A = R.withMate s) := by
  rcases mem_union.mp ha with h|h
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨s,hs,.inl rfl⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  exact ⟨s,(mem_filter.mp hs).1,.inr ⟨(mem_filter.mp hs).2,rfl⟩⟩

theorem level_bounds {A : Labels R.children.card} {s : Step n}
    (ha : A = R.afterEdges s ∨ (P.oneAt s ∧ A = R.withMate s)) :
    R.afterEdges s ⊆ A ∧ A ⊆ R.withMate s := by
  rcases ha with rfl|⟨_,rfl⟩
  · exact ⟨Subset.refl _,R.after_withMate _⟩
  exact ⟨R.after_withMate _,Subset.refl _⟩

theorem level_chain {A B : Labels R.children.card} (ha : A ∈ P.levels)
    (hb : B ∈ P.levels) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨s,hs,hA⟩ := P.level_cases ha
  obtain ⟨t,ht,hB⟩ := P.level_cases hb
  by_cases he : s = t
  · subst t
    rcases hA with rfl|⟨_,rfl⟩
    · exact Or.inl (P.level_bounds hB).1
    exact Or.inr (P.level_bounds hB).2
  obtain ⟨ha,ha'⟩ := P.level_bounds hA
  obtain ⟨hb,hb'⟩ := P.level_bounds hB
  rcases q.order _ hs _ ht he with h|h
  · exact .inr (hb'.trans ((R.withMate_before (q.selected _ ht).toAvailable h).trans ha))
  exact .inl (ha'.trans ((R.withMate_before (q.selected _ hs).toAvailable h).trans hb))

theorem mates_chronological (B : q.BlockTrees) :
    ∃ E : Completion B, q.respectsDeletion E.edges ∧ (∀ i, P.link i ∈ E.added) ∧
      ∀ s ∈ q.steps, P.oneAt s → ∃ e ∈ E.edges, Sym2.map R.childAt e = s(s.U,s.V) := by
  have hs : ∀ A ∈ P.levels, A ⊆ R.fullEdges := by
    intro A hA
    obtain ⟨s,_,h⟩ := P.level_cases hA
    exact (P.level_bounds h).2.trans (R.withMate_sub _)
  have sub : P.required B ⊆ R.fullEdges :=
    union_subset (q.lift_sub B.sub) (image_subset_iff.mpr fun i _ => P.edge i)
  have hcomp : ∀ A ∈ P.levels, ∀ W ⊆ A, (edgeGraph W).IsAcyclic → P.required B ∩ A ⊆ W →
      (edgeGraph (P.required B ∪ W)).IsAcyclic := by
    intro A hA
    obtain ⟨s,hs,rfl|⟨ho,rfl⟩⟩ := P.level_cases hA
    · exact P.compatible B hs
    exact P.mate_compatible B hs ho
  obtain ⟨T,hT,hP,hS⟩ := prescribed_chain P.levels R.fullEdges_sub sub (P.acyclic B univ)
    hs (fun _ ha _ hb => P.level_chain ha hb) hcomp
  refine ⟨⟨T,hT,subset_union_left.trans hP⟩,
    fun s hs => hS _ (mem_union_left _ (mem_image_of_mem _ hs)),
    fun i => mem_sdiff.mpr ⟨hP (mem_union_right _ (mem_image_of_mem P.link (mem_univ i))),?_⟩,
    fun s hs ho => R.withMate_has (q.selected _ hs).toAvailable (hS _
      (mem_union_right _ (mem_image_of_mem R.withMate (mem_filter.mpr ⟨hs,ho⟩))))⟩
  exact fun he => P.source_out i (P.base B i he).2.1

end Reservations.Bands.Region.Schedule.TimedContacts
