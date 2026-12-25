import Reservations.SitePairCompletion
import Reservations.CloudJointTrees
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Deterministic completion for contact requests and the surviving blocks

The mandatory prefix consists of the surviving block edges and all
requested contacts. Subsequent prefixes add the residual edges at each
removal, and the mate link at a removal with at most one request.
Numbering the children in any supplied order suffices.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
open scoped Classical
set_option maxHeartbeats 1300000

variable {m : ℕ} {F A : Labels m} {C : Finset (Labels m)}

def prefixes (A : Labels m) (C : Finset (Labels m)) :=
  insert A (C.image fun H => A ∪ H)

def chosen (tie : Label m → ℕ) (C : Finset (Labels m)) (F : Labels m) :=
  Scan.select (Scan.chainKey C tie) Scan.ask F

theorem chosen_spec (tie : Label m → ℕ) (hi : Set.InjOn tie F)
    (hf : F ⊆ TSPGap.edgeFinset m) (ha : A ⊆ F) (hA : (edgeGraph A).IsAcyclic)
    (hsub : ∀ H ∈ C, H ⊆ F)
    (hchain : ∀ H ∈ C, ∀ G ∈ C, H ⊆ G ∨ G ⊆ H)
    (hcompat : ∀ H ∈ C, ∀ W ⊆ H, (edgeGraph W).IsAcyclic → A ∩ H ⊆ W →
      (edgeGraph (A ∪ W)).IsAcyclic) :
    let T := chosen tie (prefixes A C) F
    Forest T F ∧ A ⊆ T ∧ ∀ H ∈ C, spans T H := by
  let S := prefixes A C
  have sa : ∀ B ∈ S, A ⊆ B := by
    intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · exact Subset.rfl
    obtain ⟨H,_,rfl⟩ := mem_image.mp hB
    exact subset_union_left
  have sf : ∀ B ∈ S, B ⊆ F := by
    intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · exact ha
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hB
    exact union_subset ha (hsub H hH)
  have sc : ∀ B ∈ S, ∀ D ∈ S, B ⊆ D ∨ D ⊆ B := by
    intro B hB D hD
    rcases mem_insert.mp hB with rfl|hB'
    · exact .inl (sa _ hD)
    rcases mem_insert.mp hD with rfl|hD'
    · exact .inr (sa _ hB)
    obtain ⟨H,hH,rfl⟩ := mem_image.mp hB'
    obtain ⟨G,hG,rfl⟩ := mem_image.mp hD'
    exact (hchain H hH G hG).imp (union_subset_union (Subset.refl _))
      (union_subset_union (Subset.refl _))
  obtain ⟨hT,hs⟩ := Scan.chain_select tie hf hi sf sc Scan.ask Scan.correct
  have ht := hT.contains hf ha (hs _ (mem_insert_self ..)) hA
  refine ⟨hT,ht,fun H hH => spans_of_prescribed_union hT hf ha (hsub H hH) ht ?_ (hcompat _ hH)⟩
  exact hs _ (mem_insert_of_mem (mem_image_of_mem (fun H => A ∪ H) hH))

end Reservations.Paper.Attach

namespace Reservations.Bands.Region.Schedule.TimedContacts
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
open Residual Exposure Paper.Attach
open scoped Classical
set_option maxHeartbeats 1300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    {q : Schedule R R.children} {I : Type} [Fintype I] (P : q.TimedContacts I)

def wired (B : q.BlockTrees) (tie : Label R.children.card → ℕ) :=
  chosen tie (prefixes (P.required B) P.levels) R.fullEdges

theorem wired_spec (B : q.BlockTrees) (tie : Label R.children.card → ℕ)
    (hi : Set.InjOn tie R.fullEdges) :
    Forest (P.wired B tie) R.fullEdges ∧
    q.liftEdges B.all ⊆ P.wired B tie ∧
    q.respectsDeletion (P.wired B tie) ∧
    (∀ i, P.link i ∈ P.wired B tie) ∧
    ∀ s ∈ q.steps, P.oneAt s →
      ∃ e ∈ P.wired B tie, Sym2.map R.childAt e = s(s.U,s.V) := by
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
  obtain ⟨hT,hP,hS⟩ := chosen_spec tie hi R.fullEdges_sub sub (P.acyclic B univ)
    hs (fun _ ha _ hb => P.level_chain ha hb) hcomp
  exact ⟨hT,subset_union_left.trans hP,
    fun s hs => hS _ (mem_union_left _ (mem_image_of_mem _ hs)),
    fun i => hP (mem_union_right _ (mem_image_of_mem P.link (mem_univ i))),
    fun s hs ho => R.withMate_has (q.selected _ hs).toAvailable (hS _
      (mem_union_right _ (mem_image_of_mem R.withMate (mem_filter.mpr ⟨hs,ho⟩))))⟩

end Reservations.Bands.Region.Schedule.TimedContacts
#print axioms Reservations.Bands.Region.Schedule.TimedContacts.wired_spec
