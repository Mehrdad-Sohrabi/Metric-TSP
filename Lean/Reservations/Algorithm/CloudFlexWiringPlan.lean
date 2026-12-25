import CloudFlexWiringSteps
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Every computed regional scan realizes the chronological cover

This application uses the actual link chosen by the scan, and works
at an arbitrary local numbering of the children.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Flex Cable Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Bands Bands.Region
open scoped Classical
set_option maxHeartbeats 860000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    {q : Schedule R R.children} {I : Type} [Fintype I]
    {P : q.TimedContacts I} {B : q.BlockTrees} {σ : Equiv.Perm (Fin R.children.card)}
    {p : Input}

theorem Valid.instance_spec (h : Valid σ P B p) :
    Instance σ R.fullEdges (P.required B) P.levels (packet p) := by
  refine ⟨h.size,h.full,?_,?_,?_⟩
  · rw [Schedule.TimedContacts.required,encoded_union]
    exact h.base.append h.requested
  · intro row hr
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hs,hd⟩ := h.listed _ ha
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨_,mem_union_left _ (mem_image_of_mem _ hs),hd.after h.full⟩
    by_cases ho : P.oneAt s
    · rw [ite_eq_left (hd.single.mpr ho),List.mem_singleton] at hm
      subst row
      exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hs,ho⟩)),hd.mate h.full⟩
    rw [ite_eq_right (mt hd.single.mp ho)] at hm
    exact (List.not_mem_nil hm).elim
  · intro H hh
    obtain ⟨s,hs,hH⟩ := P.level_cases hh
    obtain ⟨a,ha,hd⟩ := h.complete _ hs
    rcases hH with rfl|⟨ho,rfl⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_self ..⟩,hd.after h.full⟩
    refine ⟨extraStage p.1.2 a,List.mem_flatMap.mpr ⟨a,ha,?_⟩,hd.mate h.full⟩
    rw [levelsAt,ite_eq_left (hd.single.mpr ho)]
    simp

theorem Valid.connect_spec (h : Valid σ P B p) :
    Records (encoded σ (P.wired B (ordinal σ))) (connect p) :=
  h.instance_spec.run_spec R.fullEdges_sub

theorem Valid.complete_cover (h : Valid σ P B p) :
    ∃ T, Records (encoded σ T) (connect p) ∧
      Forest T R.fullEdges ∧ q.liftEdges B.all ⊆ T ∧ q.respectsDeletion T ∧
      (∀ i, P.link i ∈ T) ∧ ∀ s ∈ q.steps, P.oneAt s →
        ∃ e ∈ T, Sym2.map R.childAt e = s(s.U,s.V) :=
  ⟨P.wired B (ordinal σ),h.connect_spec,P.wired_spec B _ (ordinal_inj σ).injOn⟩

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Valid.complete_cover
