import CloudSecondMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

variable (C)
include C
theorem common_menu (j : J) :
    ∃ U : List A, U.length ≤ 5 ∧ (∀ a ∈ U, Short D 3 a) ∧
      ∀ S ∈ D.commonTests j, ∀ a ∈ S, a ∈ U := by
  have hi : ∃ U : List A, U.length ≤ 3 ∧ (∀ a ∈ U, Short D 3 a) ∧
      ∀ i, D.Top (D.ht i) (D.mark j) → D.mark i ∈ U ∧ ∀ d, D.mark j + D.value i d ∈ U := by
    by_cases h : ∃ i, D.Top (D.ht i) (D.mark j)
    · obtain ⟨i,hi⟩ := h
      refine ⟨[D.mark i,D.mark j+D.value i true,D.mark j+D.value i false],le_rfl,?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro a (rfl|rfl|rfl)
        · exact (Short.mark D i).mono (by decide)
        all_goals exact (Short.mark D j).add (Short.value D _ _)
      intro l hl
      obtain rfl := D.inj (D.unique_top hl hi)
      exact ⟨List.mem_cons_self,by intro d; cases d <;> simp⟩
    exact ⟨[],by simp,by simp,fun i hi => (h ⟨i,hi⟩).elim⟩
  have hj : ∃ U : List A, U.length ≤ 2 ∧ (∀ a ∈ U, Short D 3 a) ∧
      ∀ q : D.SinglePair j, D.value q.i q.b ∈ U ∧ D.value q.k q.c ∈ U := by
    by_cases h : Nonempty (D.SinglePair j)
    · obtain ⟨q⟩ := h
      refine ⟨[D.value q.i q.b,D.value q.k q.c],le_rfl,?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro a (rfl|rfl) <;> exact (Short.value D _ _).mono (by decide)
      intro p
      obtain ⟨hk,hc,hi,hb⟩ := D.one_unique C.hh q.single q.earlier p.earlier
        (q.pair.trans (add_comm _ _)) (p.pair.trans (add_comm _ _))
      simp [← hk,← hc,← hi,← hb]
    exact ⟨[],by simp,by simp,fun p => (h ⟨p⟩).elim⟩
  obtain ⟨U,hU,sU,mU⟩ := hi
  obtain ⟨V,hV,sV,mV⟩ := hj
  refine ⟨U++V,by simp;omega,fun a ha => (List.mem_append.mp ha).elim (sU _) (sV _),?_⟩
  intro S hS a ha
  rw [List.mem_append]
  rcases D.mem_common.mp hS with ⟨i,ht,rfl⟩|⟨_,i,b,ht,rfl⟩|⟨q,rfl|rfl⟩
  · rcases mem_insert.mp ha with rfl|ha
    · exact .inl (mU i ht).1
    rw [mem_singleton.mp ha];exact .inl ((mU i ht).2 _)
  · rw [mem_singleton.mp ha];exact .inl ((mU i ht).2 _)
  · rw [mem_singleton.mp ha];exact .inr (mV q).1
  rw [mem_singleton.mp ha];exact .inr (mV q).2

theorem witness_menu (j : J) :
    ∃ U : List A, U.length ≤ 4 ∧ (∀ a ∈ U, Short D 3 a) ∧
      ∀ ω d a, a ∈ (C.δ.tests C.hh ω).wit j d → a ∈ U := by
  by_cases hd : D.Double j
  · let h := (D.doubled C.hh hd).some
    refine ⟨[D.value h.i h.d,D.value h.k h.b,D.value h.i (!h.d),D.value h.l h.c],le_rfl,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro a (rfl|rfl|rfl|rfl) <;> exact (Short.value D _ _).mono (by decide)
    intro ω d a ha
    have hm : a ∈ h.firstPair ∨ a ∈ h.otherPair := by
      simp only [Descending.tests,dite_eq_left hd] at ha
      change a ∈ h.witnesses (D.forcedW (C.δ.red j d) j) ω d at ha
      unfold Doubled.witnesses at ha
      split at ha
      · exact .inl ha
      split at ha
      · exact .inr ha
      split at ha
      · exact h.forced_in_pair C.hh (C.δ.slots j d) ha
      next k e he =>
        split at ha
        · rcases mem_insert.mp ha with rfl|ha
          · exact mem_union.mp (h.optional_mem he).2
          · exact h.forced_in_pair C.hh (C.δ.slots j d) ha
        exact h.forced_in_pair C.hh (C.δ.slots j d) ha
    simpa only [Doubled.firstPair,Doubled.otherPair,mem_insert,mem_singleton,List.mem_cons,
      List.not_mem_nil,or_false,or_assoc] using hm
  exact ⟨[],by simp,by simp,by simp [Descending.tests,hd]⟩

theorem opp_menu (j : J) (d : Bool) :
    ∃ U : List A, U.length ≤ 2 ∧ (∀ a ∈ U, Short D 3 a) ∧
      ∀ a ∈ C.δ.red j d, D.mark j + a ∈ U := by
  refine ⟨(C.δ.red j d).toList.map (D.mark j + ·),by simpa using C.δ.red_two j d,?_,?_⟩
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,e,_,rfl⟩ := C.δ.slots _ _ v (Finset.mem_toList.mp hv)
    exact (Short.mark D j).add (Short.value D _ _)
  exact fun a ha => List.mem_map.mpr ⟨a,Finset.mem_toList.mpr ha,rfl⟩

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.common_menu
#print axioms Reservations.Paper.Fair.Search.Select.witness_menu
