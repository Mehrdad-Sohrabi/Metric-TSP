import CloudJointTables
import Reservations.CloudJointDrops
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The cable program recovers the omissions used in the proof

The input supplies ranks, both orientations of each active cable, and
the prerequisites for that cable. It does not supply any information
about which labels will remain in the forest. -/
namespace Reservations.Paper.Cable
open Finset TSPGap RecursiveTSP RecursiveTSP.Price
open Bands.Schedules.Realized.CableOrder
set_option maxHeartbeats 1250000
set_option maxRecDepth 8500

variable {n : ℕ} {α : Type} [LinearOrder α]
  {I : Finset α} {E : α → Label n} {P : α → Labels n} {H F : Labels n}
  {rank : α → ℕ} {D : Band} {C : Tickets} {t : Ticket} {a : α}

def Matches (rank : α → ℕ) (E : α → Label n) (P : α → Labels n) (a : α)
    (t : Ticket) : Prop :=
  t.1 = rank a ∧ Records {E a} t.2.1 ∧ Records (P a) t.2.2

structure Ledger (rank : α → ℕ) (I : Finset α) (E : α → Label n)
    (P : α → Labels n) (C : Tickets) : Prop where
  valid : ∀ t ∈ C, ∃ a ∈ I, Matches rank E P a t
  all : ∀ a ∈ I, ∃ t ∈ C, Matches rank E P a t
  order : StrictMono rank

theorem Ledger.cables_spec (s : Ledger rank I E P C) :
    Records (I.image E) (cables C) := by
  intro u v
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,br⟩ := s.valid r hr
    exact mem_image.mpr ⟨b,hb,(mem_singleton.mp ((br.2.1 u v).mp he)).symm⟩
  intro h
  obtain ⟨b,hb,eq⟩ := mem_image.mp h
  obtain ⟨r,hr,br⟩ := s.all b hb
  exact List.mem_flatMap.mpr ⟨r,hr,(br.2.1 u v).mpr (mem_singleton.mpr eq.symm)⟩

theorem Ledger.before_spec (s : Ledger rank I E P C) (aticket : Matches rank E P a t) :
    Records (frame I E P a) (before C t) := by
  have sub : Ledger rank (I.filter fun b => b < a) E P
      (C.filter fun r => decide (r.1 < t.1)) := by
    refine ⟨?_,?_,s.order⟩
    · intro r hr
      obtain ⟨hr,lt⟩ := List.mem_filter.mp hr
      obtain ⟨b,hb,br⟩ := s.valid r hr
      have lt' := of_decide_eq_true lt
      rw [aticket.1,br.1] at lt'
      exact ⟨b,mem_filter.mpr ⟨hb,s.order.lt_iff_lt.mp lt'⟩,br⟩
    intro b hb
    obtain ⟨hb,lt⟩ := mem_filter.mp hb
    obtain ⟨r,hr,br⟩ := s.all b hb
    exact ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (by rw [aticket.1,br.1];exact s.order lt)⟩,br⟩
  exact aticket.2.2.append sub.cables_spec

theorem Ledger.after_spec (s : Ledger rank I E P C) (aticket : Matches rank E P a t) :
    Records (insert (E a) (frame I E P a)) (t.2.1 ++ before C t) := by
  simpa only [singleton_union] using aticket.2.1.append (s.before_spec aticket)

theorem stages_valid (s : Ledger rank I E P D.2.2) (base : Records H D.2.1) :
    ∀ r ∈ stages D, ∃ A ∈ requests I E P H, Records A r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|rest
  · exact ⟨H,mem_insert_self ..,base⟩
  obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp rest
  obtain ⟨a,ha,h⟩ := s.valid t ht
  rcases List.mem_cons.mp ht' with rfl|rest
  · exact ⟨_,mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,mem_insert_self ..⟩),s.before_spec h⟩
  cases List.mem_singleton.mp rest
  exact ⟨_,mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem
    (mem_singleton_self _)⟩),s.after_spec h⟩

theorem stages_all (s : Ledger rank I E P D.2.2) (base : Records H D.2.1) :
    ∀ A ∈ requests I E P H, ∃ r ∈ stages D, Records A r := by
  intro A ha
  rcases mem_insert.mp ha with rfl|rest
  · exact ⟨_,List.mem_cons_self ..,base⟩
  obtain ⟨a,ha,q⟩ := mem_biUnion.mp rest
  obtain ⟨t,ht,h⟩ := s.all a ha
  rcases mem_insert.mp q with rfl|q
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨t,ht,List.mem_cons_self ..⟩),s.before_spec h⟩
  cases mem_singleton.mp q
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_cons_of_mem _
    (List.mem_singleton_self _)⟩),s.after_spec h⟩

theorem omissions_spec (s : Ledger rank I E P D.2.2)
    (size : D.1.1.length = n) (tree : Records F D.1.2) (base : Records H D.2.1)
    (wf : F ∪ I.image E ⊆ TSPGap.edgeFinset n) :
    Records (dropped I E P H F) (omissions D) := by
  obtain ⟨L,nd,rep,eq⟩ := canonical_stages (stages_valid s base) (stages_all s base)
  have scanned := select_spec (J:=graphJob D) wf write_spec nd
    (tree.append s.cables_spec) size (by simp only [graphJob,size,eq])
  rw [rep] at scanned
  intro u v
  simp only [omissions,List.mem_filter,tree u v,removed,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,scanned u v,s.cables_spec u v,
    dropped,selected,mem_sdiff]
  tauto

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.omissions_spec
