import CloudFlexWiringNames
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Assembly of the simultaneous priority table and execution of the scan

An instance contains the child list, the full adjacency graph, all
mandatory edges and the list of residual graphs. Duplicate levels
or repeated edges have no effect on the calculation.
-/
namespace Reservations.Paper.Attach
open Flex Cable Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic
set_option maxHeartbeats 720000

abbrev Packet := Tree × Rows × Stages

def stagesFor (D : Packet) : Stages :=
  D.2.1 :: D.2.2.map fun row => D.2.1 ++ row

def job (D : Packet) : Job :=
  (D.1, distinct ((stagesFor D).map (canonical D.1.1.length)))

def run (D : Packet) := canonical D.1.1.length (Cable.select (job D))

noncomputable section
open scoped Classical
variable {m : ℕ} {σ : Equiv.Perm (Fin m)} {F A : Labels m}
  {C : Finset (Labels m)} {D : Packet}

structure Instance (σ : Equiv.Perm (Fin m)) (F A : Labels m)
    (C : Finset (Labels m)) (D : Packet) : Prop where
  size : D.1.1.length = m
  full : Records (encoded σ F) D.1.2
  required : Records (encoded σ A) D.2.1
  valid : ∀ r ∈ D.2.2, ∃ H ∈ C, Records (encoded σ H) r
  complete : ∀ H ∈ C, ∃ r ∈ D.2.2, Records (encoded σ H) r

theorem encoded_union (σ : Equiv.Perm (Fin m)) (A H : Labels m) :
    encoded σ (A ∪ H) = encoded σ A ∪ encoded σ H := by
  ext e
  simp only [mem_encoded,mem_union]

theorem Instance.valid_stages (h : Instance σ F A C D) :
    ∀ r ∈ stagesFor D, ∃ H ∈ (prefixes A C).image (encoded σ), Records H r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact ⟨_,mem_image_of_mem _ (mem_insert_self ..),h.required⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  obtain ⟨G,hg,hrep⟩ := h.valid l hl
  refine ⟨encoded σ (A ∪ G),mem_image_of_mem _ (mem_insert_of_mem
    (mem_image_of_mem (fun H => A ∪ H) hg)),?_⟩
  rw [encoded_union]
  exact h.required.append hrep

theorem Instance.all_stages (h : Instance σ F A C D) :
    ∀ H ∈ (prefixes A C).image (encoded σ), ∃ r ∈ stagesFor D, Records H r := by
  intro H hh
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hh
  rcases mem_insert.mp hb with rfl|hb
  · exact ⟨_,List.mem_cons_self ..,h.required⟩
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hb
  obtain ⟨l,hl,hrep⟩ := h.complete G hg
  rw [encoded_union]
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,hl,rfl⟩),h.required.append hrep⟩

theorem Instance.output (h : Instance σ F A C D) (wf : F ⊆ TSPGap.edgeFinset m) :
    run D = writeRows (encoded σ (chosen (ordinal σ) (prefixes A C) F)) := by
  obtain ⟨L,nd,rep,eq⟩ := canonical_stages h.valid_stages h.all_stages
  have scan := select_spec (J:=job D) (encoded_wf σ F wf) write_spec nd
    h.full h.size (by simp only [job,h.size,eq])
  rw [rep,build_eq] at scan
  rw [run,h.size,canonical_spec scan]

theorem Instance.run_spec (h : Instance σ F A C D) (wf : F ⊆ TSPGap.edgeFinset m) :
    Records (encoded σ (chosen (ordinal σ) (prefixes A C) F)) (run D) := by
  rw [h.output wf]
  exact write_spec _

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Instance.run_spec
