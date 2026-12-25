import Shift.LocalOrder

/-! # Flatten all local histories into exactly the sites in the proof -/
namespace Reservations.ShiftMachine
open MetricTSP Finset Bands

abbrev Event := ℚ × Record
def historyRows (data : Layout) : List Event :=
  data.flatMap fun row => row.2.2.map fun r => (row.1.1,r)

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {s : ℚ}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {data : Layout}

section
variable {u x : Vec n} {b : Bands u x} {hw : x ∈ TSPGap.subtourLP n}
def Match (P : Schedules b hw) (a : Event) (i : Fin P.m) : Prop :=
  (a.1:ℝ) = b.s (P.site i).level ∧ interpret n a.2.1 a.2.2 = P.step i

structure Records (P : Schedules b hw) (data : Layout) : Prop where
  full : ∀ R, (P.localPlan R).Full
  sound : ∀ a ∈ historyRows data, ∃ i, Match P a i
  complete : ∀ i, ∃ a ∈ historyRows data, Match P a i

/-- Coverage only is required by the reconstruction of a priority tree.
A replay that skips sites need not be exhaustive. -/
structure Coverage (P : Schedules b hw) (data : Layout) : Prop where
  sound : ∀ a ∈ historyRows data, ∃ i, Match P a i
  complete : ∀ i, ∃ a ∈ historyRows data, Match P a i

lemma Records.coverage {P : Schedules b hw} {data : Layout} (h : Records P data) :
    Coverage P data := ⟨h.sound,h.complete⟩

end

lemma same_block (hc : Metric c) {R : Bands.Region d} {a b : Block}
    (ha : a ∈ regions (input c,s)) (hb : b ∈ regions (input c,s))
    (ha' : Describes a R) (hb' : Describes b R) : a = b := by
  have haux (z : Block) (hz : z ∈ regions (input c,s)) : Valid n z.2.1 ∧
      z.2.2 = children (Cells.partition (input c,z.1)) z.2.1 := by
    obtain ⟨t,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hz
    exact ⟨valid_partition hc _ A (List.mem_filter.mp hA).1,rfl⟩
  obtain ⟨va,ea⟩ := haux a ha
  obtain ⟨vb,eb⟩ := haux b hb
  have hp : a.1 = b.1 := Rat.cast_injective (ha'.price.trans hb'.price.symm)
  have he := decode_inj va vb (ha'.parent.trans hb'.parent.symm)
  exact Prod.ext hp (Prod.ext he (by rw [ea,eb,hp,he]))

theorem all_records (hc : Metric c)
    (h : HasSchedules (schedules (input c,xs) s) d hx) :
    ∃ P : Schedules d (Near.feasible_gap hx), Records P (schedules (input c,xs) s) := by
  classical
  obtain ⟨P,hP⟩ := h.2
  refine ⟨P,fun R => (hP R).1,?_,?_⟩
  · intro a ha
    obtain ⟨row,hr,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨R,hrow,_⟩ := h.1 row hr
    obtain ⟨row',hr',hrow',_,he⟩ := (hP R).2
    have eq : row = row' := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
      obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hr'
      exact congrArg _ (same_block hc hb hb' hrow hrow')
    subst row'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have hm : interpret n r.1 r.2 ∈ (P.localPlan R).steps := by
      rw [← he,recordSet,List.mem_toFinset]
      exact List.mem_map.mpr ⟨_,hr,rfl⟩
    let z : P.Site := ⟨R,_,hm⟩
    refine ⟨P.enum.symm z,?_⟩
    unfold Match Schedules.site Schedules.step
    rw [P.enum.apply_symm_apply z]
    exact ⟨hrow.price,rfl⟩
  · intro i
    obtain ⟨row,hr,hrow,_,he⟩ := (hP (P.site i)).2
    have hm := P.in_plan i
    rw [← he,recordSet,List.mem_toFinset] at hm
    obtain ⟨r,hr',h⟩ := List.mem_map.mp hm
    exact ⟨_,List.mem_flatMap.mpr ⟨_,hr,List.mem_map.mpr ⟨_,hr',rfl⟩⟩,hrow.price,h⟩

end Reservations.ShiftMachine
