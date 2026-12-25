import CloudJointProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Canonical stage tables

Each stage is reduced to the lexicographically ordered list of its
directed incidences before eliminating duplicate stages. Hence repeated
tickets and identical consecutive prerequisites do not affect ranks. -/
namespace Reservations.Paper.Cable
open Flex TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1150000
set_option maxRecDepth 7800

variable {n : ℕ} {F G : Labels n} {L M : Rows} {C : Finset (Labels n)}
  {S : Stages}

theorem Records.append (left : Records F L) (right : Records G M) :
    Records (F ∪ G) (L ++ M) := by
  intro u v
  rw [List.mem_append,Finset.mem_union,left u v,right u v]

def writeRows (A : Labels n) : Rows :=
  (indices n).filter fun t =>
    if hu : t.1 < n then
      if hv : t.2 < n then decide (s((⟨t.1,hu⟩ : Fin n),(⟨t.2,hv⟩ : Fin n)) ∈ A)
      else false
    else false

theorem write_spec (F : Labels n) : Records F (writeRows F) := by
  intro u v
  have mem : (u.val,v.val) ∈ indices n := List.mem_flatMap.mpr
    ⟨u.val,List.mem_range.mpr u.isLt,List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩⟩
  simp [writeRows,mem]

theorem write_inj : Function.Injective (writeRows (n:=n)) := by
  intro A B eq
  ext e
  induction e using Sym2.inductionOn with
  | _ u v => rw [←write_spec A u v,←write_spec B u v,eq]

theorem canonical_spec (rep : Records F L) : canonical n L = writeRows F := by
  unfold canonical writeRows
  apply List.filter_congr
  intro p hp
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have lt := List.mem_range.mp hi
  have lt' := List.mem_range.mp hj
  have he := rep ⟨i,lt⟩ ⟨j,lt'⟩
  simp only at he
  simp [lt,lt',he]

theorem codes_exist (S : Stages) (good : ∀ r ∈ S, ∃ F ∈ C, r = writeRows F) :
    ∃ L : List (Labels n), S = L.map writeRows := by
  induction S with
  | nil => exact ⟨[],rfl⟩
  | cons r S ih =>
    obtain ⟨F,_,rfl⟩ := good r (List.mem_cons_self ..)
    obtain ⟨L,eq⟩ := ih (fun l hl => good l (List.mem_cons_of_mem _ hl))
    exact ⟨F :: L, by simp [eq]⟩

theorem canonical_stages (good : ∀ r ∈ S, ∃ F ∈ C, Records F r)
    (all : ∀ F ∈ C, ∃ r ∈ S, Records F r) :
    ∃ L : List (Labels n), L.Nodup ∧ L.toFinset = C ∧
      distinct (S.map (canonical n)) = L.map writeRows := by
  let R := distinct (S.map (canonical n))
  have good' : ∀ r ∈ R, ∃ F ∈ C, r = writeRows F := by
    intro r hr
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (mem_distinct.mp hr)
    obtain ⟨F,hF,rep⟩ := good l hl
    exact ⟨F,hF,canonical_spec rep⟩
  obtain ⟨L,eq⟩ := codes_exist R good'
  have no : (L.map writeRows).Nodup := eq ▸ distinct_nodup _
  refine ⟨L,no.of_map _,?_,eq⟩
  ext A
  rw [List.mem_toFinset]
  constructor
  · intro h
    have hmem : writeRows A ∈ R := by rw [eq];exact List.mem_map.mpr ⟨A,h,rfl⟩
    obtain ⟨B,hB,e⟩ := good' _ hmem
    exact write_inj e ▸ hB
  intro h
  obtain ⟨l,hl,rep⟩ := all A h
  have hmem : writeRows A ∈ R :=
    mem_distinct.mpr (List.mem_map.mpr ⟨l,hl,canonical_spec rep⟩)
  rw [eq] at hmem
  obtain ⟨B,hB,e⟩ := List.mem_map.mp hmem
  exact write_inj e ▸ hB

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.canonical_stages
