import CloudDeletion
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Base rows for the second comparison

For each owner include its mark, together with the projected rows at its
own height that have this coordinate as their leading entry.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false

def basePart (p : Book) (d : Bits) (o : Owner) : Rows :=
  markWord p.1.1 o :: (projected p d o).filter fun a => matchLead p.1.1 a o

def base (p : Book) : Rows := p.2.1.2.flatMap (basePart p (deletions p))

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
variable (h : Reads p D e B edge w r row own) (hb : ∀ i,D.Below D.n (D.raw i))
include h hb

theorem base_mem (u : Bits) :
    u ∈ base p ↔ ∃ a ∈ D.BaseRows (removed own (deletions p)), u = queryAt D D.n a := by
  simp only [base,List.mem_flatMap,h.owner_mem,basePart,List.mem_cons,List.mem_filter]
  constructor
  · rintro ⟨o,⟨j,rfl⟩,he | ⟨hm,lead⟩⟩
    · exact ⟨_,.inl ⟨j,rfl⟩,he.trans (h.markWord_eq hb j)⟩
    obtain ⟨a,hit,low,rfl⟩ := (h.projected_mem hb _ _ _).mp hm
    exact ⟨_,.inr ⟨j,(h.matchLead_eq hb low j).mp lead,hit⟩,rfl⟩
  rintro ⟨a,ha,rfl⟩
  rcases ha with ⟨j,rfl⟩ | ⟨j,top,hit⟩
  · exact ⟨_,⟨j,rfl⟩,.inl (h.markWord_eq hb j).symm⟩
  have low : D.Below D.n a := fun i hi => top.1 i ((D.bound j).trans_le hi)
  exact ⟨_,⟨j,rfl⟩,.inr ⟨(h.projected_mem hb _ _ _).mpr ⟨_,hit,low,rfl⟩,
    (h.matchLead_eq hb low j).mpr top⟩⟩

theorem base_realizes [Fintype A] :
    Words D (D.BaseRows (removed own (deletions p))).toFinset (base p) := by
  constructor
  · intro a ha
    rcases Set.mem_toFinset.mp ha with ⟨j,rfl⟩ | ⟨j,top,_⟩
    · exact D.mark_below j
    exact fun i hi => top.1 i ((D.bound j).trans_le hi)
  intro u
  simp only [Set.mem_toFinset,h.base_mem hb]

omit hb in
theorem base_words [Fintype A] (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i)) :
    ∃ d, D.Follows d ∧ Words D (D.BaseRows d).toFinset (base p) :=
  ⟨_,h.deletions_follows hc hb,h.base_realizes hb⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.base_words
