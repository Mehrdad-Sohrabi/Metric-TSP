import CloudExtrasTime
import CloudDeletionBaseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Active rows, with a deterministic descending deletion schedule -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open Turing Turing.MultiTapeTM Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 9750

def activeRows (p : Book) : Rows := base p ++ supplementRows p

theorem activeRows_poly : ComputableInPolyTime activeRows bookEnc nodesCode :=
  (ComputableInPolyTime.listAppend nodeCode).comp (base_poly.prod supplementRows_poly)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] [Fintype A] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h hc hb

theorem activeRows_words :
    ∃ d, D.Follows d ∧ Words D (D.ActiveRows d).toFinset (activeRows p) := by
  obtain ⟨d,hd,hbase⟩ := h.base_words hc hb
  have hsupp := h.extras_words hc hb
  refine ⟨d,hd,?_,?_⟩
  · intro a ha
    rcases Set.mem_toFinset.mp ha with hit | hit
    · exact hbase.1 _ (Set.mem_toFinset.mpr hit)
    exact hsupp.1 _ (Set.mem_toFinset.mpr hit)
  intro u
  rw [activeRows,List.mem_append,hbase.2,hsupp.2]
  constructor
  · rintro (⟨a,hit,he⟩|⟨a,hit,he⟩)
    · exact ⟨a,Set.mem_toFinset.mpr (Or.inl (Set.mem_toFinset.mp hit)),he⟩
    exact ⟨a,Set.mem_toFinset.mpr (Or.inr (Set.mem_toFinset.mp hit)),he⟩
  rintro ⟨a,ha,he⟩
  rcases Set.mem_toFinset.mp ha with hit | hit
  · exact .inl ⟨a,Set.mem_toFinset.mpr hit,he⟩
  exact .inr ⟨a,Set.mem_toFinset.mpr hit,he⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.activeRows_words
#print axioms Reservations.Paper.Fair.Search.activeRows_poly
