import Reservations.PaperSingleCounts
import Reservations.PanelLayout

/-!
# Common exclusions in the increasing pass of §13

Construct R from the mark and its representations. The pass already tests
whether the mark lies in the current span. Here we construct the remaining
exclusions, which do not depend on the designation or the witness coins.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

/-- The three possible reasons for a common exclusion, apart from the
mark itself lying in the span. -/
def CommonTest (j : J) (S : Finset A) : Prop :=
  (∃ m, D.Top (D.ht m) (D.mark j) ∧ S = {D.mark m, D.mark j + D.value m true}) ∨
  (¬D.Represented (D.mark j) ∧
    ∃ m e, D.Top (D.ht m) (D.mark j) ∧ S = {D.mark j + D.value m e}) ∨
  ∃ q : D.SinglePair j, S = {D.value q.i q.b} ∨ S = {D.value q.k q.c}

def commonTests (j : J) : Finset (Finset A) :=
  ((univ : Finset (J × Bool)).biUnion fun r =>
    ({ {D.mark r.1, D.mark j + D.value r.1 true},
       {D.mark j + D.value r.1 r.2}, {D.value r.1 r.2} } : Finset (Finset A))).filter
    (D.CommonTest j)

theorem mem_common {j : J} {S : Finset A} : S ∈ D.commonTests j ↔ D.CommonTest j S := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_biUnion.mpr ?_,h⟩⟩
  rcases h with ⟨m,_,rfl⟩ | ⟨_,m,e,_,rfl⟩ | ⟨q,rfl|rfl⟩
  · exact ⟨(m,true),mem_univ _,mem_insert_self ..⟩
  · exact ⟨(m,e),mem_univ _,mem_insert_of_mem (mem_insert_self ..)⟩
  · exact ⟨(q.i,q.b),mem_univ _,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  · exact ⟨(q.k,q.c),mem_univ _,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩

theorem common_sound (j : J) (S : Finset A) (h : S ∈ D.commonTests j) :
    ∃ a, D.mark j + D.raw a ∈ S := by
  rcases D.mem_common.mp h with ⟨m,_,rfl⟩ | ⟨_,m,e,_,rfl⟩ | ⟨q,rfl|rfl⟩
  · exact ⟨D.slot m true,mem_insert_of_mem (mem_singleton_self _)⟩
  · exact ⟨D.slot m e,mem_singleton_self _⟩
  · refine ⟨D.slot q.k q.c,mem_singleton.mpr ?_⟩
    change D.mark j + D.value q.k q.c = _
    rw [q.pair,add_assoc,double_zero,add_zero]
  · refine ⟨D.slot q.i q.b,mem_singleton.mpr ?_⟩
    change D.mark j + D.value q.i q.b = _
    rw [q.pair,add_comm (D.value q.i q.b),add_assoc,double_zero,add_zero]

theorem common_single (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    {S : Finset A} (h : S ∈ D.commonTests j) :
    D.value q.k q.c ∈ S ∨ D.value q.i q.b ∈ S ∨
      (D.mark q.k ∈ S ∧ D.mark j + D.value q.k true ∈ S) := by
  have pair := q.pair.trans (add_comm _ _)
  rcases D.mem_common.mp h with ⟨m,top,rfl⟩|⟨hu,_⟩|⟨p,hp⟩
  · obtain rfl := D.inj (D.unique_top top (D.repr_top _ _ q.earlier pair))
    exact .inr (.inr ⟨mem_insert_self ..,mem_insert_of_mem (mem_singleton_self _)⟩)
  · exact (hu ⟨_,_,_,_,q.earlier,pair⟩).elim
  · obtain ⟨hk,hc,hi,hb⟩ := D.one_unique hh q.single q.earlier p.earlier pair
      (p.pair.trans (add_comm _ _))
    rw [← hk,← hc,← hi,← hb] at hp
    rcases hp with rfl|rfl
    · exact .inr (.inl (mem_singleton_self _))
    · exact .inl (mem_singleton_self _)

theorem common_empty {j : J} (hu : ¬D.Represented (D.mark j))
    {S : Finset A} (h : S ∈ D.commonTests j) :
    ∃ m e, D.Top (D.ht m) (D.mark j) ∧ D.mark j + D.value m e ∈ S := by
  rcases D.mem_common.mp h with ⟨m,top,rfl⟩|⟨_,m,e,top,rfl⟩|⟨q,_⟩
  · exact ⟨m,true,top,mem_insert_of_mem (mem_singleton_self _)⟩
  · exact ⟨m,e,top,mem_singleton_self _⟩
  · exact (hu ⟨_,_,_,_,q.earlier,q.pair.trans (add_comm _ _)⟩).elim

theorem common_double {j : J} (hd : D.Double j) {m : J}
    (hm : D.Top (D.ht m) (D.mark j)) {S : Finset A} (h : S ∈ D.commonTests j) :
    S = {D.mark m,D.mark j + D.value m true} := by
  rcases D.mem_common.mp h with ⟨k,top,rfl⟩|⟨hu,_⟩|⟨q,_⟩
  · rw [D.inj (D.unique_top top hm)]
  · obtain ⟨i,k,_,b,d,_,lt,_,eq,_⟩ := hd
    exact (hu ⟨i,k,b,d,lt,eq⟩).elim
  · exact (q.single hd).elim

end Reservations.Selection.System
