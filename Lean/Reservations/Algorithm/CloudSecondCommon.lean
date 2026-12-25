import CloudSecondWords
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The three common exclusion cases in increasing order: two simultaneous
collapses at the mark top, agreement at an unrepresented mark, and either
summand of a unique representation. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

set_option linter.unusedSectionVars false
abbrev Clauses := List Rows
def topClauses (n : ℕ) (j : Owner) (no : Bool) (i : Owner) : Clauses :=
  let z := fun d => xorBits n (markWord n j) (slotWord i d)
  if matchLead n (markWord n j) i then
    [markWord n i,z true] :: (if no then [[z true],[z false]] else [])
  else []

def singleClauses (p : Book) (j : Owner) (b : Bool) : Clauses :=
  let u := occurrence p j b
  if u.1 && !hasDouble p j then
    [[slotWord u.2.1 b],[slotWord u.2.2.1 u.2.2.2]]
  else []

def commonClauses (p : Book) (j : Owner) : Clauses :=
  (p.2.1.2.flatMap (topClauses p.1.1 j (!hasPair p j))) ++
    [true,false].flatMap (singleClauses p j)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {j : J}
namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i)) (hh : D.Distinct)
include h hc hb

theorem topClauses_exact (j i : J) (U : Rows) :
    U ∈ topClauses p.1.1 (own j) (!hasPair p (own j)) (own i) ↔
    D.Top (D.ht i) (D.mark j) ∧
      (U = [queryAt D D.n (D.mark i),queryAt D D.n (D.mark j + D.value i true)] ∨
        ¬D.Represented (D.mark j) ∧
          ∃ d, U = [queryAt D D.n (D.mark j + D.value i d)]) := by
  have eq (d : Bool) : xorBits p.1.1 (markWord p.1.1 (own j)) (slotWord (own i) d) =
      queryAt D D.n (D.mark j + D.value i d) := by
    rw [h.markWord_eq hb,h.slotWord_eq,h.width,query_sum (D.mark_below _) (below_value hb _ _)]
  simp only [topClauses,eq]
  simp only [Bool.not_eq_true',← Bool.not_eq_true,h.hasPair_iff hc hb,
    h.markWord_eq hb,h.matchLead_eq hb (D.mark_below _)]
  by_cases ht : D.Top (D.ht i) (D.mark j)
  · by_cases hr : D.Represented (D.mark j)
    · simp [ht,hr]
    simp [ht,hr,Bool.exists_bool,or_comm]
  simp [ht]

include hh

theorem singleClauses_exact (j : J) (U : Rows) :
    U ∈ [true,false].flatMap (singleClauses p (own j)) ↔
      ∃ z : D.SinglePair j,
        U = [queryAt D D.n (D.value z.i z.b)] ∨ U = [queryAt D D.n (D.value z.k z.c)] := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨d,_,hm⟩
    unfold singleClauses at hm
    dsimp only at hm
    split at hm
    · next ok =>
        have hit := (Bool.and_eq_true _ _).mp ok
        obtain ⟨i,k,b,lt,he⟩ := (h.occurrence_hit hc hb _ _).mp hit.1
        have hn : ¬ D.Double j := by
          rw [← h.hasDouble_iff hc hb, Bool.not_eq_true]
          exact (Bool.not_eq_true' _).mp hit.2
        let z : D.SinglePair j := ⟨k,i,b,d,lt,D.lower_top (D.repr_top _ _ lt he) (D.mark_lower j),
          he.trans (add_comm _ _),hn⟩
        simp only [h.occurrence_eq hc hb hh lt he,h.slotWord_eq,List.mem_cons,
          List.not_mem_nil,or_false] at hm
        exact ⟨z,hm.symm⟩
    exact (List.not_mem_nil hm).elim
  rintro ⟨z,hz⟩
  refine ⟨z.c,by cases z.c <;> simp,?_⟩
  have e := h.occurrence_eq hc hb hh z.earlier (z.pair.trans (add_comm _ _))
  simp only [singleClauses,e,h.slotWord_eq,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    h.hasDouble_iff hc hb,z.single,not_false_eq_true,and_self,ite_true,List.mem_cons,
    List.not_mem_nil,or_false]
  exact hz.symm

theorem commonClauses_exact (j : J) (U : Rows) :
    U ∈ commonClauses p (own j) ↔
    (∃ i, D.Top (D.ht i) (D.mark j) ∧
      (U = [queryAt D D.n (D.mark i),queryAt D D.n (D.mark j + D.value i true)] ∨
        ¬D.Represented (D.mark j) ∧
          ∃ d, U = [queryAt D D.n (D.mark j + D.value i d)])) ∨
    ∃ z : D.SinglePair j, U = [queryAt D D.n (D.value z.i z.b)] ∨
        U = [queryAt D D.n (D.value z.k z.c)] := by
  rw [commonClauses,List.mem_append,h.singleClauses_exact hc hb hh,List.mem_flatMap]
  apply or_congr_left
  constructor
  · rintro ⟨o,ho,hu⟩
    obtain ⟨i,rfl⟩ := (h.owner_mem o).mp ho
    exact ⟨i,(h.topClauses_exact hc hb _ _ _).mp hu⟩
  rintro ⟨i,ht⟩
  exact ⟨_,(h.owner_mem _).mpr ⟨i,rfl⟩,(h.topClauses_exact hc hb _ _ _).mpr ht⟩

theorem commonClauses_complete {H : Finset A} (hm : H ∈ D.commonTests j) :
    ∃ U ∈ commonClauses p (own j), Words D H U := by
  rcases D.mem_common.mp hm with ⟨i,ht,rfl⟩ | ⟨hu,i,b,ht,rfl⟩ | ⟨z,rfl|rfl⟩
  · exact ⟨_,(h.commonClauses_exact hc hb hh _ _).mpr (.inl ⟨i,ht,.inl rfl⟩),
      Words.duo (D.mark_below _) (below_sum (D.mark_below _) (below_value hb _ _))⟩
  · exact ⟨_,(h.commonClauses_exact hc hb hh _ _).mpr (.inl ⟨i,ht,.inr ⟨hu,b,rfl⟩⟩),
      Words.singleton (below_sum (D.mark_below _) (below_value hb _ _))⟩
  · exact ⟨_,(h.commonClauses_exact hc hb hh _ _).mpr (.inr ⟨z,.inl rfl⟩),
      Words.singleton (below_value hb _ _)⟩
  exact ⟨_,(h.commonClauses_exact hc hb hh _ _).mpr (.inr ⟨z,.inr rfl⟩),
    Words.singleton (below_value hb _ _)⟩

theorem commonClauses_sound {U : Rows} (hm : U ∈ commonClauses p (own j)) :
    ∃ H ∈ D.commonTests j, Words D H U := by
  rcases (h.commonClauses_exact hc hb hh _ _).mp hm with
    ⟨i,ht,rfl|⟨hu,b,rfl⟩⟩ | ⟨z,rfl|rfl⟩
  · exact ⟨_,D.mem_common.mpr (.inl ⟨i,ht,rfl⟩),
      Words.duo (D.mark_below _) (below_sum (D.mark_below _) (below_value hb _ _))⟩
  · exact ⟨_,D.mem_common.mpr (.inr (.inl ⟨hu,i,b,ht,rfl⟩)),
      Words.singleton (below_sum (D.mark_below _) (below_value hb _ _))⟩
  · exact ⟨_,D.mem_common.mpr (.inr (.inr ⟨z,.inl rfl⟩)),Words.singleton (below_value hb _ _)⟩
  exact ⟨_,D.mem_common.mpr (.inr (.inr ⟨z,.inr rfl⟩)),Words.singleton (below_value hb _ _)⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.commonClauses_sound
