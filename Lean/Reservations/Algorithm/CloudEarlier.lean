import CloudSecondWords
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The full list of lower slots and the list tested for a particular
opposite designation. Both lists are computed from the book. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


def lowerEntry (n : ℕ) (j k : Owner) :=
  (List.range n).any (atLayer false n (j,k,true))

def earlier (p : Book) (j : Owner) : Rows :=
  (p.2.1.2.filter (lowerEntry p.1.1 j)).flatMap fun k => [slotWord k true,slotWord k false]

def oppositeMember (n : ℕ) (L : Rows) (a d : Bits) := L.contains (xorBits n a d)

def opposites (p : Book) (L : Rows) (j : Owner) (b : Bool) :=
  (Search.earlier p j).filter (oppositeMember p.1.1 L (slotWord j (!b)))

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {H : Finset A} {L : Rows}

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i)) (hL : Words D H L)
include h hb

theorem lowerEntry_iff (j k : J) :
    lowerEntry p.1.1 (own j) (own k) = true ↔ D.ht k < D.ht j := by
  rw [lowerEntry,h.layer_eq hb]
  simp

theorem earlier_iff (j : J) (a : Bits) :
    a ∈ Search.earlier p (own j) ↔
      ∃ k, D.ht k < D.ht j ∧ ∃ b, a = queryAt D D.n (D.value k b) := by
  simp only [Search.earlier,List.mem_flatMap,List.mem_filter,h.owner_mem,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,⟨⟨k,rfl⟩,hlt⟩,ha⟩
    refine ⟨k,(h.lowerEntry_iff hb j k).mp hlt,?_⟩
    rcases ha with ha|ha
    · exact ⟨true,ha.trans (h.slotWord_eq k true)⟩
    exact ⟨false,ha.trans (h.slotWord_eq k false)⟩
  rintro ⟨k,hlt,b,rfl⟩
  refine ⟨_,⟨⟨k,rfl⟩,(h.lowerEntry_iff hb j k).mpr hlt⟩,?_⟩
  cases b
  · exact .inr (h.slotWord_eq k false).symm
  exact .inl (h.slotWord_eq k true).symm

theorem earlier_words [Fintype A] (j : J) :
    Words D ({a | ∃ k c, D.ht k < D.ht j ∧ a = D.value k c} : Set A).toFinset
      (Search.earlier p (own j)) := by
  constructor
  · intro a ha
    obtain ⟨k,c,_,rfl⟩ := Set.mem_toFinset.mp ha
    exact D.value_below k c
  intro u
  simp only [h.earlier_iff hb,Set.mem_toFinset,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k,hk,c,rfl⟩
    exact ⟨_,⟨k,c,hk,rfl⟩,rfl⟩
  rintro ⟨_,⟨k,c,hk,rfl⟩,rfl⟩
  exact ⟨k,hk,c,rfl⟩

include hc hL
theorem oppositeMember_iff (j : J) (b : Bool) {a : A} (ha : D.Below D.n a) :
    oppositeMember p.1.1 L (slotWord (own j) (!b)) (queryAt D D.n a) = true ↔
      D.value j (!b) + a ∈ H := by
  have hv := D.value_below j (!b)
  rw [oppositeMember,h.slotWord_eq,h.width,query_sum hv ha,List.contains_iff_mem,
    hL.mem hc (below_sum hv ha)]

theorem opposites_iff (j : J) (b : Bool) (a : Bits) :
    a ∈ opposites p L (own j) b ↔
      ∃ v ∈ D.opposite (↑H) j b, a = queryAt D D.n v := by
  rw [opposites,List.mem_filter,h.earlier_iff hb]
  constructor
  · rintro ⟨⟨k,hk,c,rfl⟩,he⟩
    exact ⟨_,⟨⟨k,c,hk,rfl⟩,(h.oppositeMember_iff hc hb hL j b (D.value_below k c)).mp he⟩,rfl⟩
  rintro ⟨_,⟨⟨k,c,hk,rfl⟩,he⟩,rfl⟩
  exact ⟨⟨k,hk,c,rfl⟩,(h.oppositeMember_iff hc hb hL j b (D.value_below k c)).mpr he⟩

theorem opposites_words [Fintype A] (j : J) (b : Bool) :
    Words D (D.opposite (↑H) j b).toFinset (opposites p L (own j) b) := by
  constructor
  · intro a ha
    obtain ⟨⟨k,c,_,rfl⟩,_⟩ := Set.mem_toFinset.mp ha
    exact D.value_below k c
  intro u
  simp only [Set.mem_toFinset,h.opposites_iff hc hb hL j b]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.opposites_words
