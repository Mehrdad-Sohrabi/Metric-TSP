import CloudThirdCodeBias
import Reservations.ManuscriptScan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Detect every ordered two-slot representation, and recover the orientation
of a double from the prescribed order of its two lower indices. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

set_option linter.unusedSectionVars false

def occurs (n : ℕ) (j : Owner) (d : Bool) (a : AdviceRow) :=
  (List.range n).any (atLayer false n a) &&
  markWord n j == xorBits n (slotWord a.1 d) (slotWord a.2.1 a.2.2)

def occurrence (p : Book) (j : Owner) (d : Bool) : AdviceCode :=
  firstCode ((advicePairs p).filter (occurs p.1.1 j d))

def hasPair (p : Book) (j : Owner) :=
  (occurrence p j true).1 || (occurrence p j false).1

def hasDouble (p : Book) (j : Owner) :=
  (occurrence p j true).1 && (occurrence p j false).1

def higherLeft (p : Book) (j : Owner) : Bool :=
  let a := (occurrence p j true).2
  let b := (occurrence p j false).2
  (List.range p.1.1).any (atLayer false p.1.1 (a.2.1,b.2.1,true))

def firstSide (p : Book) (j : Owner) :=
  higherLeft p j == hasDouble p (occurrence p j true).2.1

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

theorem occurs_eq (j i k : J) (d b : Bool) :
    occurs p.1.1 (own j) d (own i,own k,b) = true ↔
    D.ht k < D.ht i ∧ D.mark j = D.value i d + D.value k b := by
  rw [occurs,Bool.and_eq_true,h.layer_eq hb,beq_iff_eq,h.markWord_eq hb,h.slotWord_eq,
    h.slotWord_eq,h.width,query_sum (below_value hb i d) (below_value hb k b),
    query_eq_iff hc (D.mark_below j) (below_sum (below_value hb i d) (below_value hb k b))]
  simp

theorem occurrence_mem (j : J) (d : Bool) (a : AdviceRow) :
    a ∈ (advicePairs p).filter (occurs p.1.1 (own j) d) ↔
      ∃ i k b, D.ht k < D.ht i ∧ D.mark j = D.value i d + D.value k b ∧
        a = (own i,own k,b) := by
  rw [List.mem_filter,h.pair_mem]
  constructor
  · rintro ⟨⟨i,k,b,rfl⟩,ha⟩
    exact ⟨i,k,b,((h.occurs_eq hc hb _ _ _ _ _).mp ha).1,
      ((h.occurs_eq hc hb _ _ _ _ _).mp ha).2,rfl⟩
  rintro ⟨i,k,b,hk,ha,rfl⟩
  exact ⟨⟨i,k,b,rfl⟩,(h.occurs_eq hc hb _ _ _ _ _).mpr ⟨hk,ha⟩⟩

theorem occurrence_hit (j : J) (d : Bool) :
    (occurrence p (own j) d).1 = true ↔
      ∃ i k b, D.ht k < D.ht i ∧ D.mark j = D.value i d + D.value k b := by
  simp only [occurrence,firstCode,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro ne
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨i,k,b,hk,he,_⟩ := (h.occurrence_mem hc hb _ _ _).mp ha
    exact ⟨i,k,b,hk,he⟩
  rintro ⟨i,k,b,hk,he⟩ e
  have hm := (h.occurrence_mem hc hb j d _).mpr ⟨i,k,b,hk,he,rfl⟩
  rw [e] at hm
  exact List.not_mem_nil hm

theorem hasPair_iff (j : J) : hasPair p (own j) = true ↔ D.Represented (D.mark j) := by
  rw [hasPair,Bool.or_eq_true,h.occurrence_hit hc hb,h.occurrence_hit hc hb]
  constructor
  · rintro (⟨i,k,b,lt,he⟩|⟨i,k,b,lt,he⟩)
    · exact ⟨i,k,true,b,lt,he⟩
    exact ⟨i,k,false,b,lt,he⟩
  rintro ⟨i,k,d,b,lt,he⟩
  cases d
  · exact .inr ⟨i,k,b,lt,he⟩
  exact .inl ⟨i,k,b,lt,he⟩

theorem hasDouble_iff (j : J) : hasDouble p (own j) = true ↔ D.Double j := by
  rw [hasDouble,Bool.and_eq_true,h.occurrence_hit hc hb,h.occurrence_hit hc hb]
  constructor
  · rintro ⟨⟨i,k,b,lt,he⟩,⟨i',l,c,lt',he'⟩⟩
    obtain rfl := D.inj (D.unique_top (D.repr_top _ _ lt he) (D.repr_top _ _ lt' he'))
    exact ⟨i,k,l,true,b,c,lt,lt',he,he'⟩
  rintro ⟨i,k,l,d,b,c,lt,lt',he,he'⟩
  cases d
  · exact ⟨⟨i,l,c,lt',he'⟩,⟨i,k,b,lt,he⟩⟩
  exact ⟨⟨i,k,b,lt,he⟩,⟨i,l,c,lt',he'⟩⟩

include hh

theorem occurrence_eq {i k : J} {d b : Bool} (lt : D.ht k < D.ht i)
    (he : D.mark j = D.value i d + D.value k b) :
    occurrence p (own j) d = (true,own i,own k,b) := by
  let L := (advicePairs p).filter (occurs p.1.1 (own j) d)
  have mem : (own i,own k,b) ∈ L := (h.occurrence_mem hc hb j d _).mpr ⟨i,k,b,lt,he,rfl⟩
  change firstCode L = _
  cases hz : L with
  | nil => rw [hz] at mem; exact (List.not_mem_nil mem).elim
  | cons a R =>
    have ha : a ∈ L := by rw [hz]; exact List.mem_cons_self
    obtain ⟨i',k',b',lt',he',rfl⟩ := (h.occurrence_mem hc hb j d a).mp ha
    obtain rfl := D.inj (D.unique_top (D.repr_top _ _ lt he) (D.repr_top _ _ lt' he'))
    obtain ⟨rfl,rfl⟩ := D.slot_unique hh (add_left_cancel (he.symm.trans he'))
    rfl

theorem firstSide_eq (h₂ : D.Doubled j) : firstSide p (own j) = h₂.d := by
  have a := h.occurrence_eq hc hb hh h₂.lt h₂.left
  have b := h.occurrence_eq hc hb hh h₂.lt' h₂.right
  have ord := h₂.order
  cases hd : h₂.d <;> rw [hd] at a b <;> simp only [Bool.not_true,Bool.not_false] at b
  · rw [firstSide,higherLeft,b,a]
    dsimp only
    apply Bool.eq_false_iff.mpr
    intro hEq
    have lt := h.layer_eq hb false h₂.l h₂.k true
    have de := h.hasDouble_iff hc hb h₂.i
    simp only [true_or,and_true] at lt
    rw [beq_iff_eq,Bool.eq_iff_iff,lt,de] at hEq
    split at ord <;> grind
  rw [firstSide,higherLeft,a,b]
  dsimp only
  rw [beq_iff_eq,Bool.eq_iff_iff,h.layer_eq hb,h.hasDouble_iff hc hb]
  split at ord <;> grind

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.firstSide_eq

