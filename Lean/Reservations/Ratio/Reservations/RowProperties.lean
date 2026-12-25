import Reservations.Transversals

/-!
# Ordinary tops and slot representations in the physical system

Only the two slots can have their owner's top coordinate, and there
are at most two ordinary occurrences with any one top. Representations
using slots of distinct owners are outside the ordinary rows.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 600000

namespace Order
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : Order B s idx)

theorem top_left (i : I) :
    o.system.Top (idx (B.partner i)) (o.system.raw (.inl (some i))) := by
  constructor
  · intro k hk
    change testAt idx k (primaryRow _ _ i) = 0
    by_cases h : ∃ j, idx j = k
    · obtain ⟨j,rfl⟩ := h
      rw [at_index o.inj]
      exact o.later i j hk
    · simp [testAt,h]
  · exact (at_index o.inj _ _).trans (o.pair i)

theorem top_right (j : J) :
    o.system.Top (idx j) (o.system.raw (.inr j)) := by
  constructor
  · intro k hk
    change testAt idx k (raw s B.chord (.inr j)) = 0
    by_cases h : ∃ l, idx l = k
    · obtain ⟨l,rfl⟩ := h
      have ne : l ≠ j := by rintro rfl; omega
      rw [at_index o.inj]
      simp [raw,ne]
    · simp [testAt,h]
  · change testAt idx _ _ = 1
    rw [at_index o.inj]
    simp [system,raw]

end Order

namespace Physical
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {s : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis s idx)

theorem pivot_pair (span : Spans G Set.univ) (cut : A.Elementary s)
    {i : I} {a : Option I ⊕ A.Chord} (h : o.system.Top (idx (.inl i)) (o.system.raw a)) :
    a = .inl (some i) ∨ a = .inr (.inl i) := by
  rcases a with (_|k)|j
  · have he : testAt idx (idx (.inl i)) (raw s A.basis.chord (.inl none)) = 1 := h.2
    rw [at_index o.inj,A.root_group span cut] at he
    exact (zero_ne_one he).elim
  · have he : i = k := Sum.inl.inj (o.inj (o.system.unique_top h (o.top_left k)))
    exact .inl (by rw [he])
  · have he := o.inj (o.system.unique_top h (o.top_right j))
    exact .inr (by rw [he])

theorem marked_top (span : Spans G Set.univ) (cut : A.Elementary s)
    {j : Owners A.basis s} {a : Option I ⊕ A.Chord}
    (h : o.system.Top (o.system.ht j) (o.system.raw a)) :
    ∃ b, a = o.system.slot j b := by
  rcases A.pivot_pair o span cut (i := owner _ _ j) h with he|he
  · exact ⟨true,he⟩
  · exact ⟨false,he⟩

theorem at_most_two (span : Spans G Set.univ) (cut : A.Elementary s) (k : ℕ) :
    (univ.filter fun a => o.system.Top k (o.system.raw a)).card ≤ 2 := by
  by_cases h : ∃ i, idx (.inl i) = k
  · obtain ⟨i,rfl⟩ := h
    refine le_trans (card_le_card (t := {Sum.inl (some i),Sum.inr (.inl i)}) ?_) card_le_two
    intro a ha
    exact mem_insert.mpr ((A.pivot_pair o span cut (mem_filter.mp ha).2).imp_right
      mem_singleton.mpr)
  by_cases hj : ∃ j, idx j = k
  · obtain ⟨j,rfl⟩ := hj
    refine le_trans (card_le_card (t := {Sum.inl none,Sum.inr j}) ?_) card_le_two
    rintro ((_ | i)|l) ha
    · exact mem_insert_self _ _
    · exact False.elim (h ⟨i,o.system.unique_top (o.top_left i) (mem_filter.mp ha).2⟩)
    · have he := o.inj (o.system.unique_top (o.top_right l) (mem_filter.mp ha).2)
      simp [he]
  have empty : (univ.filter fun a => o.system.Top k (o.system.raw a)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    have hv : testAt idx k (o.system.raw a) = 1 := (mem_filter.mp ha).2.2
    simp [testAt,hj] at hv
  simp [empty]

end Physical
end Reservations.Cover.CycleTree

namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
    (ok : D.Distinct)

theorem value_nonzero (j : J) (b : Bool) : D.value j b ≠ 0 := by
  intro hz
  have hh := (D.top j b).2
  rw [hz,map_zero] at hh
  exact zero_ne_one hh

include ok

theorem slot_unique {j k : J} {b c : Bool} (h : D.value j b = D.value k c) :
    j = k ∧ b = c := by
  have hj := D.inj (D.unique_top (D.top j b) (h.symm ▸ D.top k c))
  subst k
  refine ⟨rfl,?_⟩
  by_contra ne
  have e : c = !b := by cases b <;> cases c <;> simp_all
  rw [e] at h
  exact ok.nz j (by rw [← D.partner j b,h,Parity.double_zero])

theorem represented_nonslot {a : A} (h : D.Represented a) : D.Nonslot a := by
  obtain ⟨j,k,b,c,hk,ha⟩ := h
  intro l d he
  have hj := D.inj (D.unique_top (D.repr_top b c hk ha) (he.symm ▸ D.top l d))
  subst l
  have eq : D.value j d + D.value j b = D.value k c := by
    rw [← he,ha,add_right_comm,Parity.double_zero,zero_add]
  by_cases hd : d = b
  · rw [hd,Parity.double_zero] at eq
    exact D.value_nonzero _ _ eq.symm
  have e : b = !d := by cases b <;> cases d <;> simp_all
  rw [e,D.partner] at eq
  exact ok.sep _ _ _ eq

variable [Fintype J]

def representations (a : A) : Finset (J × Bool × J × Bool) :=
  univ.filter fun t => D.ht t.2.2.1 < D.ht t.1 ∧
    a = D.value t.1 t.2.1 + D.value t.2.2.1 t.2.2.2

theorem few_representations (a : A) : (D.representations a).card ≤ 2 := by
  let u := fun t : J × Bool × J × Bool => t.2.1
  have inj : Set.InjOn u (D.representations a) := by
    rintro ⟨j,b,i,c⟩ h1 ⟨k,d,l,e⟩ h2 he
    change b = d at he
    subst d
    obtain ⟨hi,ha⟩ := (mem_filter.mp h1).2
    obtain ⟨hl,hb⟩ := (mem_filter.mp h2).2
    have eq : j = k := D.inj (D.unique_top (D.repr_top b c hi ha) (D.repr_top b e hl hb))
    subst k
    have h : D.value i c = D.value l e := add_left_cancel (ha.symm.trans hb)
    obtain ⟨rfl,rfl⟩ := D.slot_unique ok h
    rfl
  simpa only [card_univ,Fintype.card_bool] using
    card_le_card_of_injOn u (fun _ _ => mem_univ _) inj

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap
open scoped Classical
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {s : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis s idx)

theorem represented_external (span : Spans G Set.univ) (cut : A.Elementary s)
    (del : A.basis.Deletable) (a : Option I ⊕ A.Chord) :
    ¬ o.system.Represented (o.system.raw a) := by
  intro h
  have no := o.system.represented_nonslot (A.system_distinct o del cut) h
  obtain ⟨j,k,b,c,lt,hh⟩ := h
  obtain ⟨d,hd⟩ := A.marked_top o span cut (o.system.repr_top b c lt hh)
  exact no j d (congrArg _ hd)

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.represented_external
#print axioms Reservations.Selection.System.few_representations
