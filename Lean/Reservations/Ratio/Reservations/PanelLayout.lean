import Reservations.DonorGraph
import Reservations.Signed

/-!
# Owner types and orientation data for the donor panels

A pair is written with its higher slot first in the representation set.
In the single panel we put the earlier slot first. For a double the
unused lower slots form a representation of the parent's mark, and
their order is taken from the type of that parent.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def HasChild (j : J) (d : Bool) (u : A) := ∃ i, D.mark i = D.value j d + u

theorem child_switch (j : J) (d : Bool) {u v : A} (pair : D.mark j = u+v) :
    D.HasChild j d u ↔ D.HasChild j (!d) v := by
  have eq : D.value j d + u = D.value j (!d) + v := by
    have rhs : D.value j (!d) = D.value j d + D.mark j := by
      rw [← D.partner j d,← add_assoc,double_zero,zero_add]
    rw [rhs,pair,add_assoc,add_assoc,double_zero,add_zero]
  simp only [HasChild,eq]

def ChildUnique (j : J) (u : A) := ¬(D.HasChild j true u ∧ D.HasChild j false u)

def preferredChild (j : J) (u : A) : Bool := decide (D.HasChild j true u)

theorem preferred_child {j : J} {u : A} (uniq : D.ChildUnique j u)
    {d : Bool} (h : D.HasChild j d u) : D.preferredChild j u = d := by
  cases d
  · simp [preferredChild,show ¬ D.HasChild j true u from fun t => uniq ⟨t,h⟩]
  · simp [preferredChild,h]

def pairedChild (j : J) : Prop :=
  ∃ i k b c, D.ht k < D.ht i ∧ D.mark j = D.value i b + D.value k c ∧
    D.HasChild j true (D.value k c) ∧ D.HasChild j false (D.value k c)

def kind (j : J) : ℕ :=
  if D.Double j then 3 else if D.pairedChild j then 2
  else if D.Represented (D.mark j) then 1 else 0

theorem double_repr (j : J) (h : D.Double j) : D.Represented (D.mark j) := by
  obtain ⟨i,k,l,b,d,e,lt,_,ha,_⟩ := h
  exact ⟨i,k,b,d,lt,ha⟩

theorem paired_repr (j : J) (h : D.pairedChild j) : D.Represented (D.mark j) := by
  obtain ⟨i,k,b,c,lt,ha,_⟩ := h
  exact ⟨i,k,b,c,lt,ha⟩

theorem positive_kind (j : J) (h : D.Represented (D.mark j)) :
    D.kind j = 1 ∨ D.kind j = 2 ∨ D.kind j = 3 := by
  unfold kind
  split_ifs <;> simp_all

theorem parent_pair (hh : D.Distinct) {j i k l : J} {b d e : Bool}
    (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (h₁ : D.mark j = D.value i b + D.value k d)
    (h₂ : D.mark j = D.value i (!b) + D.value l e) :
    D.mark i = D.value k d + D.value l e ∧ k ≠ l ∧ D.ht i < D.ht j := by
  have eq : D.mark i = D.value k d + D.value l e := by
    have h : D.mark i + (D.value k d + D.value l e) = 0 := by
      rw [← D.partner i b,add_add_add_comm,← h₁,← h₂,double_zero]
    exact add_right_cancel (h.trans (double_zero _).symm)
  refine ⟨eq,?_,D.lower_top (D.repr_top _ _ hk h₁) (D.mark_lower j)⟩
  rintro rfl
  by_cases he : e = d
  · rw [he,double_zero] at eq
    exact hh.nz i eq
  have ed : e = !d := by cases d <;> cases e <;> simp_all
  rw [ed,D.partner] at eq
  exact hk.ne (congrArg D.ht (hh.inj eq).symm)

variable [Fintype J]

theorem double_many {j : J} (h : D.Double j) : 2 ≤ (D.representations (D.mark j)).card := by
  obtain ⟨i,k,l,b,d,e,hk,hl,h₁,h₂⟩ := h
  let u := (i,b,k,d)
  let v := (i,!b,l,e)
  have ne : u ≠ v := by simp [u,v]
  have hu : u ∈ D.representations (D.mark j) := by simp [representations,u,hk,h₁]
  have hv : v ∈ D.representations (D.mark j) := by simp [representations,v,hl,h₂]
  have sub : ({u,v} : Finset _) ⊆ D.representations (D.mark j) :=
    insert_subset hu (singleton_subset_iff.mpr hv)
  simpa [ne] using card_le_card sub

omit [Fintype J] in
theorem one_unique (hh : D.Distinct) {j i k i' k' : J} {b c b' c' : Bool} (one : ¬D.Double j)
    (lt : D.ht k < D.ht i) (lt' : D.ht k' < D.ht i')
    (h : D.mark j = D.value i b + D.value k c)
    (h' : D.mark j = D.value i' b' + D.value k' c') :
    i = i' ∧ b = b' ∧ k = k' ∧ c = c' := by
  obtain rfl := D.inj (D.unique_top (D.repr_top b c lt h) (D.repr_top b' c' lt' h'))
  by_cases hb : b = b'
  · subst b'
    have eq : D.value k c = D.value k' c' := add_left_cancel (h.symm.trans h')
    exact ⟨rfl,rfl,D.slot_unique hh eq⟩
  have he : b' = !b := by cases b <;> cases b' <;> simp_all
  subst b'
  exact (one ⟨i,k,k',b,c,c',lt,lt',h,h'⟩).elim

theorem single_count (hh : D.Distinct) {j : J} (one : ¬D.Double j)
    (hit : D.Represented (D.mark j)) : (D.representations (D.mark j)).card = 1 := by
  obtain ⟨i,k,b,c,lt,h⟩ := hit
  let u := (i,b,k,c)
  apply card_eq_one.mpr
  refine ⟨u,?_⟩
  apply Finset.ext
  rintro ⟨i',b',k',c'⟩
  simp only [representations,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨lt',h'⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := D.one_unique hh one lt lt' h h'
    rfl
  · intro he
    change (i',b',k',c') = (i,b,k,c) at he
    cases he
    exact ⟨lt,h⟩

def ChildRestriction : Prop :=
  ∀ j i k b c, D.ht k < D.ht i → D.mark j = D.value i b + D.value k c →
    D.Double j → D.ChildUnique j (D.value i b)

structure Doubled (j : J) where
  i : J
  k : J
  l : J
  d : Bool
  b : Bool
  c : Bool
  lt : D.ht k < D.ht i
  lt' : D.ht l < D.ht i
  top : D.ht i < D.ht j
  ne : k ≠ l
  parent : D.mark i = D.value k b + D.value l c
  left : D.mark j = D.value i d + D.value k b
  right : D.mark j = D.value i (!d) + D.value l c
  order : if D.Double i then D.ht l < D.ht k else D.ht k < D.ht l

omit [Fintype J] in
theorem doubled (hh : D.Distinct) {j : J} (h : D.Double j) : Nonempty (D.Doubled j) := by
  obtain ⟨i,k,l,d,b,c,lt,lt',hl,hr⟩ := h
  obtain ⟨hpar,ne,top⟩ := D.parent_pair hh lt lt' hl hr
  have hne : D.ht k ≠ D.ht l := fun e => ne (D.inj e)
  by_cases ho : if D.Double i then D.ht l < D.ht k else D.ht k < D.ht l
  · exact ⟨⟨i,k,l,d,b,c,lt,lt',top,ne,hpar,hl,hr,ho⟩⟩
  · refine ⟨⟨i,l,k,!d,c,b,lt',lt,top,ne.symm,hpar.trans (add_comm _ _),hr,
      by simpa using hl,?_⟩⟩
    split_ifs at ho ⊢ <;> omega

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity
open scoped Classical
variable {V I J : Type} [Fintype I] [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx)

omit [Fintype I] in
theorem child_restriction (law : o.ChildLaw) : o.system.ChildRestriction := by
  intro j i k b c lt he hd bad
  have hi := o.system.lower_top (o.system.repr_top b c lt he) (o.system.mark_lower j)
  have hb : o.Branching j true (o.system.value i b) (o.system.value k c) := by
    refine ⟨he,bad.1,?_,⟨i,b,hi,rfl⟩,⟨k,c,lt.trans hi,rfl⟩⟩
    exact (o.system.child_switch j false he).mp bad.2
  have a := (law _ _ _ _ hb).1
  have b' := o.system.double_many hd
  omega

end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Cover.CycleTree.Order.child_restriction
