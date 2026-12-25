import Reservations.CloudCycleTraversal
import Reservations.ChainLocal

/-! # Synchronous retention with a fixed list of possibly repeated cell rows

Rows may be repeated and city lists need not be canonical. Filtering is
performed on the original list every round, so the encoded state never
grows beyond that list. -/
namespace Reservations.Laminar
open Finset Classical
variable {n : ℕ} {α : Type*} {S : Finset (Finset (Fin n))}
  {R : RetRule n} {x : Vec n} {root : Fin n} {z : ℝ}
  {read : List α → Finset (Finset (Fin n))} {decode : α → Finset (Fin n)}

def ReadsCells (read : List α → Finset (Finset (Fin n))) (decode : α → Finset (Fin n)) :=
  ∀ K D, D ∈ read K ↔ D = univ ∨ (∃ v, D = {v}) ∨ ∃ row ∈ K, decode row = D

theorem ReadsCells.above (reader : ReadsCells read decode)
    (K : List α) (D : α) {strict : α → Bool}
    (cmp : ∀ E, strict E = true ↔ decode D ⊂ decode E) :
    (fun E => E ∈ read (D :: K.filter strict)) = aboveKeep (fun E => E ∈ read K) (decode D) := by
  funext E
  apply propext
  rw [reader,aboveKeep,reader]
  constructor
  · rintro (rfl|⟨v,rfl⟩|⟨row,hrow,rfl⟩)
    · by_cases eq : decode D = univ
      · exact .inl eq.symm
      exact .inr (.inl ⟨Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,eq⟩,.inl rfl⟩)
    · exact .inr (.inr (card_singleton _))
    rcases List.mem_cons.mp hrow with rfl|t
    · exact .inl rfl
    obtain ⟨m,s⟩ := List.mem_filter.mp t
    exact .inr (.inl ⟨(cmp _).mp s,.inr (.inr ⟨_,m,rfl⟩)⟩)
  rintro (rfl|⟨sub,h⟩|one)
  · exact .inr (.inr ⟨D,List.mem_cons_self ..,rfl⟩)
  · rcases h with e|e|⟨row,hr,rfl⟩
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr ⟨row,List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨hr,(cmp _).mpr sub⟩),rfl⟩)
  exact .inr (.inl (card_eq_one.mp one))

def cellRound (pool : List α) (initial : α → Bool) (test : List α → α → Bool)
    (K : List α) := pool.filter fun row => initial row || test K row

theorem ReadsCells.round (reader : ReadsCells read decode)
    (pool : List α) (initial : α → Bool) (test : List α → α → Bool)
    (K : List α) (D : Finset (Fin n)) :
    D ∈ read (cellRound pool initial test K) ↔
      D ∈ read (pool.filter initial) ∨ ∃ row ∈ pool, test K row = true ∧ decode row = D := by
  rw [reader,reader]
  constructor
  · rintro (h|h|⟨row,hrow,e⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    obtain ⟨m,t⟩ := List.mem_filter.mp hrow
    simp only [Bool.or_eq_true] at t
    rcases t with h|h
    · exact .inl (.inr (.inr ⟨row,List.mem_filter.mpr ⟨m,h⟩,e⟩))
    exact .inr ⟨row,m,h,e⟩
  rintro ((h|h|⟨row,hrow,e⟩)|⟨row,m,h,e⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨m,h⟩ := List.mem_filter.mp hrow
    exact .inr (.inr ⟨row,List.mem_filter.mpr ⟨m,by simp [h]⟩,e⟩)
  exact .inr (.inr ⟨row,List.mem_filter.mpr ⟨m,by simp [h]⟩,e⟩)

theorem ReadsCells.rounds (reader : ReadsCells read decode)
    (pool : List α) (initial : α → Bool) (test : List α → α → Bool)
    (all : ∀ D, D ∈ read pool ↔ D ∈ S)
    (nonempty : ∀ D ∈ S, D.Nonempty)
    (base : ∀ D, D ∈ read (pool.filter initial) ↔
      D ∈ S ∧ initKeep x root (Retention.eta z) D)
    (localRule : R.Local) (within : R.Within S)
    (evaluate : ∀ K, read K ⊆ S → ∀ row ∈ pool,
      ¬initKeep x root (Retention.eta z) (decode row) →
      (test K row = true ↔ root ∉ decode row ∧ R (fun E => E ∈ read K) (decode row)))
    (D : Finset (Fin n)) :
    D ∈ read ((cellRound pool initial test)^[n] (pool.filter initial)) ↔
      D ∈ S ∧ procKeep x root R z D := by
  have valid : read (pool.filter initial) ⊆ S := fun _ h => ((base _).mp h).1
  apply synchronous_retention nonempty (eligibleRule_local _ _ _ localRule)
    within.eligible _ _ _ valid
  · intro K U hU
    apply (all _).mp
    rw [reader] at hU ⊢
    rcases hU with h|h|⟨row,hr,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr ⟨row,(List.mem_filter.mp hr).1,h⟩)
  intro K hK U hU
  rw [reader.round,base,and_iff_right hU]
  by_cases h : initKeep x root (Retention.eta z) U
  · exact iff_of_true (.inl h) (.inl h)
  rw [or_iff_right h,or_iff_right h]
  constructor
  · rintro ⟨row,mem,ok,rfl⟩
    obtain ⟨off,on⟩ := (evaluate K hK row mem h).mp ok
    exact ⟨off,lt_of_not_ge (fun m => h (.inr (.inr ⟨off,m⟩))),on⟩
  rintro ⟨off,_,on⟩
  obtain ⟨row,mem,eq⟩ := ((reader pool U).mp ((all _).mpr hU)).resolve_left
    (fun e => h (.inl e)) |>.resolve_left (fun e => h (.inr (.inl e)))
  refine ⟨row,mem,?_,eq⟩
  rw [←eq] at h off on
  exact (evaluate K hK row mem h).mpr ⟨off,on⟩

end Reservations.Laminar
#print axioms Reservations.Laminar.ReadsCells.rounds
