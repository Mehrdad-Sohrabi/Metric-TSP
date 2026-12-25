import CloudProjectionScreen
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Two-test certificates, including the cases of zero or one test -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner} {j : J} {b : Bool}
    {H : Finset A} {L : Rows} {x y d : A}

variable {K : Set A}

theorem pair_exists (P : D.Outward K j b) (good : P.KeepsMarks)
    (hd : d ∈ D.opposite K j b) :
    ∃ x ∈ D.opposite K j b, ∃ y ∈ D.opposite K j b,
      ∀ a ∈ D.opposite K j b, CoversBoth D j x y a := by
  let get := fun t => (P.first t).getD d
  have mem (t : Bool) : get t ∈ D.opposite K j b := by
    dsimp only [get]
    cases e : P.first t with
    | none => exact hd
    | some a => exact P.test _ _ e
  have hit (a) (ha : a ∈ P.tests) : a = get true ∨ a = get false := by
    obtain ⟨t,ht⟩ := P.mem.mp ha
    cases t
    · exact Or.inr (by simp [get,ht])
    exact Or.inl (by simp [get,ht])
  refine ⟨_,mem true,_,mem false,fun a ha => ?_⟩
  by_cases h : a ∈ P.tests
  · exact (hit a h).imp_right Or.inl
  refine .inr (.inr ⟨fun ⟨k,he⟩ => h (good a ha k he),?_⟩)
  obtain ⟨t,z,hz,rfl|sep⟩ := P.farther a ha
  · exact (h (P.mem.mpr ⟨t,hz⟩)).elim
  rcases hit z (P.mem.mpr ⟨t,hz⟩) with rfl|rfl
  · exact Or.inl sep
  exact Or.inr sep

def fromPair (hx : x ∈ D.opposite K j b) (hy : y ∈ D.opposite K j b)
    (h : ∀ a ∈ D.opposite K j b, CoversBoth D j x y a) : D.Outward K j b where
  first t := if t then some x else some y
  test := by
    intro t a e
    split at e
    · exact Option.some.inj e ▸ hx
    exact Option.some.inj e ▸ hy
  farther := by
    intro a ha
    rcases h a ha with e|e|⟨_,sep|sep⟩
    · exact ⟨true,x,rfl,.inl e⟩
    · exact ⟨false,y,rfl,.inl e⟩
    · exact ⟨true,x,rfl,.inr sep⟩
    exact ⟨false,y,rfl,.inr sep⟩

theorem fromPair_mem (hx : x ∈ D.opposite K j b) (hy : y ∈ D.opposite K j b)
    (h : ∀ a ∈ D.opposite K j b, CoversBoth D j x y a) (a : A) :
    a ∈ (fromPair hx hy h).tests ↔ a = x ∨ a = y := by
  rw [Outward.mem]
  simp [fromPair,Bool.exists_bool,eq_comm,or_comm]

theorem fromPair_keeps (hx : x ∈ D.opposite K j b) (hy : y ∈ D.opposite K j b)
    (h : ∀ a ∈ D.opposite K j b, CoversBoth D j x y a) :
    (fromPair hx hy h).KeepsMarks := by
  intro a ha k e
  rw [fromPair_mem]
  rcases h a ha with eq|eq|⟨bad,_⟩
  · exact Or.inl eq
  · exact Or.inr eq
  exact (bad ⟨k,e⟩).elim

def fromEmpty (h : ∀ a, a ∉ D.opposite K j b) : D.Outward K j b where
  first _ := none
  test := by simp
  farther a ha := (h a ha).elim

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.pair_exists
#print axioms Reservations.Paper.Fair.Search.fromPair_keeps
