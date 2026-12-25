import CloudProjectionPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The first successful pair represents a valid outward test list -/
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

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i)) (hL : Words D H L)
include h hc hb hL

theorem choose_path (j : J) (b : Bool) (P : D.Outward (↑H) j b) (good : P.KeepsMarks) :
    ∃ R : D.Outward (↑H) j b, R.KeepsMarks ∧
      ∀ u, u ∈ twoTests p (own j) (opposites p L (own j) b) ↔
        ∃ a ∈ R.tests, u = queryAt D D.n a := by
  let U := opposites p L (own j) b
  have mem : ∀ a, a ∈ U ↔ ∃ v ∈ D.opposite (↑H) j b, a = queryAt D D.n v :=
    h.opposites_iff hc hb hL j b
  by_cases ne : ∃ d, d ∈ D.opposite (↑H) j b
  · obtain ⟨d,hd⟩ := ne
    obtain ⟨x,hx,y,hy,ok⟩ := pair_exists P good hd
    have hit : (queryAt D D.n x,queryAt D D.n y) ∈ passedPairs p (own j) U :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,(mem _).mpr ⟨x,hx,rfl⟩,
        List.mem_map.mpr ⟨_,(mem _).mpr ⟨y,hy,rfl⟩,rfl⟩⟩,(h.matchesAll_iff hc hb hL hx hy).mpr ok⟩
    cases e₀ : passedPairs p (own j) U with
    | nil => rw [e₀] at hit; contradiction
    | cons a t =>
      have head : a ∈ passedPairs p (own j) U := by simp [e₀]
      obtain ⟨ha,hg⟩ := List.mem_filter.mp head
      obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu'
      obtain ⟨z,hz,rfl⟩ := (mem u).mp hu
      obtain ⟨q,hq,rfl⟩ := (mem v).mp hv
      have hs := (h.matchesAll_iff hc hb hL hz hq).mp hg
      refine ⟨fromPair hz hq hs,fromPair_keeps hz hq hs,fun s => ?_⟩
      change s ∈ twoTests p (own j) U ↔ _
      simp only [twoTests,e₀,List.map_cons,List.headD_cons,List.mem_cons,List.not_mem_nil,
        or_false,fromPair_mem]
      constructor
      · rintro (rfl|rfl)
        · exact ⟨_,Or.inl rfl,rfl⟩
        exact ⟨_,Or.inr rfl,rfl⟩
      rintro ⟨a,rfl|rfl,he⟩
      · exact Or.inl he
      exact Or.inr he
  have empty := not_exists.mp ne
  have nil : U = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
    obtain ⟨z,hz,_⟩ := (mem a).mp ha
    exact empty z hz
  refine ⟨fromEmpty empty,fun a ha => (empty a ha).elim,fun s => ?_⟩
  change s ∈ twoTests p (own j) U ↔ _
  simp [nil,twoTests,passedPairs,Outward.mem,fromEmpty]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.choose_path
