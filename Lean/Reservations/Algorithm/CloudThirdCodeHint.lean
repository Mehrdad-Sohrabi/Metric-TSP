import CloudThirdCodeBias
import CloudThirdCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Advice chosen by the first successful lower-slot test -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false

def encodeHint {J : Type} (o : J → Owner) : Hint J → AdviceCode
  | none => (false,default)
  | some (i,l,d) => (true,o i,o l,d)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h hc hb

theorem justified_tall (j i l : J) (d : Bool) :
    justified true p.1.1 (own j) (own i,own l,d) = true ↔ D.tall j i l d := by
  rw [h.justified_eq hc hb,tall]
  simp only [Bool.true_eq_false,false_or]
  exact ⟨fun ⟨⟨lt,high⟩,sum⟩ => ⟨lt,sum,high⟩,fun ⟨lt,sum,high⟩ => ⟨⟨lt,high⟩,sum⟩⟩

theorem hintCode_spec (j : J) :
    ∃ z : Hint J, D.advised j z ∧ hintCode p (own j) = encodeHint own z := by
  unfold hintCode
  cases f : (advicePairs p).filter (justified true p.1.1 (own j)) with
  | nil =>
    refine ⟨none,?_,rfl⟩
    intro i l d hi
    have m : (own i,own l,d) ∈ (advicePairs p).filter (justified true p.1.1 (own j)) :=
      List.mem_filter.mpr ⟨(h.pair_mem _).mpr ⟨i,l,d,rfl⟩,(h.justified_tall hc hb j i l d).mpr hi⟩
    rw [f] at m
    contradiction
  | cons z zs =>
    have h₀ : z ∈ (advicePairs p).filter (justified true p.1.1 (own j)) :=
      f.symm ▸ List.mem_cons_self
    obtain ⟨hz,hj⟩ := List.mem_filter.mp h₀
    obtain ⟨i,l,d,rfl⟩ := (h.pair_mem z).mp hz
    exact ⟨some (i,l,d),(h.justified_tall hc hb j i l d).mp hj,rfl⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.hintCode_spec
