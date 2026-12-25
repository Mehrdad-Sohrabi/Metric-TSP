import CloudCoverChannels
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A split is supplied with both sides and two directions. Each direction
may use any ordered arm from the relevant side into its original opposite
region. Keeping all four choices avoids relying on a rule for ties. -/
namespace Reservations.Paper.DirectedLP
open Flex SmallCut

abbrev Blueprint := (ℕ × Pair) × (Cell × Cell) × ℕ × ℕ

def hitsSide (S Z : Cell) (p : Pair) := S.contains p.1 && Z.contains p.2

def possibilities (n : ℕ) (U : Sides) (S : Cell) (j : ℕ) : List Pair :=
  (indices n).filter (hitsSide S (U.getD j ([],[])).2)

def choicesFor (n : ℕ) (U : Sides) (s : Cell × Cell) (j : ℕ) : List (Pair × Pair) :=
  (possibilities n U s.1 j).product (possibilities n U s.2 j)

def armRow (n : ℕ) (U : Sides) (w : Blueprint) :
    List ((ℕ × Pair) × Cell × (ℕ × Pair × Pair) × ℕ × Pair × Pair) :=
  ((choicesFor n U w.2.1 w.2.2.1).product
    (choicesFor n U w.2.1 w.2.2.2)).map fun p =>
    (w.1,w.2.1.2,(w.2.2.1,p.1),w.2.2.2,p.2)

def arms (n : ℕ) (U : Sides) (W : List Blueprint) := W.flatMap (armRow n U)

theorem possibilities_iff {n : ℕ} {U : Sides} {S : Cell} {j : ℕ} {p : Pair} :
    p ∈ possibilities n U S j ↔ ∃ e : Fin n × Fin n, plainPair e = p ∧
      e.1.val ∈ S ∧ e.2.val ∈ (U.getD j ([],[])).2 := by
  simp only [possibilities, List.mem_filter, hitsSide, Bool.and_eq_true,
    List.contains_iff_mem, indices_iff]
  constructor
  · rintro ⟨⟨h,k⟩,a,b⟩
    exact ⟨(⟨_,h⟩,⟨_,k⟩),rfl,a,b⟩
  · rintro ⟨e,rfl,a,b⟩
    exact ⟨⟨e.1.isLt,e.2.isLt⟩,a,b⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.possibilities_iff
