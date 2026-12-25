import CloudJointInputs
import CloudJointProbeSearch
import CloudJointProbeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Preparing orientations for the two adaptive comparisons

Test the top forest on all pairs of right-hand final contacts.
Either choice of direction is permitted when both sides are intact.
Here the right-hand test has priority. -/
namespace Reservations.Paper.Cable.Pins
open TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1360000
set_option maxRecDepth 10600

def adjust (f : Occupied → Bool) (r : Occupied) : Occupied :=
  ((r.1.1,f r,r.1.2.2),r.2)

def install (f : Occupied → Bool) (b : Bundle) : Bundle :=
  (b.1,b.2.1,b.2.2.map (adjust f))

def stranded (m : ℕ) (g : Rows) (C : City) (u : ℕ) : Bool :=
  let W := PathBoard.search m g u
  C.contains u && !((List.range m).filter fun v => C.contains v && !(W.contains v)).isEmpty

def intact (m : ℕ) (g : Rows) (C : City) : Bool :=
  ((List.range m).filter (stranded m g C)).isEmpty

def preferRight (r : Occupied) : Bool :=
  let w := rhs r.1
  intact w.1.1.1 r.2.2.1.2 w.2.flatten

theorem intact_iff {n : ℕ} {F : Finset (Label n)} {g : Rows}
    (wf : F ⊆ TSPGap.edgeFinset n) (rep : Records F g) (C : City) :
    intact n g C = true ↔
      ∀ i : Fin n, i.val ∈ C → ∀ j : Fin n, j.val ∈ C → (edgeGraph F).Reachable i j := by
  have no (a : Bool) : a = true ↔ ¬(!a) = true := by cases a <;> decide
  rw [intact,no,PathBoard.any_vertex]
  simp only [stranded,Bool.and_eq_true,PathBoard.any_vertex]
  simp only [List.contains_iff_mem,
    Bool.not_eq_true',←Bool.not_eq_true,PathBoard.search_spec wf rep,
    not_exists,not_and,not_not]

abbrev testCode := encPair PathBoard.dataCode nodeCode
section
attribute [local irreducible] encPair encNat encBits encList encUnary encRat PathBoard.search
theorem stranded_poly :
    ComputableInPolyTime (fun q : ((ℕ × Rows) × City) × ℕ =>
      stranded q.1.1.1 q.1.1.2 q.1.2 q.2) (encPair testCode encNat) encBool := by
  have p := fst testCode encNat
  have u := snd testCode encNat
  have seen := PathBoard.search_poly.comp (p.fst'.prod u)
  have pair := fst (encPair nodeCode nodeCode) encNat
  have v := snd (encPair nodeCode nodeCode) encNat
  have hit := bool_and' (contains pair.fst' v) (bool_not.comp (contains pair.snd' v))
  have late := filterWith hit (p.snd'.prod seen) (binary_range.comp p.fst'.fst')
  exact bool_and' (contains p.snd' u) (bool_not.comp ((listIsEmpty' encNat).comp late))

theorem intact_poly :
    ComputableInPolyTime (fun q : (ℕ × Rows) × City => intact q.1.1 q.1.2 q.2)
      testCode encBool := by
  have n := (fst PathBoard.dataCode nodeCode).fst'
  exact (listIsEmpty' encNat).comp (filterWith stranded_poly id' (binary_range.comp n))

attribute [local irreducible] intact
theorem preferRight_poly :
    ComputableInPolyTime preferRight occupiedCode encBool := by
  have w := (fst portCode Board.stripCode).snd'.snd'.snd'.snd'.snd'
  have g := (snd portCode Board.stripCode).snd'.fst'.snd'
  exact intact_poly.comp ((w.fst'.fst'.fst'.prod g).prod ((flatten encNat).comp w.snd'))

variable {f : Occupied → Bool}
theorem install_poly (hf : ComputableInPolyTime f occupiedCode encBool) :
    ComputableInPolyTime (install f) bundleCode bundleCode := by
  have a := fst portCode Board.stripCode
  have p : ComputableInPolyTime (adjust f) occupiedCode occupiedCode :=
    (a.fst'.prod (hf.prod a.snd'.snd')).prod (snd portCode Board.stripCode)
  have b := snd setupCode inputsCode
  exact (fst setupCode inputsCode).prod (b.fst'.prod ((ComputableInPolyTime.map p).comp b.snd'))
end
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.intact_iff
#print axioms Reservations.Paper.Cable.Pins.preferRight_poly
#print axioms Reservations.Paper.Cable.Pins.install_poly
