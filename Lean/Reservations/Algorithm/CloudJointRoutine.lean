import CloudJointParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Turning a reconstructed kit into both parity questions

An entry lists its site position, the pair label, the three possible
fixed labels in order (active, off left, off right), and the two ends.
All city identifiers and positions are binary natural numbers. -/
namespace Reservations.Paper.Cable
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Incidence.Plan
open Attachments Attachments.Connectors
set_option maxHeartbeats 1400000
set_option maxRecDepth 8600

abbrev Choices := Flex.Index × Flex.Index × Flex.Index × Flex.Index
abbrev Entry := ℕ × Choices × City × City
abbrev Entries := List Entry
abbrev Routine := Ordinary × Entries

def atEntry (s : History) (r : Entry) : Bits := s.reverse.getD r.1 (false,false)

def live (s : History) (r : Entry) : Bool :=
  !(atEntry s r).1 && !(atEntry s r).2

def fixed (s : History) (r : Entry) : Flex.Index :=
  if (atEntry s r).1 then r.2.1.2.2.1
  else if (atEntry s r).2 then r.2.1.2.2.2 else r.2.1.2.1

def advancing (s : History) (r : Entry) : Bool :=
  live s r && decide (r.1 < s.length)

def skipped (s : History) (r : Entry) : Bool := !decide (r.1 = s.length)

def initEdges (s : History) (R : Routine) : Rows :=
  R.1.1 ++ R.2.map (fixed s) ++ (R.2.filter (live s)).map (·.2.1.1)

def probeEdges (s : History) (R : Routine) : Rows :=
  R.1.1 ++ (R.2.filter (skipped s)).map (fixed s) ++
    (R.2.filter (advancing s)).map (·.2.1.1)

def prepare (R : Routine) (s : History) : Query :=
  ((initEdges s R,R.1.2),probeEdges s R,(R.2.map (·.2.2)).getD s.length ([],[]))

def solve {α : Type} (count : α → ℕ) (build : α × History → Routine) :=
  compute count (fun x => check (prepare (build x) x.2))

variable {n k : ℕ} {A : Finset (Fin k)} {f : Fin k → Label n}
  {rows : Fin k → Entry} {T : Entries} {s : History}

theorem copies_map (z : List (Fin k)) (choose : Entry → Flex.Index)
    (good : ∀ i, Names (f i) (choose (rows i))) :
    Copies ((z : Multiset (Fin k)).map f) ((z.map rows).map choose) := by
  induction z with
  | nil => exact .nil
  | cons i z ih => exact .add (good i) ih

theorem copies_filter (list : T = (List.finRange k).map rows)
    (test : Entry → Bool) (choose : Entry → Flex.Index)
    (keep : ∀ i, test (rows i) = true ↔ i ∈ A)
    (good : ∀ i, Names (f i) (choose (rows i))) :
    Copies (copies A f) ((T.filter test).map choose) := by
  let z := (List.finRange k).filter (test ∘ rows)
  have eq : A = z.toFinset := by
    ext i
    simp [z,keep i]
  have nd : z.Nodup := (List.nodup_finRange k).filter _
  have val : A.val = (z : Multiset (Fin k)) := by
    rw [eq,List.toFinset_val,List.dedup_eq_self.mpr nd]
  rw [copies,val,list,List.filter_map]
  exact copies_map z choose good

structure Prepared (e : Fin k → Label n) (g : Fin k → Action → Label n)
    (U V : Fin k → Finset (Fin n)) (rows : Fin k → Entry) : Prop where
  number : ∀ i, (rows i).1 = i.val
  cable : ∀ i, Names (e i) (rows i).2.1.1
  on : ∀ i, Names (g i .on) (rows i).2.1.2.1
  offLeft : ∀ i, Names (g i .offLeft) (rows i).2.1.2.2.1
  offRight : ∀ i, Names (g i .offRight) (rows i).2.1.2.2.2
  left : ∀ i, Side (U i) (rows i).2.2.1
  right : ∀ i, Side (V i) (rows i).2.2.2

variable {e : Fin k → Label n} {g : Fin k → Action → Label n}
    {U V : Fin k → Finset (Fin n)} (P : Prepared e g U V rows)

include P in
theorem Prepared.live_iff (s : History) (i : Fin k) :
    live s (rows i) = true ↔ i ∈ activeOf (read k s) := by
  rw [activeOf,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  simp only [read,live,atEntry,P.number i,decode]
  cases s.reverse.getD i.val (false,false) with
  | mk l r => cases l <;> cases r <;> decide

include P in
theorem Prepared.fixed_ok (s : History) (i : Fin k) :
    Names (g i (read k s i)) (fixed s (rows i)) := by
  simp only [read,decode,fixed,atEntry,P.number i]
  split
  · exact P.offLeft i
  split
  · exact P.offRight i
  exact P.on i

theorem entry_sides (list : T = (List.finRange k).map rows)
    (i : Fin k) (size : s.length = i.val) :
    (T.map (·.2.2)).getD s.length ([],[]) = (rows i).2.2 := by
  simp [list,size,List.getD_eq_getElem?_getD,i.isLt]

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.copies_filter
