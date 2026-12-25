import CloudCoverCompressionDirection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! One integral elimination. The multiplier is the positive
direction coordinate with minimum incoming mass per unit direction.
The update is computed over natural numbers by separating the two
halves of every signed direction coefficient. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

abbrev Table := List TaggedSeed
abbrev Pivot := Table × List Pair

def valid (n : ℕ) (L : Table) := L.all fun x => x.2.length == n

def cell (q : Pivot) (i : ℕ) : TaggedSeed := q.1.getD i default
def wt (q : Pivot) (i : ℕ) := (cell q i).1.2
def coef (q : Pivot) (i : ℕ) := q.2.getD i (0,0)
def pos (q : Pivot) (i : ℕ) := (coef q i).1 - (coef q i).2

def wins (q : Pivot) (i : ℕ) :=
  decide (0 < pos q i) && (List.range q.1.length).all
    (fun j => decide (wt q i * pos q j ≤ wt q j * pos q i))

def best (q : Pivot) := ((List.range q.1.length).filter (wins q)).headD 0

def revised (q : Pivot) (k i : ℕ) :=
  (wt q i * (coef q k).1 + wt q k * (coef q i).2) -
    (wt q i * (coef q k).2 + wt q k * (coef q i).1)

def replace (q : Pivot) (k i : ℕ) : TaggedSeed :=
  (((cell q i).1.1,revised q k i),(cell q i).2)

def reduce (q : Pivot) : Table :=
  ((List.range q.1.length).map (replace q (best q))).filter fun x => !(x.1.2 == 0)

def step (d : Direction) (n : ℕ) (L : Table) : Table :=
  if valid n L then
    if n+1 < L.length then reduce (L,d n (L.map Prod.snd)) else L
  else []

def run (d : Direction) (n : ℕ) (L : Table) := (step d n)^[L.length] L

def compress (d : Direction) : Compression := fun n L => (run d n L).map Prod.fst

theorem valid_iff (n : ℕ) (L : Table) :
    valid n L = true ↔ ∀ x ∈ L, x.2.length = n := by simp [valid]

theorem cell_mem {q : Pivot} {i : ℕ} (h : i < q.1.length) : cell q i ∈ q.1 := by
  rw [cell,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem _

theorem member {q : Pivot} {x : TaggedSeed} (h : x ∈ reduce q) :
    ∃ i < q.1.length, x = replace q (best q) i := by
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨i,List.mem_range.mp hi,e.symm⟩

theorem reduce_length (q : Pivot) : (reduce q).length ≤ q.1.length :=
  List.length_filter_le _ _ |>.trans (by simp)

theorem step_length (d : Direction) (n : ℕ) (L : Table) : (step d n L).length ≤ L.length := by
  unfold step
  split
  · split
    · exact reduce_length _
    exact le_rfl
  exact Nat.zero_le _

theorem step_from {d : Direction} {n : ℕ} {L : Table} {x : TaggedSeed} (h : x ∈ step d n L) :
    ∃ y ∈ L, x.1.1 = y.1.1 ∧ x.2 = y.2 := by
  unfold step at h
  split at h
  · split at h
    · obtain ⟨i,hi,rfl⟩ := member h
      exact ⟨_,cell_mem hi,rfl,rfl⟩
    exact ⟨x,h,rfl,rfl⟩
  exact (List.not_mem_nil h).elim

end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.step_from
