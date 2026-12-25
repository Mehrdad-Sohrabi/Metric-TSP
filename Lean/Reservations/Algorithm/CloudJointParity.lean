import CloudJointMachine
import CloudJointHistorySite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Multiplicity-sensitive parity tests on binary city lists

In contrast with the adjacency table, each paid copy of an edge
is stored exactly once, with either orientation. The ordinary rows
are processed in decreasing order. -/
namespace Reservations.Paper.Cable
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Incidence.Plan
set_option maxHeartbeats 1100000
set_option maxRecDepth 6600

abbrev City := List ℕ
abbrev PairRow := City × Flex.Index × Flex.Index
abbrev Ordinary := Rows × List PairRow
abbrev Query := Ordinary × Rows × City × City

def hit (X : City) (e : Flex.Index) : Bool :=
  (X.contains e.1 && !(X.contains e.2)) || (X.contains e.2 && !(X.contains e.1))

def odd (X : City) (R : Rows) : Bool :=
  !decide ((R.filter (hit X)).length % 2 = 0)

def retain (G : Rows) (old : Rows) (t : PairRow) : Rows :=
  (if odd t.1 (G ++ old) then t.2.2 else t.2.1) :: old

def replay (D : Ordinary) := D.2.foldl (retain D.1) []

def check (p : Query) : Bits :=
  let R := p.2.1 ++ replay p.1
  (odd p.2.2.1 R, odd p.2.2.2 R)

variable {n m : ℕ} {G H : Edges n} {L M : Rows} {X : City} {U : Finset (Fin n)}

def Side (U : Finset (Fin n)) (X : City) := ∀ i : Fin n, i.val ∈ X ↔ i ∈ U

def Names (e : Label n) (p : Flex.Index) :=
  ∃ u v : Fin n, e = s(u,v) ∧ p = (u.val,v.val)

inductive Copies : Edges n → Rows → Prop
  | nil : Copies 0 []
  | cons {G : Edges n} {L : Rows} (u v : Fin n) :
      Copies G L → Copies (s(u,v) ::ₘ G) ((u.val,v.val) :: L)

theorem Copies.add {e : Label n} {p : Flex.Index} (he : Names e p) (rest : Copies G L) :
    Copies (e ::ₘ G) (p :: L) := by
  obtain ⟨u,v,rfl,rfl⟩ := he
  exact .cons u v rest

theorem Copies.append (g : Copies G L) (h : Copies H M) :
    Copies (G + H) (L ++ M) := by
  induction g with
  | nil => simpa using h
  | cons u v _ ih =>
    rw [Multiset.cons_add,List.cons_append]
    exact .cons u v ih

theorem hit_spec (side : Side U X) (u v : Fin n) :
    hit X (u.val,v.val) = true ↔ s(u,v) ∈ cutEdges U := by
  simp only [hit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    List.contains_iff_mem,side u,side v,mem_cutEdges_pair]

theorem Copies.total (g : Copies G L) (side : Side U X) :
    (L.filter (hit X)).length = crossings U G := by
  induction g with
  | nil => rfl
  | cons u v _ ih =>
    rw [crossings_cons',List.filter_cons]
    by_cases c : s(u,v) ∈ cutEdges U
    · have y := (hit_spec side u v).mpr c
      simp [y,c,ih,add_comm]
    have z : hit X (u.val,v.val) ≠ true := mt (hit_spec side u v).mp c
    simp [z,c,ih]

theorem Copies.odd_eq (g : Copies G L) (side : Side U X) :
    odd X L = !decide (Even (crossings U G)) := by
  simp only [odd,g.total side,Nat.even_iff]

theorem Copies.odd_iff (g : Copies G L) (side : Side U X) :
    odd X L = true ↔ Odd (crossings U G) := by
  rw [g.odd_eq side,Bool.not_eq_true',←Bool.not_eq_true,decide_eq_true_eq,Nat.not_even_iff_odd]

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.Copies.odd_eq
