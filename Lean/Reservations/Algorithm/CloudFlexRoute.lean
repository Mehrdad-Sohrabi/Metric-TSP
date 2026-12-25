import CloudFlexLabel
import CloudFlexPole
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Materializing every static signal from routes and rational portions

Routes are computed once, independently of the retention list. This file
turns a common indexed list of oriented routes and edge portions into the
static input for any wall, and proves the table representation.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
set_option maxHeartbeats 950000

abbrev Route := (Cell × Cell) × Cells × List Part

def atWall (n : ℕ) (D : Cell) (q : Route) :=
  !((q.2.1.filter (equalCity n D)).isEmpty)

def toSignal (r : ℕ) (q : Route) : Signal :=
  (q.1,ledger r q.1.2 q.2.2)

def signals (n r : ℕ) (D : Cell) (U : List Route) :=
  (U.filter (atWall n D)).map (toSignal r)

def prepare (n r : ℕ) (D : Cell) (U : List Route) (H : Tree) (L : Cells) :=
  bundle n H L (signals n r D U)

noncomputable section
open scoped Classical

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (r : Fin n)

local notation "W" => paidWeights C por r

structure RouteFor (i : Rows C) (q : Route) : Prop where
  start : members n q.1.1 = sideOf (paidAdj C i.1) i.2
  opposite : members n q.1.2 = sideOf (paidAdj C i.1) (!i.2)
  stops : ∀ A : Finset (Fin n), A.Nonempty →
    ((∃ E ∈ q.2.1, members n E = A) ↔ arrives hn (paidAdj C i.1) (W i.1) r i.2 A)
  portions : RepresentsParts (W i.1) q.2.2

/-- One occurrence of each orientation, in any order. -/
def Routed (U : List Route) : Prop :=
  ∃ (I : List (Rows C)) (label : Rows C → Route), I.Nodup ∧ I.toFinset = univ ∧
    U = I.map label ∧ ∀ i, RouteFor hn C por r i (label i)

theorem atWall_iff {i : Rows C} {q : Route} (h : RouteFor hn C por r i q)
    {D : Cell} (hd : (members n D).Nonempty) :
    atWall n D q = true ↔ i ∈ reaching hn C por r (members n D) := by
  rw [reaching,mem_filter,and_iff_right (mem_univ _),← h.stops _ hd]
  simp only [atWall,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff,
    equalCity_iff]
  simp [eq_comm]

theorem signals_static {U : List Route} (h : Routed hn C por r U)
    {D : Cell} (hd : (members n D).Nonempty) :
    Static hn C por r (members n D) (signals n r.val D U) := by
  obtain ⟨I,g,hI,hfull,rfl,hg⟩ := h
  refine ⟨I.filter (atWall n D ∘ g),toSignal r.val ∘ g,hI.filter _,?_,?_,?_⟩
  · ext i
    rw [List.mem_toFinset,List.mem_filter,← List.mem_toFinset,hfull,and_iff_right (mem_univ _)]
    exact atWall_iff hn C por r (hg i) hd
  · rw [signals,List.filter_map,List.map_map]
  · intro i hi
    have hit := (atWall_iff hn C por r (hg i) hd).mp (List.mem_filter.mp hi).2
    have off := arrival_off hn (paidAdj C i.1) (W i.1) r i.2 (mem_filter.mp hit).2
    refine ⟨(hg i).start,(hg i).opposite,?_⟩
    intro B hb
    exact ledger_eq (paidAdj C i.1) r i.2 (hg i).portions (hg i).opposite (off.mono_left hb)

variable {U : List Route} {D : Cell} {R : d.Region} {H : Tree} {L : Cells}
    {B : Finset (Fin R.children.card)}

theorem prepare_spec (h : Routed hn C por r U) (hd : members n D = R.P)
    (ht : TreeFor C R H) (hp : Poles R B L) :
    (∀ Y ∈ prepare n r.val D U H L,
      Static hn C por r R.P Y.1 ∧ Cuts C R.P Y.2.1 ∧
      ∃ (a b : Fin R.children.card) (he : s(a,b) ∈ C.tree R) (hne : a ≠ b),
        CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ Y.2.2 ∧ OnPath C R B a b) ∧
    (∀ (a b : Fin R.children.card) (he : s(a,b) ∈ C.tree R) (hne : a ≠ b),
      OnPath C R B a b → ∃ Y ∈ prepare n r.val D U H L,
        CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ Y.2.2) := by
  constructor
  · intro Y hY
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hY
    have hs := signals_static hn C por r h (D:=D) (hd.symm ▸ R.upper.nonempty)
    rw [hd] at hs
    exact ⟨hs,cuts_spec ht,(options_spec ht hp).1 t hm⟩
  · intro a b he hne hpath
    obtain ⟨t,hm,hs⟩ := (options_spec ht hp).2 a b he hne hpath
    exact ⟨_,List.mem_map.mpr ⟨t,hm,rfl⟩,hs⟩

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.signals_static
#print axioms Reservations.Paper.Flex.prepare_spec
