import CloudFlexSelect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Assembling live signals from the original edge portions

An input row describes the two original sides of an oriented link,
the child lists below its head side and the rational portions on that
link. No per-threshold data or per-split table is supplied here.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
set_option maxHeartbeats 900000

abbrev InputRow := (Cell × Cell) × Atlas × List Part

def seed (n r : ℕ) (M : Priority) (v : InputRow) : RouteSeed :=
  let F := ledger r v.1.2 v.2.2
  (v.1,transitions n M F v.2.1,v.2.2)

def initialRoutes (n r : ℕ) (M : Priority) (V : List InputRow) :=
  routes n (V.map (seed n r M))

def register (n r : ℕ) (M : Priority) (V : List InputRow) (D : Cell) :=
  signals n r D (initialRoutes n r M V)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (r : Fin n)
    (M : Priority) (Z : Finset (Finset (Fin n)))

local notation "W" => paidWeights C por r
local notation "L" => ofBands d hn

def router (i : Rows C) :=
  priorityWeight M.1 Z (landing C por r i)

/-- This equality selects the routing convention. With ordinary mass
routing take M.1 = false. With the remaining-child priority take M.1 =
true and Z equal to the set of removed children. -/
def Convention : Prop :=
  ∀ (i : Rows C) (A : Finset (Fin n)),
    (L).chain (onlyAt A) (router C por r M Z i) (sideNode hn (paidAdj C i.1) i.2) =
      starOf hn (keep:=onlyAt A) (paidAdj C i.1) (W i.1) r i.2

structure InputFor (i : Rows C) (v : InputRow) : Prop where
  start : members n v.1.1 = sideOf (paidAdj C i.1) i.2
  opposite : members n v.1.2 = sideOf (paidAdj C i.1) (!i.2)
  portions : RepresentsParts (W i.1) v.2.2
  lists : ListedBelow (L) (sideNode hn (paidAdj C i.1) i.2) v.2.1
  ties : HonorsTies (L) (sideNode hn (paidAdj C i.1) i.2) (router C por r M Z i) v.2.1

theorem seed_spec (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B)
    (hmode : Convention hn C por r M Z)
    {i : Rows C} {v : InputRow} (h : InputFor hn C por r M Z i v) :
    SeedFor hn C por r i (seed n r.val M v) := by
  refine ⟨h.start,h.opposite,⟨_,?_,hmode i⟩,h.portions⟩
  refine transitions_spec h.lists ?_ h.ties
  intro U hu
  rw [score_eq hz]
  unfold router priorityWeight
  have ho : Disjoint (members n U) (sideOf (paidAdj C i.1) (!i.2)) :=
    (sideOf_disjoint (paidAdj C i.1) i.2).mono_left hu
  rw [ledger_eq _ r i.2 h.portions h.opposite ho]
  rfl

theorem register_spec (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B)
    (hmode : Convention hn C por r M Z)
    {I : List (Rows C)} {label : Rows C → InputRow} (hi : I.Nodup) (hall : I.toFinset = univ)
    (hl : ∀ i, InputFor hn C por r M Z i (label i))
    {D : Cell} (hd : (members n D).Nonempty) :
    Static hn C por r (members n D) (register n r.val M (I.map label) D) := by
  unfold register initialRoutes
  rw [List.map_map]
  refine signals_static hn C por r ?_ hd
  exact routes_spec hn C por r hi hall (fun i => seed_spec hn C por r M Z hz hmode (hl i))

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.register_spec
