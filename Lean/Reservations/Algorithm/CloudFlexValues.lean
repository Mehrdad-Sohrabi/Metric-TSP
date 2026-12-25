import CloudFlexActive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Simultaneous weight sums and locations

The first identity holds for every test function. It accounts for
multiplicities of coincident signals. The second identifies exactly
the pairs of original cells passed to the common-edge search.
-/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {A : Finset (Fin n)} {D : Cell} {K : Cells} {keep : Finset (Fin n) → Prop}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (r : Fin n)
    {S : WallSplit C A} {t : Split} {X : List Signal}

theorem values_sum (hk : Current hn d A K keep) (hd : members n D = A)
    (ht : CutFor C S t) (hx : Static hn C por r A X)
    (f : Finset (Fin n) → ℝ → ℝ) :
    ((values n K D X t).map fun j => f (members n j.1) j.2).sum =
      ∑ i ∈ flexDirs hn C por r keep A S.R S.a S.a',
        f (sideOf (paidAdj C i.1) (!i.2)) (landing C por r i A) := by
  obtain ⟨I,label,hI,hset,hmap,hlabel⟩ := chosen_spec hn C por r hk hd ht hx
  rw [values,hmap,List.map_map,List.map_map,← hset,List.sum_toFinset _ hI]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  have h := hlabel i hi
  simp only [Function.comp_apply,h.opposite,mass_eq,hd,h.shares _ (Subset.refl _)]

def matchesPair (j : Cell × Cell) (i : Rows C) : Prop :=
  members n j.1 = sideOf (paidAdj C i.1) i.2 ∧
  members n j.2 = sideOf (paidAdj C i.1) (!i.2)

theorem places_exact (hk : Current hn d A K keep) (hd : members n D = A)
    (ht : CutFor C S t) (hx : Static hn C por r A X) :
    (∀ j ∈ places n K D X t, ∃ i ∈ flexDirs hn C por r keep A S.R S.a S.a',
      matchesPair C j i) ∧
    (∀ i ∈ flexDirs hn C por r keep A S.R S.a S.a', ∃ j ∈ places n K D X t,
      matchesPair C j i) := by
  obtain ⟨I,label,_,hset,hmap,hlabel⟩ := chosen_spec hn C por r hk hd ht hx
  rw [places,hmap,List.map_map,← hset]
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact ⟨i,List.mem_toFinset.mpr hi,(hlabel _ hi).start,(hlabel _ hi).opposite⟩
  · intro i hi
    have hm := List.mem_toFinset.mp hi
    exact ⟨_,List.mem_map.mpr ⟨i,hm,rfl⟩,(hlabel _ hm).start,(hlabel _ hm).opposite⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.values_sum
#print axioms Reservations.Paper.Flex.places_exact
