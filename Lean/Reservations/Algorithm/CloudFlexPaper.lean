import CloudFlexMachine
import CloudFlexValues
import CloudSidePaper
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The generated direction tables supply all three wall tests
-/
noncomputable section
namespace Reservations.Paper.Flex
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1700000

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {d : Bands (realCost c) (edgeVec n xs)}
    (hn : 0 < n) (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (C : ChildTrees d) (L : d.Schedules (Near.feasible_gap hx))
    {T K₀ : Finset (Label n)} (hK : IsKruskal (-(realCost c)) K₀)
    (r : Fin n) (K : Nodes) (D : Node)

local notation "𝕗" => portionAt (T:=T) C L (metric_gap hc) hK
local notation "ℙ" => (fun U => U ∈ readFamily n K)

theorem current_of (hk : readFamily n K ⊆ (ofBands d hn).sets)
    (hd : decode n D ∈ readFamily n K) :
    Current hn d (decode n D) K ℙ := by
  refine ⟨fun E => ?_,fun _ h => hk h,hd⟩
  simpa only [SmallCut.members_decode] using read_iff K E

variable {X : List Signal} {S : WallSplit C (decode n D)} {t : Flex.Split}

theorem weights_spec (hk : Current hn d (decode n D) K ℙ)
    (hs : Static hn C 𝕗 r (decode n D) X) (ht : CutFor C S t) :
    DescribesSplit (T:=T) hn hc hx C L hK r K S.R S.a S.a' (values n K D X t) := by
  intro f
  have h := values_sum hn C 𝕗 r hk (SmallCut.members_decode n D) ht hs f
  simp only [SmallCut.members_decode] at h
  rw [S.hR]
  exact h

theorem positions_spec (hk : Current hn d (decode n D) K ℙ)
    (hs : Static hn C 𝕗 r (decode n D) X) (ht : CutFor C S t) :
    RecordsSplit (T:=T) hn hc hx C L hK r K S (t.1,places n K D X t) := by
  have h := places_exact hn C 𝕗 r hk (SmallCut.members_decode n D) ht hs
  simp only [matchesPair,SmallCut.members_decode] at h
  exact ⟨ht.indices,h⟩

theorem tables_spec (hk : readFamily n K ⊆ (ofBands d hn).sets)
    (hd : decode n D ∈ readFamily n K) (Y : Data)
    (hs : Static hn C 𝕗 r (decode n D) Y.1) (ha : Cuts C (decode n D) Y.2.1)
    (ht : CutFor C S Y.2.2) :
    let M := tables n K D Y
    WeightTable (T:=T) hn hc hx C L hK r K (decode n D) M.1 ∧
      FullTable (T:=T) hn hc hx C L hK r K (decode n D) M.2.1 ∧
      DescribesSplit (T:=T) hn hc hx C L hK r K S.R S.a S.a' M.2.2 := by
  have hcur := current_of hn K D hk hd
  have weight := fun {B : WallSplit C (decode n D)} {u : Flex.Split} (h : CutFor C B u) =>
    weights_spec (T:=T) hn hc hx C L hK r K D hcur hs h
  have pos := fun {B : WallSplit C (decode n D)} {u : Flex.Split} (h : CutFor C B u) =>
    positions_spec (T:=T) hn hc hx C L hK r K D hcur hs h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,weight ht⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨B,hB⟩ := ha.1 u hu
    exact ⟨B,hB.indices,weight hB⟩
  · intro B
    obtain ⟨u,hu,hB⟩ := ha.2 B
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,hB.indices,weight hB⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨B,hB⟩ := ha.1 u hu
    exact ⟨B,pos hB⟩
  · intro B
    obtain ⟨u,hu,hB⟩ := ha.2 B
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,pos hB⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.tables_spec
