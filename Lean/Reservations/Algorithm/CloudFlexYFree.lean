import CloudFlexXHigh
import CloudKeepIncome
import Reservations.SpokeAdvanceCheapest
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Sources for free and shared supplemental contacts

Assignment tests are needed only in the low regime. The ordinary
low-column test determines them before evaluating the actual pool.
This avoids any dependence on the final chosen tree.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2500000
set_option maxRecDepth 9400

def vacant (g : Evaluation) (K : Cells) :=
  siteData g [] ((picks g K g.2.1.1.1,picks g K g.2.1.1.2),branched g K)

def vacantTest (g : Evaluation) (K : Cells) (b : Bool) :=
  decide (trialRate g < k0) && Sign.available (vacant g K) b

def topExcess (g : Evaluation) :=
  max (excess g g.2.1.1.1) (excess g g.2.1.1.2)

def shareTest (g : Evaluation) (K : Cells) :=
  let e := vacant g K
  decide (trialRate g < k0) && (Sign.low e && (decide (topExcess g ≤ y) &&
    (Sign.openEnd e false && (Sign.openEnd e true && Sign.spare e))))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
    {rx : RationalData x}

def emptyRequest (L : d.Schedules hx) : SiteRequests L := ⟨fun _ _ => 0,fun _ => 0⟩

theorem sideSharing_iff (L : d.Schedules hx) (i : Fin L.m) :
    sideSharing L i ↔ lowOpen L i ∧ largeEx L i ≤ (y:ℝ) ∧
    (unassigned L i (L.U i) ∧ freeOutput L i (L.U i) = 0) ∧
    (unassigned L i (L.V i) ∧ freeOutput L i (L.V i) = 0) ∧ 0 < mateMass L i := by
  constructor
  · rintro ⟨⟨ho,he⟩,⟨hu,hv⟩,hz,hp⟩
    exact ⟨ho,he,⟨hu,hz _⟩,⟨hv,hz _⟩,hp⟩
  rintro ⟨ho,he,⟨hu,zu⟩,⟨hv,zv⟩,hp⟩
  refine ⟨⟨ho,he⟩,⟨hu,hv⟩,?_,hp⟩
  intro U
  by_cases mem : U ∈ (L.step i).ends
  · rcases mem_insert.mp mem with rfl|m
    · exact zu
    rw [mem_singleton.mp m]
    exact zv
  exact le_antisymm (not_lt.mp fun h => mem ((freeOutput_contact L i h).1.2.2.1.1))
    (freeOutput_bounds L i U).1

local notation "𝕢" => L.localPlan (L.site i)
namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem low_rate : trialRate g < k0 ↔ (L.trial i).z < (k0:ℝ) := by
  rw [← Rat.cast_lt (K:=ℝ),h.trialRate_eq]

theorem top_eq : (topExcess g:ℝ) = largeEx L i := by
  rw [topExcess,Rat.cast_max,h.excess_eq,h.excess_eq,h.atStep.first,h.atStep.second]
  rfl

theorem vacant_spec (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (rx : RationalData x) (hz : (L.trial i).z < (k0:ℝ)) :
    Sign.Describes rx (emptyRequest L) i (vacant g K) := by
  have test (U : Cell) :
      picks g K U = (𝕢).hasLow (L.step i) (members (n+1) U) := by
    apply Bool.eq_iff_iff.mpr
    rw [h.picks_iff hk rule hz,hasLow,decide_eq_true_eq]
  have hu := test g.2.1.1.1
  have hv := test g.2.1.1.2
  rw [h.atStep.first] at hu
  rw [h.atStep.second] at hv
  have hp : ListsPool (emptyRequest L) [] := by simp [ListsPool,emptyRequest]
  exact h.siteData_spec rx hp hu hv (h.branched_eq hk)

theorem vacantTest_iff (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (rx : RationalData x) (b : Bool) :
    vacantTest g K b = true ↔ 0 < freeOutput L i (Sign.corner L i b) := by
  rw [vacantTest,Bool.and_eq_true,decide_eq_true_eq,h.low_rate]
  by_cases hz : (L.trial i).z < (k0:ℝ)
  · rw [and_iff_right hz,(h.vacant_spec hk rule rx hz).available_iff b]
  exact iff_of_false (fun j => hz j.1) (fun p => hz (freeOutput_contact L i p).1.1.1)

theorem shareTest_iff (hk : reads (n+1) K = (𝕢).contributes)
    (rule : FirstOwner L) (rx : RationalData x) :
    shareTest g K = true ↔ sideSharing L i := by
  have hy : topExcess g ≤ y ↔ largeEx L i ≤ (y:ℝ) := by
    rw [← Rat.cast_le (K:=ℝ),h.top_eq]
  simp only [shareTest,Bool.and_eq_true,decide_eq_true_eq,h.low_rate,hy]
  by_cases hz : (L.trial i).z < (k0:ℝ)
  · have v := h.vacant_spec hk rule rx hz
    rw [and_iff_right hz,v.low_iff,v.open_iff,v.open_iff,v.spare_iff,sideSharing_iff]
    rfl
  exact iff_of_false (fun j => hz j.1) (fun p => hz p.1.1.1)
end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.shareTest_iff

