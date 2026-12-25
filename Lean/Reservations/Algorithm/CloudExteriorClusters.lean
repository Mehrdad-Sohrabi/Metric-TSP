import Shift.Regions
import CloudKeepEntriesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The shifted region routine already returns exactly the list
representation needed by the wall and exterior algorithms. -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM SmallCut
open ShiftMachine
set_option maxHeartbeats 640000

theorem shift_members (n : ℕ) (A : Cell) : members n A = ShiftMachine.decode n A := by
  ext v
  rw [mem_members,ShiftMachine.mem_decode]

theorem shift_family (n : ℕ) (D : Cells) :
    (D.map (members n)).toFinset = family n D := by
  simp only [family,show members n = ShiftMachine.decode n from funext (shift_members n)]

theorem shift_clusters_poly :
    ComputableInPolyTime ShiftMachine.regions Reservations.Cells.queryEnc (encList clusterCode) :=
  ShiftMachine.regions_poly

theorem shift_clusters {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
    {s : ℚ} (hc : Metric c) (hs : (s:ℝ) = d.u) :
    Clusters d (ShiftMachine.regions (input c,s)) := by
  have of_desc {B : Cluster} {R : d.Region} (h : Describes B R) : ClusterFor R B :=
    ⟨h.price,(shift_members _ _).trans h.parent,(shift_family _ _).trans h.child⟩
  obtain ⟨sound,complete⟩ := ShiftMachine.regions_machine.2 c hc x d s hs
  constructor
  · intro B hb
    obtain ⟨R,h⟩ := sound B hb
    exact ⟨R,of_desc h⟩
  intro R
  obtain ⟨B,hb,h⟩ := complete R
  exact ⟨B,hb,of_desc h⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.shift_clusters_poly
#print axioms Reservations.Paper.Flex.shift_clusters
