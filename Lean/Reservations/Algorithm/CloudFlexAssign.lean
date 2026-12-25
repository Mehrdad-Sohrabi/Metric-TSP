import CloudFlexRise
import CloudKeepEvaluation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ordinary attachment predicates from exact site measurements

The endpoint tested by the assignment routine may be any cell.
The target must first occur among the contributing children. This
test supplies the final-child hypothesis needed for the visible
and previous-time identities.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1650000
set_option maxRecDepth 8600

def portionRate (z : ℚ) := min 1 (scQ*z/(1-z))

def canAssign (g : Evaluation) (K : Cells) (a : Arc) :=
  let z := trialRate g
  let α := portionRate z
  let t := clock g.1 g.2.1 g.2.2.2 a.2
  let m := link g.1 a
  let r := increment g.1 g.2.1 g.2.2.2 a.2
  listedIn g.1.1.1 K a.2 && (decide (0 < r) && (adjacent g.1 a &&
    (decide (1-z ≤ t+m) && decide (r ≤ α*m-(1-α)*t))))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation}

theorem portionRate_eq (z : ℚ) : (portionRate z : ℝ) = scAlpha z := by
  rw [portionRate,scAlpha]
  push_cast
  rfl

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem clock_eq {U : Cell} (hu : members n U ∈ (L.localPlan (L.site i)).final) :
    (clock g.1 g.2.1 g.2.2.2 U : ℝ) =
      (L.localPlan (L.site i)).time (members n U) (L.step i).live :=
  (congrArg (fun n => (clock ((n,g.1.1.2),g.1.2) g.2.1 g.2.2.2 U : ℝ)) h.size).trans
    (h.ctx.clock_eq h.atStep (L.avail i) h.final hu)

theorem increment_eq {U : Cell} (hu : members n U ∈ (L.localPlan (L.site i)).final) :
    (increment g.1 g.2.1 g.2.2.2 U : ℝ) =
      (L.localPlan (L.site i)).rise thresholdQ (members n U) (L.step i) :=
  (congrArg (fun n => (increment ((n,g.1.1.2),g.1.2) g.2.1 g.2.2.2 U : ℝ)) h.size).trans
    (h.ctx.increment_eq h.atStep (L.avail i) h.final hu)

theorem arc_amount (a : Arc) :
    (link g.1 a : ℝ) = (L.site i).link (members n a.1) (members n a.2) :=
  (congrArg (fun n => (link ((n,g.1.1.2),g.1.2) a : ℝ)) h.size).trans
    (h.ctx.link_eq a)

theorem arc_adj (a : Arc) :
    adjacent g.1 a = true ↔ (L.site i).graph.Adj (members n a.1) (members n a.2) := by
  have hs := congrArg (fun n => adjacent ((n,g.1.1.2),g.1.2) a) h.size
  exact (iff_of_eq (congrArg (· = true) hs)).trans (h.ctx.adjacent_iff a)

theorem contributes_iff {K : Cells}
    (hk : (K.map (members n)).toFinset = (L.localPlan (L.site i)).contributes) (U : Cell) :
    listedIn g.1.1.1 K U = true ↔ members n U ∈ (L.localPlan (L.site i)).contributes := by
  rw [h.size,listedIn_iff,← hk,List.mem_toFinset,List.mem_map]

theorem canAssign_iff {K : Cells}
    (hk : (K.map (members n)).toFinset = (L.localPlan (L.site i)).contributes) (a : Arc) :
    canAssign g K a = true ↔ (L.localPlan (L.site i)).canAssign (L.step i)
      (members n a.1) (members n a.2) := by
  simp only [canAssign,Bool.and_eq_true,decide_eq_true_eq,Region.Schedule.canAssign,
    h.contributes_iff hk,h.arc_adj]
  apply and_congr_right
  intro hv
  have hf := (mem_filter.mp hv).1
  rw [← Rat.cast_lt (K:=ℝ),← Rat.cast_le (K:=ℝ),← Rat.cast_le (K:=ℝ)]
  simp only [Rat.cast_zero,Rat.cast_one,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,portionRate_eq,
    h.trialRate_eq,h.clock_eq hf,h.increment_eq hf,h.arc_amount]
  rfl

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.canAssign_iff
