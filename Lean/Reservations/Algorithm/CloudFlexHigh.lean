import CloudFlexAssign
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Direction tests in the high single-site regime

A fixed tie rule agrees with the first endpoint convention for
small and large ends. The threshold increment splits into the
large-end contribution and its remainder before testing positivity.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2050000
set_option maxRecDepth 8400

def leftSmall (g : Evaluation) := decide (excess g g.2.1.1.1 ≤ excess g g.2.1.1.2)
def lesser (g : Evaluation) := if leftSmall g then g.2.1.1.1 else g.2.1.1.2
def greater (g : Evaluation) := if leftSmall g then g.2.1.1.2 else g.2.1.1.1
def tall (g : Evaluation) := decide (fH ≤ trialRate g) &&
  decide (y < max (excess g g.2.1.1.1) (excess g g.2.1.1.2))

def fullRise (g : Evaluation) (U : Cell) := increment g.1 g.2.1 g.2.2.2 U
def largePart (g : Evaluation) (U : Cell) :=
  let z := trialRate g
  let t := clock g.1 g.2.1 g.2.2.2 U
  let m := link g.1 (greater g,U)
  if z < 1-Column.theta then if 1-z ≤ t+m then fullRise g U else 0
  else min (fullRise g U) m

def highTarget (g : Evaluation) (K : Cells) (U : Cell) :=
  listedIn g.1.1.1 K U && decide (0 < fullRise g U)

def allowed (g : Evaluation) (K : Cells) (a : Arc) :=
  if tall g then
    let r := largePart g a.2
    if equalCity g.1.1.1 a.1 (greater g)
    then highTarget g K a.2 && decide (0 < r)
    else equalCity g.1.1.1 a.1 (lesser g) &&
      (highTarget g K a.2 && decide (0 < fullRise g a.2-r))
  else canAssign g K a

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem leftSmall_iff : leftSmall g = true ↔ (L.trial i).left ≤ (L.trial i).right := by
  rw [leftSmall,decide_eq_true_eq,← Rat.cast_le (K:=ℝ),h.excess_eq,h.excess_eq,
    h.atStep.first,h.atStep.second]
  rfl

theorem lesser_eq : members (n+1) (lesser g) = smallerEnd L i := by
  simp only [lesser,apply_ite (members (n+1)),h.leftSmall_iff,h.atStep.first,h.atStep.second,
    smallerEnd]

theorem greater_eq : members (n+1) (greater g) = largerEnd L i := by
  simp only [greater,apply_ite (members (n+1)),h.leftSmall_iff,h.atStep.first,h.atStep.second,
    largerEnd]

theorem tall_iff : tall g = true ↔ highSingle L i := by
  rw [tall,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← Rat.cast_le (K:=ℝ),← Rat.cast_lt (K:=ℝ),h.trialRate_eq,Rat.cast_max,
    h.excess_eq,h.excess_eq,h.atStep.first,h.atStep.second]
  rfl

local notation "𝕢" => L.localPlan (L.site i)

theorem fullRise_eq {U : Cell} (hu : members (n+1) U ∈ (𝕢).final) :
    (fullRise g U:ℝ) = (𝕢).rise thresholdQ (members (n+1) U) (L.step i) :=
  h.increment_eq hu

theorem largePart_eq {U : Cell} (hu : members (n+1) U ∈ (𝕢).final) :
    (largePart g U:ℝ) = (𝕢).largeRise (L.step i) (largerEnd L i) (members (n+1) U) := by
  have lt : trialRate g < 1-Column.theta ↔ (L.trial i).z < 1-thresholdQ := by
    rw [← Rat.cast_lt (K:=ℝ),h.trialRate_eq,Rat.cast_sub,Rat.cast_one]
    rfl
  have le : 1-trialRate g ≤ clock g.1 g.2.1 g.2.2.2 U + link g.1 (greater g,U) ↔
      1-(L.trial i).z ≤ (𝕢).time (members (n+1) U) (L.step i).live +
        (L.site i).link (largerEnd L i) (members (n+1) U) := by
    rw [← Rat.cast_le (K:=ℝ),Rat.cast_sub,Rat.cast_one,h.trialRate_eq,
      Rat.cast_add,h.clock_eq hu,h.arc_amount,h.greater_eq]
  simp only [largePart,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,Rat.cast_min,h.fullRise_eq hu,
    h.arc_amount,h.greater_eq,lt,le]
  rfl

theorem highTarget_iff (hk : (K.map (members (n+1))).toFinset = (𝕢).contributes) (U : Cell) :
    highTarget g K U = true ↔ members (n+1) U ∈ (𝕢).highPositive (L.step i) := by
  rw [highTarget,Bool.and_eq_true,h.contributes_iff hk,Region.Schedule.highPositive,mem_filter]
  apply and_congr_right
  intro hu
  rw [decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,h.fullRise_eq (mem_filter.mp hu).1]

theorem allowed_iff (hk : (K.map (members (n+1))).toFinset = (𝕢).contributes) (a : Arc) :
    allowed g K a = true ↔ withLargeTarget L i (members (n+1) a.1) (members (n+1) a.2) := by
  have eq (U : Cell) : equalCity g.1.1.1 a.1 U = true ↔
      members (n+1) a.1 = members (n+1) U := by rw [h.size,equalCity_iff]
  by_cases hi : highSingle L i
  · simp only [allowed,withLargeTarget,assignmentTarget,h.tall_iff,hi,true_and,ite_true,
      eq,h.greater_eq,h.lesser_eq,Bool.and_eq_true,h.highTarget_iff hk,
      Region.Schedule.highAssigned,mem_filter]
    by_cases hg : members (n+1) a.1 = largerEnd L i
    · rw [ite_eq_left hg,ite_eq_left hg,Bool.and_eq_true,h.highTarget_iff hk]
      apply and_congr_right
      intro hp
      have hf := (mem_filter.mp (mem_filter.mp hp).1).1
      rw [decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,h.largePart_eq hf,hg]
    rw [ite_eq_right hg,ite_eq_right hg,Bool.and_eq_true,eq,h.lesser_eq,Bool.and_eq_true,h.highTarget_iff hk]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hp
    have hf := (mem_filter.mp (mem_filter.mp hp).1).1
    rw [decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,Rat.cast_sub,h.fullRise_eq hf,
      h.largePart_eq hf,Region.Schedule.smallRise]
  simp only [allowed,h.tall_iff,hi,ite_false,withLargeTarget,false_and,assignmentTarget,h.canAssign_iff hk]

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.allowed_iff
