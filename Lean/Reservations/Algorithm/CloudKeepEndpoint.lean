import CloudKeepData
import Reservations.CloudCycleScheduled
import Shift.Build
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Linking computed wall decisions to the real retention construction

The removal schedule is the one realized by the particular priority
forest run, including its actual choices at ties. No equality to a
preselected full schedule is required. -/
noncomputable section
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees d) {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    (en : Piece (n+1) → Prop) (m : Piece (n+1) → ℝ)
    {b : ShiftMachine.Bundle} (v : Built d hx b)

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "Enabled" => WallAudit.Scheduled.enable 𝕘 (Near.feasible_gap hx) C v.P ht en m
local notation "Picked" => WallAudit.Scheduled.pick 𝕘 (Near.feasible_gap hx) C v.P ht en m
local notation "Other" => pairOnCut (T:=T) 𝕟 C v.P 𝕘 ht
local notation "Rule" => Witness.rule (T:=T) 𝕟 C 𝔼 𝕘 ht 𝕣 Enabled Other Picked

theorem chosen_retention {A : Register}
    (registered : Hierarchy (T:=T) 𝕟 hc hx C 𝔼 ht 𝕣 m A)
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ row ∈ solve ((A,b.1),(((input c,s),xs),(𝕣).val)),
      (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ D, D ∈ readFamily (n+1) row.2 ↔ D ∈ (ofBands d 𝕟).sets ∧
        procKeep (edgeVec (n+1) xs) 𝕣 Rule z D := by
  rw [← WallAudit.Scheduled.audit_retention 𝕘 (Near.feasible_gap hx) C v.P ht en m z hz.1]
  exact solve_covers (T:=T) 𝕟 hc hx C 𝔼 v.P ht 𝕣 m hl v.records registered hs hz

end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.chosen_retention
