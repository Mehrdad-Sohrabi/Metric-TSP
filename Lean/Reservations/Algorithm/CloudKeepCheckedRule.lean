import CloudKeepActivation
import Reservations.CloudCycleCheckedRule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The screened policy with a schedule and incoming credit -/
noncomputable section
namespace Reservations.Paper.Keep.Checked
open TSPGap RecursiveTSP Finset Classical Column Grid Bands Laminar
open HeadTripod HeadSite HeadSite.Access Laminar.WallAudit.Scheduled
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} (hc : IsMetric c)
    (hx : x ∈ subtourLP (n+1)) (C : ChildTrees d) (M : d.Schedules hx)
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (en : Piece (n+1) → Prop) (m : Piece (n+1) → ℝ)
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "Original" => enlarged C M en m
local notation "Computed" => Flex.offered C M 𝕣 en m

def loss (D : Piece (n+1)) : Prop :=
  ∃ P : d.Region, P.P = D ∧
    Grid.excess x D ≤ (actual (T:=K₀) 𝕟 C M hc ht en P).loss

def rule : RetRule (n+1) :=
  WallAudit.Checked.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
    (WallAudit.Checked.due hc hx C M ht (loss hc hx C M ht en))
    (enable hc hx C M ht en Original) (pairOnCut (T:=K₀) 𝕟 C M hc ht)
    (pick hc hx C M ht en Original)

theorem coverage (ok : Laminar.HeadSite.Access.FinalCredit C M m en)
    {z : ℝ} (hz : 0 ≤ z) :
    procKeep x 𝕣 (WallAudit.Checked.wall (T:=K₀) 𝕟 C 𝔼 M hc ht 𝕣 Computed
        (loss hc hx C M ht en)) z =
      procKeep x 𝕣 (rule hc hx C M ht en m) z := by
  rw [WallAudit.Checked.audit_retention hc hx C M ht en Computed _ z hz,
    Flex.enable_eq C M hc ht en m ok, Flex.pick_eq C M hc ht en m ok]
  rfl

end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.coverage
