import CloudKeepCheckedPolicy
import Reservations.CloudCheckedDebt
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Equivalence of the computed and analytical tests for every threshold -/
noncomputable section
namespace Reservations.Paper.Keep.Checked
open TSPGap RecursiveTSP Finset Classical Column Grid Bands Laminar
open HeadTripod HeadSite HeadSite.Access Review.Initial.Access
open Assembly Assembly.SiteRequests.Selection
set_option maxHeartbeats 2700000
set_option maxRecDepth 12500

variable {n : ℕ} {c x : Vec (n+1)} {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (en : Fin (Schedules.provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
    (m a : Piece (n+1) → ℝ)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => Schedules.provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
local notation "cells" => extraEnabled (𝕃) en
local notation "raised" => LowWalls.gated hc hx C ht (cells) m a
local notation "enabled" => LowWalls.enable hc hx C ht (cells) (raised)
local notation "selected" => LowWalls.pick hc hx C ht (cells) (raised)
local notation "other" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht

theorem rule_executed
    (ok : FinalCredit C (𝕃) m (cells)) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    rule hc hx C (𝕃) ht (cells) m =
      Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (enabled) (other) (selected) := by
  apply rule_activation hc hx C ht (cells) m (raised) rfl
  funext U
  apply propext
  rw [Manuscript.audit_gate hc hx C ht en m a ok ha U]
  constructor
  · rintro ⟨P,rfl,hL,common⟩
    exact ⟨P,rfl,⟨P,rfl,hL⟩,common⟩
  rintro ⟨P,rfl,⟨R,h,hL⟩,common⟩
  obtain rfl : R = P := Bands.Region.P_injective h
  exact ⟨R,rfl,hL,common⟩

end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.rule_executed
