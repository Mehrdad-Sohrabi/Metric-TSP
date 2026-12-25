import Reservations.CloudCycleRatio
import Reservations.CloudJointDistant
import Reservations.CloudKruskalFeeRoom
import Reservations.CloudKruskalFeeFinal
import Reservations.CloudWallGatedGap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The reclaimed comparison uses one signed wall rebate. The stopping
rule and its cost can be chosen separately from the physical schedule.
The extra proposal allocation is used once in the exterior estimate. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 3500000
set_option maxRecDepth 11500

section Terminal
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
local notation "before" => retainedNeed 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en) (H.stopAt far)
open Review.Initial.Access.LowWalls
variable (m a : Piece (n+1) → ℝ)
local notation "onCell" => extraEnabled (𝕃) en
local notation "raised" => Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht (onCell) m a
local notation "enabled" => enable hc hx C ht (onCell) (raised)
local notation "selected" => pick hc hx C ht (onCell) (raised)
local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)



def gatedGain :=
  ∫ t in (0:ℝ)..1, terminalGain 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (onCell)
    (H.stopAt far) (rule) (fees) t

end Terminal

set_option maxHeartbeats 1800000 in
theorem Sparse.reclaim {n : ℕ} {c x : Vec (n+1)} {d : Bands c x}
    {hx : x ∈ subtourLP (n+1)} {L : d.Schedules hx} {T : Labels (n+1)}
    {W : Realized L T} {hc : IsMetric c} {rx : RationalData x}
    {full : ∀ R, (L.localPlan R).Full} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
    {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
    {H : (fundedRequests L p q t l w).Selection} {pay : Fin L.m → ℝ}
    {K₀ : Finset (Label (n+1))} {ht : IsKruskal (-c) K₀} {hn : 2 ≤ n} {unit : lpCost c x = 1}
    {saving total direct spare gain cost switch debt pole rem returned b : ℝ}
    (bad : UnfundedSites W hc rx full H far
      (extraRoom W hc rx hn unit ht saving + spare + (total - min total direct) +
        ((gamma:ℝ) * gain - cost)) pay debt)
    (compare : debt + returned + pole ≤
       (gamma:ℝ) * (gain + switch) + rem + total - min total direct + spare + b) :
    UnfundedSites W hc rx full H far (extraRoom W hc rx hn unit ht (saving+b) + pole)
      pay (rem + (gamma:ℝ) * switch + cost - returned) := by
  have eq : extraRoom W hc rx hn unit ht saving =
      extraRoom W hc rx hn unit ht (saving+b) + b := by
    unfold extraRoom
    ring
  intro S r packed
  linarith only [compare,eq,bad S r packed]

end Reservations.Manuscript
