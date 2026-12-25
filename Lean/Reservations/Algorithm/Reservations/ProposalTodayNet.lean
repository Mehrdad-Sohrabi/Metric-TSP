import Reservations.ProposalTodayClearing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The remaining head charge after all closed-site transfers

High and medium sites use their original budgets. Every low site with
two assigned ends has paid the exterior charges. Only low sites with
at least one unassigned end can now have an additional adjustment.
The separate regional term concerns unlisted cells.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Reservations.Exterior.Proposals
open Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 8600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (rx : RationalData x)

def unassignedCost (i : Fin L.m) :=
  if lowOpen L i then
    omittedSite L i + (gamma:ℝ)/2*(extraMass L rx i (L.U i) + extraMass L rx i (L.V i))
  else 0

section Physical
variable (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable {p : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
  {q : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ}
  {t l w : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
local notation "𝒵" => fundedRequests 𝕃 p q t l w
local notation "𝔸" => supplement 𝕃 rx
local notation "𝕒" => rateMap (L:=𝕃) (bonusRate 𝕃 rx)
local notation "𝕞" => SiteRequests.extraAt (ExtraAttachments.pair rx (𝔸)) (𝒵) (ExtraAttachments.inc (𝔸))
local notation "Ω" => extraEnabled 𝕃 (ExtraAttachments.en rx (𝔸))

local notation "𝕐" => siteAdjustment hx C (Ω) (𝕞) (𝕒)

theorem net_adjustment (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (i : Fin (𝕃).m) :
    𝕐 i ((𝕃).U i) + 𝕐 i ((𝕃).V i) ≤ paidOmission 𝕃 i + unassignedCost 𝕃 rx i := by
  by_cases hz : ((𝕃).trial i).z < (k0:ℝ)
  · have h {U} (hu : U ∈ ((𝕃).step i).ends) :
        𝕐 i U ≤ 1.26*(gamma:ℝ)*min 0.36 (((𝕃).site i).outer U) +
          (gamma:ℝ)*extraMass 𝕃 rx i U/2 := by
      have hl := low_change C 𝕃 rx (Ω) ok hq hz (full _) hu
      rw [siteAdjustment,extraMass,leakAllowance]
      split
      · have hh := mul_nonneg HeadPole.gamma_nn
          (le_min (by norm_num : (0:ℝ) ≤ 0.36) (((𝕃).site i).outer_nn hx U))
        linarith only [hl,hh]
      linarith only [hl]
    have h₁ := h (U:=(𝕃).U i) (mem_insert_self _ _)
    have h₂ := h (U:=(𝕃).V i) (mem_insert_of_mem (mem_singleton_self _))
    by_cases ho : lowOpen 𝕃 i
    · rw [paidOmission,ite_eq_right (fun ht => ht.2 ho),unassignedCost,ite_eq_left ho,
        omittedSite,omittedCharge]
      change 𝕐 i _ + 𝕐 i _ ≤ 0 + (1.26*(gamma:ℝ)*
        (min 0.36 (((𝕃).site i).outer ((𝕃).U i)) + min 0.36 (((𝕃).site i).outer ((𝕃).V i))) + _)
      linarith only [h₁,h₂]
    rw [no_supplement 𝕃 rx ho] at h₁ h₂
    rw [paidOmission,ite_eq_left ⟨hz,ho⟩,unassignedCost,ite_eq_right ho,omittedSite,omittedCharge]
    change 𝕐 i _ + 𝕐 i _ ≤ 1.26*(gamma:ℝ)*
      (min 0.36 (((𝕃).site i).outer ((𝕃).U i)) + min 0.36 (((𝕃).site i).outer ((𝕃).V i))) + 0
    linarith only [h₁,h₂]
  have hn : ¬lowOpen 𝕃 i := fun h => hz h.1
  have h := adjustment_at rx hx C ok full hq hd i
  rw [adjustmentBudget,ite_eq_right hz] at h
  rw [paidOmission,ite_eq_right (fun ht => hz ht.1),unassignedCost,ite_eq_right hn,add_zero]
  exact h

theorem net_bound (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t) :
    adjustedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx -
      atSites 𝕃 (paidOmission 𝕃) ≤
    openTotal hc hx C ht (Ω) (𝕞) (𝕒) + atSites 𝕃 (unassignedCost 𝕃 rx) := by
  have valid : rateAllowed (L:=𝕃) (bonusRate 𝕃 rx) := fun i {U} _ => bonusRate_range 𝕃 rx i U
  have bound := to_sites hc hx C ht (Ω) (𝕞) (𝕒) ok (rate_allowed _ valid)
  have sites : siteAdjustments hx C (Ω) (𝕞) (𝕒) ≤
      atSites 𝕃 (paidOmission 𝕃) + atSites 𝕃 (unassignedCost 𝕃 rx) := by
    simp only [siteAdjustments,atSites,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (net_adjustment rx hx C ok full hq hd i)
      (sitePrice_nonneg 𝕃 i)
  rw [adjustedRemainder]
  linarith only [bound,sites]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.net_bound
