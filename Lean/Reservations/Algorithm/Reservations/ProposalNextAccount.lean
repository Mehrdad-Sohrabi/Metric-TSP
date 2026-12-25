import Reservations.ProposalNextRate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The activated head bill with the ordinary and assigned site columns

Replace the old measured remainder by the sum of unlisted deficits,
assigned leak charges and the signed change at arrivals. Neither the
tour optimum nor any chosen tree law occurs in this account.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
open Exterior.Proposals
set_option maxHeartbeats 5700000
set_option maxRecDepth 8900
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
def revisedRemainder (Z : SiteRequests 𝕃)
    (inc : Fin (𝕃).m → Piece (n+1) → ℝ) (live : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x) :=
  sumHeads hc hx C ht (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (revisedRate 𝕃 rx)) +
  changeTotal hc hx C (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (revisedRate 𝕃 rx))

theorem revised_pair {Z : SiteRequests 𝕃} (H : Z.Selection)
    (far inc : Fin (𝕃).m → Piece (n+1) → ℝ)
    (live : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x)
    (ha : H.LowAdditional C far inc live pair) (P : pairFound 𝕃 C live pair)
    (bonus : Fin (𝕃).m → ℝ)
    (hb : ∀ i, bonus i ≤ lowBonus (revisedRate 𝕃 rx) Z inc pair i ((𝕃).U i) +
      lowBonus (revisedRate 𝕃 rx) Z inc pair i ((𝕃).V i))
    (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    extraCharge hc hx C ht H far live (tourOpt c) - atSites 𝕃 (memberBill 𝕃) ≤
    revisedRemainder hc hx C ht Z inc live pair rx +
      atSites 𝕃 (fun i => H.enabledNet far live (fun i U => inc i U + pair i U) i -
        bonus i - H.lowRefund far live i) + (R:ℝ)*(𝕃).art := by
  have hr : rateAllowed (L:=𝕃) (revisedRate 𝕃 rx) := fun i {U} _ => revised_range 𝕃 rx i U
  have h := adjusted_price hc hx C ht (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (revisedRate 𝕃 rx)) (H.stopAt far) (H.extra_valid live pair inc far ha P)
    (rate_allowed _ hr) (fun U hm => revised_column 𝕃 rx hm) hn2 unit
  have h' := H.extra_sites far inc live pair (revisedRate 𝕃 rx) ha hr hc bonus hb
  let b := fun i => H.enabledNet far live (fun i U => inc i U + pair i U) i - bonus i
  have eq : atSites 𝕃 (fun i => b i - H.lowRefund far live i) =
      atSites 𝕃 b - atSites 𝕃 (H.lowRefund far live) := by
    simp only [atSites,mul_sub,sum_sub_distrib]
  dsimp only [b] at eq
  rw [eq,extraCharge,revisedRemainder]
  linarith only [h,h']

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.revised_pair
