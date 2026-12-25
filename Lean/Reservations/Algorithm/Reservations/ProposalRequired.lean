import Reservations.ProposalAutomatic
import Reservations.SiteExtraPrice
import Reservations.JointBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The §8 proposal saving in the actual forest-budget comparison
The measured remainder depends on the LP, original regions, contact
allocations and printed coefficients. Its definition has no tour optimum,
sampled tree law, or externally supplied list.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

def extraRemainder (Z : SiteRequests 𝕃)
    (inc : Fin (𝕃).m → Piece (n+1) → ℝ) (en : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x) :=
  measuredRemainder hc hx C ht (extraEnabled 𝕃 en) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (bonusRate 𝕃 rx))

theorem extra_remainder (Z : SiteRequests 𝕃)
    (inc : Fin (𝕃).m → Piece (n+1) → ℝ) (en : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x)
    (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    extraBalance hc hx C ht Z inc en pair (bonusRate 𝕃 rx) (tourOpt c) ≤
      extraRemainder hc hx C ht Z inc en pair rx := by
  refine automatic_remainder hc hx C ht (extraEnabled 𝕃 en) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (bonusRate 𝕃 rx)) hn2 unit ?_
  have valid : rateAllowed (L:=𝕃) (bonusRate 𝕃 rx) := fun i {U} _ => bonusRate_range 𝕃 rx i U
  exact fun U hm => (rate_allowed _ valid U hm).1

theorem reduce_required (Z : SiteRequests 𝕃)
    (inc : Fin (𝕃).m → Piece (n+1) → ℝ) (en : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x)
    (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    {T : Finset (Label (n+1))} {W : Realized 𝕃 T} (F : Discount.ForestPlan rx W)
    {H D₀ : ℝ} {S R : ConnectorQuote c x} {cost : Fin (𝕃).m → ℝ} {child : ℝ}
    (due : F.Required hc H D₀ S R cost (extraRemainder hc hx C ht Z inc en pair rx) child) :
    F.Required hc H D₀ S R cost
      (extraBalance hc hx C ht Z inc en pair (bonusRate 𝕃 rx) (tourOpt c)) child := by
  exact le_trans (add_le_add (add_le_add (sub_le_sub
    (add_le_add le_rfl (extra_remainder hc hx C ht Z inc en pair rx hn2 unit)) le_rfl)
    le_rfl) le_rfl) due

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.reduce_required
