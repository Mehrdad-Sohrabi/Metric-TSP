import Reservations.WallJointSlack
import Reservations.WallChainActivePrice
import Reservations.ProposalNextGrossAccount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Carry the additional head premium through the gross
proposal payment, including the enlarged mark, mixed rate,
selected pair schedule and low refund in the objective. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en stop : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

private theorem combine_augmented_prices {δ s r b a f p q g z c t e : ℝ}
    (h₁ : δ+s ≤ r+b+a) (h₂ : b+f ≤ p)
    (h₃ : q+g+e ≤ δ-z+f-c+t) (h₄ : r ≤ z+g) :
    q+s+e ≤ a-c+p+t := by
  linarith only [h₁,h₂,h₃,h₄]

theorem gross_active_price_with_walls (ok : FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) +
      grossSavings (c:=c) (s:=s) (hs:=hs) hx +
        (gamma:ℝ)*ChainWalls.paidExtra (T:=K₀) 𝕟 C 𝕃 hc ht en ≤
      grossBalance hc hx C ht en m a β +
        (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + (R:ℝ)*(𝕃).art := by
  have h₁ := gross_sum_delta 𝕟 C 𝕃 hc ht (T := K₀) m en a ok ha
  have h₂ := sum_le_sum (s := members c ∩ (𝕃).removals)
    fun _ hU => activated_transfer 𝕟 C 𝕃 hc ht (T:=K₀) m en stop a ok hU
  conv_rhs at h₂ => rw [sum_add_distrib,← mul_sum,neutral,mul_zero,add_zero]
  rw [sum_add_distrib] at h₂
  have h₃ := activation_price_with_walls hc hx C ht en stop m a ok ha β
  have h₄ := rate_sum (s:=s) (hs:=hs) hc hx
  unfold activatedBalance activatedChange at h₃
  unfold grossBalance grossSavings gross_perRegion
  exact combine_augmented_prices h₁ h₂ h₃ h₄


end Reservations.Review.Initial.Access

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

theorem gross_adjusted_price_with_walls (stop : Piece (n+1) → Prop)
    (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    retainedCharge hc hx C ht en stop (tourOpt c) - atSites 𝕃 (memberBill 𝕃) +
      grossSavings (c:=c) (s:=s) (hs:=hs) hx +
        (gamma:ℝ)*ChainWalls.paidExtra (T:=K₀) (Nat.succ_pos n) C 𝕃 hc ht en +
        listingSlack hc hx C ht en m a ≤
      gross_sumHeads hc hx C ht en m a + changeTotal hc hx C en m a +
        (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + (R:ℝ)*(𝕃).art := by
  have eq : (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U *
      (retainedNet C 𝕃 (𝕀) en stop U - claim x (𝕀) (𝕓) U)) =
      (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + changeTotal hc hx C en m a := by
    rw [changeTotal,← sum_add_distrib]
    refine sum_congr rfl fun U hU => ?_
    rw [mixed_endpoint C 𝕃 en m a ok stop (mem_inter.mp hU).2,mul_add]
  have h := gross_active_price_with_walls hc hx C ht en stop (𝕀) (𝕓)
    (enlarged_ok C 𝕃 en m ok) (mixed_ok C 𝕃 en m a ok ha) (tourOpt c)
  rw [eq] at h
  unfold listingSlack
  linarith only [h]


theorem gross_revised_pair_with_walls {Z : SiteRequests 𝕃} (H : Z.Selection)
    (far inc : Fin (𝕃).m → Piece (n+1) → ℝ)
    (live : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x)
    (ha : H.LowAdditional C far inc live pair) (P : pairFound 𝕃 C live pair)
    (bonus : Fin (𝕃).m → ℝ)
    (hb : ∀ i, bonus i ≤ lowBonus (revisedRate 𝕃 rx) Z inc pair i ((𝕃).U i) +
      lowBonus (revisedRate 𝕃 rx) Z inc pair i ((𝕃).V i))
    :
    extraCharge hc hx C ht H far live (tourOpt c) - atSites 𝕃 (memberBill 𝕃) +
      (gamma:ℝ)*ChainWalls.paidExtra (T:=K₀) (Nat.succ_pos n) C 𝕃 hc ht (extraEnabled 𝕃 live) +
      listingSlack hc hx C ht (extraEnabled 𝕃 live) (Z.extraAt pair inc)
        (rateMap (L:=𝕃) (revisedRate 𝕃 rx)) ≤
    gross_revisedRemainder hc hx C ht Z inc live pair rx +
      atSites 𝕃 (fun i => H.enabledNet far live (fun i U => inc i U + pair i U) i -
        bonus i - H.lowRefund far live i) + (R:ℝ)*(𝕃).art := by
  have hr : rateAllowed (L:=𝕃) (revisedRate 𝕃 rx) := fun i {U} _ => revised_range 𝕃 rx i U
  have h := gross_adjusted_price_with_walls hc hx C ht (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (revisedRate 𝕃 rx)) (H.stopAt far) (H.extra_valid live pair inc far ha P)
    (rate_allowed _ hr)
  have h' := H.extra_sites far inc live pair (revisedRate 𝕃 rx) ha hr hc bonus hb
  let b := fun i => H.enabledNet far live (fun i U => inc i U + pair i U) i - bonus i
  have eq : atSites 𝕃 (fun i => b i - H.lowRefund far live i) =
      atSites 𝕃 b - atSites 𝕃 (H.lowRefund far live) := by
    simp only [atSites,mul_sub,sum_sub_distrib]
  dsimp only [b] at eq
  rw [eq,extraCharge,gross_revisedRemainder]
  linarith only [h,h']


end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_revised_pair_with_walls
