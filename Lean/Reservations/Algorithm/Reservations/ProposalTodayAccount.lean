import Reservations.ProposalTodayBound
import Reservations.ProposalTodaySelection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The exact head comparison at site requests with fractional activation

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

def changeTotal :=
  ∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * changeAt C 𝕃 en m a U

theorem adjusted_price (stop : Piece (n+1) → Prop)
    (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (choices : ∀ U ∈ (𝕃).removals, Small.Survivor.Choice (Grid.excess x U) (a U))
    (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    retainedCharge hc hx C ht en stop (tourOpt c) - atSites 𝕃 (memberBill 𝕃) ≤
      sumHeads hc hx C ht en m a + changeTotal hc hx C en m a +
        (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + (R:ℝ)*(𝕃).art := by
  have eq : (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U *
      (retainedNet C 𝕃 (𝕀) en stop U - claim x (𝕀) (𝕓) U)) =
      (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * (retainedNet C 𝕃 m en stop U -
          claim x m a U)) + changeTotal hc hx C en m a := by
    rw [changeTotal,← sum_add_distrib]
    refine sum_congr rfl fun U hU => ?_
    rw [mixed_endpoint C 𝕃 en m a ok stop (mem_inter.mp hU).2,mul_add]
  have h := active_price hc hx C ht en stop (𝕀) (𝕓)
    (enlarged_ok C 𝕃 en m ok) (mixed_ok C 𝕃 en m a ok ha) (tourOpt c)
  rw [eq] at h
  have p := mixed_remainder hc hx C ht en m a ok ha choices hn2 unit
  linarith only [h,p]

def adjustedRemainder (Z : SiteRequests 𝕃)
    (inc : Fin (𝕃).m → Piece (n+1) → ℝ) (live : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x) :=
  sumHeads hc hx C ht (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (bonusRate 𝕃 rx)) +
  changeTotal hc hx C (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (bonusRate 𝕃 rx))

theorem adjusted_pair {Z : SiteRequests 𝕃} (H : Z.Selection)
    (far inc : Fin (𝕃).m → Piece (n+1) → ℝ)
    (live : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair : Fin (𝕃).m → Piece (n+1) → ℝ) (rx : RationalData x)
    (ha : H.LowAdditional C far inc live pair) (P : pairFound 𝕃 C live pair)
    (bonus : Fin (𝕃).m → ℝ)
    (hb : ∀ i, bonus i ≤ lowBonus (bonusRate 𝕃 rx) Z inc pair i ((𝕃).U i) +
      lowBonus (bonusRate 𝕃 rx) Z inc pair i ((𝕃).V i))
    (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    extraCharge hc hx C ht H far live (tourOpt c) - atSites 𝕃 (memberBill 𝕃) ≤
    adjustedRemainder hc hx C ht Z inc live pair rx +
      atSites 𝕃 (fun i => H.enabledNet far live (fun i U => inc i U + pair i U) i -
        bonus i - H.lowRefund far live i) + (R:ℝ)*(𝕃).art := by
  have hr : rateAllowed (L:=𝕃) (bonusRate 𝕃 rx) := fun i {U} _ => bonusRate_range 𝕃 rx i U
  have h := adjusted_price hc hx C ht (extraEnabled 𝕃 live) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) (bonusRate 𝕃 rx)) (H.stopAt far) (H.extra_valid live pair inc far ha P)
    (rate_allowed _ hr) (fun U hm => actual_head_column 𝕃 rx hm) hn2 unit
  have h' := H.extra_sites far inc live pair (bonusRate 𝕃 rx) ha hr hc bonus hb
  let b := fun i => H.enabledNet far live (fun i U => inc i U + pair i U) i - bonus i
  have eq : atSites 𝕃 (fun i => b i - H.lowRefund far live i) =
      atSites 𝕃 b - atSites 𝕃 (H.lowRefund far live) := by
    simp only [atSites,mul_sub,sum_sub_distrib]
  dsimp only [b] at eq
  rw [eq,extraCharge,adjustedRemainder]
  linarith only [h,h']

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.adjusted_pair
