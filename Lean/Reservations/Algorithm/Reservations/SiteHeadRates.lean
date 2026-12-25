import Reservations.MixedHeadMiddle
import Reservations.SiteHeadPart
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Regional charge at physical supplementary arrivals
The ordinary loss charge uses half the incoming credit and a half
price for the candidate term. At a remaining parent the full pole
estimate applies to the same loss matrix.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "𝕄" => site_lossCell hn C L hc hK (T := T) 𝕣 P
local notation "I" => incoming hn C 𝔼 hc hK (T := T) W 𝕣 P
local notation "J" => site_rowShare hn C L hc hK (T := T) 𝕣 P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕍" => HeadTripod.remaining L P
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W 𝕣 P
local notation "E" => Grid.excess x P.P


theorem site_extra :
    headCoeff * (F * (𝕄).extraDebit (poleFee P)) + savings L P ≤
      (∑ U ∈ (L.localPlan P).final, localExtra P U) + headCoeff * (F * candidateD L P) := by
  have eq : (𝕄).extraDebit (poleFee P) =
      ∑ U ∈ (L.localPlan P).final, extraUnit P U := rem_sum L P (extraUnit P)
  have h := extraDebit_paid hn C L hc hK (T := T) 𝕣 P
  rw [extraUnit_sum] at h
  rw [eq]
  exact h

def siteDelta :=
  headCoeff * 𝔻 - (∑ U ∈ (L.localPlan P).final, localExtra P U) +
    priceChange L (bestSplit L) P

theorem removed_full (ha : P.P ∈ L.removals) :
    siteDelta hn C L hc hK (T := T) P ≤ headCoeff * inbound C P.P - savings L P := by
  unfold siteDelta
  linarith only [mul_le_mul_of_nonneg_left (removed_first_bound hn C L hc hK (T := T) P ha)
    head_nn,localExtra_sum L P,best_nonpos L P]

theorem removed_half (hr : 𝕣 ∉ P.P) (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ inbound C P.P) (hi : ordinaryRange E m) :
    siteDelta hn C L hc hK (T := T) P ≤
      headCoeff * (inbound C P.P - m/2) + halfExtra E - savings L P := by
  have ht := best_half L P hr ha (half_range hi)
  have h := mul_le_mul_of_nonneg_left
    (removed_ordinary hn C L hc hK (T := T) P ha hm hi) head_nn
  have hd := site_extra hn C L hc hK (T := T) P
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (candidateD_nn L P) (F_le E)) head_nn
  unfold siteDelta halfExtra
  linarith only [ht,h,hd,hle,localExtra_sum L P]

theorem site_poles :
    siteDelta hn C L hc hK (T := T) P ≤
      headCoeff * (F * (candidateD L P +
        (𝕄).poleAmount (edgeGraph (C.tree P)) (poleFee P))) -
      savings L P + priceChange L (bestSplit L) P := by
  have hp := (𝕄).all_counts (child_connected C P) (poleFee P) (fun u _ => poleFee_nn P hx u)
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (F_nn (parent_excess_nn P hx))) head_nn
  have hd := site_extra hn C L hc hK (T := T) P
  rw [siteDelta,site_loss_eq]
  linarith only [h,hd]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.removed_half
#print axioms Reservations.Laminar.HeadSite.site_poles
