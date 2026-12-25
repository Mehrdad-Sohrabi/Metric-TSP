import Reservations.HeadDropCases
import Reservations.SiteHeadOrdinary
import Reservations.SiteHeadTraffic
import Reservations.SiteHeadMatrix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The physical loss matrix on an attachment
The upper bound on the sum of the normalized rows holds before
the first drop. This is why the incoming credit can be drawn
from the actual labels and need not be a parameter of the matrix.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 850000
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

theorem removed_mass (ha : P.P ∈ L.removals) :
    (∑ r ∈ (𝕄).live, (𝕄).mass r) ≤ inbound C P.P := by
  change ∑ r, ∑ v ∈ 𝕍, J r (P.kid v) / F ≤ _
  rw [sum_comm]
  simp_rw [← sum_div,site_rowShare_sum]
  rw [rem_sum L P I]
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with h|h
  · rw [← h,div_zero]
    exact inbound_nn C hx _
  have hin := removed_incoming hn C L hc hK (T := T) W 𝕣 P (site_prefers C L hc hK 𝕣) ha
  rw [incoming_total] at hin
  exact (div_le_iff₀ h).mpr ((sum_le_sum_of_subset_of_nonneg (L.localPlan P).final_sub
    (fun U _ _ => HeadT1.incoming_nn hn C 𝔼 hc hK W 𝕣 P U)).trans hin)

theorem removed_first_bound (ha : P.P ∈ L.removals) :
    𝔻 ≤ inbound C P.P := by
  have hm := (𝕄).total (inbound C P.P) (removed_mass hn C L hc hK P ha)
  have h0 : 0 ≤ ∑ i ∈ (𝕄).live, (𝕄).kept i := sum_nonneg (𝕄).keep_nn
  rw [site_loss_eq]
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h0).trans hm)
    (F_nn (parent_excess_nn P hx))).trans
      (mul_le_of_le_one_left (inbound_nn C hx _) (F_le _))

theorem removed_ordinary (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ inbound C P.P) (hi : ordinaryRange E m) :
    𝔻 ≤ inbound C P.P - m/2 + F*((𝕄).extraDebit (poleFee P))/2 := by
  have h := (𝕄).ordinary_part (removed_mass hn C L hc hK P ha) hm (range_ordinary hi)
  have hh := (𝕄).fee_le_extra (poleFee P) (fun u _ => poleFee_nn P hx u)
  have hf := F_nn (parent_excess_nn P hx)
  have hn' : 0 ≤ inbound C P.P - m/2 := by linarith only [hm,inbound_nn C hx P.P]
  rw [site_loss_eq]
  linarith only [mul_le_mul_of_nonneg_left h hf,mul_le_mul_of_nonneg_left hh hf,
    mul_le_of_le_one_left hn' (F_le E)]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.removed_ordinary
