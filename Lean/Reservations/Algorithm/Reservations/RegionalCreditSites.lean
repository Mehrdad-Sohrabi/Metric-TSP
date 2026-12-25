import Reservations.SpokeAdvanceEarlyLayers
import Reservations.RegionalCreditExact
import Reservations.RegionalCreditBalance
import Reservations.SpokeAdvanceSupplementPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Transfer the actual incoming returns and the extra outgoing contacts
to the site inequality before applying any cover. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Reservations.Exterior.Proposals
open Bands.Region.Schedule
set_option maxHeartbeats 4800000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (rx : RationalData x)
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
local notation "𝔸" => fundedSupplement 𝕃 rx
local notation "𝕒" => rateMap (L:=𝕃) (revisedRate 𝕃 rx)
local notation "𝕞" => SiteRequests.extraAt (ExtraAttachments.pair rx (𝔸)) (𝒵) (ExtraAttachments.inc (𝔸))
local notation "Ω" => extraEnabled 𝕃 (ExtraAttachments.en rx (𝔸))

local notation "𝕐" => siteAdjustment hx C (Ω) (𝕞) (𝕒)

variable {T : Finset (Label (n+1))} {far : Fin (provided (ProjectionBound.band c x s hs) hx).m → ℝ}
open Discount.Cutoff Manuscript


local notation "𝔽" => fundedAt hc hx C ht (Ω) (𝕞) (𝕒)
local notation "ℬ" => regionBalance hc hx C ht (Ω) (𝕞) (𝕒)

local notation "𝕔" => countedSiteCost 𝕃 rx p q t l

/-- Use both actual end adjustments, and restore the amount that was
lost in rounding the site charge to its tariff. -/
def actualDue (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (far : Fin (𝕃).m → ℝ) (i : Fin (𝕃).m) :=
  Discount.rest rx W (revisedPrice rx H E far (𝔸)) i +
    (𝕃).price i * (𝕐 i ((𝕃).U i) + 𝕐 i ((𝕃).V i)) -
    (𝕃).price i * siteMargin 𝕃 (𝕔) i - 14.55 * shareAt W i - 18.55 * Early.funds 𝕃 i

theorem actualDue_le (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (far : Fin (𝕃).m → ℝ)
    (full : ∀ R, ((𝕃).localPlan R).Full) (hq : LowDirections 𝕃 rx q)
    (hd : HighDirections 𝕃 t) (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (net : ∀ i, siteCharge 𝕃 (𝕃).sideCredit i + memberBill 𝕃 i -
      Paths.Global.improvement 𝕃 i ≤ (𝕔) i) (i : Fin (𝕃).m) :
    actualDue rx hx C H E W far i + 18.55 * Early.funds 𝕃 i ≤
      Discount.rest rx W (revisedPrice rx H E far (𝔸)) i +
      (𝕃).price i * siteReserve 𝕃 i - 14.55 * shareAt W i := by
  rw [actualDue,sub_add_cancel]
  have nn := sitePrice_nonneg 𝕃 i
  refine sub_le_sub ((sub_le_self _ ?_).trans (add_le_add le_rfl ?_)) le_rfl
  · exact mul_nonneg nn (sub_nonneg.mpr (net i))
  exact mul_le_mul_of_nonneg_left (revised_adjustment rx hx C ok full hq hd i) nn

include hc in
theorem covered_sites (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (ha : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hp : MediumDirections 𝕃 p) (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w) (secondary : SecondaryPaid 𝕃 rx w)
    (positive : ∀ i, 0 < ((𝕃).trial i).x) (i : Fin (𝕃).m) :
    Discount.rest rx W (revisedPrice rx H E far (𝔸)) i + (𝕃).price i * siteReserve 𝕃 i -
      14.55 * shareAt W i + sideReceipt 𝕃 i ≤ netBill rx H far W i := by
  have paid := final_revised_rest H E W hc hT ha full hp hq hd hl hw secondary positive i
  rw [← fundedSupplement_rest rx H E far W i] at paid
  rw [netBill]
  linarith only [paid]

/-- Positive and negative balances are summed before testing a cover. -/
theorem site_balance (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (far : Fin (𝕃).m → ℝ)
    (ok : FinalCredit C 𝕃 (𝕞) (Ω)) :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (𝔸)) i) +
      gross_revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx -
      atSites 𝕃 (siteMargin 𝕃 (𝕔)) -
      (∑ P, 𝔽 P) ≤
    (∑ i, actualDue rx hx C H E W far i) + 18.55 * Early.credit 𝕃 +
      14.55 * W.bonus + (∑ P, ℬ P) -
      firstReturns hc (𝔇) (HeadSite.childReturn 𝕃) - (poleCost:ℝ)*precision := by
  have valid : rateAllowed (L:=𝕃) (revisedRate 𝕃 rx) := fun i {U} _ => revised_range 𝕃 rx i U
  have reg := regional_balance_bound hc hx C ht (Ω) (𝕞) (𝕒) ok (rate_allowed _ valid)
  simp only [gross_revisedRemainder,atSites,actualDue,sum_sub_distrib,sum_add_distrib]
  rw [← mul_sum,← mul_sum,Early.credit]
  have hb : (∑ i, shareAt W i) = W.bonus := rfl
  rw [hb]
  rw [siteAdjustments,atSites] at reg
  linarith only [reg]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.site_balance
