import Reservations.SpokeAdvanceCheapPlan
import Reservations.RegionalCreditSites
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §12. Charge the lost side receipt and apply the disjoint edge
credit at the same site. The total and the local upper bound use the
same replacement plan. -/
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


def adjustedDue (H : (𝒵).Selection) (E : H.plan.Placed C) (W : Realized 𝕃 T)
    (far : Fin (𝕃).m → ℝ) (i : Fin (𝕃).m) :=
  actualDue rx hx C H E W far i + Cheap.due 𝕃 i - Cheap.take 𝕃 i

theorem adjustedDue_le (H : (𝒵).Selection) (E : H.plan.Placed C) (W : Realized 𝕃 T)
    (far : Fin (𝕃).m → ℝ) (i : Fin (𝕃).m) :
    adjustedDue rx hx C H E W far i ≤ actualDue rx hx C H E W far i := by
  unfold adjustedDue
  linarith only [Cheap.due_le_take 𝕃 i]

theorem adjusted_balance (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (far : Fin (𝕃).m → ℝ)
    (ok : FinalCredit C 𝕃 (𝕞) (Ω)) :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (Cheap.plan 𝕃 rx)) i) +
      gross_revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx -
      atSites 𝕃 (siteMargin 𝕃 (𝕔)) - (∑ i, Cheap.take 𝕃 i) -
      (∑ P, 𝔽 P) ≤
    (∑ i, adjustedDue rx hx C H E W far i) + 18.55 * Early.credit 𝕃 +
      14.55 * W.bonus + (∑ P, ℬ P) -
      firstReturns hc (𝔇) (HeadSite.childReturn 𝕃) - (poleCost:ℝ)*precision := by
  rw [Cheap.cost_sum rx H E far W]
  simp only [adjustedDue,sum_sub_distrib,sum_add_distrib]
  linarith only [site_balance rx hc hx C ht H E W far ok]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.adjusted_balance
