import Reservations.RegionalCreditCheap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]



/-! Exact site price before the exterior listing. A change of proposal
parent can consume the unused part of the site allowance. Carry that
amount only once and keep the same placement in the direct estimate. -/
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
def siteSlack (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) :=
  gross_openTotal hc hx C ht en m a + siteAdjustments hx C en m a -
    (gross_sumHeads hc hx C ht en m a + changeTotal hc hx C en m a)

def listingSlack (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) :=
  gross_sumHeads hc hx C ht en m a -
    grossBalance hc hx C ht en (enlarged C 𝕃 en m) (mixedRate C 𝕃 en m a) (tourOpt c)

theorem siteSlack_nonneg (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
    (ok : FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ siteSlack hc hx C ht en m a :=
  sub_nonneg.mpr (gross_to_sites hc hx C ht en m a ok ha)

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


private theorem site_balance_exact (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (far : Fin (𝕃).m → ℝ)
    :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (𝔸)) i) +
      gross_revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx -
      atSites 𝕃 (siteMargin 𝕃 (𝕔)) -
      (∑ P, 𝔽 P) + siteSlack hc hx C ht (Ω) (𝕞) (𝕒) ≤
    (∑ i, actualDue rx hx C H E W far i) + 18.55 * Early.credit 𝕃 +
      14.55 * W.bonus + (∑ P, ℬ P) -
      firstReturns hc (𝔇) (HeadSite.childReturn 𝕃) - (poleCost:ℝ)*precision := by
  have reg := balance_sum hc hx C ht (Ω) (𝕞) (𝕒)
  simp only [gross_revisedRemainder,atSites,actualDue,sum_sub_distrib,sum_add_distrib]
  rw [← mul_sum,← mul_sum,Early.credit]
  have hb : (∑ i, shareAt W i) = W.bonus := rfl
  rw [hb]
  simp only [siteSlack,siteAdjustments,atSites]
  linarith only [reg]

theorem adjusted_balance_exact (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (far : Fin (𝕃).m → ℝ)
    :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (Cheap.plan 𝕃 rx)) i) +
      gross_revisedRemainder hc hx C ht (𝒵) (𝔸).inc ((𝔸).en rx) ((𝔸).pair rx) rx -
      atSites 𝕃 (siteMargin 𝕃 (𝕔)) - (∑ i, Cheap.take 𝕃 i) -
      (∑ P, 𝔽 P) + siteSlack hc hx C ht (Ω) (𝕞) (𝕒) ≤
    (∑ i, adjustedDue rx hx C H E W far i) + 18.55 * Early.credit 𝕃 +
      14.55 * W.bonus + (∑ P, ℬ P) -
      firstReturns hc (𝔇) (HeadSite.childReturn 𝕃) - (poleCost:ℝ)*precision := by
  rw [Cheap.cost_sum rx H E far W]
  simp only [adjustedDue,sum_sub_distrib,sum_add_distrib]
  linarith only [site_balance_exact rx hc hx C ht H E W far]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.adjusted_balance_exact
