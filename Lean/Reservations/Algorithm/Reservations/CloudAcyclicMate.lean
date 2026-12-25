import Reservations.CloudAcyclicMatePay
import Reservations.CloudKruskalFeeMute
import Reservations.CloudCycleUpper
import Reservations.CloudKruskalFeeFinal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Simultaneous payment of the secondary credit and the muted mate charge -/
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


include hc in
theorem adjusted_with_mate (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (ha : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hp : MediumDirections 𝕃 p)
    (hpool : ∀ i, isMedium 𝕃 i →
      ((𝕃).localPlan ((𝕃).site i)).mediumPool ((𝕃).step i) (smallerEnd 𝕃 i) (p i))
    (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w) (secondary : SecondaryPaid 𝕃 rx w)
     (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (positive : ∀ i, 0 < ((𝕃).trial i).x)
    (net : ∀ i, siteCharge 𝕃 (𝕃).sideCredit i + memberBill 𝕃 i -
      Paths.Global.improvement 𝕃 i ≤ (𝕔) i) (i : Fin (𝕃).m) :
    0.062563 * (𝕃).price i * (((𝕃).step i).increase ((𝕃).site i):ℝ) + secondaryCredit W i +
      (𝕃).price i * H.mateFee C ((Cheap.plan 𝕃 rx).far far) ((Cheap.plan 𝕃 rx).en rx) i ≤
      max 0 (-adjustedDue rx hx C H E W far i) +
        (Discount.spokeFee 𝕃 rx i + Discount.mateSpoke 𝕃 rx i) := by
  exact H.mate_fee_total C _ _ rx (i:=i) (full _) (side_receipt_nn 𝕃 i)
    (adjusted_on_secondary_credit rx hc hx C H E W hT ha full hp hq hd hl hw secondary ok positive net i)
    (muted_low_fee rx hc hx C H E W hT ha full hq hd hw ok net i)
    (muted_upper_fee rx hc hx C H E W hT ha full hp hpool hq hd hl hw ok positive net i)

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.adjusted_with_mate
