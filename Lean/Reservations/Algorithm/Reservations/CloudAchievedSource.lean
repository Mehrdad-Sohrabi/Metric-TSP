import Reservations.CloudAchievedCharge
import Reservations.CloudAcyclicMate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Prices and refunds for each adjusted payment. The terms involve only
the given choices, and the inequalities do not assume any bound on the
optimal tour. -/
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
theorem actual_prices (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (hfar : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hp : MediumDirections 𝕃 p)
    (hpool : ∀ i, isMedium 𝕃 i →
      ((𝕃).localPlan ((𝕃).site i)).mediumPool ((𝕃).step i) (smallerEnd 𝕃 i) (p i))
    (hq : LowDirections 𝕃 rx q) (hdir : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w) (ws : SecondaryPaid 𝕃 rx w)

    (hadd : H.LowAdditional C ((Cheap.plan 𝕃 rx).far far) (Cheap.plan 𝕃 rx).inc
      ((Cheap.plan 𝕃 rx).en rx) ((Cheap.plan 𝕃 rx).pair rx))
    (hpair : pairFound 𝕃 C ((Cheap.plan 𝕃 rx).en rx) ((Cheap.plan 𝕃 rx).pair rx))
    (hpos : ∀ i, 0 < ((𝕃).trial i).x)
    (netpay : ∀ i, siteCharge 𝕃 (𝕃).sideCredit i + memberBill 𝕃 i -
      Paths.Global.improvement 𝕃 i ≤ (𝕔) i) :
    Sparse.Prices W (adjustedDue rx hx C H E W far) := by
  let L := 𝕃
  let B := Cheap.plan L rx
  have valid := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have initial := actualDue_le rx hx C H E W far full hq hdir valid netpay
  have actual (i : Fin L.m) :=
    (add_le_add (adjustedDue_le rx hx C H E W far i) le_rfl).trans (initial i)
  have sites (i : Fin L.m) (positive : 0 < adjustedDue rx hx C H E W far i) :
      pendingSite W i := by
    have h := (lt_add_of_pos_left _ positive).trans_le (actual i)
    have h₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 18.55) (Early.funds_nn L i)).trans_lt h
    have hz : (L.trial i).z < (k0:ℝ) := lt_of_not_ge fun hk =>
      h₀.not_ge (actual_upper_paid H E W hc hT hfar full hp hq hdir hl hw ws hpos hk)
    refine ⟨hz,Cheap.remaining_far H E W hc hT hfar full hp hq hdir hl hw ws hpos hz ?_⟩
    unfold adjustedDue at positive
    linarith only [positive,initial i]
  exact Sparse.prices H E W hc hT hfar full hq hdir hw sites actual

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.actual_prices
