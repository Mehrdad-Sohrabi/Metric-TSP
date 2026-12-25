import Reservations.CloudSecondaryCredit
import Reservations.CloudKruskalFeeMuteLow
import Reservations.RegionalCreditCheap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pass the unrounded low price through the actual physical plan. -/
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
theorem muted_low_fee (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (ha : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t) (hw : WitnessDirections 𝕃 w)
    (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (net : ∀ i, siteCharge 𝕃 (𝕃).sideCredit i + memberBill 𝕃 i -
      Paths.Global.improvement 𝕃 i ≤ (𝕔) i) (i : Fin (𝕃).m)
    (hz : ((𝕃).trial i).z < (k0:ℝ))
    (hn : ¬ (Cheap.plan 𝕃 rx).en rx i ((𝕃).V i))
    (hout : H.outgoing i ((𝕃).V i) + (Cheap.plan 𝕃 rx).far far i ((𝕃).V i) = 0)
    (hdiff : ((𝕃).trial i).z < mateDifference x ((𝕃).step i)) :
    adjustedDue rx hx C H E W far i + secondaryCredit W i + 18.55 * Early.funds 𝕃 i + sideReceipt 𝕃 i +
      (𝕃).price i * (componentFees 𝕃 i + (gamma:ℝ) * HeadT1.restore (Grid.excess x ((𝕃).V i))) ≤ 0 := by
  obtain ⟨hi,hk,hv,hf⟩ := muted_low_data H ha hq hw hz hout
  have paid := mul_le_mul_of_nonneg_left
    (muted_low_price H E ha full hq hw hi hk hv hf hn hdiff) (sitePrice_nonneg 𝕃 i)
  have initial := actualDue_le rx hx C H E W far full hq hd ok net i
  have reserve : siteReserve 𝕃 i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun h => h.2 hi),openOmission,
      ite_eq_right (fun h => h.2.1 hk),add_zero]
  have off : i ∉ Discount.activeSpokes 𝕃 rx :=
    fun h => ExtraAttachments.lowOpen_off hi (mem_filter.mp h).2.1
  have heq := fundedSupplement_rest rx H E far W i
  rw [reserve,mul_zero,add_zero] at initial
  simp only [Discount.rest,ite_eq_right off] at heq initial
  linarith only [adjustedDue_le rx hx C H E W far i,initial,heq,paid,secondaryCredit_le W hc hT i,
    spendable_nn W hc hT i]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.muted_low_fee
