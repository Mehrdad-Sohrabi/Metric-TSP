import Reservations.CloudSecondaryCredit
import Reservations.CloudCycleMedium
import Reservations.CloudAcyclicUpper
import Reservations.RegionalCreditCheap
import Reservations.RegionalCreditUpperLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Physical payment for the muted mate at upper sites -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount Manuscript
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x}
  {a : Fin L.m → ℝ} {C : ChildTrees D}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {T : Finset (Label (n+1))}
local notation "𝒵" => fundedRequests L p q t l w

theorem revised_mate_rest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hw : WitnessDirections L w)
    (hk : (k0:ℝ) ≤ (L.trial i).z) {b r : ℝ}
    (under : L.price i * (actualPrice rx H E a i + b) ≤ Discount.payment L rx i + r) :
    Discount.rest rx W (revisedPrice rx H E a (fundedSupplement L rx)) i +
      L.price i * siteReserve L i + sideReceipt L i +
      L.price i * b ≤ r := by
  have closed : ¬lowOpen L i := fun h => hk.not_gt h.1
  have reserve : siteReserve L i = 0 := by
    rw [siteReserve,paidOmission,ite_eq_right (fun h => hk.not_gt h.1),
      openOmission,ite_eq_right (fun h => closed h.1.1),add_zero]
  have reduce := extra_rest_le rx H E a (supplement_valid H hq hw) ht W closed
  have heq := fundedSupplement_rest rx H E a W i
  rw [Discount.payment] at under
  have paid : Discount.rest rx W (actualPrice rx H E a) i + L.price i * b ≤ r := by
    rw [Discount.rest]
    split at under <;> rename_i h
    · rw [ite_eq_left h]
      linarith only [under]
    · rw [ite_eq_right h]
      linarith only [under,spendable_nn W hc hT i]
  rw [reserve,mul_zero,add_zero]
  have rev : Discount.rest rx W (revisedPrice rx H E a (supplement L rx)) i ≤
      Discount.rest rx W (actualPrice rx H E a) i := by
    unfold Discount.rest
    rw [revised_closed H E a rx _ closed]
    exact reduce
  linarith only [rev,heq,paid,share_nn hc hT W i]

theorem upper_mate_margin (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p)
    (hpool : ∀ i, isMedium L i →
      (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i))
    (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (positive : ∀ i, 0 < (L.trial i).x)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i -
      Paths.Global.improvement L i ≤ countedSiteCost L rx p q t l i)
    (hk : (k0:ℝ) ≤ (L.trial i).z)
    (hout : H.outgoing i (L.V i) + (Cheap.plan L rx).far a i (L.V i) = 0)
    (hdiff : (L.trial i).z < mateDifference x (L.step i)) :
    L.price i * (actualPrice rx H E a i +
      (componentFees L i + (gamma:ℝ) * min (HeadT1.restore (Grid.excess x (L.V i)))
        (min (max 0 (mateDifference x (L.step i) - (L.trial i).z)) (removedVolume L C i)))) ≤
        Discount.payment L rx i +
          (Discount.mateSpoke L rx i + L.price i * siteMargin L (countedSiteCost L rx p q t l) i) := by
  have muted : H.outgoing i (L.V i) + farPortion L a i (L.V i) = 0 := by
    have h := (Cheap.valid H hq hw).bounds i (L.V i)
    rw [ExtraAttachments.far] at hout
    linarith only [h.1,h.2.1,hout,H.outgoing_nn i (L.V i),far_nonnegative ha i (L.V i)]
  rw [← add_assoc (actualPrice ..)]
  by_cases hi : highSingle L i
  · have h := high_mate_price H E ha full hp hq ht hl hw positive hi hdiff muted
    rw [← add_assoc (Discount.payment ..)]
    exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (sitePrice_nonneg L i) (sub_nonneg.mpr (net i))))
  have off : i ∉ Discount.activeSpokes L rx := fun h => hi (mem_filter.mp h).2.1
  rw [Discount.payment,ite_eq_right off,Discount.mateSpoke,ite_eq_right (fun h => off h.1),
    zero_add,zero_add]
  apply mul_le_mul_of_nonneg_left _ (sitePrice_nonneg L i)
  refine le_trans (add_le_add le_rfl ?_) (medium_mate_price H E ha full hpool ht hk hi hdiff muted)
  apply le_min (mul_le_mul_of_nonneg_left (min_le_left ..) gamma_nn)
  apply mul_le_mul_of_nonneg_left _ gamma_nn
  exact (min_le_right ..).trans ((min_le_left ..).trans_eq (max_eq_right (sub_nonneg.mpr hdiff.le)))

end Reservations.Assembly.Discount.Cutoff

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
theorem muted_upper_fee (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized 𝕃 T) (hT : Bands.Greedy (𝕃).priorityKey T)
    (ha : FarDirections 𝕃 far) (full : ∀ R, ((𝕃).localPlan R).Full)
    (hp : MediumDirections 𝕃 p)
    (hpool : ∀ i, isMedium 𝕃 i →
      ((𝕃).localPlan ((𝕃).site i)).mediumPool ((𝕃).step i) (smallerEnd 𝕃 i) (p i))
    (hq : LowDirections 𝕃 rx q) (hd : HighDirections 𝕃 t)
    (hl : CountDirections 𝕃 rx l) (hw : WitnessDirections 𝕃 w)
    (ok : FinalCredit C 𝕃 (𝕞) (Ω))
    (positive : ∀ i, 0 < ((𝕃).trial i).x)
    (net : ∀ i, siteCharge 𝕃 (𝕃).sideCredit i + memberBill 𝕃 i -
      Paths.Global.improvement 𝕃 i ≤ (𝕔) i) (i : Fin (𝕃).m)
    (hz : (k0:ℝ) ≤ ((𝕃).trial i).z)
    (_hn : ¬ (Cheap.plan 𝕃 rx).en rx i ((𝕃).V i))
    (hout : H.outgoing i ((𝕃).V i) + (Cheap.plan 𝕃 rx).far far i ((𝕃).V i) = 0)
    (hdiff : ((𝕃).trial i).z < mateDifference x ((𝕃).step i)) :
    adjustedDue rx hx C H E W far i + secondaryCredit W i + 18.55 * Early.funds 𝕃 i + sideReceipt 𝕃 i +
      (𝕃).price i * (componentFees 𝕃 i + (gamma:ℝ) * min (HeadT1.restore (Grid.excess x ((𝕃).V i)))
        (min (max 0 (mateDifference x ((𝕃).step i) - ((𝕃).trial i).z)) (removedVolume 𝕃 C i))) ≤
        Discount.mateSpoke 𝕃 rx i := by
  have a := adjustedDue_le rx hx C H E W far i
  rw [actualDue] at a
  have b : (𝕃).price i * (𝕐 i ((𝕃).U i) + 𝕐 i ((𝕃).V i)) ≤
      (𝕃).price i * siteReserve 𝕃 i :=
    mul_le_mul_of_nonneg_left (revised_adjustment rx hx C ok full hq hd i)
      (sitePrice_nonneg 𝕃 i)
  have g := revised_mate_rest H E W hc hT hq hd hw hz
    (upper_mate_margin H E ha full hp hpool hq hd hl hw positive net hz hout hdiff)
  linarith only [a,b,g,secondaryCredit_le W hc hT i]

end Physical
end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.muted_upper_fee
