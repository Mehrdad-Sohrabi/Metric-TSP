import Reservations.SpokeAdvanceReversePayment
import Reservations.SpokeAdvanceReversePool
import Reservations.ProposalNextSolePaid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The reverse primary site with actual incoming credit (§12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
variable {a : Fin L.m → ℝ}

theorem wide_aggregate (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (a : Fin L.m → ℝ) (A : ExtraAttachments L) (h : soleReverse L i)
    (hv : reverseWindow L rx i) :
    revisedPrice rx H E a A i + (gamma:ℝ)/2 * q i (largerEnd L i) ≤
      residualLow L rx i (q i) +
      revisedNet rx H a A i (L.U i) + revisedNet rx H a A i (L.V i) := by
  rw [revisedPrice,countedSiteCost,enabledNet,lowRefund]
  unfold revisedNet extraAdd
  linarith only [wide_settlement H E full hq h hv,assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem wide_revised_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleReverse L i) (hv : reverseWindow L rx i) :
    revisedPrice rx H E a (supplement L rx) i + (Sites.chosen (exactRate L rx i):ℝ) +
      (gamma:ℝ)/2 * q i (largerEnd L i) ≤ reverseDue L rx i := by
  have hs := h.2.2.1
  have h1 := revised_reverse_needy H ha hq hw h hs
  have h2 := reverse_partner H ha hq hw h
  have h3 := wide_base rx h hv (q i (largerEnd L i))
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [large_net_eq rx H a (supplement L rx) i h.2.1] at h5
  have h6 := wide_aggregate H E full hq a (supplement L rx) h hv
  have cap : ((min 0.084 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      needyCap L i := by
    rw [needyCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.084:ℚ):ℝ) = 0.084 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (reverse_large rx h).not_ge,
    ite_eq_right Bool.false_ne_true,Sites.Low.needCredit,Rat.cast_add,Rat.cast_add,Rat.cast_add,
    cap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    lowMembers,Rat.cast_add,Rat.cast_mul,memberBill_ordered] at h6
  have hm := Grid.sc_le (min_le_right Sites.G
    (Sites.G₂credit + Sites.Pb (exactRate L rx i) (exactLarge L rx i)))
  rw [Rat.cast_add] at hm
  rw [hs] at h2
  rw [show Sites.γ = gamma from rfl] at h3
  rw [reverseDue,hs,savingPair]
  linarith only [h1,h2,h3,h4,h5,h6,hm,Paths.Global.improvement_nn L i]

theorem primary_reverse_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleReverse L i) (hp : L.Principal i) :
    revisedPrice rx H E a (supplement L rx) i ≤ 0 := by
  by_cases hv : reverseWindow L rx i
  · linarith only [wide_revised_price H E ha full hq hw h hv,reverse_payment (full _) hq h hp]
  have he := reverse_primary rx (full _) h hp
  unfold reverseWindow at hv
  rw [wideSurcharge,ite_eq_right hv] at he
  have hf : 0 ≤ componentFees L i := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  linarith only [he,hf,revised_reverse_price H E ha full hq hw h]

end Reservations.Assembly
#print axioms Reservations.Assembly.primary_reverse_paid
