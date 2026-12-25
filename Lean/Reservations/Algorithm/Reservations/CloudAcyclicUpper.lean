import Reservations.CloudAcyclicHighV
import Reservations.SiteFixedPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pay the silent mate at high sites from unused local credit and the
part of the active primary spoke saving retained for this purpose. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3900000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m}
local notation "𝒵" => fundedRequests L p q t l w

theorem high_mate_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (_hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (positive : ∀ i, 0 < (L.trial i).x)
    (hi : highSingle L i)
    (hd : (L.trial i).z < mateDifference x (L.step i))
    (muted : H.outgoing i (L.V i) + farPortion L a i (L.V i) = 0) :
    L.price i * (actualPrice rx H E a i + componentFees L i +
      (gamma:ℝ) * min (HeadT1.restore (Grid.excess x (L.V i)))
        (min (max 0 (mateDifference x (L.step i) - (L.trial i).z)) (removedVolume L C i))) ≤
      Discount.payment L rx i + Discount.mateSpoke L rx i := by
  have h := root_site_net H E full hq ht i
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have hu : ¬upperPair L rx i := fun h => hd.not_ge h.2.2.2.2.2
  have hn : ¬lowPairUsed L i := fun h => hk.not_gt h.1
  rw [rootNetRemainder,ite_eq_right hk.not_gt,ite_eq_right hi.1.not_gt,ite_eq_left hi.2,
    residualHigh,contactGap,highSurplus,highReserve,largeClaim,
    ite_eq_right (show ¬ usesLarge L rx i from fun h => hd.not_ge h.2.2.2.2.2)] at h
  have ref : H.activeRefund a i ≤ H.stoppedRefund rx a i := by
    rw [H.activeRefund_eq,stoppedRefund]
    have u := H.live_stopped rx a i (tested_stops L i)
    have v : H.liveRefund a i (L.V i) = 0 := by rw [liveRefund,ite_eq_left muted]
    exact add_le_add u (v.le.trans (H.stoppedAt_nonneg rx a i (L.V i)))
  have b := Mate.quoted ha (full _) hl (positive i) hi hd (Mate.quiet H ha ht hi muted)
    (Mate.price_eligible C hd)
  rw [Mate.need,Mate.funds,Mate.allowance] at b
  have w₀ := mul_nonneg gamma_nn (witness_nn L hw i)
  have hr : 0 ≤ highRestoration L rx i := by
    rw [highRestoration]
    split
    · exact mul_nonneg gamma_nn (HeadT1.restore_nn _)
    exact le_rfl
  have he := (high_funding L rx full (baseLarge_spec L rx hl) i hi).2.2.2
  have factor : Discount.payment L rx i + Discount.mateSpoke L rx i =
      L.price i * ((if i ∈ activeSpokes L rx then
        highImprovement L rx i - highUnused L rx i + spokeCharge L rx i else 0) +
        (if i ∈ activeSpokes L rx ∧ (L.step i).increase (L.site i) = 0
          then 0.8 * highUnused L rx i else 0)) := by
    rw [Discount.payment,Discount.mateSpoke,mul_add,mul_ite,mul_ite,mul_zero,Discount.item]
  rw [actualPrice,countedSiteCost,H.net_without_mate ha hu,H.suppressed_net_eq ha,
    siteGain,ite_eq_right hn,assignedGain,ite_eq_right hu,factor]
  apply mul_le_mul_of_nonneg_left _ (sitePrice_nonneg L i)
  linarith only [b,h,ref,w₀,hr,he,assignedSurplus_nn L rx i,secondSurplus_nn L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.high_mate_price
