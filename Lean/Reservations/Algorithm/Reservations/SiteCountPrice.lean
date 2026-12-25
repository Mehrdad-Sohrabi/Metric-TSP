import Reservations.SiteCountSettlement
import Reservations.SiteBonusChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Net joint comparison after all lower high-rate savings (§12)

Activation uses the fractions of the actual incoming masses.
The remaining high-site price has only active restoration, upper-rate
spoke and contact corrections, and the reserved component fees.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ}
  {C : ChildTrees D} {rx : RationalData x} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

def countedRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then residualLow L rx i (q i) +
    H.suppressedAdd (farPortion L a) i (L.U i) + H.suppressedAdd (farPortion L a) i (L.V i)
  else if highSingle L i then
    assignedTail rx H a i + countCorrection L rx i (l i) (w i) - componentFees L i - 0.000000200
  else 0

theorem no_high_gain (rx : RationalData x) (ht : HighDirections L t)
    {i : Fin L.m} (hi : ¬ highSingle L i) : assignedGain L rx i (t i) = 0 := by
  have h0 := (ht i).2 hi
  have hh : ¬upperPair L rx i := fun h => hi h.1
  have hφ : 0 ≤ 3+(Column.phi:ℝ) := by norm_num [Column.phi]
  have hx := mul_nonneg hφ (high_small_nn L i)
  rw [assignedGain,ite_eq_right hh,highGain]
  split
  · rw [h0,activeGain,max_eq_left (by linarith only [hx]),mul_zero]
  exact rfl

theorem counted_tail_paid (H : (𝒵).Selection) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (a : Fin L.m → ℝ) {i : Fin L.m} (hi : highSingle L i)
    (hn : ¬upperPair L rx i) :
    H.activeRefund a i - highRestoration L rx i ≤ assignedTail rx H a i + multiTail L i := by
  have hs : H.liveRefund a i (smallerEnd L i) ≤ smallRefund L i := H.liveRefund_le _ _ _
  have hh : smallRefund L i ≤ (gamma:ℝ)*HeadT1.restore (smallEx L i) := by
    rw [smallRefund,HeadT1.refund,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
    exact mul_le_mul_of_nonneg_left (by split; exacts [HeadT1.restore_nn _,le_rfl]) gamma_nn
  rw [Selection.activeRefund,highRestoration,assignedTail,ite_eq_right hn,multiTail]
  by_cases h2 : 2 ≤ (L.step i).increase (L.site i)
  · have hu : ¬countLarge L rx i := by
      rintro (h|h)
      · have := h.2.2.2.1
        omega
      exact h.1.2.2.2 h2
    have hw' := (hw i).2 (fun h => by have := h.2.2.1; omega)
    have h := H.outgoing_zero i _ ((high_small_pool p q t l w hi).2.1.trans ((hl i).2 hu)) hw'
    have hv : H.liveRefund a i (largerEnd L i) = 0 := by
      simp [Selection.liveRefund,h,farPortion,(smaller_ne_larger L i).symm]
    rw [ite_eq_left h2,ite_eq_left h2,hv]
    split <;> linarith only [hs,(small_refund_cap L i).2,mul_nonneg gamma_nn
      (HeadT1.restore_nn (smallEx L i))]
  simp only [ite_eq_right h2]
  split <;> linarith only [hs,hh]

theorem counted_mate_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) {i : Fin L.m} (hi : upperPair L rx i) :
    countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        assignedGain L rx i (t i)) - H.fixed E i ≤ countedRemainder rx H a i := by
  have hd := pair_small_price L rx ha hi ((ht i).1 hi.1)
  have ho := high_ordinary H E ht hi.1
  have he := H.net_with_mate a hi
  have hx := high_half_max L i
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1.1
  have hu : ¬countFirst L i := fun h =>
    Bool.false_ne_true (hi.2.1.symm.trans (count_lower L rx h.2.1))
  have hc := upper_pair_correction L rx (baseLarge_spec L rx hl) hi (w i)
  rw [baseLarge_eq L rx hl hu] at hc
  rw [countedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi.1,assignedGain,ite_eq_left hi,
    assignedTail,ite_eq_left hi,countCorrection,ite_eq_right
      (show ¬highLower L rx i = true by simp [hi.2.1]),hc]
  rw [countedSiteCost,discountedSiteCost,siteReturn,ite_eq_left hi.1,
    lowerNetSiteCost,ite_eq_left hi.1,lowerHighRow]
  linarith only [hd,ho,he,hx,mul_nonneg gamma_nn (witness_nn L hw i),assignedSurplus_nn L rx i,
    secondSurplus_nn L i]

theorem counted_site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w) (i : Fin L.m) :
    countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        assignedGain L rx i (t i)) - H.fixed E i ≤ countedRemainder rx H a i := by
  by_cases hu : upperPair L rx i
  · exact counted_mate_net H E ha ht hl hw hu
  have h := suppressed_site_net H E ha full hp hq ht hw i
  rw [H.net_without_mate ha hu,countedSiteCost,countedRemainder]
  rw [suppressedRemainder] at h
  by_cases hi : highSingle L i
  · have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
    rw [ite_eq_right hk.not_gt,ite_eq_left hi,assignedGain,ite_eq_right hu]
    rw [ite_eq_right hk.not_gt,ite_eq_left hi,residualHigh] at h
    linarith only [h,count_adjusted_gap L rx full ha hl hw secondary hi hu,
      counted_tail_paid H hl hw a hi hu]
  rw [no_high_gain rx ht hi,ite_eq_right hi]
  rw [ite_eq_right hi] at h
  linarith only [h,assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem counted_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * countedRemainder rx H a i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        assignedGain L rx i (t i)) - H.fixed E i) ≤ spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (counted_site_net H E ha full hp hq ht hl hw secondary i)
    (sitePrice_nonneg L i)).trans (budget i)

end Reservations.Assembly
