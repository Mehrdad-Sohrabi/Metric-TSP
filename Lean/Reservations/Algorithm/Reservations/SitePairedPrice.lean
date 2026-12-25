import Reservations.SitePairPlan
import Reservations.SitePairCorrection
import Reservations.SitePairRate
import Reservations.SiteEnabledNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Site settlement after reserving the upper pair directions (§§8,12)

The only additional contact charge is in the second upper branch with
one nonprincipal component touched from both removed vertices. The
chosen incoming volumes determine the exact remaining activation target.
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

def assignedGain (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) (u : ℝ) :=
  if upperPair L rx i then mateGain L rx i u else highGain L rx i u

def assignedTail (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ) (i : Fin L.m) :=
  if upperPair L rx i then H.liveRefund a i (smallerEnd L i) + largeRefund L i
  else if 2 ≤ (L.step i).increase (L.site i) then 0
  else H.liveRefund a i (largerEnd L i) +
    if charged L rx i then 0 else H.liveRefund a i (smallerEnd L i)

def pairedRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then residualLow L rx i (q i) +
    H.suppressedAdd (farPortion L a) i (L.U i) + H.suppressedAdd (farPortion L a) i (L.V i)
  else if highSingle L i then
    assignedGain L rx i (t i) + assignedTail rx H a i +
      highCorrection L rx i (l i) (w i) - componentFees L i - highExteriorExtra L i - 0.000000200
  else 0

theorem unrequested_large (H : (𝒵).Selection) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (a : Fin L.m → ℝ) {i : Fin L.m} (hi : highSingle L i)
    (hn : ¬usesLarge L rx i) (hw' : w i = 0) :
    H.liveRefund a i (largerEnd L i) = 0 := by
  have h := H.outgoing_zero i _ ((high_small_pool p q t l w hi).2.1.trans ((hl i).2 hn)) hw'
  simp [Selection.liveRefund,h,farPortion,(smaller_ne_larger L i).symm]

theorem assigned_tail_paid (H : (𝒵).Selection) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (a : Fin L.m → ℝ) {i : Fin L.m} (hi : highSingle L i)
    (hn : ¬upperPair L rx i) :
    H.activeRefund a i - highRestoration L rx i ≤ assignedTail rx H a i + multiTail L i := by
  have hs : H.liveRefund a i (smallerEnd L i) ≤ smallRefund L i := H.liveRefund_le _ _ _
  have hh : smallRefund L i ≤ (gamma:ℝ)*HeadT1.restore (smallEx L i) := by
    rw [smallRefund,HeadT1.refund,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
    exact mul_le_mul_of_nonneg_left (by split; exacts [HeadT1.restore_nn _,le_rfl]) gamma_nn
  rw [Selection.activeRefund,highRestoration,assignedTail,ite_eq_right hn,multiTail]
  by_cases h2 : 2 ≤ (L.step i).increase (L.site i)
  · have hu : ¬ usesLarge L rx i := fun h => by have := h.2.2.2.1; omega
    have hw' := (hw i).2 (fun h => by have := h.2.2.1; omega)
    rw [ite_eq_left h2,ite_eq_left h2,unrequested_large H hl hw a hi hu hw']
    split <;> linarith only [hs,(small_refund_cap L i).2,mul_nonneg gamma_nn
      (HeadT1.restore_nn (smallEx L i))]
  simp only [ite_eq_right h2]
  split <;> linarith only [hs,hh]

theorem paired_mate_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) {i : Fin L.m} (hi : upperPair L rx i) :
    discountedSiteCost L rx p q t l i +
      H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i - H.fixed E i ≤
        pairedRemainder rx H a i := by
  have hd := pair_small_price L rx ha hi ((ht i).1 hi.1)
  have ho := high_ordinary H E ht hi.1
  have he := H.net_with_mate a hi
  have hx := high_half_max L i
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1.1
  rw [pairedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi.1,assignedGain,ite_eq_left hi,
    assignedTail,ite_eq_left hi,upper_pair_correction L rx hl hi]
  rw [discountedSiteCost,siteReturn,ite_eq_left hi.1,lowerNetSiteCost,ite_eq_left hi.1,
    lowerHighRow]
  linarith only [hd,ho,he,hx,mul_nonneg gamma_nn (witness_nn L hw i)]

theorem paired_site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w) (i : Fin L.m) :
    discountedSiteCost L rx p q t l i +
      H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i - H.fixed E i ≤
        pairedRemainder rx H a i := by
  by_cases hu : upperPair L rx i
  · exact paired_mate_net H E ha ht hl hw hu
  rw [H.net_without_mate ha hu]
  refine (suppressed_site_net H E ha full hp hq ht hw i).trans ?_
  rw [suppressedRemainder,pairedRemainder]
  split
  · exact le_rfl
  split
  next hi =>
    rw [assignedGain,ite_eq_right hu,residualHigh]
    linarith only [adjusted_gap L rx full ha hl hw secondary hi hu,
      assigned_tail_paid H hl hw a hi hu]
  exact le_rfl

theorem paired_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * pairedRemainder rx H a i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (discountedSiteCost L rx p q t l i +
      H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
      H.fixed E i) ≤ spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (paired_site_net H E ha full hp hq ht hl hw secondary i)
    (sitePrice_nonneg L i)).trans (budget i)

end Reservations.Assembly
