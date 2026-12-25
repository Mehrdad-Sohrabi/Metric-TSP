import Reservations.SiteDensePrice
import Reservations.SiteStopBridge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The restoration refund on the common reverse cover (§12)
Subtract the same stopped amount from the head balance and the
site comparison. This is a pointwise equality at the price of the
charged site, independent of the spoke classification.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {a : Fin L.m → ℝ} {C : ChildTrees D} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}


variable {L rx}
local notation "𝒵" => fundedRequests L p q t l w

def stoppedRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) := denseRemainder rx H a i - H.stoppedRefund rx a i

theorem stopped_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * stoppedRemainder rx H a i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        siteGain L rx i (t i) (q i) - H.stoppedRefund rx a i) - H.fixed E i) ≤ spendable W i + exceptional i :=
by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sitePrice_nonneg L i)) (budget i)
  unfold stoppedRemainder
  linarith only [dense_site_net H E ha full hp hq ht hl hw secondary positive i]

theorem stopped_rest (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    {T : Finset (Label (n+1))} (W : Realized L T) (i : Fin L.m) :
    rest rx W (stoppedRemainder rx H a) i =
      L.price i * (localRemainder rx H a i - H.stoppedRefund rx a i) -
      if i ∈ activeSpokes L rx then 0 else spendable W i := by
  have h := dense_rest (rx := rx) H a W i
  unfold Discount.rest at h ⊢
  rw [stoppedRemainder,mul_sub,mul_sub]
  linarith only [h]

#print axioms stopped_site_price
#print axioms stopped_rest
end Reservations.Assembly
