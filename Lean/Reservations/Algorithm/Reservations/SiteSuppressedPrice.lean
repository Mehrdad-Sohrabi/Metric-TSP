import Reservations.SiteLiveRefund
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Net site settlement for the joint covering, manuscript §§8–12

Medium sites and high sites with two small members are settled outright.
At any one-small high site only positive outgoing directions have a
restoration term, and the paid farthest contact is deducted explicitly.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3300000
set_option maxRecDepth 6900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ}
  {C : ChildTrees D} {rx : RationalData x} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

def suppressedRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then residualLow L rx i (q i) +
    H.suppressedAdd (farPortion L a) i (L.U i) + H.suppressedAdd (farPortion L a) i (L.V i)
  else if highSingle L i then
      residualHigh L rx i (l i) (w i) + highGain L rx i (t i) +
        (H.activeRefund a i - highRestoration L rx i) - (gamma:ℝ)*a i
  else 0

theorem no_tail_class (H : (𝒵).Selection) (ha : FarDirections L a)
    (hp : MediumDirections L p) (hw : WitnessDirections L w) (i : Fin L.m)
    (hk : (k0:ℝ) ≤ (L.trial i).z) (hn : ¬ highSingle L i) :
    rootNetRemainder L rx p q t l w i + H.activeRefund a i - rootRestoration L i ≤ 0 := by
  have hm := H.liveRefund_le a i (smallerEnd L i)
  rw [rootNetRemainder,ite_eq_right hk.not_gt,Selection.activeRefund]
  by_cases hz : (L.trial i).z < (fH:ℝ)
  · have h0 := (medium_unassigned H hw (i := i) ⟨hk,hz⟩).1
    have hL : H.liveRefund a i (largerEnd L i) = 0 := by
      rw [Selection.liveRefund,h0,far_other ha hn,add_zero,ite_eq_left rfl]
    have hc : 0 ≤ componentFees L i := by unfold componentFees; positivity
    change _ ≤ smallRefund L i at hm
    rw [ite_eq_left hz,hL]
    linarith only [hm,(small_refund_cap L i).1,hc]
  have hy := le_of_not_gt fun hy => hn ⟨le_of_not_gt hz,hy⟩
  have zero (U : Piece (n+1)) : H.liveRefund a i U = 0 := by
    rw [Selection.liveRefund,(high_two_unassigned H hp hw (le_of_not_gt hz) hy U).1,
      far_other ha hn,add_zero,ite_eq_left rfl]
  rw [ite_eq_right hz,ite_eq_right hy.not_gt,zero,zero]
  linarith only

theorem suppressed_site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hw : WitnessDirections L w)
    (i : Fin L.m) :
    discountedSiteCost L rx p q t l i + H.suppressedNet (farPortion L a) i - H.fixed E i ≤
      suppressedRemainder rx H a i := by
  have hr := root_site_net H E full hq ht i
  have hg := mul_nonneg gamma_nn (ha i).1
  rw [suppressedRemainder]
  by_cases hk : (L.trial i).z < (k0:ℝ)
  · rw [ite_eq_left hk,Selection.suppressedNet,far_split]
    rw [rootNetRemainder,ite_eq_left hk,rootNet] at hr
    linarith only [hr,hg]
  rw [ite_eq_right hk,H.suppressed_net_eq ha]
  by_cases hi : highSingle L i
  · rw [ite_eq_left hi]
    rw [rootNetRemainder,ite_eq_right hk,ite_eq_right hi.1.not_gt,ite_eq_left hi.2] at hr
    linarith only [hr]
  rw [ite_eq_right hi]
  linarith only [hr,hg,no_tail_class (rx := rx) H ha hp hw i (le_of_not_gt hk) hi]

theorem suppressed_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hw : WitnessDirections L w)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * suppressedRemainder rx H a i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (discountedSiteCost L rx p q t l i + H.suppressedNet (farPortion L a) i -
      H.fixed E i) ≤ spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (suppressed_site_net H E ha full hp hq ht hw i)
    (sitePrice_nonneg L i)).trans (budget i)

end Reservations.Assembly
