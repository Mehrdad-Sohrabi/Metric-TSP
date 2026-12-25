import Reservations.SiteCountInput
import Reservations.SiteCountCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Retaining the chosen medium mass in the simultaneous site construction -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review
set_option maxHeartbeats 2400000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) {T K₀ : Finset (Label (n+1))}

theorem joint_sites_pool (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, isMedium L i →
      (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i)) ∧
      ∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i := by
  obtain ⟨p,hp,hzero,dir⟩ := medium_verified L full
  refine ⟨p,⟨hzero,?_⟩,dir,?_⟩
  · intro i hi
    exact (L.localPlan (L.site i)).mediumPool_direction hx (L.in_plan i)
      (smallerEnd_spec L i).1 (dir i hi)
  intro i
  rw [jointSiteCost]
  split
  next h =>
    have hb := hp i h.1 h.2
    unfold mediumTransfer at hb
    rw [witnessed_charge]
    change siteCharge L (fun _ _ => 0) i + memberBill L i ≤
      (Column.R:ℝ)*L.sideCredit (L.site i) (L.step i) + (gamma:ℝ)*p i -
      0.073*((L.step i).increase (L.site i):ℝ) - (gamma:ℝ)*smallEx L i/2 at hb
    linarith only [hb]
  next _ =>
    split
    next h =>
      have hh := twoSmall_site_lean L i (full _) h.1 h.2.1 h.2.2
      have hR : (0:ℝ) ≤ Column.R := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.R)
      have hc : 0 ≤ L.sideCredit (L.site i) (L.step i) :=
        ((L.localPlan (L.site i)).sideCredit_bounds hx (L.in_plan i)).1
      rw [witnessed_charge]
      linarith only [hh,mul_nonneg hR hc]
    next _ => exact le_rfl

theorem counted_joint_price_pool (rx : RationalData x) (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, isMedium L i →
      (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i)) ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∃ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) ∧
    ∃ t : Fin L.m → ℝ, HighDirections L t ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) ∧
    ∃ l : Fin L.m → ℝ, CountDirections L rx l ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      countedSiteCost L rx p q t l i) := by
  obtain ⟨p,hp,hpool,medium⟩ := joint_sites_pool L full
  obtain ⟨q,hq⟩ := low_directions L rx full
  have low (i) : siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i := by
    rw [resolvedSiteCost]
    split
    next hz => exact (low_row L rx q hq i hz).le
    next _ => exact medium i
  obtain ⟨t,ht⟩ := high_directions L full
  have high := all_site_prices L rx full low ht
  obtain ⟨l,hl⟩ := count_directions L rx
  have net (i : Fin L.m) :
      siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      lowerNetSiteCost L rx p q t l i := by
    rw [lowerNetSiteCost]
    split
    next h => exact (lower_high_row L rx i h (full _) ((ht i).1 h) _).le
    next => linarith only [high i]
  exact ⟨p,hp,hpool,medium,q,hq,low,t,ht,high,l,hl,
    counted_all (l := l) L rx full ht (discounted_price L rx full ht net)⟩

end Reservations.Assembly
#print axioms Reservations.Assembly.counted_joint_price_pool
