import Reservations.SiteCountPrice
import Reservations.SiteBonusEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Applying the counted lower comparison to the full covering (§12)
The large assignment now uses the actual contact count. The improved
comparison is applied before multiplying by the regional prices.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review Exterior.Controls.Region Reservations.Directed
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem counted_to_gross (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) {child head rhs : ℝ}
    (bill : atSites L (countedSiteCost L rx p q t l) - child + head ≤ rhs) :
    atSites L (countedSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) - child +
      (head - atSites L (Paths.Global.improvement L)) ≤ rhs := by
  linarith only [bill]

theorem counted_joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∃ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) ∧
    ∃ t : Fin L.m → ℝ, HighDirections L t ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) ∧
    ∃ l : Fin L.m → ℝ, CountDirections L rx l ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      countedSiteCost L rx p q t l i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (countedSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,h1,q,hq,h2,t,ht,h3,_,_,_,net,_⟩ := discounted_joint_price L rx full
  obtain ⟨l,hl⟩ := count_directions L rx
  have sites := counted_all (l := l) L rx full ht net
  refine ⟨p,hp,h1,q,hq,h2,t,ht,h3,l,hl,sites,?_⟩
  intro hc K links T' W β H
  have h : atSites L (siteCharge L L.sideCredit) + atSites L (memberBill L) ≤
      atSites L (countedSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) := by
    unfold atSites
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (sites i)) (sitePrice_nonneg L i)
  rw [witnessed_joint,pairCharges_sites]
  linarith only [h]

end Reservations.Assembly
