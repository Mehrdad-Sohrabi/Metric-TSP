import Reservations.SiteFixedPair
import Reservations.SiteJoint
import Reservations.SiteTodaySelect
import Reservations.RegionalCreditPath
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The site tariff is only an upper bound. Deduct the difference from
the total before spending any of the common connector gain. -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
set_option maxHeartbeats 7200000
set_option maxRecDepth 12500

section Physical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {T : Finset (Label (n+1))} (W : Realized L T) {Z : SiteRequests L}
    (H : Z.Selection) {C : ChildTrees D} (E : H.plan.Placed C)

/-- Charge the realized placement before rounding any individual site up. -/
def physicalPrice (i : Fin L.m) :=
  siteCharge L L.sideCredit i - Paths.Global.improvement L i - H.fixed E i

def siteMargin (L : D.Schedules hx) (price : Fin L.m → ℝ) (i : Fin L.m) :=
  price i - (siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i)

theorem physical_le_gross (rx : RationalData x) {net price : Fin L.m → ℝ}
    {head gross debit : ℝ} (limit : debit ≤ -((R:ℝ)*L.art))
    (heads : head - atSites L (memberBill L) ≤ gross + atSites L net + (R:ℝ)*L.art) :
    (∑ i, Discount.rest rx W (physicalPrice H E) i) + (head + debit) ≤
    (∑ i, Discount.rest rx W (fun j => price j + net j - H.fixed E j) i) + gross -
      atSites L (siteMargin L price) := by
  have h : (∑ i, Discount.rest rx W (physicalPrice H E) i) +
      atSites L (memberBill L) + atSites L net + atSites L (siteMargin L price) ≤
      ∑ i, Discount.rest rx W (fun j => price j + net j - H.fixed E j) i := by
    rw [atSites,atSites,atSites,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [Discount.rest,physicalPrice,siteMargin]
    exact le_of_eq (by ring)
  linarith only [h,heads,limit]

theorem price_joint_sites (rx : RationalData x) (hc : IsMetric c)
    {K : Finset (Label (n+1))} (links : CommonLinks L K) (β : ℝ)
    {head saving debit room : ℝ}
    (path : links.path - pathAt hc links W L.sideCredit β ≤
      debit - atSites L (Paths.Global.improvement L))
    (paid : (∑ i, Discount.rest rx W (physicalPrice H E) i) + (head + debit) -
        (Reservations.Directed.childRoom hc L + saving) + Discount.Cutoff.earnings rx W ≤ room) :
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) +
      (head - saving) ≤ (∑ i, spendable W i) + room + chargedAmount C L E.credited := by
  have eq := Discount.rest_sum rx W (physicalPrice H E)
  change _ = (∑ i, Discount.rest rx W (physicalPrice H E) i) + Discount.Cutoff.earnings rx W at eq
  simp only [physicalPrice,mul_sub,sum_sub_distrib] at eq
  rw [witnessed_joint,pairCharges_sites,H.fixed_eq E]
  unfold atSites at path ⊢
  linarith only [eq,path,paid]

end Physical
end Reservations.Manuscript
#print axioms Reservations.Manuscript.physical_le_gross
#print axioms Reservations.Manuscript.price_joint_sites
