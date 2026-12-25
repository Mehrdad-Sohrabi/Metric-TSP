import Reservations.JointAdvances
import Reservations.JointSiteFlow
import Reservations.SiteHeadAssigned
import Reservations.SiteHighDiscount
import Reservations.PathMiddleDisjoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Price comparison on a single covering tree
The directional charges and fixed credit below use the same placement.
The compensation for each site is stated in original price units.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3000000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T : Finset (Label (n+1))}

theorem price_sites (W : Realized L T) (A : Additional) {Z : SiteRequests L}
    (H : Z.Selection) {C : ChildTrees D} (E : H.plan.Placed C)
    {price other : Fin L.m → ℝ} {head surviving child : ℝ}
    (point : ∀ i, L.price i * (price i + Z.headNet i - H.fixed E i) ≤ spendable W i + other i)
    (balance : head ≤ surviving + atSites L Z.headNet)
    (paid : (∑ i, other i) + surviving - child ≤
      13.51*A.split + 1.04*A.later + 2.70*A.spokes) :
    atSites L price - child + head ≤ wholeFunds W A + chargedAmount C L E.credited := by
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h
  rw [wholeFunds_eq,H.fixed_eq E]
  unfold atSites at balance ⊢
  linarith only [h,balance,paid]

#print axioms price_sites
end Reservations.Assembly
