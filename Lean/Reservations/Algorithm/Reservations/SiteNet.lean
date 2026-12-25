import Reservations.SiteHeadNet
import Reservations.SiteLowSettlement
import Reservations.HighSpokes
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Pointwise settlement of the site and covering-tree costs (§§8–12)

No pool or fixed-credit obligation remains in the net balance. The
exceptional terms are the local head, stopping, additional attachment,
split and spoke requirements. Each is charged once at its site price.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2650000
set_option maxRecDepth 6100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def netRemainder (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l w : Fin L.m → ℝ) (i : Fin L.m) :=
  let Z := fundedRequests L p q t l w
  if (L.trial i).z < (k0:ℝ) then residualLow L rx i (q i) +
    Z.headAdd i (L.U i) + Z.headAdd i (L.V i)
  else if (L.trial i).z < (fH:ℝ) then
    restorationBill L i - (gamma:ℝ)*smallEx L i/2 - componentFees L i
  else if (y:ℝ) < largeEx L i then highRemainder L rx i (t i) (l i) (w i)
  else restorationBill L i

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}
local notation "𝒵" => fundedRequests L p q t l w

theorem site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (i : Fin L.m) :
    discountedSiteCost L rx p q t l i + (𝒵).headNet i - H.fixed E i ≤
      netRemainder L rx p q t l w i := by
  unfold netRemainder
  dsimp only
  split
  next hz =>
    rw [headNet]
    linarith only [low_settlement H E full hq hz]
  next hz =>
    split
    next hm => exact medium_net_actual rx H E ⟨not_lt.mp hz,hm⟩
    next hm =>
      split
      next hh => exact high_net_actual rx H E ht ⟨not_lt.mp hm,hh⟩
      next hh => exact high_two_actual rx H E (not_lt.mp hm) (not_lt.mp hh)

theorem site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (ht : HighDirections L t)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * netRemainder L rx p q t l w i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (discountedSiteCost L rx p q t l i + (𝒵).headNet i - H.fixed E i) ≤
      spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (site_net H E full hq ht i) (sitePrice_nonneg L i)).trans (budget i)

end Reservations.Assembly
