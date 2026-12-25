import Reservations.CloudSecondaryCredit
import Reservations.CloudJointDistant

/-! A failed terminal comparison leaves an uncovered sum on the distant
sites after paying for the ordinary secondary slots at their new prices. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
open Discount.Cutoff Spokes
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m} {R : d.Region}
  {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}


def NetShortage (W : Realized L T) (hc : IsMetric c)
    (pay : Fin L.m → ℝ) (pole regional : ℝ) : Prop :=
  pole + postSpokeRoom W hc + 16.15*tourRoom W +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ)) <
    (∑ i ∈ distant L pay univ, pay i) + regional

theorem net_shortage (hc : IsMetric c)
    {full : ∀ R, (L.localPlan R).Full}
    {extra pole rem cost returned : ℝ} {fee mate : Fin L.m → ℝ}
    (paid : (∑ i, fee i) ≤ extra)
    (increase : ∀ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) + secondaryCredit W i +
      L.price i * mate i ≤ max 0 (-pay i) + fee i)
    (bad : DistantShortage W hc rx full H far (extra + pole) pay (rem + cost - returned)) :
    NetShortage W hc pay pole (rem + cost - atSites L mate - returned - ∑ i, secondaryCredit W i) := by
  have fees := sum_le_sum (s:=univ) fun i _ => increase i
  simp only [sum_add_distrib] at fees
  unfold NetShortage atSites
  linarith only [fees,paid,distant_uncovered bad]

theorem distant_payment (hc : IsMetric c)
    {pole regional : ℝ}
    (covered : regional + (∑ i, secondaryCredit W i) ≤ pole + postSpokeRoom W hc +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision)
    (physical : (∑ i ∈ distant L pay univ, pay i) ≤
       16.15*tourRoom W + (∑ i, secondaryCredit W i) +
         ∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ)) :
    ¬ NetShortage W hc pay pole regional := by
  unfold NetShortage
  linarith only [covered,physical]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.distant_payment
