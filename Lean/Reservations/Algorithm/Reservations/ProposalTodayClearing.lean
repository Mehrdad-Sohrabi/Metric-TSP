import Reservations.ProposalTodayCost
import Reservations.SiteTodayCases
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Subtracting omitted witness payments from the actual head bill

On a low site with both ends assigned, the incidence estimate pays
both exterior deductions. The comparison with the case ledger
therefore leaves the head bill minus exactly this credit.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {W : Realized L T}
local notation "𝒵" => fundedRequests L p q t l w

def paidOmission (L : D.Schedules hx) (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) ∧ ¬lowOpen L i then omittedSite L i else 0

theorem paid_rest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (extraPrice rx H E a (supplement L rx)) i + L.price i * paidOmission L i ≤
      caseBill rx H a W i := by
  rw [paidOmission]
  split
  next hi => exact closed_rest_omitted H E W hc hT ha full hq ht (supplement_valid H hq hw) hi.1 hi.2
  rw [mul_zero,add_zero]
  exact rest_cases H E W hc hT ha full hp hq ht hl hw secondary positive i

namespace Discount.Cutoff.Receipt
variable {h d : ℝ}

theorem paid_required (F : Receipt rx W h d) (H : (𝒵).Selection) (E : H.plan.Placed C)
    {hc : IsMetric c} (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {surviving child : ℝ} {S R : ConnectorQuote c x}
    (fund : F.CaseRequired hc S R H a (surviving - atSites L (paidOmission L)) child) :
    F.Required hc S R (extraPrice rx H E a (supplement L rx)) surviving child := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    paid_rest H E W hc hT ha full hp hq ht hl hw secondary positive i)
  rw [sum_add_distrib] at hs
  rw [Required]
  rw [CaseRequired,atSites] at fund
  linarith only [fund,hs]

theorem paid_required_of_le (F : Receipt rx W h d) (H : (𝒵).Selection) (E : H.plan.Placed C)
    {hc : IsMetric c} (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {surviving child price : ℝ} {S R : ConnectorQuote c x}
    (bound : surviving - atSites L (paidOmission L) ≤ price)
    (fund : F.CaseRequired hc S R H a price child) :
    F.Required hc S R (extraPrice rx H E a (supplement L rx)) surviving child := by
  apply F.paid_required H E hT ha full hp hq ht hl hw secondary positive
  exact le_trans (add_le_add (add_le_add (sub_le_sub (add_le_add le_rfl bound) le_rfl)
    le_rfl) le_rfl) fund

end Discount.Cutoff.Receipt
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.Receipt.paid_required
