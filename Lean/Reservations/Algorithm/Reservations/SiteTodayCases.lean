import Reservations.SiteTodayReceipt
import Reservations.SiteCaseRequired
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Case-by-case pricing for the quotient receipt (§§8–12)

The incidence accounts use the same local credits as the fixed-label
comparison. The choice of the spoke cutoff does not alter those credits.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Receipt
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {W : Realized L T}
local notation "𝒵" => fundedRequests L p q t l w

variable {h d : ℝ}

def CaseRequired (F : Receipt rx W h d) (hc : IsMetric c) (S R : ConnectorQuote c x)
    (H : (𝒵).Selection) (a : Fin L.m → ℝ) (surviving child : ℝ) : Prop :=
  (∑ i, caseBill rx H a W i) + surviving - child + F.charge +
    2.70*(F.released + floorPrice L hc - W.bonus) ≤ 13.51 * Cutoff.split W hc h d S + 1.04 * Cutoff.later W hc h d R

theorem case_required (F : Receipt rx W h d) (H : (𝒵).Selection) (E : H.plan.Placed C)
    {hc : IsMetric c} (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {surviving child : ℝ} {S R : ConnectorQuote c x}
    (fund : F.CaseRequired hc S R H a surviving child) :
    F.Required hc S R (extraPrice rx H E a (supplement L rx)) surviving child := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    rest_cases H E W hc hT ha full hp hq ht hl hw secondary positive i)
  exact le_trans (add_le_add (add_le_add (sub_le_sub (add_le_add hs le_rfl) le_rfl)
    le_rfl) le_rfl) fund
end Reservations.Assembly.Discount.Cutoff.Receipt

#print axioms Reservations.Assembly.Discount.Cutoff.Receipt.case_required
