import Reservations.SiteSoleNeedy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Site prices by manuscript case, after correction by actual directional receipts

The connector fee 0.073 is kept distinct from the component charges. At
the two-assigned sites the upgrade of both fixed credits has used at most
30 percent of the original local funds. The remaining 70 percent is still
available to the global comparison. Elsewhere the full local funds remain.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1600000
set_option maxRecDepth 4700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {T : Finset (Label (n+1))}
local notation "𝒵" => fundedRequests L p q t l w

def soloBill (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :=
  if soleOpen L i then L.price i * (soleDue L rx i - componentFees L i) - spendable W i
  else classBill rx H E a W i

theorem rest_solo (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (extraPrice rx H E a (supplement L rx)) i ≤ soloBill rx H E a W i := by
  rw [soloBill]
  split
  next h =>
    have hn : i ∉ activeSpokes L rx := fun he =>
      h.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp he).2.1.1)
    rw [Discount.rest,ite_eq_right hn]
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (by linarith only [sole_open_paid H E ha full hq hw h]) (sitePrice_nonneg L i)) le_rfl
  exact rest_class H E W hc hT ha full hp hq ht hl hw secondary positive i
end Reservations.Assembly
end

noncomputable section
namespace Reservations.Assembly.Discount.ForestPlan
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {W : Realized L T}
local notation "𝒵" => fundedRequests L p q t l w

def SoloRequired (F : ForestPlan rx W) (hc : IsMetric c) (h d : ℝ) (S R : ConnectorQuote c x)
    (H : (𝒵).Selection) (E : H.plan.Placed C) (a : Fin L.m → ℝ) (surviving child : ℝ) : Prop :=
  let A := F.quotes hc h d S R
  (∑ i, soloBill rx H E a W i) + surviving - child + F.charge +
    2.70*(F.released + floorPrice L hc - W.bonus) ≤ 13.51*A.split + 1.04*A.later

theorem solo_required (F : ForestPlan rx W) (H : (𝒵).Selection) (E : H.plan.Placed C)
    {hc : IsMetric c} (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {h d surviving child : ℝ} {S R : ConnectorQuote c x}
    (fund : F.SoloRequired hc h d S R H E a surviving child) :
    F.Required hc h d S R (extraPrice rx H E a (supplement L rx)) surviving child := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    rest_solo H E W hc hT ha full hp hq ht hl hw secondary positive i)
  exact le_trans (add_le_add (add_le_add (sub_le_sub (add_le_add hs le_rfl) le_rfl)
    le_rfl) le_rfl) fund
end Reservations.Assembly.Discount.ForestPlan
