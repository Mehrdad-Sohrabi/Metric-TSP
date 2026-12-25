import Reservations.SiteReverseDue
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

def caseBill (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then
    if lowPairUsed L i then
      L.price i * (connectorDue L i - componentFees L i) - 0.70 * localFunds W i -
        L.price i * fixedSurplus W i
    else if singleAssigned L i then
      L.price i * (-componentFees L i) - spendable W i
    else if selectedOpen L i then
      L.price i * (selectedDue L rx i - componentFees L i) - spendable W i
    else if soleOpen L i then
      L.price i * (soleDue L rx i - componentFees L i) - spendable W i
    else L.price i * reverseDue L rx i - spendable W i
  else L.price i * upperDue rx H a i - if i ∈ activeSpokes L rx then 0 else spendable W i

theorem rest_cases (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (extraPrice rx H E a (supplement L rx)) i ≤ caseBill rx H a W i := by
  have hA := supplement_valid H hq hw
  rw [caseBill]
  split
  next hz =>
    have hn : i ∉ activeSpokes L rx := fun h =>
      hz.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
    split
    next hi => exact extra_pair_rest H E W hc hT ha full hq ht hA hi
    rw [Discount.rest,ite_eq_right hn]
    split
    next hi =>
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        (by linarith only [single_paid H E ha full hq hA hi]) (sitePrice_nonneg L i)) le_rfl
    split
    next hi =>
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        (by linarith only [open_selected_paid H E ha full hq hw hi]) (sitePrice_nonneg L i)) le_rfl
    split
    next hi =>
      exact sub_le_sub (mul_le_mul_of_nonneg_left
        (by linarith only [sole_open_paid H E ha full hq hw hi]) (sitePrice_nonneg L i)) le_rfl
    rename_i h1 h2 h3 h4
    have hi : soleReverse L i := by
      by_cases h : largeEx L i ≤ (y:ℝ)
      · have hp : ¬lowOpen L i := fun t => h3 ⟨t,h⟩
        exact (h1 ⟨hz,h,Bool.eq_true_of_not_eq_false (fun e => hp ⟨hz,.inl e⟩),
          Bool.eq_true_of_not_eq_false (fun e => hp ⟨hz,.inr e⟩)⟩).elim
      have hh := lt_of_not_ge h
      have hb : largeAssigned L i = true := Bool.eq_true_of_not_eq_false (fun e => h4 ⟨hz,hh,e⟩)
      exact ⟨hz,hh,Bool.eq_false_iff.mpr (fun e => h2 ⟨hz,hh,e,hb⟩),hb⟩
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (reverse_price H E ha full hq hw hi) (sitePrice_nonneg L i)) le_rfl
  next hz =>
    have hn : ¬lowOpen L i := fun h => hz h.1
    exact (extra_rest_le rx H E a hA ht W hn).trans
      ((actual_rest_le H E W ha full hp hq ht hl hw secondary positive i).trans
        (sub_le_sub (mul_le_mul_of_nonneg_left (upper_due H a hl hw (not_lt.mp hz))
          (sitePrice_nonneg L i)) le_rfl))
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

def CaseRequired (F : ForestPlan rx W) (hc : IsMetric c) (h d : ℝ) (S R : ConnectorQuote c x)
    (H : (𝒵).Selection) (a : Fin L.m → ℝ) (surviving child : ℝ) : Prop :=
  let A := F.quotes hc h d S R
  (∑ i, caseBill rx H a W i) + surviving - child + F.charge +
    2.70*(F.released + floorPrice L hc - W.bonus) ≤ 13.51*A.split + 1.04*A.later

theorem case_required (F : ForestPlan rx W) (H : (𝒵).Selection) (E : H.plan.Placed C)
    {hc : IsMetric c} (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {h d surviving child : ℝ} {S R : ConnectorQuote c x}
    (fund : F.CaseRequired hc h d S R H a surviving child) :
    F.Required hc h d S R (extraPrice rx H E a (supplement L rx)) surviving child := by
  have hs := sum_le_sum (s := univ) (fun i _ =>
    rest_cases H E W hc hT ha full hp hq ht hl hw secondary positive i)
  exact le_trans (add_le_add (add_le_add (sub_le_sub (add_le_add hs le_rfl) le_rfl)
    le_rfl) le_rfl) fund
end Reservations.Assembly.Discount.ForestPlan
