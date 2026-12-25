import Reservations.SiteNeedyDue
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

def upperDue (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ) (i : Fin L.m) :=
  if highSingle L i then
    (if mateDifference x (L.step i) ≤ (L.trial i).z ∨ 2 ≤ (L.step i).increase (L.site i)
     then -componentFees L i
     else if ¬countFirst L i ∧ (L.step i).increase (L.site i) ≠ 0 then 0
     else assignedTail rx H a i - H.stoppedRefund rx a i - componentFees L i) - 0.000000200
  else 0

theorem upper_due (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (hk : (k0:ℝ) ≤ (L.trial i).z) :
    localRemainder rx H a i - H.stoppedRefund rx a i ≤ upperDue rx H a i := by
  rw [upperDue]
  split
  next hi =>
    split
    next h => linarith only [stopped_high_cost (rx := rx) H a hi h]
    split
    next h => linarith only [secondary_upper_cost H a hl hw hi h.1 h.2]
    rw [localRemainder,ite_eq_left hi]
    exact le_of_eq (by ring)
  next h => exact stopped_middle_cost H a hk h

def classBill (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then
    if lowPairUsed L i then
      L.price i * (connectorDue L i - componentFees L i) - 0.70 * localFunds W i -
        L.price i * fixedSurplus W i
    else if singleAssigned L i then
      L.price i * (-componentFees L i) - spendable W i
    else if selectedOpen L i then
      L.price i * (selectedDue L rx i - componentFees L i) - spendable W i
    else L.price i * extraPrice rx H E a (supplement L rx) i - spendable W i
  else L.price i * upperDue rx H a i - if i ∈ activeSpokes L rx then 0 else spendable W i

theorem rest_class (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (extraPrice rx H E a (supplement L rx)) i ≤ classBill rx H E a W i := by
  have hA := supplement_valid H hq hw
  rw [classBill]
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
    exact le_rfl
  next hz =>
    have hn : ¬lowOpen L i := fun h => hz h.1
    exact (extra_rest_le rx H E a hA ht W hn).trans
      ((actual_rest_le H E W ha full hp hq ht hl hw secondary positive i).trans
        (sub_le_sub (mul_le_mul_of_nonneg_left (upper_due H a hl hw (not_lt.mp hz))
          (sitePrice_nonneg L i)) le_rfl))
end Reservations.Assembly
