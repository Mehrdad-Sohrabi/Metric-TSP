import Reservations.SiteConnectorPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Net connector demand from actual placed, priced contacts

The two upgrades use at most 0.30 of the integrated local funds. All
remaining sites with two assigned selected members pay their component
fees and leave only the connector demand of the manuscript.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {a : Fin L.m → ℝ}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))}
local notation "𝒵" => fundedRequests L p q t l w

theorem low_pair_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    L.price i * (actualPrice rx H E a i + componentFees L i - connectorDue L i) ≤
      0.30 * localFunds W i := by
  have h₁ := actual_low_pair H E ha full hq hi
  have pos := sitePrice_nonneg L i
  by_cases hd : lowDirect L i
  · have hn : ¬connectorClass L i := fun h => h.2.1 hd
    have hf := low_fixed_paid H E full hq hi.1
    rw [ends_permute L i (lowFixed L rx i)] at hf
    have hs : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = true := hi.2.2.1
    have hb : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := hi.2.2.2
    rw [lowFixed,lowFixed,ite_eq_left hs,ite_eq_left hb] at hf
    have h₂ := afterAssigned_direct L rx full i hi.1 hd
    rw [connectorDue,ite_eq_right hn]
    exact (mul_nonpos_of_nonneg_of_nonpos pos
      (by linarith only [hf,h₂,h₁,savingPair_nonneg L i])).trans
        (mul_nonneg (by norm_num) (funds_nonneg W hc hT i))
  have hp := (direct_off L hd).1
  have he := connector_reduction L rx full hi hd
  have hf := fixed_two H E W hc hT hq hi hp
  have hfee : componentFees L i = 0 := by
    change (L.step i).increase (L.site i) = 0 at hp
    rw [componentFees,hp,Nat.cast_zero,mul_zero]
  rw [hfee]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pos) hf
  linarith only [h₁,he]

theorem low_pair_rest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    rest rx W (actualPrice rx H E a) i ≤
      L.price i * (connectorDue L i - componentFees L i) - 0.70 * localFunds W i -
        L.price i * fixedSurplus W i := by
  have hn : i ∉ activeSpokes L rx := fun h =>
    hi.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
  rw [Discount.rest,ite_eq_right hn,spendable]
  linarith only [low_pair_price H E W hc hT ha full hq hi]

theorem actual_rest_le (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    rest rx W (actualPrice rx H E a) i ≤
      L.price i * (localRemainder rx H a i - H.stoppedRefund rx a i) -
        if i ∈ activeSpokes L rx then 0 else spendable W i := by
  rw [← stopped_rest H a W i]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (actualPrice_le H E ha full hp hq ht hl hw
    secondary positive i) (sitePrice_nonneg L i)) le_rfl
end Reservations.Assembly
