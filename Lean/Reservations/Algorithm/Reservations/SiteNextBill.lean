import Reservations.SiteNextFar
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The case bill after the new far-contact test -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Incidence Discount
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {W : Realized L T}
local notation "𝒵" => fundedRequests L p q t l w

theorem far_pair_omitted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    L.price i * (actualPrice rx H E a i + componentFees L i + omittedSite L i - farDue L i) ≤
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
    have h₂ := after_assigned_omitted L rx full i hi.1 hd
    have no : ¬farClass L i := fun h => hn h.1
    rw [farDue,ite_eq_right no,connectorDue,ite_eq_right hn,min_self]
    exact (mul_nonpos_of_nonneg_of_nonpos pos
      (by linarith only [hf,h₂,h₁,savingPair_nonneg L i])).trans
        (mul_nonneg (by norm_num) (funds_nonneg W hc hT i))
  have hp := (direct_off L hd).1
  have he := far_omitted L rx full hi hd
  have hf := fixed_two H E W hc hT hq hi hp
  have hfee : componentFees L i = 0 := by
    change (L.step i).increase (L.site i) = 0 at hp
    rw [componentFees,hp,Nat.cast_zero,mul_zero]
  rw [hfee]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pos) hf
  linarith only [h₁,he]

theorem far_rest_omitted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    rest rx W (actualPrice rx H E a) i + L.price i*omittedSite L i ≤
      L.price i * (farDue L i - componentFees L i) - 0.70 * localFunds W i -
        L.price i * fixedSurplus W i := by
  have hn : i ∉ activeSpokes L rx := fun h =>
    hi.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
  rw [Discount.rest,ite_eq_right hn,spendable]
  linarith only [far_pair_omitted H E W hc hT ha full hq hi]


def finalBill (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :=
  if lowPairUsed L i then
    L.price i * (farDue L i - componentFees L i) - 0.70 * localFunds W i -
      L.price i * fixedSurplus W i
  else caseBill rx H a W i

theorem final_open (rx : RationalData x) (H : (𝒵).Selection)
    (a : Fin L.m → ℝ) (W : Realized L T) {i : Fin L.m} (hi : lowOpen L i) :
    finalBill rx H a W i = caseBill rx H a W i := by
  rw [finalBill,ite_eq_right (show ¬lowPairUsed L i from fun h =>
    assigned_closed h.2.2.1 h.2.2.2 hi)]

theorem paid_final (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    Discount.rest rx W (extraPrice rx H E a (supplement L rx)) i + L.price i * paidOmission L i ≤
      finalBill rx H a W i := by
  rw [finalBill]
  split
  next hi =>
    have closed := assigned_closed hi.2.2.1 hi.2.2.2
    rw [paidOmission,ite_eq_left ⟨hi.1,closed⟩]
    exact (add_le_add (extra_rest_le rx H E a (supplement_valid H hq hw) ht W closed)
      le_rfl).trans (far_rest_omitted H E W hc hT ha full hq hi)
  exact paid_rest H E W hc hT ha full hp hq ht hl hw secondary positive i

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.paid_final
