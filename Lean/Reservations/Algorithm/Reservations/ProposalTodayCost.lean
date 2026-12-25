import Reservations.ProposalTodayConnector
import Reservations.SiteCaseRequired
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Actual fixed-contact payment with the two witness deductions

Both assigned ends pay their possible omitted masses before the
remaining connector demand is formed. This covers the low rows
with two selected members as well as those with one selected end.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1450000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {A : ExtraAttachments L}
local notation "𝒵" => fundedRequests L p q t l w

variable (L rx)

theorem solo_direct_omitted (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hz : (L.trial i).z < (k0:ℝ)) (hd : lowDirect L i) :
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V + 0.125 +
      componentFees L i + omittedSite L i ≤ siteY L L.sideCredit i +
        lowMargin L rx (smallAssigned L i) i := by
  let Q := L.localPlan (L.site i)
  have hs := L.in_plan i
  have hm := low_margin_bound L rx i
  have hf := (L.valid i).2.2.2
  have h0 : 0 ≤ lowMargin L rx (smallAssigned L i) i := by linarith only [hm,hf]
  by_cases hp : (L.step i).increase (L.site i) = 0
  · rw [componentFees,Q.primary_no_surcharge hx (full _) hs hz hp,hp,Nat.cast_zero,mul_zero]
    rcases hd.resolve_left (not_not.mpr hp) with hd|hd
    · change _ + omittedCharge (L.site i) (L.step i) ≤ Q.incidencePay hx (L.step i) + _
      linarith only [h0,Q.primary_low_zero hx hs hp hd,omitted_cap (L.site i) (L.step i)]
    have hZ : (Sites.z₁:ℝ) = (f:ℝ)+0.0044 := by
      rw [Sites.z₁,Rat.cast_add,show ((0.0044:ℚ):ℝ) = 0.0044 by norm_num]
      rfl
    linarith only [primary_omitted L (i:=i) hp,hd,hZ,hm]
  change Q.sideSurcharge (L.step i) (L.step i).V + 0.125 +
    0.073*((L.step i).increase (L.site i):ℝ) + omittedCharge (L.site i) (L.step i) ≤
    Q.incidencePay hx (L.step i) + _
  linarith only [h0,Q.secondary_low_omitted hx hs hz hp]

variable {L rx}

theorem single_omitted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (hA : A.Valid H) {i : Fin L.m} (hi : singleAssigned L i) :
    extraPrice rx H E a A i + componentFees L i + omittedSite L i ≤ 0 := by
  have hm := single_unweighted H E ha full hq hA hi
  have hs := savingPair_nonneg L i
  have hc : singleCap L i ≤ 0.120 := min_le_left ..
  by_cases hd : lowDirect L i
  · linarith only [hm,hs,hc,solo_direct_omitted L rx full i hi.1 hd,unusedFixed_nonneg L i]
  have hp : (L.step i).increase (L.site i) = 0 := (direct_off L hd).1
  have h0 : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  have he := (reduced_incidence L (i:=i) (direct_off L hd).1 (direct_off L hd).2.1).2
  have hfee : componentFees L i = 0 := by simp [componentFees,hp]
  have hs₀ := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1 hp
  rw [hs₀] at hm
  rw [hfee]
  by_cases h : mateDifference x (L.step i) ≤ (L.trial i).z
  · have hf : 0.005 ≤ (Sites.σ:ℝ)*Column.theta := by
      have ht := Grid.sc_le (by decide +kernel : 5/1000 ≤ Sites.σ*Column.theta)
      push_cast at ht; linarith only [ht]
    have hc' : singleCap L i ≤ savingPair L i := by
      rw [singleCap,savingPair,stopSaving,stopSaving,
        ite_eq_left (both_stop L i h (smallerEnd_spec L i).1),
        ite_eq_left (both_stop L i h (largerEnd_spec L i).1),
        endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i),
        endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
      exact (min_le_right ..).trans_eq (by ring)
    rw [unusedFixed] at hm
    rw [outsideW_eq] at he
    linarith only [he,hf,hc',hm,h0,((L.localPlan _).mateDifference_nn (L.in_plan i)),(L.valid i).2.1]
  have hh : 0.16 ≤ L.outsideW i := by
    rw [outsideW_eq]
    linarith only [(L.valid i).2.2.2,(L.valid i).2.1,lt_of_not_ge h,
      show (0.16:ℝ) ≤ f by norm_num [f]]
  linarith only [hm,h0,hh,he,hs,hc,unusedFixed_nonneg L i,mul_nonneg sigma_nn (L.valid i).2.1]

theorem low_pair_omitted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    L.price i * (actualPrice rx H E a i + componentFees L i + omittedSite L i - connectorDue L i) ≤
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
    rw [connectorDue,ite_eq_right hn]
    exact (mul_nonpos_of_nonneg_of_nonpos pos
      (by linarith only [hf,h₂,h₁,savingPair_nonneg L i])).trans
        (mul_nonneg (by norm_num) (funds_nonneg W hc hT i))
  have hp := (direct_off L hd).1
  have he := connector_omitted L rx full hi hd
  have hf := fixed_two H E W hc hT hq hi hp
  have hfee : componentFees L i = 0 := by
    change (L.step i).increase (L.site i) = 0 at hp
    rw [componentFees,hp,Nat.cast_zero,mul_zero]
  rw [hfee]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pos) hf
  linarith only [h₁,he]

theorem pair_rest_omitted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) :
    rest rx W (actualPrice rx H E a) i + L.price i*omittedSite L i ≤
      L.price i * (connectorDue L i - componentFees L i) - 0.70 * localFunds W i -
        L.price i * fixedSurplus W i := by
  have hn : i ∉ activeSpokes L rx := fun h =>
    hi.1.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
  rw [Discount.rest,ite_eq_right hn,spendable]
  linarith only [low_pair_omitted H E W hc hT ha full hq hi]


theorem closed_rest_omitted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hA : A.Valid H) {i : Fin L.m} (hi : (L.trial i).z < (k0:ℝ))
    (closed : ¬lowOpen L i) :
    rest rx W (extraPrice rx H E a A) i + L.price i*omittedSite L i ≤ caseBill rx H a W i := by
  have hh : smallAssigned L i = true :=
    Bool.eq_true_of_not_eq_false (fun h => closed ⟨hi,.inl h⟩)
  have hl : largeAssigned L i = true :=
    Bool.eq_true_of_not_eq_false (fun h => closed ⟨hi,.inr h⟩)
  rw [caseBill,ite_eq_left hi]
  split
  next hp =>
    exact (add_le_add (extra_rest_le rx H E a hA ht W closed) le_rfl).trans
      (pair_rest_omitted H E W hc hT ha full hq hp)
  next hp =>
    have he : (y:ℝ) < largeEx L i := lt_of_not_ge fun hs => hp ⟨hi,hs,hh,hl⟩
    have hs : singleAssigned L i := ⟨hi,he,hh,hl⟩
    have hn : i ∉ activeSpokes L rx := fun h =>
      hi.not_ge (Incidence.paperPolicy.ordered'.trans (mem_filter.mp h).2.1.1)
    rw [ite_eq_left hs,Discount.rest,ite_eq_right hn]
    linarith only [mul_le_mul_of_nonneg_left
      (single_omitted H E ha full hq hA hs) (sitePrice_nonneg L i)]

end Reservations.Assembly
#print axioms Reservations.Assembly.closed_rest_omitted
