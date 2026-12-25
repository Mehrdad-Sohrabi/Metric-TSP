import Reservations.SpokeAdvanceSideWitness
import Reservations.SpokeAdvanceSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The two-needy secondary row is paid by one witness direction

The weak deficit estimate is used twice, with different coefficients.
On small witness mass the first bound pays directly. At larger masses
the physical outgoing direction adds the saving that is needed.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

theorem selected_misses (full : (L.localPlan (L.site i)).Full)
    (hi : selectedOpen L i) (h1 : (L.step i).increase (L.site i) = 1) :
    MissesSide (L.site i) (L.step i) :=
  (L.localPlan _).first_misses hx full (L.in_plan i) h1 hi.1.1
    ((excess_le_large L (show (L.step i).U ∈ (L.step i).ends from mem_insert_self ..)).trans hi.2)

theorem side_refund_weak (full : (L.localPlan (L.site i)).Full)
    (hs : sideEligible L i) : 0.48 * sideEntry L i ≤ sideRefund L i := by
  rcases (side_entry_bounds L i).1.eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact side_refund_nn L i
  have hm := selected_misses full hs.1 hs.2.1.1
  obtain ⟨U,hu,V,hv,_,hi⟩ :=
    (L.localPlan _).entire_credit hx (L.in_plan i) hs.2.1.1 hs.2.2.1 hm hp
  exact (mul_le_mul_of_nonneg_right needy_rates.1 hp.le).trans
    ((mul_le_mul_of_nonneg_left (le_min (side_entry_bounds L i).2 hi) gamma_nn).trans
      (side_refund_link (side_sharing hs) hu hv))

theorem needy_one_budget (full : (L.localPlan (L.site i)).Full)
    (hi : selectedOpen L i) (hn : oneSideNeedy L i) :
    0.977 + high (L.site i) (L.step i) ≤ siteY L L.sideCredit i + sideRefund L i := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hs : s ∈ Q.steps := L.in_plan i
  have hm := selected_misses full hi hn.1
  have hp := Q.missing_deficit hx hs (show s.increase (L.site i) ≠ 0 from
    fun h => zero_ne_one (h.symm.trans hn.1)) hm
  have hh := (Q.high_bounds hx hs).1
  have ha := (Q.bounded hx hs).1
  have he := side_refund_nn L i
  change 0.977 + high (L.site i) s ≤ Q.incidencePay hx s + sideRefund L i
  rcases (Q.sideCredit_bounds hx hs).2.eq_or_lt with strong|weak
  · linarith only [hh,ha,he,Q.strong_b_payment hx hs hn.1 strong hp]
  have h1 := Q.weak_b_payment hx hs hn.1 weak hp
  have h2 := Q.weak_credit_payment hx hs hn.1 weak
  have hd := Q.mateDifference_nn hs
  by_cases hm : 0 < mateMass L i
  · have hr : 0.48 * Q.sideCredit s ≤ sideRefund L i :=
      side_refund_weak full ⟨hi,hn,weak,hm⟩
    linarith only [hh,ha,h1,h2,hd,hr]
  have hm' : 1 - (L.trial i).z - shortLoss L i ≤ 0 :=
    (le_max_right ..).trans (not_lt.mp hm)
  have ht : 0.4 ≤ high (L.site i) s := by
    rw [shortLoss] at hm'
    change 0.4 ≤ high (L.site i) (L.step i)
    linarith only [hm',hi.1.1,(L.valid i).2.2.1,
      show (k0:ℝ)+(Column.theta:ℝ) ≤ 0.6 by norm_num [k0,Column.theta]]
  linarith only [ht,h1,hd,ha,he]

theorem selected_side_paid (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (hi : selectedOpen L i) (hn : ¬L.Principal i) :
    selectedDue L rx i - componentFees L i + 0.043 ≤ sideRefund L i := by
  rw [selectedDue,ite_eq_right hn,sideDue]
  split
  next hs =>
    have ht := open_secondary_bounds L rx i hi hn
    rw [ite_eq_left hs.2] at ht
    have hb := needy_one_budget full hi hs
    have hM : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
      linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
    have h := min_le_right (0.474:ℝ) (openTotal L rx i + componentFees L i -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i - savingPair L i)
    linarith only [hb,ht,h,hM,unusedFixed_nonneg L i,savingPair_nonneg L i]
  have hq : 1 ≤ (L.step i).increase (L.site i) := Nat.one_le_iff_ne_zero.mpr hn
  have hq' : (1:ℝ) ≤ (L.step i).increase (L.site i) := by exact_mod_cast hq
  rw [componentFees]
  linarith only [hq',side_refund_nn L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.selected_side_paid
