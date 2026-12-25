import Reservations.SpokeAdvanceSidePayment
import Reservations.CloudKruskalFeeNeedy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The full component fee with two selected members

The sharper tariff for two needy members and the unrounded side
receipt together pay the component charge. -/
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
open Exterior.Controls.Region (φ phiBill)

theorem needy_side_refund (full : (L.localPlan (L.site i)).Full)
    (hs : sideEligible L i) : 0.488 * sideEntry L i ≤ sideRefund L i := by
  rcases (side_entry_bounds L i).1.eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact side_refund_nn L i
  have hm := selected_misses full hs.1 hs.2.1.1
  obtain ⟨U,hu,V,hv,_,hi⟩ :=
    (L.localPlan _).entire_credit hx (L.in_plan i) hs.2.1.1 hs.2.2.1 hm hp
  have lower : (0.488:ℝ) ≤ gamma := by
    have h := Grid.sc_le (by decide +kernel : 488/1000 ≤ gamma)
    push_cast at h
    linarith only [h]
  exact (mul_le_mul_of_nonneg_right lower hp.le).trans
    ((mul_le_mul_of_nonneg_left (le_min (side_entry_bounds L i).2 hi) gamma_nn).trans
      (side_refund_link (side_sharing hs) hu hv))

theorem needy_component_budget (full : (L.localPlan (L.site i)).Full)
    (hi : selectedOpen L i) (hn : oneSideNeedy L i) :
    0.9805 + high (L.site i) (L.step i) ≤ siteY L L.sideCredit i + sideRefund L i := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hs : s ∈ Q.steps := L.in_plan i
  have hm := selected_misses full hi hn.1
  have hp := Q.missing_deficit hx hs (show s.increase (L.site i) ≠ 0 from
    fun h => zero_ne_one (h.symm.trans hn.1)) hm
  have hh := (Q.high_bounds hx hs).1
  have ha := (Q.bounded hx hs).1
  have he := side_refund_nn L i
  change 0.9805 + high (L.site i) s ≤ Q.incidencePay hx s + sideRefund L i
  rcases (Q.sideCredit_bounds hx hs).2.eq_or_lt with strong|weak
  · linarith only [hh,ha,he,Q.strong_b_payment hx hs hn.1 strong hp]
  have h1 := Q.weak_b_payment hx hs hn.1 weak hp
  have h2 := Q.weak_credit_payment hx hs hn.1 weak
  have hd := Q.mateDifference_nn hs
  by_cases hm : 0 < mateMass L i
  · have hr : 0.488 * Q.sideCredit s ≤ sideRefund L i :=
      needy_side_refund full ⟨hi,hn,weak,hm⟩
    linarith only [hh,ha,h1,h2,hd,hr]
  have hm' : 1 - (L.trial i).z - shortLoss L i ≤ 0 :=
    (le_max_right ..).trans (not_lt.mp hm)
  have ht : 0.4 ≤ high (L.site i) s := by
    rw [shortLoss] at hm'
    change 0.4 ≤ high (L.site i) (L.step i)
    linarith only [hm',hi.1.1,(L.valid i).2.2.1,
      show (k0:ℝ)+(Column.theta:ℝ) ≤ 0.6 by norm_num [k0,Column.theta]]
  linarith only [ht,h1,hd,ha,he]

theorem selected_side_fee (rx : RationalData x) (full : (L.localPlan (L.site i)).Full)
    (hi : selectedOpen L i) (hn : ¬L.Principal i)
    {s : ℝ} (hs : 0 ≤ s) (hm : twoNeedy L i → 0.00535 ≤ s) :
    selectedDue L rx i - componentFees L i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤
      sideRefund L i + s := by
  rw [selectedDue,ite_eq_right hn,sideDue]
  split
  next need =>
    have hk := keep_if_closed hi.1 (fun h => hn h.1)
    have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
    have hb := needy_component_budget full hi need
    have hj := kept_simple L rx i hi hk
    have ht : (L.trial i).b ≤ 0.366 :=
      (L.valid i).2.2.1.trans (by norm_num [Column.theta])
    have small : pairShort L i ≤ 0.17 + high (L.site i) (L.step i) := by
      rw [pairShort,shortLoss]
      exact max_le (by linarith only [hh]) (by linarith only [(L.valid i).2.2.1])
    have total : openTotal L rx i ≤ 0.9322 + high (L.site i) (L.step i) := by
      rw [shortLoss] at hj
      linarith only [hh,hj,ht,small,(freeOutput_bounds L i (L.U i)).1,
        (freeOutput_bounds L i (L.V i)).1]
    have he : exactLarge L rx i ≤ Sites.y := by
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [exactLarge_cast]
      exact hi.2
    have hM : 0.00951 ≤ lowMargin L rx (smallAssigned L i) i := by
      rw [lowMargin,Sites.Low.slack,ite_eq_left he,Rat.cast_add,Rat.cast_mul,
        Rat.cast_sub,exactRate_cast,show ((0.00951:ℚ):ℝ) = 0.00951 by norm_num,
        show ((35.5:ℚ):ℝ) = 35.5 by norm_num,show Sites.f = f by rfl]
      linarith only [(L.valid i).2.2.2]
    have h := min_le_right (0.474:ℝ) (openTotal L rx i + componentFees L i -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i - savingPair L i)
    rw [need.1,Nat.cast_one]
    linarith only [hb,total,h,hM,hm need.2,unusedFixed_nonneg L i,savingPair_nonneg L i]
  rw [componentFees]
  linarith only [Nat.cast_nonneg (α:=ℝ) ((L.step i).increase (L.site i)),side_refund_nn L i,hs]

end Reservations.Assembly
#print axioms Reservations.Assembly.selected_side_fee
