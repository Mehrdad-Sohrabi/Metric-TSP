import Reservations.SiteNeedySecondary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# All open rows at low sites where both members are selected

The remaining charges are the cheapest attachment from §12 and the
single-side payment for two needy members. They occur on disjoint classes.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1500000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m}
local notation "𝒵" => fundedRequests L p q t l w

def oneSideNeedy (L : D.Schedules hx) (i : Fin L.m) :=
  (L.step i).increase (L.site i) = 1 ∧ twoNeedy L i

def sideDue (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  if oneSideNeedy L i then
    min 0.474 (openTotal L rx i + componentFees L i - siteY L L.sideCredit i -
      unusedFixed L i - lowMargin L rx (smallAssigned L i) i - savingPair L i)
  else 0

def selectedDue (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  if L.Principal i then cheapestDue L i else sideDue L rx i

theorem no_unassigned_charge (hi : unassigned L i (L.V i)) :
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V = 0 := by
  rw [sideSurcharge]
  refine ite_eq_left ?_
  intro V hv
  exact (Bool.false_ne_true (hi.symm.trans (decide_eq_true ⟨V,hv⟩))).elim

theorem open_selected_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ selectedDue L rx i := by
  rw [selectedDue]
  split
  next hp => exact open_primary_paid H E ha full hq hw hi hp
  next hn =>
    have h := open_price H E ha full hq hw hi
    change _ ≤ openTotal L rx i + _ - _ - _ - _ at h
    have hb := open_secondary_bounds L rx i hi hn
    have hs := secondary_simple L i (full _) hi.1 hn
    have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
    have hm : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
      linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
    have h0 := savingPair_nonneg L i
    have hu := unusedFixed_nonneg L i
    rw [sideDue]
    by_cases ht : twoNeedy L i
    · rw [ite_eq_left ht] at hb
      rw [no_unassigned_charge ht.2] at h hs
      split
      · exact le_min (by linarith only [h,hb,hs,hh,hm,h0,hu]) (by linarith only [h])
      next hc =>
        have hq' : 2 ≤ (L.step i).increase (L.site i) := by
          have h1 : (L.step i).increase (L.site i) ≠ 1 := fun he => hc ⟨he,ht⟩
          change (L.step i).increase (L.site i) ≠ 0 at hn
          omega
        linarith only [h,hb,hs,hh,hm,h0,hu,secondary_multiple L i hq']
    rw [ite_eq_right ht] at hb
    rw [ite_eq_right (show ¬oneSideNeedy L i from fun h => ht h.2)]
    linarith only [h,hb,hs,hh,hm,h0,hu]
end Reservations.Assembly
