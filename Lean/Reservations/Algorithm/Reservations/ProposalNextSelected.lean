import Reservations.ProposalNextUnkept
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All selected low sites with open ends -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 3300000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w
theorem revised_open_selected_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i +
      openOmission L i ≤ selectedDue L rx i := by
  rw [selectedDue]
  split
  next hp => exact revised_open_primary_paid H E ha full hq hw hi hp
  next hn =>
    have h := revised_open_price H E ha full hq hw hi
    have hk := keep_if_closed hi.1 (fun h => hn h.1)
    rw [openOmission,ite_eq_right (fun h => h.2.1 hk),add_zero]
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
      rw [keptCorrection,ite_eq_left (.inl ht),add_zero] at h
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
    linarith only [h,hb,hs,hh,hm,h0,hu,correction_bound L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_open_selected_paid
