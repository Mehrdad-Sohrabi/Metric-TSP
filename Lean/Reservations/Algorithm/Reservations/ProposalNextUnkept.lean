import Reservations.ProposalNextKept
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exterior charges for an assigned end when the mate is absent -/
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


def openOmission (L : D.Schedules hx) (i : Fin L.m) :=
  if selectedOpen L i ∧ ¬ keepMate L i ∧ ¬ twoNeedy L i then
    0.62 * farLoss (L.site i) (L.step i)
  else 0

theorem omitted_open_nn (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ openOmission L i := by
  rw [openOmission]
  split
  · exact mul_nonneg (by norm_num) (farLoss_nn L i)
  exact le_rfl

theorem revised_primary_mixed_raised (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : openPrimary L i)
    (hk : ¬keepMate L i) (ht : ¬twoNeedy L i) (hl : largeEx L i < 0.105) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i +
      0.62 * farLoss (L.site i) (L.step i) ≤ 0 := by
  have h := revised_raised_price H E ha full hq hw hi hk hl
  have hs := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1.1 hp.1
  rw [hs] at h
  have hf : componentFees L i = 0 := by
    have hz : (L.step i).increase (L.site i) = 0 := hp.1
    simp [componentFees,hz]
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  have hm : 0.00951 ≤ lowMargin L rx (smallAssigned L i) i := by
    rw [lowMargin,Sites.Low.slack,ite_eq_left he,Rat.cast_add,Rat.cast_mul,
      Rat.cast_sub,exactRate_cast,show ((0.00951:ℚ):ℝ) = 0.00951 by norm_num,
      show ((35.5:ℚ):ℝ) = 35.5 by norm_num,show Sites.f = f by rfl]
    linarith only [(L.valid i).2.2.2]
  have hu : raisedCost L i (L.U i) + raisedCost L i (L.V i) =
      0.0094+0.98*farLoss (L.site i) (L.step i) := by
    rw [raisedCost,raisedCost]
    rcases open_unassigned hi.1 with h'|h'
    · rw [ite_eq_left h',ite_eq_right (fun h'' => ht ⟨h',h''⟩)]; ring
    rw [ite_eq_left h',ite_eq_right (fun h'' => ht ⟨h'',h'⟩)]; ring
  linarith only [h,hf,hm,hu,primary_simple L i hp,savingPair_nonneg L i,unusedFixed_nonneg L i,
    farLoss_eq L i,shortLoss_nn L i,(L.localPlan _).mateDifference_nn (L.in_plan i)]

theorem revised_primary_unkept (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : openPrimary L i)
    (hk : ¬keepMate L i) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i +
      openOmission L i ≤ 0 := by
  have h := revised_activation_margin H E ha full hq hw hi hp.1
  have hb := unkept_bound L rx i hi hk hp
  rw [keptCorrection,ite_eq_left (.inr hk),add_zero] at h
  rw [openOmission]
  by_cases ht : twoNeedy L i
  · rw [ite_eq_left ht] at hb
    rw [ite_eq_right (fun h => h.2.2 ht)]
    linarith only [hb,h,savingPair_nonneg L i]
  rw [ite_eq_right ht] at hb
  rw [ite_eq_left ⟨hi,hk,ht⟩]
  by_cases hl : largeEx L i < 0.105
  · exact revised_primary_mixed_raised H E ha full hq hw hi hp hk ht hl
  by_cases hd : mateDifference x (L.step i) ≤ (L.trial i).z
  · linarith only [hb,h,stopped_low_gain L i hd,hl,farLoss_nn L i]
  linarith only [hb,h,savingPair_nonneg L i,hd,farLoss_eq L i,shortLoss_nn L i,
    (L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f]]

theorem revised_open_primary_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : L.Principal i) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i +
      openOmission L i ≤ cheapestDue L i := by
  by_cases hk : keepMate L i
  case neg =>
    have hn : openPrimary L i := by_contra (fun h => hk (keep_if_closed hi.1 h))
    exact (revised_primary_unkept H E ha full hq hw hi hn hk).trans (cheapestDue_nonneg L i)
  rw [openOmission,ite_eq_right (fun h => h.2.1 hk),add_zero]
  have paid (h : openTotal L rx i + keptCorrection L i ≤ siteY L L.sideCredit i) :
      revisedPrice rx H E a (supplement L rx) i + componentFees L i ≤ cheapestDue L i := by
    linarith only [revised_activation_margin H E ha full hq hw hi hp,h,
      savingPair_nonneg L i,cheapestDue_nonneg L i]
  by_cases ht : twoNeedy L i
  case neg => exact paid (retained_mixed_paid L rx i (full _) hi hk hp ht)
  have zero : keptCorrection L i = 0 := ite_eq_left (.inl ht)
  by_cases hd : (L.localPlan (L.site i)).D ≤ 0
  · exact paid (by rw [zero,add_zero];exact kept_zero L rx i hi hk hp hd)
  have hn : openPrimary L i := ⟨hp,lt_of_not_ge hd⟩
  by_cases hs : shortLoss L i ≤ (theta:ℝ)
  · exact paid (by rw [zero,add_zero];exact kept_larger L rx i (full _) hi hk hn hs)
  exact revised_primary_cheapest H E ha full hq hw hi hn hk ht (lt_of_not_ge hs)

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_open_primary_paid
