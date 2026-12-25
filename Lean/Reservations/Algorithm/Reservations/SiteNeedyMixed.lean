import Reservations.SiteNeedyRaised
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Mixed selected members and the 0.105 activation threshold. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1550000
set_option maxRecDepth 3900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

theorem raised_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hk : ¬keepMate L i) (hl : largeEx L i < 0.105) :
    extraPrice rx H E a (supplement L rx) i + savingPair L i ≤
      raisedCost L i (L.U i) + raisedCost L i (L.V i) +
      (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  obtain ⟨_,_,hj,hy,hjl,_⟩ := low_domain L rx i hi.1.1
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  have ht : exactLarge L rx i < 0.105 := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    rw [exactLarge_cast,show ((0.105:ℚ):ℝ) = 0.105 by norm_num]
    exact hl
  have hn := ExtraAttachments.lowOpen_off hi.1
  have h₁ := raised_member H ha full hq hw hi.1 (smallerEnd_spec L i).1
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy hk (hjl.trans_lt ht)
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_left rfl])
  have h₂ := raised_member H ha full hq hw hi.1 (largerEnd_spec L i).1
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm) (hj.trans hjl) he hk ht
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_right (smaller_ne_larger L i).symm])
  have h₃ := low_aggregate H E full hq a (supplement L rx) hi.1.1
  have h₄ := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h₅ := ends_permute L i (extraNet rx H a (supplement L rx) i)
  rw [residualLow,lowPending,lowRequest,Sites.Low.required,ite_eq_left he,Rat.cast_add,
    lowMembers,Sites.Low.partnerPrice,ite_eq_left he,memberBill_ordered,smallAssigned,
    largeAssigned,Rat.cast_add,Rat.cast_mul,Rat.cast_mul] at h₃
  rw [savingPair,ends_permute L i (raisedCost L i),smallAssigned]
  linarith only [h₁,h₂,h₃,h₄,h₅,Paths.Global.improvement_nn L i]

theorem activation_margin (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : L.Principal i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i + savingPair L i ≤
      openTotal L rx i -
        siteY L L.sideCredit i - 0.00951 := by
  have h := open_price H E ha full hq hw hi
  have hs := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1.1 hp
  rw [hs] at h
  have hf : componentFees L i = 0 := by
    change (L.step i).increase (L.site i) = 0 at hp
    simp [componentFees,hp]
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  have hm : 0.00951 ≤ lowMargin L rx (smallAssigned L i) i := by
    rw [lowMargin,Sites.Low.slack,ite_eq_left he,Rat.cast_add,Rat.cast_mul,
      Rat.cast_sub,exactRate_cast,show ((0.00951:ℚ):ℝ) = 0.00951 by norm_num,
      show ((35.5:ℚ):ℝ) = 35.5 by norm_num,show Sites.f = f by rfl]
    linarith only [(L.valid i).2.2.2]
  rw [openTotal]
  linarith only [h,hm,hf,unusedFixed_nonneg L i]

theorem open_unassigned (hl : lowOpen L i) :
    unassigned L i (L.U i) ∨ unassigned L i (L.V i) := by
  by_contra! hx'
  have hsmall : ¬unassigned L i (smallerEnd L i) := by
    rw [smallerEnd]; split; exact hx'.1; exact hx'.2
  have hlarge : ¬unassigned L i (largerEnd L i) := by
    rw [largerEnd]; split; exact hx'.2; exact hx'.1
  exact (assigned_closed (Bool.eq_true_of_not_eq_false hsmall)
    (Bool.eq_true_of_not_eq_false hlarge)) hl

theorem primary_mixed_raised (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : openPrimary L i)
    (hk : ¬keepMate L i) (ht : ¬twoNeedy L i) (hl : largeEx L i < 0.105) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ 0 := by
  have h := raised_price H E ha full hq hw hi hk hl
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

theorem stopped_low_gain (L : D.Schedules hx) (i : Fin L.m)
    (hd : mateDifference x (L.step i) ≤ (L.trial i).z) :
    0.24*largeEx L i ≤ savingPair L i := by
  rw [savingPair,stopSaving,stopSaving,ite_eq_left (both_stop L i hd (smallerEnd_spec L i).1),
    ite_eq_left (both_stop L i hd (largerEnd_spec L i).1),
    endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i),
    endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
  linarith only [mul_nonneg gamma_nn (high_small_nn L i),
    mul_le_mul_of_nonneg_right needy_rates.1 (high_large_nn L i)]

theorem primary_unkept (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : openPrimary L i)
    (hk : ¬keepMate L i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ 0 := by
  have h := activation_margin H E ha full hq hw hi hp.1
  have hb := unkept_bound L rx i hi hk hp
  by_cases ht : twoNeedy L i
  · rw [ite_eq_left ht] at hb
    linarith only [hb,h,savingPair_nonneg L i]
  rw [ite_eq_right ht] at hb
  by_cases hl : largeEx L i < 0.105
  · exact primary_mixed_raised H E ha full hq hw hi hp hk ht hl
  by_cases hd : mateDifference x (L.step i) ≤ (L.trial i).z
  · linarith only [hb,h,stopped_low_gain L i hd,hl,farLoss_nn L i]
  linarith only [hb,h,savingPair_nonneg L i,hd,farLoss_eq L i,shortLoss_nn L i,
    (L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f]]
end Reservations.Assembly
