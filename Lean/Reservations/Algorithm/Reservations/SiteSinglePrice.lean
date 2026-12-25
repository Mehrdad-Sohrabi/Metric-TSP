import Reservations.SiteSinglePartner
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The entire low-site row with one selected member and two assignments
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

def singleCap (L : D.Schedules hx) (i : Fin L.m) :=
  min 0.120 ((gamma:ℝ)*(smallEx L i + largeEx L i)/2)

theorem single_pending (H : (𝒵).Selection) (ha : FarDirections L a)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    {i : Fin L.m} (hi : singleAssigned L i) :
    lowPending L rx i (q i) + memberBill L i + H.suppressedAdd (farPortion L a) i (L.U i) +
      H.suppressedAdd (farPortion L a) i (L.V i) - H.stoppedRefund rx a i -
      lowMembers L rx (smallAssigned L i) i + savingPair L i ≤
        activatedLow (exactSmall L rx i) (q i (smallerEnd L i)) + 0.005 + singleCap L i := by
  obtain ⟨_,_,hj,hy,_,_⟩ := low_domain L rx i hi.1
  have he := (single_gt rx hi).not_ge
  have hs := (smallerEnd_spec L i).1
  have h1 := H.stopped_member rx ha hs
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy hi.2.2.1
    ((low_fixed_at L rx (full _) hi.1 (((hq i).2 hi.1).1 _ hs)).2.2)
  have h2 := single_partner_price H rx ha hi
  have h3 := other_paid rx hi (q i (largerEnd L i))
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (H.suppressedAdd (farPortion L a) i)
  have cap : ((min 0.120 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      singleCap L i := by
    rw [singleCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.120:ℚ):ℝ) = 0.120 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [lowPending,lowRequest,hi.2.2.1,Sites.Low.required,ite_eq_right he,ite_eq_left rfl,
    Sites.Low.assignCredit,Rat.cast_add,Rat.cast_add,cap,Rat.cast_add,Rat.cast_add,
    show ((0.005:ℚ):ℝ) = 0.005 by norm_num,lowMembers,Rat.cast_add,Rat.cast_mul,
    memberBill_ordered,savingPair,H.stopped_split]
  rw [Sites.Low.memberCredit,ite_eq_left rfl,Rat.cast_add,Rat.cast_add,Rat.cast_div,
    show ((2:ℚ):ℝ) = 2 by norm_num] at h1
  linarith only [h1,h2,h3,h4,h5]

theorem single_unweighted (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (hA : A.Valid H) {i : Fin L.m} (hi : singleAssigned L i) :
    extraPrice rx H E a A i + savingPair L i ≤
      0.005 + singleCap L i + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
        siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have hn : ¬highSingle L i := fun h => hi.1.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  have hn' : ¬upperPair L rx i := fun h => hn h.1
  have h₁ := single_pending H ha full hq hi
  have h₂ := low_settlement H E full hq hi.1
  obtain ⟨_,_,hj,hy,_,_⟩ := low_domain L rx i hi.1
  have h₃ : activatedLow (exactSmall L rx i) (q i (smallerEnd L i)) ≤
      activatedBonus rx (bonusRate L rx) (𝒵) i (smallerEnd L i) := by
    refine low_bonus_one rx hi.1 ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm)
      hj hy ?_
    rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1,ite_eq_left rfl]
  have h₄ : 0 ≤ activatedBonus rx (bonusRate L rx) (𝒵) i (largerEnd L i) :=
    HeadSite.Access.gain_nn _ _ (bonusRate_range L rx i _).1
  rw [inactive_extra rx H E a hA (assigned_closed hi.2.2.1 hi.2.2.2),
    H.net_without_mate ha hn',suppressedNet,far_split,countedSiteCost,
    ends_permute L i (activatedBonus rx (bonusRate L rx) (𝒵) i)]
  rw [residualLow] at h₂
  linarith only [h₁,h₂,h₃,h₄,mul_nonneg gamma_nn (ha i).1,
    assignedSurplus_nn L rx i,secondSurplus_nn L i,Paths.Global.improvement_nn L i]

variable (L rx)
theorem single_direct_credit (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hz : (L.trial i).z < (k0:ℝ)) (hd : lowDirect L i) :
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V + 0.125 +
      componentFees L i ≤ siteY L L.sideCredit i + lowMargin L rx (smallAssigned L i) i := by
  let Q := L.localPlan (L.site i)
  have hs := L.in_plan i
  have hm := low_margin_bound L rx i
  have hf := (L.valid i).2.2.2
  have h0 : 0 ≤ lowMargin L rx (smallAssigned L i) i := by linarith only [hm,hf]
  change Q.sideSurcharge (L.step i) (L.step i).V + 0.125 +
      0.073*((L.step i).increase (L.site i):ℝ) ≤ Q.incidencePay hx (L.step i) + _
  by_cases hp : (L.step i).increase (L.site i) = 0
  · rw [Q.primary_no_surcharge hx (full _) hs hz hp,hp,Nat.cast_zero,mul_zero]
    rcases hd.resolve_left (not_not.mpr hp) with hd|hd
    · linarith only [h0,Q.primary_low_zero hx hs hp hd]
    have hZ : (Sites.z₁:ℝ) = (f:ℝ)+0.0044 := by
      rw [Sites.z₁,Rat.cast_add,show ((0.0044:ℚ):ℝ) = 0.0044 by norm_num]
      rfl
    have he := Q.incidencePay_floor hx hs
    rw [hp,Nat.cast_zero,mul_zero] at he
    split at he <;> linarith only [hd,hZ,hm,he]
  linarith only [h0,Q.secondary_low_budget hx hs hz hp]

variable {L rx}

theorem single_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (hA : A.Valid H) {i : Fin L.m} (hi : singleAssigned L i) :
    extraPrice rx H E a A i + componentFees L i ≤ 0 := by
  have hm := single_unweighted H E ha full hq hA hi
  have hs := savingPair_nonneg L i
  have hc : singleCap L i ≤ 0.120 := min_le_left ..
  by_cases hd : lowDirect L i
  · linarith only [hm,hs,hc,single_direct_credit L rx full i hi.1 hd,unusedFixed_nonneg L i]
  have hp : (L.step i).increase (L.site i) = 0 := (direct_off L hd).1
  have h0 : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  have he := (connector_earnings L hd).2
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
end Reservations.Assembly
