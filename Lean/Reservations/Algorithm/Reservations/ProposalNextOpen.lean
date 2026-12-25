import Reservations.ProposalNextMember
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Aggregate low bill and the mixed pair without a retained mate -/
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


def keptCorrection (L : D.Schedules hx) (i : Fin L.m) :=
  if twoNeedy L i ∨ ¬keepMate L i then (0:ℝ) else (gamma:ℝ)*high (L.site i) (L.step i)/2

theorem correction_bound (L : D.Schedules hx) (i : Fin L.m) :
    keptCorrection L i ≤ 0.245*high (L.site i) (L.step i) := by
  have h := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  rw [keptCorrection];split <;> linarith only [h,mul_le_mul_of_nonneg_right needy_rates.2.1 h]

theorem revised_open_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i ≤
      openTotal L rx i + keptCorrection L i +
      (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  obtain ⟨_,_,hj,hy,hjl,_⟩ := low_domain L rx i hi.1.1
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  have hn := ExtraAttachments.lowOpen_off hi.1
  have h₁ := revised_open_selected_member H ha full hq hw hi.1 (smallerEnd_spec L i).1
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_left rfl])
  have h₂ := revised_open_selected_member H ha full hq hw hi.1 (largerEnd_spec L i).1
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm) (hj.trans hjl) he
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_right (smaller_ne_larger L i).symm])
  have h₃ := revised_aggregate H E full hq a (supplement L rx) hi.1.1
  have h₄ := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h₅ := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [residualLow,lowPending,lowRequest,Sites.Low.required,ite_eq_left he,Rat.cast_add,
    lowMembers,Sites.Low.partnerPrice,ite_eq_left he,memberBill_ordered,smallAssigned,
    largeAssigned,Rat.cast_add,Rat.cast_mul,Rat.cast_mul] at h₃
  have h₆ := keptExtra_total hi.1
  rw [ends_permute L i (keptExtra L i)] at h₆
  rw [savingPair,openTotal,ends_permute L i (openDemand L rx i),smallAssigned,keptCorrection]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,Paths.Global.improvement_nn L i]
theorem revised_raised_member (H : (𝒵).Selection) (ha : FarDirections L a)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (hw : WitnessDirections L w)
    (hi : lowOpen L i) (hu : U ∈ (L.step i).ends)
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y)
    (hk : ¬keepMate L i) (hj₁ : j < 0.105)
    (hr : bonusRate L rx i U = (Sites.Low.assignedCoeff j:ℝ)) :
    (Sites.Low.memberCredit ((L.localPlan (L.site i)).hasLow (L.step i) U)
        (exactRate L rx i) j:ℝ) - lowBase L rx i U (q i U) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x U) + revisedNet rx H a (supplement L rx) i U -
      (Sites.Ss:ℝ)*j + stopSaving L U ≤ raisedCost L i U := by

  rw [raisedCost]
  by_cases hn : unassigned L i U
  case neg =>
    rw [ite_eq_right hn]
    have hl := revised_open_selected_member H ha full hq hw hi hu hj h0 hy hr
    rw [keptExtra,ite_eq_left (.inr hk),add_zero] at hl
    exact hl.trans (assigned_demand L rx i hn)
  rw [ite_eq_left hn]
  have h := Bool.eq_false_iff.mp hn
  let B := supplement L rx
  have he := extra_selected rx H a B hu hj h0 hy
  obtain ⟨hf,_,_,_⟩ := Sites.Low.bonus_bounds h0
  have hm := ExtraAttachments.Valid.no_upper rx B hi U
  have hp : (0:ℝ) ≤ B.mate i U := (supplement_bound L rx i U).1
  have hinc : B.inc i U = freeOutput L i U := rfl
  rw [open_revised_net H rx ha hq hw hi U,Sites.Low.memberCredit]
  have hbase : lowBase L rx i U (q i U) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,h]
  have ht : freeOutput L i U + B.mate i U ≤
      (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,hinc]; linarith only [((𝒵).incoming_bounds i U).1]
  have hb := (output_present L i hu hk hn).2.2
  have hr' := revised_ordinary L rx hu ⟨hi,.inl hn⟩ hj
  have hg := table_activation H B rx hj h0 hy hr' (Sites.Low.coeff_le_assigned j) hf le_rfl
    (1-Sites.fH) (s := missingAt L i U) ht
    (by rw [Rat.cast_sub,Rat.cast_one,show Sites.fH = fH from rfl]
        linarith only [hp,hb]) (missingAt_nn L i U)
  obtain ⟨h1,h2,_⟩ := low_domain L rx i hi.1
  have ha' := Grid.sc_le (Sites.Low.raised_target h1 h2.le h0 hj₁)
  rw [Rat.cast_add] at ha'
  have hc := Grid.sc_le (by decide +kernel :
    gamma*(1-f)/2+Sites.g₀+5775/100000 - (3/2)*gamma*(1-fH) - 213/10000 ≤ -3635/100000)
  push_cast at hc
  have hd : ((213/10000:ℚ):ℝ) = 0.0213 := by norm_num
  rw [hd] at ha'
  have hn' : (Sites.needy j:ℝ) ≤ 0.1155 :=
    (Rat.cast_le.mpr (min_le_left _ _)).trans_eq (by norm_num)
  rw [ite_eq_right h,hbase]
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_one,exactRate_cast,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
  linarith only [he,hg,hn',ha',hc,mul_nonneg gamma_nn hp,
    congrArg (fun z => (gamma:ℝ)*z) hb,
    mul_le_mul_of_nonneg_left (L.valid i).2.2.2 gamma_nn,
    mul_le_mul_of_nonneg_right needy_rates.2.1 (missingAt_nn L i U),missingAt_le L i U]
theorem revised_raised_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hk : ¬keepMate L i) (hl : largeEx L i < 0.105) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i ≤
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
  have h₁ := revised_raised_member H ha full hq hw hi.1 (smallerEnd_spec L i).1
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy hk (hjl.trans_lt ht)
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_left rfl])
  have h₂ := revised_raised_member H ha full hq hw hi.1 (largerEnd_spec L i).1
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm) (hj.trans hjl) he hk ht
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_right (smaller_ne_larger L i).symm])
  have h₃ := revised_aggregate H E full hq a (supplement L rx) hi.1.1
  have h₄ := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h₅ := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [residualLow,lowPending,lowRequest,Sites.Low.required,ite_eq_left he,Rat.cast_add,
    lowMembers,Sites.Low.partnerPrice,ite_eq_left he,memberBill_ordered,smallAssigned,
    largeAssigned,Rat.cast_add,Rat.cast_mul,Rat.cast_mul] at h₃
  rw [savingPair,ends_permute L i (raisedCost L i),smallAssigned]
  linarith only [h₁,h₂,h₃,h₄,h₅,Paths.Global.improvement_nn L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_open_price
#print axioms Reservations.Assembly.revised_raised_price
