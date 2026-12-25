import Reservations.SiteNeedySelected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Demand from the two selected members, including every actual direction. -/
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

def selectedOpen (L : D.Schedules hx) (i : Fin L.m) := lowOpen L i ∧ largeEx L i ≤ (y:ℝ)

theorem open_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) :
    extraPrice rx H E a (supplement L rx) i + savingPair L i ≤
      openDemand L rx i (L.U i) + openDemand L rx i (L.V i) +
      (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
      siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  obtain ⟨_,_,hj,hy,hjl,_⟩ := low_domain L rx i hi.1.1
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  have hn := ExtraAttachments.lowOpen_off hi.1
  have h₁ := open_selected_member H ha full hq hw hi.1 (smallerEnd_spec L i).1
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_left rfl])
  have h₂ := open_selected_member H ha full hq hw hi.1 (largerEnd_spec L i).1
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm) (hj.trans hjl) he
    (by rw [bonusRate,ite_eq_right hn,ite_eq_left hi.1.1,ite_eq_right (smaller_ne_larger L i).symm])
  have h₃ := low_aggregate H E full hq a (supplement L rx) hi.1.1
  have h₄ := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h₅ := ends_permute L i (extraNet rx H a (supplement L rx) i)
  rw [residualLow,lowPending,lowRequest,Sites.Low.required,ite_eq_left he,Rat.cast_add,
    lowMembers,Sites.Low.partnerPrice,ite_eq_left he,memberBill_ordered,smallAssigned,
    largeAssigned,Rat.cast_add,Rat.cast_mul,Rat.cast_mul] at h₃
  rw [savingPair,ends_permute L i (openDemand L rx i),smallAssigned]
  linarith only [h₁,h₂,h₃,h₄,h₅,Paths.Global.improvement_nn L i]

theorem open_primary (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : L.Principal i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤
      openDemand L rx i (L.U i) + openDemand L rx i (L.V i) -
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
  linarith only [h,hm,hf,savingPair_nonneg L i,unusedFixed_nonneg L i]
end Reservations.Assembly
