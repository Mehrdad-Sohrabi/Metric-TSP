import Reservations.ProposalNextOpen
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Paying the extra half shortfall when the mate is kept -/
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

open Incidence

theorem retained_mixed_paid (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)
    (full : (L.localPlan (L.site i)).Full) (hi : selectedOpen L i) (hk : keepMate L i)
    (hp : L.Principal i) (h : ¬twoNeedy L i) :
    openTotal L rx i + keptCorrection L i ≤ siteY L L.sideCredit i := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨_,hg,hθ,_,_,hc,_⟩ := needy_rates
  have cap {U : Piece (n+1)} (hU : U ∈ (L.step i).ends) :
      openDemand L rx i U ≤ 0.335 + 0.49*shortLoss L i := by
    have h₀ : 0 ≤ pairShort L i := le_max_left ..
    linarith only [kept_demand L rx i hi hk hU,hc,pair_short_le L i,
      mul_nonneg gamma_nn (freeOutput_bounds L i U).1,mul_le_mul_of_nonneg_right hg h₀,
      mul_le_mul_of_nonneg_right hg (shortLoss_nn L i)]
  have hc₀ := correction_bound L i
  have hh : high (L.site i) (L.step i) ≤ shortLoss L i :=
    le_add_of_nonneg_left (L.valid i).2.1
  have hcost : openTotal L rx i + keptCorrection L i ≤ 0.381 + 0.735*shortLoss L i := by
    rw [openTotal]
    rcases not_and_or.mp h with h|h
    · linarith only [cap hv,assigned_demand L rx i h,hc₀,hh]
    linarith only [cap hu,assigned_demand L rx i h,hc₀,hh]
  by_cases hd : (L.localPlan (L.site i)).D ≤ 0
  · linarith only [hcost,zero_simple L i hp hd,shortLoss_nn L i]
  have hn : openPrimary L i := ⟨hp,lt_of_not_ge hd⟩
  obtain ⟨U,hU,hna,h₀⟩ := hk
  by_cases hs : missingAt L i U ≤ (Column.theta:ℝ)
  · have he : eligibleEnd L i U := ⟨hi.1,hn,⟨hU,hna,(excess_le_large L hU).trans hi.2⟩,hs⟩
    have hl : ¬offersFinal L i U := by
      intro ho
      rw [freeOutput,ite_eq_left ⟨he,ho⟩] at h₀
      linarith only [h₀,hs,show (fH:ℝ)+(Column.theta:ℝ) < 1 by norm_num [fH,Column.theta]]
    have hsmall := missingAt_le L i U
    have hlo : shortLoss L i ≤ missingAt L i U := by
      rw [missingAt]
      split
      · exact le_rfl
      rw [farLoss_eq]
      exact le_add_of_nonneg_right ((L.localPlan _).mateDifference_nn (L.in_plan i))
    linarith only [hcost,hlo,later_simple L i full he hl,hs,needy_rates.2.2.2.1]
  linarith only [hcost,primary_simple L i hn,hs,missingAt_le L i U,farLoss_eq L i,
    hθ,shortLoss_nn L i,(L.localPlan _).mateDifference_nn (L.in_plan i)]

theorem revised_activation_margin (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : L.Principal i) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i + savingPair L i ≤
      openTotal L rx i + keptCorrection L i -
        siteY L L.sideCredit i - 0.00951 := by
  have h := revised_open_price H E ha full hq hw hi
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
  linarith only [h,hm,hf,unusedFixed_nonneg L i]
theorem revised_primary_cheapest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : openPrimary L i)
    (hk : keepMate L i) (ht : twoNeedy L i) (hs : (theta:ℝ) < shortLoss L i) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i ≤ cheapestDue L i := by
  have h := revised_open_price H E ha full hq hw hi
  have hb := kept_large_strong L rx i hi hk hp hs.le
  have hst := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1.1 hp.1
  rw [hst] at h
  have hf : componentFees L i = 0 := by
    have hz : (L.step i).increase (L.site i) = 0 := hp.1
    simp [componentFees,hz]
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  rw [lowMargin,Sites.Low.slack,ite_eq_left he,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,exactRate_cast,show ((0.00951:ℚ):ℝ) = 0.00951 by norm_num,
    show ((35.5:ℚ):ℝ) = 35.5 by norm_num,show Sites.f = f by rfl] at h
  rw [keptCorrection,ite_eq_left (.inl ht),add_zero] at h
  have h0 := savingPair_nonneg L i
  have hd := (L.localPlan _).mateDifference_nn (L.in_plan i)
  have hz := (L.valid i).2.2.2
  have bound : revisedPrice rx H E a (supplement L rx) i + componentFees L i +
      savingPair L i + 1.48*(shortLoss L i - (theta:ℝ)) +
        1.88*mateDifference x (L.step i) + 35.5*((L.trial i).z - (f:ℝ)) ≤ 0.01999 :=
    by linarith only [h,hf,hb,unusedFixed_nonneg L i]
  rw [cheapestDue]
  split
  · linarith only [bound,h0,hd,hz,hs]
  next hnot =>
    by_contra! hpos
    have h₁ : shortLoss L i < 0.38 := by
      linarith only [hpos,bound,h0,hd,hz,needy_rates.2.2.2.1]
    have h₂ : mateDifference x (L.step i) < 0.011 := by
      linarith only [hpos,bound,h0,hz,hs]
    have hm : mateDifference x (L.step i) ≤ (L.trial i).z := by
      linarith only [h₂,hz,show (0.16:ℝ) ≤ f by norm_num [f]]
    exact hnot ⟨hi,hp,ht,hs,h₁,h₂,
      by linarith only [hpos,bound,hd,hz,hs,stopped_low_gain L i hm],
      by linarith only [hpos,bound,h0,hd,hs]⟩

end Reservations.Assembly
#print axioms Reservations.Assembly.retained_mixed_paid
#print axioms Reservations.Assembly.revised_primary_cheapest
