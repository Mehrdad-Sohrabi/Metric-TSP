import Reservations.SiteNeedyBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Actual choices for the primary two-selected low row
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 1600000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)

theorem kept_larger (full : (L.localPlan (L.site i)).Full)
    (hi : selectedOpen L i) (hk : keepMate L i) (hn : openPrimary L i)
    (hs : shortLoss L i ≤ (Column.theta:ℝ)) :
    openTotal L rx i ≤ siteY L L.sideCredit i := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have hu' : missingAt L i (L.U i) = shortLoss L i := ite_eq_left rfl
  have hv' : missingAt L i (L.V i) = farLoss (L.site i) (L.step i) :=
    ite_eq_right (show L.V i ≠ L.U i from (L.avail i).adj.ne.symm)
  have test {U : Piece (n+1)} (hU : U ∈ (L.step i).ends) (hna : unassigned L i U)
      (he : missingAt L i U ≤ (Column.theta:ℝ)) : eligibleEnd L i U :=
    ⟨hi.1,hn,⟨hU,hna,(excess_le_large L hU).trans hi.2⟩,he⟩
  by_cases hLater : ∃ U, eligibleEnd L i U ∧ ¬offersFinal L i U
  · obtain ⟨U,he,h⟩ := hLater
    exact kept_later L rx i hi hk full he h
  have paid {U : Piece (n+1)} (he : eligibleEnd L i U) :
      freeOutput L i U = 1-(fH:ℝ)-missingAt L i U :=
    ite_eq_left ⟨he,by_contra (fun h => hLater ⟨U,he,h⟩)⟩
  have hxw : (Column.theta:ℝ) < farLoss (L.site i) (L.step i) := by
    obtain ⟨U,hU,hna,h₀⟩ := hk
    by_contra! h
    have hm := (missingAt_le L i U).trans h
    have hh := paid (test hU hna hm)
    linarith only [hh,h₀,hm,show (fH:ℝ)+(Column.theta:ℝ) < 1 by norm_num [fH,Column.theta]]
  rw [farLoss_eq] at hxw
  have he := primary_simple L i hn
  have ht := pair_short_cut L i hs
  obtain ⟨_,hg,hθ,hθ',_,hc,_⟩ := needy_rates
  by_cases hna : unassigned L i (L.U i)
  · have ho := paid (test hu hna (hu'.trans_le hs))
    rw [hu'] at ho
    linarith only [kept_simple L rx i hi hk,he,ht,hxw,hθ,hθ',hs,
      (freeOutput_bounds L i (L.V i)).1,ho,show (fH:ℝ) ≤ 0.246 by norm_num [fH]]
  have hh := kept_demand L rx i hi hk hv
  have hk' := mul_le_mul_of_nonneg_right hg (shortLoss_nn L i)
  have h₀ : 0 ≤ pairShort L i := le_max_left ..
  rw [openTotal]
  linarith only [hh,hk',hc,ht,he,hxw,hθ,shortLoss_nn L i,
    mul_le_mul_of_nonneg_right hg h₀,mul_nonneg gamma_nn (freeOutput_bounds L i (L.V i)).1,
    assigned_demand L rx i hna]

def twoNeedy (L : D.Schedules hx) (i : Fin L.m) :=
  unassigned L i (L.U i) ∧ unassigned L i (L.V i)

theorem kept_mixed (hi : selectedOpen L i) (hk : keepMate L i) (hn : openPrimary L i)
    (hs : (Column.theta:ℝ) ≤ shortLoss L i) (hm : ¬twoNeedy L i) :
    openTotal L rx i ≤ siteY L L.sideCredit i := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨_,hg,hθ,_,_,hc,_⟩ := needy_rates
  have cap {U : Piece (n+1)} (hU : U ∈ (L.step i).ends) :
      openDemand L rx i U ≤ 0.335 + 0.49*shortLoss L i := by
    have h₀ : 0 ≤ pairShort L i := le_max_left ..
    linarith only [kept_demand L rx i hi hk hU,hc,pair_short_le L i,
      mul_nonneg gamma_nn (freeOutput_bounds L i U).1,mul_le_mul_of_nonneg_right hg h₀,
      mul_le_mul_of_nonneg_right hg (shortLoss_nn L i)]
  have he := primary_simple L i hn
  have h0 := (L.localPlan _).mateDifference_nn (L.in_plan i)
  rw [openTotal]
  rcases not_and_or.mp hm with h|h
  · linarith only [assigned_demand L rx i h,cap hv,he,h0,hs,hθ]
  linarith only [assigned_demand L rx i h,cap hu,he,h0,hs,hθ]

theorem unkept_bound (hi : selectedOpen L i) (hk : ¬keepMate L i) (hn : openPrimary L i) :
    openTotal L rx i ≤ siteY L L.sideCredit i +
      (if twoNeedy L i then 0 else 0.0307 - 0.90 * farLoss (L.site i) (L.step i)) := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have hu' : missingAt L i (L.U i) = shortLoss L i := ite_eq_left rfl
  have hv' : missingAt L i (L.V i) = farLoss (L.site i) (L.step i) :=
    ite_eq_right (show L.V i ≠ L.U i from (L.avail i).adj.ne.symm)
  have h₁ : (gamma:ℝ)*(1-(f:ℝ))/2 - (Sites.g₀:ℝ) + 0.1035 ≤ 0.0307 := by
    have h := Grid.sc_le (by decide +kernel : gamma*(1-f)/2-Sites.g₀+1035/10000 ≤ 307/10000)
    push_cast at h
    linarith only [h]
  have test {U : Piece (n+1)} (hU : U ∈ (L.step i).ends) (he : unassigned L i U) :
      openDemand L rx i U ≤ -0.01505 + 0.98*missingAt L i U := by
    linarith only [h₁,full_demand L rx i hU hk he,
      mul_le_mul_of_nonneg_right needy_rates.2.1 (missingAt_nn L i U)]
  have cap {U : Piece (n+1)} (hU : U ∈ (L.step i).ends) (he : unassigned L i U) :
      openDemand L rx i U ≤ -0.01505 + 0.98*farLoss (L.site i) (L.step i) := by
    linarith only [test hU he,missingAt_le L i U]
  have hm := primary_simple L i hn
  have hf := farLoss_eq L i
  have h0 := shortLoss_nn L i
  have hd := (L.localPlan _).mateDifference_nn (L.in_plan i)
  rw [openTotal]
  by_cases h : twoNeedy L i
  · rw [ite_eq_left h]
    linarith only [test hu h.1,test hv h.2,hu',hv',hf,hm,h0,hd]
  rw [ite_eq_right h]
  have needs : unassigned L i (L.U i) ∨ unassigned L i (L.V i) := by
    by_contra! hx'
    have hsmall : ¬unassigned L i (smallerEnd L i) := by
      rw [smallerEnd]; split; exact hx'.1; exact hx'.2
    have hlarge : ¬unassigned L i (largerEnd L i) := by
      rw [largerEnd]; split; exact hx'.2; exact hx'.1
    exact (assigned_closed (Bool.eq_true_of_not_eq_false hsmall)
      (Bool.eq_true_of_not_eq_false hlarge)) hi.1
  rcases needs with h'|h'
  · linarith only [cap hu h',assigned_demand L rx i (fun t => h ⟨h',t⟩),hm,hf,h0,hd]
  linarith only [cap hv h',assigned_demand L rx i (fun t => h ⟨t,h'⟩),hm,hf,h0,hd]
end Reservations.Assembly
