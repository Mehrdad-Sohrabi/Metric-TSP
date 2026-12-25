import Reservations.SiteNeedyPrimary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Secondary mixed selected sites and multiple components at low rates
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)

theorem secondary_simple (full : (L.localPlan (L.site i)).Full) (hi : lowOpen L i)
    (hn : ¬L.Principal i) :
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V + componentFees L i +
      0.46 + 2.6*high (L.site i) (L.step i) ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hs := L.in_plan i
  change (L.step i).increase (L.site i) ≠ 0 at hn
  have hR : 0 ≤ paperRates.R := by linarith only [paper_secondary_rates.1]
  have hw : 0.46 ≤ paperRates.R-(2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ-0.073 := by
    have h := Grid.sc_le (by decide +kernel : 46/100 ≤ Column.R-
      (2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta-73/1000)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  change Q.sideSurcharge (L.step i) (L.step i).V + 0.073*((L.step i).increase (L.site i):ℝ)
    + 0.46 + paperRates.b₁*high (L.site i) (L.step i) ≤ Q.incidencePay hx (L.step i)
  rcases (Q.sideCredit_bounds hx hs).2.eq_or_lt with e|e
  · obtain ⟨hr,hd,ho,_⟩ := paper_secondary_rates
    have hq : (1:ℝ) ≤ (L.step i).increase (L.site i) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₁ := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hq)
    have h₂ := mul_nonneg (hR.trans hd) (sub_nonneg.mpr (Q.bounded hx hs).2)
    have hθ : ((L.step i).trial x).b ≤ paperRates.θ := (L.valid i).2.2.1
    have h₃ := mul_nonneg (show 0 ≤ 2*paperRates.d+paperRates.ω by linarith only [hR,hd,ho])
      (sub_nonneg.mpr hθ)
    have h₄ := Grid.sc_le (by decide +kernel : 84/100 ≤ Sites.Bplus)
    push_cast at h₄
    linarith only [h₁,h₂,h₃,h₄,Q.strong_budget hx hs e,Q.surcharge_bound _ hi.1]
  have hp : Q.assignedLow (L.step i) (L.step i).V ⊆ (L.step i).C := by
    intro V hv
    obtain ⟨hu,ha,_⟩ := Q.low_assigned hx full hs hi.1 hv
    exact Q.weak_principal hx hs e (mem_filter.mp hv).1 hu ha.2.2.1
  rw [sideSurcharge,ite_eq_left hp]
  have h := Q.secondary_pay hx hs hn
  rw [ite_eq_left e] at h
  linarith only [h,hw,mul_nonneg hR (Q.mateDifference_nn hs)]

theorem open_scalars (hi : lowOpen L i) :
    (gamma:ℝ)*shortLoss L i ≤ 0.18+0.49*high (L.site i) (L.step i) ∧
    (gamma:ℝ)*pairShort L i ≤ 0.084+0.49*high (L.site i) (L.step i) ∧
    0.376 ≤ (gamma:ℝ)*(1-(L.trial i).z) := by
  obtain ⟨hg,hg',_,hθ,_⟩ := needy_rates
  have ht := (L.valid i).2.2.1
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hm : pairShort L i ≤ 0.17 + high (L.site i) (L.step i) := by
    rw [pairShort,shortLoss]
    exact max_le (by linarith only [hh]) (by linarith only [ht])
  have h0 : 0 ≤ pairShort L i := le_max_left ..
  have hs : shortLoss L i ≤ (Column.theta:ℝ) + high (L.site i) (L.step i) :=
    add_le_add_left ht _
  have hk : (L.trial i).z ≤ 0.216 := hi.1.le.trans (by norm_num [k0])
  refine ⟨?_,?_,?_⟩
  · linarith only [hs,hθ,mul_le_mul_of_nonneg_right hg' (shortLoss_nn L i)]
  · linarith only [hm,mul_le_mul_of_nonneg_right hg' h0]
  linarith only [hk,mul_le_mul_of_nonneg_right hg (show 0 ≤ 1-(L.trial i).z by linarith only [hk])]

theorem open_secondary_bounds (hi : selectedOpen L i) (hn : ¬L.Principal i) :
    openTotal L rx i ≤ (if twoNeedy L i then 0.934 else 0.416) + high (L.site i) (L.step i) := by
  have hk := keep_if_closed hi.1 (fun h => hn h.1)
  obtain ⟨hs,hp,hz⟩ := open_scalars L i hi.1
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hg := needy_rates.2.2.2.2.2.1
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have bound {U : Piece (n+1)} (h : U ∈ (L.step i).ends) :
      openDemand L rx i U ≤ 0.46675 + 0.49*high (L.site i) (L.step i) := by
    linarith only [hs,hp,hg,kept_demand L rx i hi hk h,
      mul_nonneg gamma_nn (freeOutput_bounds L i U).1]
  have assigned {U : Piece (n+1)} (h : U ∈ (L.step i).ends) (ha : ¬unassigned L i U) :
      openDemand L rx i U ≤ -0.05225 + 0.245*high (L.site i) (L.step i) := by
    linarith only [hs,hz,kept_assigned L rx i hi hk h ha]
  rw [openTotal]
  split
  · linarith only [bound hu,bound hv,hh]
  next h =>
    rcases not_and_or.mp h with h|h
    · linarith only [assigned hu h,bound hv,hh]
    linarith only [assigned hv h,bound hu,hh]

theorem secondary_multiple (hn : 2 ≤ (L.step i).increase (L.site i)) :
    1.51 + componentFees L i ≤ siteY L L.sideCredit i := by
  have hq : (2:ℝ) ≤ (L.step i).increase (L.site i) := by exact_mod_cast hn
  have hr : 1.15 ≤ paperRates.R := by
    change 1.15 ≤ (Column.R:ℝ)
    have h := Grid.sc_le (by decide +kernel : 115/100 ≤ Column.R)
    push_cast at h; linarith only [h]
  have hw := Grid.sc_le (by decide +kernel : 46/100 ≤ Sites.W₀)
  push_cast at hw
  have h := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ ((L.step i).increase (L.site i):ℝ)-1 by
    linarith only [hq])
  rw [componentFees]
  change _ ≤ (L.localPlan _).incidencePay hx (L.step i)
  linarith only [h,hw,hq,(L.localPlan _).multi_budget hx (L.in_plan i) (by omega)]
end Reservations.Assembly
