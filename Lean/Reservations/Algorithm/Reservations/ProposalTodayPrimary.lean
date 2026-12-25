import Reservations.ProposalTodayIncidence
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Primary incidence funds after reserving omitted witness mass

The two ends consume at most 2.52γ b + 1.26γ D'. The remaining
incidence funds cover the connector reserve and, alternatively,
a 1.16 multiple of the larger exterior budget.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Incidence Discount
set_option maxHeartbeats 2650000
set_option maxRecDepth 6600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def omittedSite (i : Fin L.m) := omittedCharge (L.site i) (L.step i)

theorem reduced_incidence {i : Fin L.m} (hp : L.Principal i)
    (hd : 0 < (L.localPlan (L.site i)).D) :
    connectorFund L i + (Sites.σ:ℝ)*(L.trial i).b + omittedSite L i ≤ siteY L L.sideCredit i ∧
    1.16 * L.outsideW i + (Sites.σ:ℝ)*(L.trial i).b + omittedSite L i ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hs : (L.step i).increase (L.site i) = 0 := hp
  have hy : siteY L L.sideCredit i = paperRates.b₁ * high (L.site i) (L.step i) +
      ((2*paperRates.b₀-paperRates.ω)*(L.trial i).b +
        ((Column.d:ℝ)*Q.deficit (L.step i) - (Column.share:ℝ)*Q.allocated (L.step i))) := by
    change Q.incidencePay hx (L.step i) = _
    rw [incidencePay,Site.Y,Bands.Region.Schedule.account,dite_eq_left (L.in_plan i)]
    dsimp only
    rw [ite_eq_left hs,ite_eq_left hd]
    rfl
  have ho : omittedSite L i ≤
      2.52*(gamma:ℝ)*(L.trial i).b + 1.26*(gamma:ℝ)*mateDifference x (L.step i) :=
    (omitted_le_exterior _ _).trans (exterior_pair L i)
  have hn₁ : 1.16 + (Sites.σ:ℝ) + 2.52*(gamma:ℝ) ≤ 2*paperRates.b₀-paperRates.ω := by
    change _ ≤ 2*(Column.share:ℝ)-((Column.rho/Column.v:ℚ):ℝ)
    have ht := Grid.sc_le (by decide +kernel : 116/100+Sites.σ+252/100*Column.gamma ≤
      2*Column.share-Column.rho/Column.v)
    push_cast at ht ⊢
    linarith only [ht]
  have hβ := mul_le_mul_of_nonneg_right hn₁ (L.valid i).2.1
  have hH := mul_nonneg paperRates.b₁_nn (Q.high_bounds hx (L.in_plan i)).1
  have hD := Q.mateDifference_nn (L.in_plan i)
  have hdiff := Q.primary_deficit hx (L.in_plan i) hp
  have hd' := Grid.sc_le (by decide +kernel : 116/100+126/100*Column.gamma ≤ Column.d)
  push_cast at hd'
  have hb : (Column.share:ℝ) ≤ (Column.d:ℝ) :=
    Rat.cast_le.mpr (by decide +kernel : Column.share ≤ Column.d)
  have hh := mul_le_mul_of_nonneg_right hb (Q.bounded hx (L.in_plan i)).1
  have hd₀ := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ (Column.d:ℝ) by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.d))
  rw [hy,connectorFund,outsideW_eq]
  constructor
  · linarith only [hβ,hH,ho,(L.valid i).2.1]
  linarith only [hβ,hH,hh,hd₀,ho,mul_le_mul_of_nonneg_right hd' hD]

theorem primary_omitted {i : Fin L.m} (hp : L.Principal i) :
    omittedSite L i ≤ siteY L L.sideCredit i := by
  by_cases hd : 0 < (L.localPlan (L.site i)).D
  · have h₀ := connector_lower L i hp
    have h := (L.localPlan (L.site i)).bounded hx (L.in_plan i)
    linarith only [(reduced_incidence L hp hd).1,h₀,h.1,h.2,
      mul_nonneg SiteRequests.sigma_nn (L.valid i).2.1]
  exact (omitted_cap _ _).trans ((by norm_num : (0.45:ℝ) ≤ 1).trans
    ((L.localPlan (L.site i)).primary_low_zero hx (L.in_plan i) hp (not_lt.mp hd)))

theorem direct_omitted (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hz : (L.trial i).z < (k0:ℝ)) (hd : lowDirect L i) :
    (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V + 0.1155 +
      componentFees L i + omittedSite L i ≤ siteY L L.sideCredit i +
        lowMargin L rx (smallAssigned L i) i := by
  let Q := L.localPlan (L.site i)
  have hs := L.in_plan i
  have hm := low_margin_bound L rx i
  have hf := (L.valid i).2.2.2
  have h0 : 0 ≤ lowMargin L rx (smallAssigned L i) i := by linarith only [hm,hf]
  by_cases hp : (L.step i).increase (L.site i) = 0
  · rw [componentFees,Q.primary_no_surcharge hx (full _) hs hz hp,hp,Nat.cast_zero,mul_zero]
    rcases hd.resolve_left (not_not.mpr hp) with hd|hd
    · change _ + omittedCharge (L.site i) (L.step i) ≤ Q.incidencePay hx (L.step i) + _
      linarith only [h0,Q.primary_low_zero hx hs hp hd,omitted_cap (L.site i) (L.step i)]
    have hZ : (Sites.z₁:ℝ) = (f:ℝ)+0.0044 := by
      rw [Sites.z₁,Rat.cast_add,show ((0.0044:ℚ):ℝ) = 0.0044 by norm_num]
      rfl
    linarith only [primary_omitted L (i:=i) hp,hd,hZ,hm]
  change Q.sideSurcharge (L.step i) (L.step i).V + 0.1155 +
    0.073*((L.step i).increase (L.site i):ℝ) + omittedCharge (L.site i) (L.step i) ≤
    Q.incidencePay hx (L.step i) + _
  linarith only [h0,Q.secondary_low_omitted hx hs hz hp]

theorem after_assigned_omitted (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m)
    (hz : (L.trial i).z < (k0:ℝ)) (hd : lowDirect L i) :
    afterAssigned L rx i + componentFees L i + omittedSite L i ≤ -0.024 := by
  rw [afterAssigned]
  linarith only [selectedColumn_upper L rx i,direct_omitted L rx full i hz hd,
    unusedFixed_nonneg L i,Paths.Global.improvement_nn L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.reduced_incidence
#print axioms Reservations.Assembly.after_assigned_omitted
