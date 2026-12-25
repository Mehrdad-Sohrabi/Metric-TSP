import Reservations.ProposalTodayPrimary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paying the connector column with the omitted charges included

The incidence rate after the two exterior deductions is only 1.16.
We use it above 0.063. Between 0.05 and 0.063, a large-end excess of
at least 0.10 also guarantees its actual stopping credit.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 2300000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem small_outside_stop (i : Fin L.m)
    (h : L.outsideW i ≤ 0.063) (hl : 0.10 ≤ largeEx L i) :
    0.024 ≤ savingPair L i := by
  have he : mateDifference x (L.step i) ≤ (L.trial i).z := by
    rw [outsideW_eq] at h
    have hf : 0.063 ≤ (L.trial i).z :=
      le_trans (by norm_num [f] : (0.063:ℝ) ≤ f) (L.valid i).2.2.2
    linarith only [hf,h,(L.valid i).2.1]
  have hg := Grid.sc_le (by decide +kernel : 24/1000 ≤ gamma*(10/100)/2)
  push_cast at hg
  rw [savingPair,stopSaving,stopSaving,ite_eq_left (both_stop L i he (smallerEnd_spec L i).1),
    ite_eq_left (both_stop L i he (largerEnd_spec L i).1),
    endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i),
    endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
  linarith only [hg,mul_le_mul_of_nonneg_left hl gamma_nn,mul_nonneg gamma_nn (high_small_nn L i)]

theorem column_omitted (i : Fin L.m) (hi : lowPairUsed L i) (hn : ¬lowDirect L i) :
    selectedColumn L rx i - savingPair L i - 0.0185 +
      (Sites.σ:ℝ)*(L.trial i).b - siteY L L.sideCredit i + omittedSite L i ≤ connectorDue L i := by
  have hb := selectedColumn_upper L rx i
  have hs := savingPair_nonneg L i
  obtain ⟨hp,hd,_⟩ := direct_off L hn
  obtain ⟨hf,hw⟩ := reduced_incidence L hp hd
  rw [connectorDue]
  split
  · linarith only [hb,hs,hf]
  next hc =>
    by_cases ho : 0.063 ≤ L.outsideW i
    · linarith only [hb,hs,hw,ho]
    have h0 : 0 ≤ connectorFund L i := by
      have hh := (L.localPlan _).bounded hx (L.in_plan i)
      linarith only [connector_lower L i hp,hh.1,hh.2]
    by_cases hh : L.outsideW i ≤ 0.05
    · by_cases hl : 0.23 ≤ largeEx L i
      · linarith only [h0,hf,savingPair_large L rx i hh hl]
      have hD : 0.073 ≤ connectorFund L i := by
        apply connector_paid L i hp
        by_contra h
        apply hc
        exact ⟨hi,hn,lt_of_not_ge (fun h₁ => h (.inl h₁)),
          fun he => lt_of_not_ge (fun h₁ => h (.inr ⟨he,h₁⟩)),
          lt_of_not_ge ho,lt_of_not_ge hl,.inl hh⟩
      linarith only [hb,hs,hf,hD]
    by_cases hl : 0.10 ≤ largeEx L i
    · linarith only [hb,small_outside_stop L i (not_le.mp ho).le hl,hw,hh]
    have hD : 0.073 ≤ connectorFund L i := by
      apply connector_paid L i hp
      by_contra h
      apply hc
      exact ⟨hi,hn,lt_of_not_ge (fun h₁ => h (.inl h₁)),
        fun he => lt_of_not_ge (fun h₁ => h (.inr ⟨he,h₁⟩)),
        lt_of_not_ge ho,by linarith only [hl],.inr (lt_of_not_ge hl)⟩
    linarith only [hb,hs,hf,hD]

theorem connector_omitted (full : ∀ R, (L.localPlan R).Full)
    {i : Fin L.m} (hi : lowPairUsed L i) (hn : ¬lowDirect L i) :
    afterAssigned L rx i + 2*(Sites.chosen (exactRate L rx i):ℝ) - savingPair L i -
      (2*(Sites.σ:ℝ) - 0.0002) + omittedSite L i ≤ connectorDue L i := by
  have hp := (direct_off L hn).1
  have hg := low_margin_bound L rx i
  have hs := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1 hp
  rw [afterAssigned,hs]
  linarith only [column_omitted L rx i hi hn,upgrade_gain L rx i,hg,
    (L.valid i).2.2.2,Paths.Global.improvement_nn L i]

end Reservations.Assembly
#print axioms Reservations.Assembly.connector_omitted
