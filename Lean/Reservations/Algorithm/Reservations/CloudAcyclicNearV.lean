import Reservations.CloudAcyclicSecondaryV
import Reservations.SiteLowDirect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The narrow range near the high threshold.  A silent smaller mate has
no assigned contact, and its larger partner retains the large offer. -/
noncomputable section
namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2800000
set_option maxRecDepth 7800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g u : ℝ}

theorem base_main (hi : highSingle L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hp : (L.step i).increase (L.site i) = 0) : 0.46 ≤ funds L i := by
  rw [funds,componentFees,hp,Nat.cast_zero,mul_zero,sub_zero]
  refine le_trans ?_ (le_add_of_nonneg_right (Paths.Global.improvement_nn L i))
  let q := L.localPlan (L.site i)
  have hs := L.in_plan i
  by_cases hq : 0 < q.D
  swap
  · refine le_trans (by norm_num : (0.46:ℝ) ≤ 1) (q.primary_low_zero hx hs hp (not_lt.mp hq))
  have h := q.primary_pay hx hs hp
  rw [ite_eq_left hq] at h
  have h₁ := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  have h₂ := mul_nonneg paper_secondary_rates.2.2.2.2.2.2.1
    (((q.selected _ hs).site_terms hx).2.1)
  have h₃ := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
    linarith only [paperRates.gap,paperRates.mg_nn]) (show 0 ≤ q.deficit (L.step i) -
      mateDifference x (L.step i) by linarith only [q.primary_deficit hx hs hp,(q.bounded hx hs).1])
  have he := mul_le_mul_of_nonneg_right (show 1.883 ≤ paperRates.d from rates.2.2.1)
    (q.mateDifference_nn hs)
  have hz := rates.2.2.2.2.2.1.trans hi.1
  change _ ≤ q.incidencePay hx (L.step i)
  linarith only [h,h₁,h₂,h₃,he,hz,hd]

theorem base_funds (hi : highSingle L i) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    0.46 ≤ funds L i ∧ (2 ≤ (L.step i).increase (L.site i) → 1 ≤ funds L i) := by
  by_cases hp : (L.step i).increase (L.site i) = 0
  · exact ⟨base_main hi hd hp,fun h => by omega⟩
  have hh : (Sites.W₀:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*((Column.R:ℝ)-0.073) +
      0.073*((L.step i).increase (L.site i):ℝ) ≤ siteY L L.sideCredit i :=
    (L.localPlan _).multi_budget hx (L.in_plan i) hp
  have hb := sc_le (by decide +kernel : 46/100 ≤ Sites.W₀)
  push_cast at hb
  have h1 : 1 ≤ ((L.step i).increase (L.site i):ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hr : 1 ≤ (Column.R:ℝ)-0.073 := by linarith only [rates.2.2.2.1]
  have hq := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h1)
  rw [funds,componentFees]
  constructor
  · linarith only [hb,h1,hq,hh,Paths.Global.improvement_nn L i]
  intro hm
  have h2 : 2 ≤ ((L.step i).increase (L.site i):ℝ) := by exact_mod_cast hm
  linarith only [hb,h2,hq,hh,Paths.Global.improvement_nn L i]

theorem near (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i)
    (hf : highSecond L i = false) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hm : silent L i) (he : eligible L C i g) (hn : ¬ large L i)
    (hz : (L.trial i).z ≤ 0.260) (hu : 0 ≤ u)
    (paid : ¬ 2 ≤ (L.step i).increase (L.site i) →
      (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*u) :
    need L rx i + (gamma:ℝ)*g ≤ funds L i + allowance L rx i + (gamma:ℝ)*u := by
  have hl : highLower L rx i = true := by
    apply decide_eq_true
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num]
    linarith only [hz]
  have cost := first_paid_small rx hi hf hd hm he hn
  have hq := base_funds hi hd
  have hv := (low_delta hi hl).1
  rw [lower_margin hl]
  by_cases many : 2 ≤ (L.step i).increase (L.site i)
  · linarith only [hq.2 many,hv,cost,highUnused_nn L rx i hi full,
      mul_nonneg (show 0 ≤ (gamma:ℝ) by linarith only [rates.1]) hu]
  have hr := mul_le_mul_of_nonneg_right rates.1 (sub_nonneg.mpr (rate_ceiling L i))
  linarith only [hq.1,cost,hv,hr,hz,paid many]

end Reservations.Assembly.Mate
#print axioms Reservations.Assembly.Mate.near
