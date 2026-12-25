import Reservations.SiteCountActual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Second copy of the near-fH first-row payment (§12, pair:count)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Incidence
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) {a w : Fin L.m → ℝ}

theorem count_secondary_budget {i : Fin L.m} (hn : (L.step i).increase (L.site i) ≠ 0) :
    0.4 + componentFees L i ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hR : 0 ≤ paperRates.R := by linarith only [paper_secondary_rates.1]
  have hw : 0.4 ≤ paperRates.R-(2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ-0.073 := by
    have h := Grid.sc_le (by decide +kernel : 4/10 ≤ Column.R-
      (2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta-73/1000)
    simp only [paperRates]
    push_cast at h ⊢
    linarith only [h]
  have hd := mul_nonneg hR (Q.mateDifference_nn (L.in_plan i))
  have hm := mul_nonneg paperRates.b₁_nn (Q.high_bounds hx (L.in_plan i)).1
  rw [componentFees]
  refine le_trans ?_ (Q.secondary_pay hx (L.in_plan i) hn)
  split <;> linarith only [hm,hw,hd]

theorem count_J {i : Fin L.m} (h : countFirst L i) :
    highJ L i ≤ 0.008 ∧ (gamma:ℝ)*(1-(L.trial i).z) ≤ 0.38 := by
  have hw : 0 ≤ (Sites.ω:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ Sites.ω)
  have ht := Grid.sc_le (by decide +kernel : Sites.ω*(260/1000-fH) ≤ 8/1000)
  push_cast at ht
  have hz : min (Column.h:ℝ) (min (Column.theta:ℝ) (min ((L.trial i).z-fH)
      (1-(L.trial i).z))) ≤ (L.trial i).z-fH :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  rw [highJ]
  have h1 := mul_le_mul_of_nonneg_left h.2.1 hw
  have h2 := mul_le_mul_of_nonneg_left hz hw
  have h3 := mul_le_mul_of_nonneg_right count_constants.1 (sub_nonneg.mpr (rate_ceiling L i))
  exact ⟨by linarith only [ht,h1,h2],by linarith only [h3,h.1.1,count_constants.2.2.2.1]⟩

theorem count_far_available (ha : FarDirections L a) {i : Fin L.m} (h : countFirst L i)
    (hk : highCount L i = 0) :
    (gamma:ℝ)*(1-(L.trial i).z) ≤
      highSurplus L rx i - highOutstanding L rx i + (gamma:ℝ)*a i := by
  have hn := mul_nonneg gamma_nn (ha i).1
  by_cases hp : (L.step i).increase (L.site i) = 0
  · by_cases hd : 0 < (L.localPlan (L.site i)).D
    · have hh := primary_spend L rx i h.2.2.1 hp hd
      have hf := (far_payment L ha (i := i) ⟨h.1,h.2.2.1,hp,hd,hk⟩).1
      linarith only [hh,hf,mul_nonneg gamma_nn (shortLoss_nn L i)]
    have h₀ := (first_direct_paid L rx i h.1 h.2.2.1 hp).1 (not_lt.mp hd)
    have hh : highZeroExtra L rx i = 0.845*(1-(L.trial i).z) := by
      simp only [highZeroExtra,Sites.High.zeroExtra,h.2.2.1,count_lower L rx h.2.1,
        Bool.false_eq_true,ite_true,ite_false,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
        show ((0.845:ℚ):ℝ) = 0.845 by norm_num,exactRate_cast]
    have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,hp]
    rw [ho]
    linarith only [hn,h₀,hh,mul_le_mul_of_nonneg_right price_gamma.2.2.1
      (sub_nonneg.mpr (rate_ceiling L i))]
  obtain ⟨hj,hg⟩ := count_J L h
  have hh : highCommon L rx i = highJ L i := by simp [high_common_eq,h.2.2.1]
  rw [highSurplus,hh]
  linarith only [hn,hj,hg,count_secondary_budget L hp,Paths.Global.improvement_nn L i]

def assignedSurplus (i : Fin L.m) : ℝ :=
  if usesLarge L rx i ∧ highCount L i ≠ 0 then
    largeClaim L rx i - highAssignedExtra L rx i else 0

def countTail (i : Fin L.m) :=
  if highCount L i = 0 then (Sites.T:ℝ)*smallEx L i
  else if usesLarge L rx i then 0 else highSurplus L rx i

theorem countTail_nonneg (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m) :
    0 ≤ countTail L rx i := by
  unfold countTail
  split
  · exact small_price_nn L i
  split
  · exact le_rfl
  exact highSurplus_nn L rx i (full _)

theorem count_first_funds (ha : FarDirections L a) (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) {i : Fin L.m} (h : countFirst L i) {u : ℝ}
    (hu : (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) u) :
    contactGap L rx i (w i) + highImprovement L rx i - highReserve L rx i u -
      highExteriorExtra L i - assignedSurplus L rx i - (gamma:ℝ)*a i + countTail L rx i ≤ 0 := by
  have hi := count_improvement L rx h.1 h.2.1
  have hb := large_count_credit L rx h hu
  have hw' := mul_nonneg gamma_nn (witness_nn L hw i)
  obtain ⟨hz,hk⟩ := count_contact_spare L rx h
  rw [contactGap,residualContact,highReserve,assignedSurplus,countTail]
  by_cases h0 : highCount L i = 0
  · rw [ite_eq_left h0,ite_eq_right (fun hh => hh.2 h0),ite_eq_left h0]
    linarith only [hi,hb,hw',hz,count_far_available L rx ha h h0,small_price_nn L i]
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,highAdditional,h.2.2.1]
  have he : upperExtra L rx i = 0 := by simp [upperExtra,count_lower L rx h.2.1]
  have hs := highSurplus_nn L rx i (full _)
  have hf := mul_nonneg gamma_nn (ha i).1
  rw [ite_eq_right h0,ho,he,ite_eq_right h0]
  by_cases hu' : usesLarge L rx i
  · rw [ite_eq_left hu',ite_eq_left ⟨hu',h0⟩,ite_eq_left hu']
    linarith only [hi,hb,hw',hk,hf,hs]
  rw [ite_eq_right hu',ite_eq_right (fun hh => hu' hh.1),largeClaim,ite_eq_right hu',ite_eq_right hu']
  linarith only [hi,hb,hw',hk,hf,hs]


theorem count_two_caps {i : Fin L.m} (h : countFirst L i) :
    2*(gamma:ℝ)*(1-(L.trial i).z) + highJ L i ≤ 0.750 ∧
    (gamma:ℝ)*(1-(L.trial i).z) ≤ (d:ℝ)*(L.trial i).z := by
  have h₁ := Grid.sc_le (by decide +kernel : 2*gamma*(1-fH)+8/1000 ≤ 750/1000)
  have h₂ := Grid.sc_le (by decide +kernel : gamma*(1-fH) ≤ d*fH)
  push_cast at h₁ h₂
  have hγ := mul_le_mul_of_nonneg_left h.1.1 gamma_nn
  have hd := mul_le_mul_of_nonneg_left h.1.1 (show 0 ≤ (d:ℝ) by linarith only [price_gamma.2.2.2])
  constructor <;> linarith only [h₁,h₂,hγ,hd,(count_J L h).1]

theorem count_secondary_direct {i : Fin L.m} (hn : (L.step i).increase (L.site i) ≠ 0)
    (hd : (fH:ℝ) ≤ mateDifference x (L.step i)) :
    0.750 + componentFees L i ≤ siteY L L.sideCredit i := by
  let Q := L.localPlan (L.site i)
  have hs := L.in_plan i
  obtain ⟨hR,hD,hω,_⟩ := paper_secondary_rates
  have h₁ : (1:ℝ) ≤ (L.step i).increase (L.site i) :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hR)
  change 0.750 + 0.073*((L.step i).increase (L.site i):ℝ) ≤ Q.incidencePay hx (L.step i)
  rcases (Q.sideCredit_bounds hx hs).2.lt_or_eq with hw|hw
  · have hb := Q.weak_budget hx hs hw hn (r:=0) le_rfl (by simpa only [add_zero] using hD)
    simp only [mul_zero,zero_mul,add_zero] at hb
    have he : (0.750:ℝ) ≤ (Sites.W₀:ℝ)+paperRates.R*fH := by
      change (0.750:ℝ) ≤ (Sites.W₀:ℝ)+(Column.R:ℝ)*fH
      have hc := Grid.sc_le (by decide +kernel : 750/1000 ≤ Sites.W₀+Column.R*fH)
      push_cast at hc
      linarith only [hc]
    linarith only [h₂,hb,he,mul_le_mul_of_nonneg_left hd
      (show 0 ≤ paperRates.R by linarith only [hR])]
  have h₀ := Q.strong_budget hx hs hw
  have ht : ((L.step i).trial x).b ≤ paperRates.θ := (Q.selected _ hs).eligible.2.1
  have hh := mul_nonneg (show 0 ≤ 2*paperRates.d+paperRates.ω by linarith only [hR,hD,hω])
    (sub_nonneg.mpr ht)
  have hk := mul_nonneg paperRates.b₁_nn (Q.high_bounds hx hs).1
  have ha := mul_nonneg (show 0 ≤ paperRates.d by linarith only [hR,hD])
    (sub_nonneg.mpr (Q.bounded hx hs).2)
  have hc := Grid.sc_le (by decide +kernel : 823/1000 ≤ Sites.Bplus)
  push_cast at hc
  linarith only [h₀,hh,hk,ha,h₂,hc]

/-- The count credit does not need a direction when its partner cannot stop. -/
theorem count_without_direction (ha : FarDirections L a) {i : Fin L.m}
    (h : countFirst L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hu : smallerEnd L i = (L.step i).U) :
    (if highCount L i = 0 then 2 else 1) * (gamma:ℝ) * (1-(L.trial i).z) ≤
      highSurplus L rx i - highOutstanding L rx i + (gamma:ℝ)*a i := by
  have hc := count_two_caps L h
  have hn := mul_nonneg gamma_nn (ha i).1
  have hh : highCommon L rx i = highJ L i := by simp [high_common_eq,h.2.2.1]
  have ht := mul_nonneg gamma_nn (sub_nonneg.mpr (rate_ceiling L i))
  have direct : 0.750 + componentFees L i ≤ siteY L L.sideCredit i →
      2*(gamma:ℝ)*(1-(L.trial i).z) ≤
        highSurplus L rx i - highOutstanding L rx i + (gamma:ℝ)*a i := by
    intro pay
    rw [highSurplus,hh]
    linarith only [hc.1,hn,pay,Paths.Global.improvement_nn L i]
  by_cases hp : (L.step i).increase (L.site i) = 0
  · rcases le_or_gt (L.localPlan (L.site i)).D 0 with hD|hD
    · have hp₀ := (L.localPlan _).primary_pay hx (L.in_plan i) hp
      rw [ite_eq_right (not_lt.mpr hD)] at hp₀
      have hb : 0.750 ≤ paperRates.Bp := by
        have eq : (Sites.Bp:ℝ) = paperRates.Bp := by
          simp only [Sites.Bp,Sites.ωb,Rates.Bp,paperRates]
          push_cast
          rw [mul_assoc 2]
          rfl
        rw [← eq]
        have he := Grid.sc_le (by decide +kernel : 750/1000 ≤ Sites.Bp)
        push_cast at he
        linarith only [he]
      have hh₀ := mul_nonneg paper_secondary_rates.2.2.2.2.2.2.1
        ((L.localPlan _).selected (L.step i) (L.in_plan i) |>.site_terms hx).2.1
      have hm := mul_nonneg paperRates.b₁_nn ((L.localPlan _).high_bounds hx (L.in_plan i)).1
      refine le_trans ?_ (direct ?_)
      · split <;> linarith only [ht]
      rw [componentFees,hp,Nat.cast_zero,mul_zero,add_zero]
      change _ ≤ (L.localPlan _).incidencePay hx (L.step i)
      linarith only [hp₀,hh₀,hm,hb]
    have funds := primary_spend L rx i h.2.2.1 hp hD
    rw [farLoss_eq,mul_add] at funds
    have hn₀ : 0 ≤ (d:ℝ) := by linarith only [price_gamma.2.2.2]
    have hs := mul_nonneg hn₀ (shortLoss_nn L i)
    have hl := mul_nonneg gamma_nn (laterFund_nn L i hp)
    have hm := mul_le_mul_of_nonneg_left hd.le hn₀
    split
    · rename_i h0
      by_cases he : shortLoss L i ≤ (theta:ℝ)
      · have eq : farThreshold L i = shortLoss L i := ite_eq_left hu
        have avail := (ha i).2.2 ⟨h.1,h.2.2.1,hp,hD,h0⟩ (eq.trans_le he)
        rw [eq] at avail
        have gap := mul_le_mul_of_nonneg_left avail gamma_nn
        have k := mul_le_mul_of_nonneg_right far_rate_comparison.2.1 (shortLoss_nn L i)
        linarith only [hc.2,funds,hm,gap,k,hs]
      have paid := far_rate_comparison.2.2.2.trans (mul_le_mul_of_nonneg_left (le_of_not_ge he) hn₀)
      linarith only [hc.2,funds,hm,paid,hn,hl,(count_J L h).2]
    linarith only [hc.2,funds,hm,hs,hn,hl]
  have pay := direct (count_secondary_direct L hp (h.1.1.trans hd.le))
  split <;> linarith only [pay,ht]

theorem count_without_large (ha : FarDirections L a) (hw : WitnessDirections L w)
    {i : Fin L.m} (h : countFirst L i) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hu : smallerEnd L i = (L.step i).U) :
    contactGap L rx i (w i) + highImprovement L rx i - highReserve L rx i 0 -
      highExteriorExtra L i - assignedSurplus L rx i - (gamma:ℝ)*a i ≤ 0 := by
  obtain ⟨u,ho,_⟩ := large_pool_at L rx i h.1 (count_lower L rx h.2.1)
  have ub : u ≤ 1-(L.trial i).z := by
    rcases ho with he|⟨v,hv,_,he,_⟩
    · rw [he.1]; exact sub_nonneg.mpr (rate_ceiling L i)
    rw [he]
    exact sub_le_self _ ((L.localPlan _).time_nn hx (mem_filter.mp (mem_filter.mp hv).1).1 (L.in_plan i))
  have hs := large_count_credit L rx h ho
  have none : ¬usesLarge L rx i := fun hh => hd.not_ge hh.2.2.2.2.2
  have he : upperExtra L rx i = 0 := by simp [upperExtra,count_lower L rx h.2.1]
  have pay := count_without_direction L rx ha h hd hu
  obtain ⟨hz,hk⟩ := count_contact_spare L rx h
  have h₁ := count_improvement L rx h.1 h.2.1
  have h₂ := mul_le_mul_of_nonneg_left ub gamma_nn
  have h₃ := mul_nonneg gamma_nn (witness_nn L hw i)
  simp only [contactGap,residualContact,highReserve,assignedSurplus,none,largeClaim,
    false_and,ite_false,mul_zero,add_zero,sub_zero,he]
  by_cases h0 : highCount L i = 0 <;> simp only [h0,ite_true,ite_false] at pay ⊢ <;>
    linarith only [hs,h₁,h₂,h₃,pay,hz,hk,small_price_nn L i]

end Reservations.Assembly
