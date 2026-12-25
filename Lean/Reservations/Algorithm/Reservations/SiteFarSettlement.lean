import Reservations.SiteSuppressedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Farthest-contact payment, manuscript §12

At k = 0 the incidence budget can be used together with a heavy
contact of either member. This removes the need to choose a pair
direction for D′ > z. Below one half this closes the contact bill
on every one-small site.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) {a w : Fin L.m → ℝ}

theorem highJ_nonnegative (i : Fin L.m) (hi : highSingle L i) : 0 ≤ highJ L i :=
  mul_nonneg (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.ω))
    (le_min (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.h))
      (le_min Incidence.paperPolicy.theta_nn
        (le_min (sub_nonneg.mpr hi.1) (sub_nonneg.mpr (rate_ceiling L i)))))

theorem far_large_difference (ha : FarDirections L a) (hw : WitnessDirections L w)
    {i : Fin L.m} (h : needsFar L i) (hd : (L.trial i).z ≤ mateDifference x (L.step i)) :
    contactGap L rx i (w i) ≤ (gamma:ℝ)*a i := by
  have h₀ := (first_secondary_claim L rx i h.1 h.2.1).1
  have hh : highCommon L rx i = highJ L i := by simp [high_common_eq,h.2.1]
  rw [hh] at h₀
  have hb := (far_payment L ha h).2 hd
  have hc := primary_spend L rx i h.2.1 h.2.2.1 h.2.2.2.1
  have hl : 0 ≤ largeClaim L rx i := by
    rw [largeClaim]
    split
    · exact mul_nonneg gamma_nn (sub_nonneg.mpr (rate_ceiling L i))
    exact le_rfl
  rw [contactGap,residualContact,ite_eq_left h.2.2.2.2]
  linarith only [hb,hc,hl,h₀,highJ_nonnegative L i h.1,small_price_nn L i,
    mul_nonneg gamma_nn (witness_nn L hw i)]

theorem far_full_rate (ha : FarDirections L a) (hw : WitnessDirections L w)
    {i : Fin L.m} (h : needsFar L i) :
    contactGap L rx i (w i) ≤ highZeroExtra L rx i - largeClaim L rx i -
      (Sites.T:ℝ)*smallEx L i - (gamma:ℝ)*(1-(L.trial i).z) -
      (gamma:ℝ)*shortLoss L i + (gamma:ℝ)*a i := by
  have hb := (far_payment L ha h).1
  have hc := primary_spend L rx i h.2.1 h.2.2.1 h.2.2.2.1
  rw [contactGap,residualContact,ite_eq_left h.2.2.2.2]
  linarith only [hb,hc,mul_nonneg gamma_nn (witness_nn L hw i)]

theorem far_lower_paid (ha : FarDirections L a) (hw : WitnessDirections L w)
    {i : Fin L.m} (h : needsFar L i) (hl : highLower L rx i = true) :
    contactGap L rx i (w i) ≤ (gamma:ℝ)*a i := by
  rcases le_total (L.trial i).z (mateDifference x (L.step i)) with hd|hd
  · exact far_large_difference L rx ha hw h hd
  have hu : usesLarge L rx i := ⟨h.1,hl,h.2.1,h.2.2.1,h.2.2.2.1,hd⟩
  have hz := far_full_rate L rx ha hw h
  rw [zero_large L rx i hu] at hz
  linarith only [hz,mul_nonneg gamma_nn (shortLoss_nn L i),small_price_nn L i,
    mul_le_mul_of_nonneg_right price_gamma.1 (sub_nonneg.mpr (rate_ceiling L i))]

theorem every_lower_contact (ha : FarDirections L a) (hw : WitnessDirections L w)
    (hp : SecondaryPaid L rx w) (hf : ∀ R, (L.localPlan R).Full)
    {i : Fin L.m} (hi : highSingle L i) (hl : highLower L rx i = true) :
    contactGap L rx i (w i) ≤ (gamma:ℝ)*a i := by
  have hn := mul_nonneg gamma_nn (ha i).1
  by_cases h : highCount L i ≠ 0 ∨ highSecond L i = true
  · exact (contact_lower L rx hw hp hf hi hl h).trans hn
  push Not at h
  have hs := Bool.eq_false_iff.mpr h.2
  by_cases hp₀ : (L.step i).increase (L.site i) = 0
  · by_cases hd : 0 < (L.localPlan (L.site i)).D
    · exact far_lower_paid L rx ha hw ⟨hi,hs,hp₀,hd,h.1⟩ hl
    exact (contact_direct L rx hw hp hi hs (.inr (.inl (not_lt.mp hd)))).trans hn
  exact (contact_direct L rx hw hp hi hs (.inl hp₀)).trans hn

/-- Remaining need for a pair direction, first upper row only. -/
def pairDemand (i : Fin L.m) : ℝ :=
  if highCount L i = 0 then
    highZeroExtra L rx i - (Sites.T:ℝ)*smallEx L i - (gamma:ℝ)*(1-(L.trial i).z) -
      (gamma:ℝ)*shortLoss L i
  else highAssignedExtra L rx i + upperExtra L rx i - (gamma:ℝ)*shortLoss L i

def needsPair (i : Fin L.m) : Prop :=
  (L.step i).increase (L.site i) = 0 ∧ 0 < (L.localPlan (L.site i)).D ∧
    mateDifference x (L.step i) ≤ (L.trial i).z

theorem first_upper_contact (ha : FarDirections L a) (hw : WitnessDirections L w)
    (hp : SecondaryPaid L rx w) {i : Fin L.m} (hi : highSingle L i)
    (hl : highLower L rx i = false) (hs : highSecond L i = false) :
    contactGap L rx i (w i) ≤ (gamma:ℝ)*a i + if needsPair L i then pairDemand L rx i else 0 := by
  have hn := mul_nonneg gamma_nn (ha i).1
  by_cases he : needsPair L i
  · rw [ite_eq_left he]
    have hu : ¬usesLarge L rx i := fun h => Bool.false_ne_true (hl.symm.trans h.2.1)
    by_cases hk : highCount L i = 0
    · have h := far_full_rate L rx ha hw (i := i) ⟨hi,hs,he.1,he.2.1,hk⟩
      rw [largeClaim,ite_eq_right hu] at h
      rw [pairDemand,ite_eq_left hk]
      linarith only [h]
    have hc := primary_far_spend L rx i hs he.1 he.2.1
    rw [contactGap,residualContact,ite_eq_right hk,ite_eq_right hu,pairDemand,ite_eq_right hk]
    linarith only [hc,hn,farLoss_nn L i,mul_nonneg gamma_nn (laterFund_nn L i he.1),
      mul_nonneg gamma_nn (witness_nn L hw i)]
  rw [ite_eq_right he,add_zero]
  by_cases h0 : (L.step i).increase (L.site i) = 0
  · by_cases hd : 0 < (L.localPlan (L.site i)).D
    · have hm := lt_of_not_ge (fun hm => he ⟨h0,hd,hm⟩)
      by_cases hk : highCount L i = 0
      · exact far_large_difference L rx ha hw ⟨hi,hs,h0,hd,hk⟩ hm.le
      exact (contact_direct L rx hw hp hi hs (.inr (.inr ⟨hm,hk⟩))).trans hn
    exact (contact_direct L rx hw hp hi hs (.inr (.inl (not_lt.mp hd)))).trans hn
  exact (contact_direct L rx hw hp hi hs (.inl h0)).trans hn

end Reservations.Assembly
