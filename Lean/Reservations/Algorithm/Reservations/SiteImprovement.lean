import Reservations.SiteNoContacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Where the extra high-site saving must be supplied (§12)

For z at least 0.260 through 0.61 both formulas for Δ are nonpositive
on their respective domains. For all lower rates the debit is at most
0.170. At multiple nonprincipal components the direct budget covers it
without any restriction on the excess.
-/
namespace Reservations.Sites
set_option maxHeartbeats 1600000

theorem lower_delta (z E : ℚ) (hz : fH ≤ z) :
    improvement true z E ≤ 0.170 ∧ (0.260 ≤ z → improvement true z E ≤ 0) := by
  have h₁ := le_max_left (0:ℚ) (2-E)
  have h₂ := le_max_left (0:ℚ) (E-2)
  have hf : fH ≤ 0.2455 := by decide +kernel
  simp only [improvement,ite_true,posPart]
  exact ⟨by linarith only [hz,h₁,h₂],fun h => by linarith only [hf,h,h₁,h₂]⟩

theorem upper_delta {z : ℚ} (E : ℚ) (hz : z ≤ 0.61) :
    improvement false z E ≤ 0 := by
  have h₁ := le_max_right (0:ℚ) (zc-z)
  have h₂ := le_max_left (0:ℚ) (z-zc)
  have h₃ := mul_nonneg (by decide +kernel : 0 ≤ lam) (le_max_left (0:ℚ) (E₀ z-E))
  have h₄ : 0.633 ≤ zc := by decide +kernel
  simp only [improvement,Bool.false_eq_true,ite_false,tent,posPart]
  linarith only [hz,h₁,h₂,h₃,h₄]

end Reservations.Sites

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests
set_option maxHeartbeats 2500000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem through_upper (i : Fin L.m) (hi : highSingle L i)
    (hz : (L.trial i).z ≤ 0.61) :
    highImprovement L rx i ≤ 0.170 ∧
      (0.260 ≤ (L.trial i).z ∨ highLower L rx i = false → highImprovement L rx i ≤ 0) := by
  have hf : Sites.fH ≤ exactRate L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast]
    exact hi.1
  have hu : exactRate L rx i ≤ 0.61 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast,show ((0.61:ℚ):ℝ) = 0.61 by norm_num]
    exact hz
  let e := exactSmall L rx i + exactLarge L rx i
  rw [highImprovement]
  cases hl : highLower L rx i with
  | false =>
    have h := Grid.sc_le (Sites.upper_delta e hu)
    rw [Rat.cast_zero] at h
    exact ⟨h.trans (by norm_num),fun _ => h⟩
  | true =>
    obtain ⟨ha,hb⟩ := Sites.lower_delta (exactRate L rx i) e hf
    have h := Grid.sc_le ha
    rw [show ((0.170:ℚ):ℝ) = 0.170 by norm_num] at h
    refine ⟨h,fun he => ?_⟩
    have ht : 0.260 ≤ exactRate L rx i := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [exactRate_cast,show ((0.260:ℚ):ℝ) = 0.260 by norm_num]
      exact he.resolve_right (Ne.symm Bool.false_ne_true)
    exact (Grid.sc_le (hb ht)).trans_eq Rat.cast_zero

theorem first_contact_price (i : Fin L.m) (hi : highSingle L i)
    (hs : highSecond L i = false) (hn : ¬usesLarge L rx i) :
    residualContact L rx i + highCommon L rx i ≤ 0.640 := by
  obtain ⟨h0,h1,_⟩ := first_secondary_claim L rx i hi hs
  rw [residualContact]
  split
  · rw [largeClaim,ite_eq_right hn]
    linarith only [h0,small_price_nn L i]
  linarith only [h1,upperExtra_bound L rx i]

theorem lower_second_contact (i : Fin L.m) (hs : highSecond L i = true)
    (hl : highLower L rx i = true) :
    residualContact L rx i + highCommon L rx i ≤ (Sites.Bplus:ℝ)-0.073 := by
  have hz : highZeroExtra L rx i = 0 := by simp [highZeroExtra,Sites.High.zeroExtra,hs,hl]
  have ha : highAssignedExtra L rx i = 0 := by simp [highAssignedExtra,Sites.High.assignedExtra,hs,hl]
  have hh : highCommon L rx i = (Sites.Bplus:ℝ)-0.073 := by
    simp [high_common_eq,highAdditional,hs,hl]
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans hs)
  rw [residualContact,hh]
  simp only [upperExtra,hs,ha,hz,ite_true,ite_eq_right hn,largeClaim]
  split <;> linarith only [small_price_nn L i]

theorem multi_lower_gap {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m) (hi : highSingle L i)
    (hz : (L.trial i).z ≤ 0.61) (h2 : 2 ≤ (L.step i).increase (L.site i)) :
    contactGap L rx i (w i) + highImprovement L rx i + (gamma:ℝ)*y/2 ≤ 0 := by
  have hn : (L.step i).increase (L.site i) ≠ 0 := by omega
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  have ht := Paths.Global.improvement_nn L i
  have hq : (2:ℝ) ≤ (L.step i).increase (L.site i) := by exact_mod_cast h2
  have hr : 0 ≤ (Column.R:ℝ)-0.073 := by norm_num [Column.R,Column.B,Column.f,Column.zeta,
    Column.mu,Column.rho,Column.v]
  have hmore := mul_nonneg (sub_nonneg.mpr hq) hr
  obtain ⟨hd,hu⟩ := through_upper L rx i hi hz
  rw [contactGap,highSurplus,componentFees]
  cases hs : highSecond L i with
  | false =>
    have hm := (L.localPlan (L.site i)).multi_budget hx (L.in_plan i) hn
    change (Sites.W₀:ℝ) + (((L.step i).increase (L.site i):ℝ)-1)*((Column.R:ℝ)-0.073) +
      0.073*((L.step i).increase (L.site i):ℝ) ≤ siteY L L.sideCredit i at hm
    have hc := first_contact_price L rx i hi hs (fun h => hn h.2.2.2.1)
    have hb := Grid.sc_le (by decide +kernel : 640/1000+170/1000+gamma*y/2 ≤
        Sites.W₀+Column.R-73/1000)
    push_cast at hb
    linarith only [hd,hb,hg,ht,hm,hc,hmore]
  | true =>
    have hh := high_second_funds L i (full _) hs
    cases hl : highLower L rx i with
    | true =>
      have hb := Grid.sc_le (by decide +kernel : 170/1000+gamma*y/2 ≤ Column.R-73/1000)
      push_cast at hb
      linarith only [hd,hb,hg,ht,hh,hmore,lower_second_contact L rx i hs hl]
    | false =>
      have hb := Grid.sc_le (by decide +kernel :
        Column.d*Column.theta+gamma*y/2 ≤ Column.R-73/1000)
      push_cast at hb
      linarith only [hu (.inr hl),hb,hg,ht,hh,hmore,second_side_claim L rx i hs hl]

end Reservations.Assembly
