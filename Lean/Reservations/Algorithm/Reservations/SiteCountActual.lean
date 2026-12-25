import Reservations.SiteCountRate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Realizing the count spare from the chosen large contact (§12, pair:count) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

/-- The first-branch count test extends the large outgoing rule near fH. -/
def countFirst (i : Fin L.m) :=
  highSingle L i ∧ (L.trial i).z ≤ 0.260 ∧ highSecond L i = false ∧
    ¬2 ≤ (L.step i).increase (L.site i)

theorem count_lower {i : Fin L.m} (hz : (L.trial i).z ≤ 0.260) :
    highLower L rx i = true := by
  apply decide_eq_true
  apply (Rat.cast_le (K:=ℝ)).mp
  rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 0.5 by norm_num]
  linarith only [hz]

theorem count_excess_nn (i : Fin L.m) : 0 ≤ L.excess i := by
  rw [← small_add_large]
  exact add_nonneg (high_small_nn L i) (high_large_nn L i)

theorem count_first_capacity {i : Fin L.m} (hs : highSecond L i = false) :
    (highM L rx i:ℝ) = 1+(L.trial i).z := by
  simp [highM,hs,exactRate_cast]

theorem large_count_credit {i : Fin L.m} (hh : countFirst L i) {u : ℝ}
    (hu : (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) u) :
    countSaving (L.excess i) ≤ highUnused L rx i + (gamma:ℝ)*u -
      (gamma:ℝ)*(1-(L.trial i).z) + highExteriorExtra L i := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  let V := largerEnd L i
  have hi := hh.1
  have hz := hh.2.1
  have hm := count_first_capacity L rx hh.2.2.1
  obtain ⟨ht,hI,hY⟩ := Q.count_prior hx (L.in_plan i) (high_pair L i hi) (count_jump hz)
  rw [← highM_cast L rx i,hm,(largerEnd_spec L i).2] at hY
  have he : largeEx L i = L.excess i-smallEx L i := by linarith only [small_add_large L i]
  rw [he,← add_sub_assoc] at hY
  have hp : 0 ≤ u := by
    rcases hu with h|⟨_,_,_,_,h,_⟩
    · exact h.1.ge
    exact h.le
  have hT (hn : (Q.largeAssigned s V).card ≠ 0) :
      1-(L.trial i).z ≤ u+Q.largePrior s V :=
    Q.large_offer_count hx (L.in_plan i) hu hn
  rw [highUnused,hm,highExteriorExtra]
  exact count_large_save hi.1 hz (high_small_nn L i) (high_small_bound L i) (count_excess_nn L i)
    rfl (highA_min L i hi) hp hT ht hI hY

theorem count_improvement {i : Fin L.m} (h : highSingle L i) (hz : (L.trial i).z ≤ 0.260) :
    highImprovement L rx i ≤ 0.091 + countSaving (L.excess i) := by
  have hh := count_lower L rx hz
  have he := exactTotal_cast L rx i
  rw [highImprovement,Sites.improvement,ite_eq_left hh]
  simp only [Sites.posPart,Rat.cast_sub,Rat.cast_max,Rat.cast_zero,Rat.cast_mul,
    show ((0.170:ℚ):ℝ) = 0.170 by norm_num,show ((0.4:ℚ):ℝ) = 0.4 by norm_num,
    show ((0.2:ℚ):ℝ) = 0.2 by norm_num,show ((12:ℚ):ℝ) = 12 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,he,exactRate_cast,show Sites.fH = fH from rfl]
  rw [countSaving]
  linarith only [h.1]

theorem count_contact_spare {i : Fin L.m} (h : countFirst L i) :
    0.091 + highZeroExtra L rx i ≤ 2*(gamma:ℝ)*(1-(L.trial i).z) ∧
    0.091 + highAssignedExtra L rx i ≤ (gamma:ℝ)*(1-(L.trial i).z) := by
  have hg : 0.488 ≤ (gamma:ℝ) := by norm_num [gamma,Column.J,Column.t,Column.p,mu,rho]
  have he := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr (rate_ceiling L i))
  have hz := h.2.1
  simp only [highAssignedExtra,highZeroExtra,Sites.High.zeroExtra,Sites.High.assignedExtra,
    h.2.2.1,count_lower L rx hz,Bool.false_eq_true,ite_false,ite_true,
    Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    show ((2:ℚ):ℝ) = 2 by norm_num,show ((0.845:ℚ):ℝ) = 0.845 by norm_num,
    show ((0.12:ℚ):ℝ) = 0.12 by norm_num,exactRate_cast,show Sites.γ = gamma from rfl]
  constructor <;> linarith only [hz,he]

end Reservations.Assembly
