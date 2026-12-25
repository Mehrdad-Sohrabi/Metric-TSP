import Reservations.SiteHeadNet
import Reservations.SiteSideMiss
import Reservations.SiteOmitted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Separating the S7 adjustment and the exceptional single-component cases (§§11–12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2500000
set_option maxRecDepth 6300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def largeLimit (i : Fin L.m) := ((gamma:ℝ)+0.03)*Column.theta + 0.48*(1-(L.trial i).z)

def spokeCharge (i : Fin L.m) :=
  if 2 ≤ (L.step i).increase (L.site i) then
    -(Sites.omittedCost:ℝ) - (((L.step i).increase (L.site i):ℝ)-2)*((Column.R:ℝ)-0.073)
  else if highSecond L i then min (highUnused L rx i) (largeLimit L i)
  else 0

def directFirst (i : Fin L.m) :=
  (L.step i).increase (L.site i) ≠ 0 ∨ (L.localPlan (L.site i)).D ≤ 0 ∨
    ((L.trial i).z < mateDifference x (L.step i) ∧ highCount L i ≠ 0)

def directSpoke (i : Fin L.m) :=
  if highSecond L i then
    MissesSide (L.site i) (L.step i) ∨ (highCount L i ≠ 0 ∧ largeLimit L i ≤ highUnused L rx i)
  else directFirst L i

theorem upper_reserve {l : Fin L.m → ℝ} (hl : LargeDirections L rx l)
    (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z) :
    highReserve L rx i (l i) = highUnused L rx i := by
  have hn : ¬ usesLarge L rx i := fun h =>
    Bool.false_ne_true ((lower_false L rx i hz).symm.trans h.2.1)
  rw [highReserve,largeClaim,ite_eq_right hn,(hl i).2 hn,mul_zero,add_zero,sub_zero]

theorem limit_nn (i : Fin L.m) : 0 ≤ largeLimit L i :=
  add_nonneg (mul_nonneg (add_nonneg gamma_nn (by norm_num))
    (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.theta)))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (rate_ceiling L i)))

theorem second_assigned_limit {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) (i : Fin L.m) (hz : 0.61 ≤ (L.trial i).z)
    (hs : highSecond L i = true) (hk : highCount L i ≠ 0) :
    contactGap L rx i (w i) ≤ largeLimit L i := by
  have hl := lower_false L rx i hz
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (hl.symm.trans h.2.1)
  have h0 := highSurplus_nn L rx i (full _)
  have hg := mul_nonneg gamma_nn (witness_nn L hw i)
  have hj : highOutstanding L rx i ≤ 0.48*(1-(L.trial i).z) := by
    rw [highOutstanding]
    split
    · simp only [highAdditional,hs,hl,ite_true,Bool.false_eq_true,ite_false]
      exact min_le_left ..
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (rate_ceiling L i))
  have hσ := Grid.sc_le (by decide +kernel : (gamma+Sites.σ)*Column.theta ≤
      (gamma+3/100)*Column.theta)
  push_cast at hσ
  rw [contactGap,residualContact,ite_eq_right hk,ite_eq_right hn,highAssignedExtra,
    Sites.High.assignedExtra,upperExtra,largeLimit]
  simp only [hs,hl,ite_true,Bool.false_eq_true,ite_false,Rat.cast_mul,Rat.cast_add,
    show Sites.γ = gamma from rfl,show Sites.θ = Column.theta from rfl]
  linarith only [hg,h0,hj,hσ]

theorem ordinary_spoke_gap {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    (hp : SecondaryPaid L rx w) (full : ∀ R, (L.localPlan R).Full)
    (i : Fin L.m) (h : highSingle L i) (hz : 0.61 ≤ (L.trial i).z)
    (hcase : 2 ≤ (L.step i).increase (L.site i) ∨ directSpoke L rx i) :
    contactGap L rx i (w i) + (if 2 ≤ (L.step i).increase (L.site i) then
      (gamma:ℝ)*y/2 else 0) ≤ spokeCharge L rx i := by
  rw [spokeCharge]
  by_cases h2 : 2 ≤ (L.step i).increase (L.site i)
  · simp only [ite_eq_left h2]
    exact multi_omission L rx hw full i h h2 hz
  simp only [ite_eq_right h2,add_zero]
  have hh := hcase.resolve_left h2
  rw [directSpoke] at hh
  split
  next hs =>
    have h1 : (L.step i).increase (L.site i) = 1 := by
      have h0 : (L.step i).increase (L.site i) ≠ 0 := by
        intro he
        have hb := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) hs
        have ha := (L.localPlan _).sideCredit_primary hx (L.in_plan i) he
        exact zero_ne_one (ha.symm.trans hb)
      omega
    rw [ite_eq_left hs] at hh
    rcases hh with hm|⟨hk,hb⟩
    · have hh := missed_contact_gap L rx hw full i h1 hs (lower_false L rx i hz) hm
      exact hh.trans (le_min (highUnused_nn L rx i h (full _)) (limit_nn L i))
    rw [min_eq_right hb]
    exact second_assigned_limit L rx hw full i hz hs hk
  next hs =>
    rw [ite_eq_right hs] at hh
    exact contact_direct L rx hw hp h (Bool.eq_false_iff.mpr hs) hh

end Reservations.Assembly
