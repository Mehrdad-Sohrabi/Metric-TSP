import Reservations.SitePairChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Spoke and component credits for the high rows (§§11,12)

Only a second-branch site with exactly one nonprincipal component
touched by both ends can carry a further contact charge.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2950000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) {a l w : Fin L.m → ℝ}

def bothTouched (i : Fin L.m) : Prop :=
  highSecond L i = true ∧ (L.step i).increase (L.site i) = 1 ∧
    ¬ MissesSide (L.site i) (L.step i)

def extraContact (i : Fin L.m) (w : ℝ) : ℝ :=
  if bothTouched L i then max 0 (contactGap L rx i w - spokeCharge L rx i) else 0

def highCorrection (i : Fin L.m) (l w : ℝ) : ℝ :=
  if 2 ≤ (L.step i).increase (L.site i) ∧ (L.trial i).z ≤ 0.61 then 0
  else if highLower L rx i then highImprovement L rx i - highReserve L rx i l
    else highImprovement L rx i - highUnused L rx i + spokeCharge L rx i + extraContact L rx i w

def multiTail (i : Fin L.m) : ℝ :=
  if 2 ≤ (L.step i).increase (L.site i) then (gamma:ℝ)*y/2 else 0

theorem reserve_upper {i : Fin L.m} (hl : LargeDirections L rx l)
    (hu : highLower L rx i = false) : highReserve L rx i (l i) = highUnused L rx i := by
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (hu.symm.trans h.2.1)
  rw [highReserve,largeClaim,ite_eq_right hn,(hl i).2 hn,mul_zero,add_zero,sub_zero]

theorem extraContact_nonnegative (i : Fin L.m) (w : ℝ) : 0 ≤ extraContact L rx i w := by
  rw [extraContact]
  split
  · exact le_max_left ..
  exact le_rfl

theorem one_component_upper (full : ∀ R, (L.localPlan R).Full)
    (ha : FarDirections L a) (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    {i : Fin L.m} (hi : highSingle L i) (hn : ¬upperPair L rx i)
    (hu : highLower L rx i = false) (h2 : ¬ 2 ≤ (L.step i).increase (L.site i)) :
    contactGap L rx i (w i) - (gamma:ℝ)*a i ≤ spokeCharge L rx i + extraContact L rx i (w i) := by
  have hg := mul_nonneg gamma_nn (ha i).1
  by_cases hs : highSecond L i = true
  · have h0 : (L.step i).increase (L.site i) ≠ 0 := by
      intro he
      have hb := (L.localPlan _).branch_strong hx (full _) (L.in_plan i) hs
      have ha := (L.localPlan _).sideCredit_primary hx (L.in_plan i) he
      exact zero_ne_one (ha.symm.trans hb)
    have h1 : (L.step i).increase (L.site i) = 1 := by omega
    by_cases hm : MissesSide (L.site i) (L.step i)
    · have hh := missed_contact_gap L rx hw full i h1 hs hu hm
      have hb : 0 ≤ spokeCharge L rx i := by
        rw [spokeCharge,ite_eq_right h2,ite_eq_left hs]
        exact le_min (highUnused_nn L rx i hi (full _)) (limit_nn L i)
      linarith only [hg,hh,hb,extraContact_nonnegative L rx i (w i)]
    have hc : bothTouched L i := ⟨hs,h1,hm⟩
    rw [extraContact,ite_eq_left hc]
    linarith only [hg,le_max_right 0 (contactGap L rx i (w i)-spokeCharge L rx i)]
  have hh := first_upper_contact L rx ha hw hp hi hu (Bool.eq_false_iff.mpr hs)
  have hm : ¬needsPair L i := fun h => hn ⟨hi,hu,Bool.eq_false_iff.mpr hs,h⟩
  rw [ite_eq_right hm] at hh
  rw [spokeCharge,ite_eq_right h2,ite_eq_right hs]
  linarith only [hh,extraContact_nonnegative L rx i (w i)]

theorem adjusted_gap (full : ∀ R, (L.localPlan R).Full)
    (ha : FarDirections L a) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    {i : Fin L.m} (hi : highSingle L i) (hn : ¬upperPair L rx i) :
    contactGap L rx i (w i) - (gamma:ℝ)*a i +
      highImprovement L rx i - highReserve L rx i (l i) + multiTail L i ≤
        highCorrection L rx i (l i) (w i) := by
  have hg := mul_nonneg gamma_nn (ha i).1
  rw [highCorrection,multiTail]
  by_cases h2 : 2 ≤ (L.step i).increase (L.site i)
  · rw [ite_eq_left h2]
    by_cases hz : (L.trial i).z ≤ 0.61
    · rw [ite_eq_left ⟨h2,hz⟩]
      linarith only [multi_lower_gap L rx hw full i hi hz h2,hg,
        (high_funding L rx full hl i hi).2.1]
    have hz' := le_of_not_ge hz
    have hu := lower_false L rx i hz'
    have hm := ordinary_spoke_gap L rx hw hp full i hi hz' (.inl h2)
    rw [ite_eq_left h2] at hm
    rw [ite_eq_right (fun h => hz h.2),ite_eq_right (fun h => Bool.false_ne_true (hu.symm.trans h)),
      reserve_upper L rx hl hu]
    linarith only [hm,hg,extraContact_nonnegative L rx i (w i)]
  rw [ite_eq_right h2,ite_eq_right (fun h => h2 h.1)]
  split
  next hu =>
    linarith only [every_lower_contact L rx ha hw hp full hi hu]
  next hu =>
    rw [reserve_upper L rx hl (Bool.eq_false_iff.mpr hu)]
    linarith only [one_component_upper L rx full ha hw hp hi hn (Bool.eq_false_iff.mpr hu) h2]

theorem upper_pair_correction (hl : LargeDirections L rx l) {i : Fin L.m}
    (hi : upperPair L rx i) (v : ℝ) :
    highCorrection L rx i (l i) v = highImprovement L rx i - highReserve L rx i (l i) := by
  rw [highCorrection,reserve_upper L rx hl hi.2.1]
  simp [hi.2.2.2.1,hi.2.1,hi.2.2.1,extraContact,bothTouched,spokeCharge]

end Reservations.Assembly
