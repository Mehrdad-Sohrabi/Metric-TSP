import Reservations.WallMiddleRegional
import Reservations.WallMiddlePlus
import Reservations.WallMiddleDiag
import Reservations.WallMiddleY
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, scalar verification for two poles. Each score includes t₁.
The regional contribution is capped independently of the case. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Middle
set_option maxHeartbeats 900000

def regional (e t z : ℝ) :=
  if 0.17 ≤ t then 0 else
    if 0.312 ≤ e then min 0.08 (max 0 (upper e)) else lowerCredit e z

def scoreY (e t z : ℝ) :=
  if 0.17 ≤ t ∨ 0.312 ≤ e then priceY e t z else plus e t z

def saving (e t z : ℝ) := min (priceI e t) (scoreY e t z + regional e t z)

theorem capped (e t z : ℝ) : regional e t z ∈ Set.Icc (0:ℝ) 0.08 := by
  unfold regional lowerCredit
  split_ifs <;> exact ⟨by positivity,by first | exact min_le_left _ _ | norm_num⟩

theorem both_cases {e t z : ℝ} (he : 0.282 ≤ e) (hu : e ≤ 0.4)
    (hz : 0 ≤ z) (hzt : z ≤ t) (ht : t ≤ 0.227) :
    D e ≤ saving e t z := by
  have nn := hz.trans hzt
  have zu := hzt.trans ht
  refine le_min ?_ ?_
  · rcases le_total t 0.1135 with l|r
    · linarith only [caseI_left he hu nn l]
    linarith only [caseI_right he hu r ht]
  unfold scoreY regional
  by_cases large : 0.17 ≤ t
  · rw [ite_eq_left (.inl large),ite_eq_left large]
    linarith only [caseY_large he hu large ht hz zu]
  rw [ite_eq_right large]
  by_cases high : 0.312 ≤ e
  · rw [ite_eq_left (.inr high),ite_eq_left high,add_min]
    have diag : S e ≤ priceY e t z := by
      linarith only [caseY_slope he hu nn ht hz zu hzt,caseY_diagonal he hu hz zu,hzt]
    exact le_min (by linarith only [spare he hu,diag])
      (by linarith only [caseY_upper high hu,diag,le_max_right (0:ℝ) (upper e)])
  rw [ite_eq_right (not_or_intro large high),ite_eq_right high]
  have cut := le_of_not_ge large
  have low := le_of_not_ge high
  linarith only [plus_slope he low nn cut hz (hzt.trans cut) hzt,
    plus_diagonal he low hz (hzt.trans cut),lower_credit hz (hzt.trans cut) e,hzt,he]

end Reservations.Laminar.HeadTripod.Middle
#print axioms Reservations.Laminar.HeadTripod.Middle.both_cases
