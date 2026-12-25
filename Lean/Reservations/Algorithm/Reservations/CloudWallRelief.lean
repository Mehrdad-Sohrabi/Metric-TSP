import Reservations.HeadActive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A stronger ancestor crossing estimate. It pays a fixed reserve
for the target tariff on the short middle interval. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical

def extraRelief (c : ℝ) :=
  if 0.28299968382075 < c ∧ c < 0.312 then (0.06035:ℝ) else 0

def broadRelief (c : ℝ) := relief c + extraRelief c

theorem broad_relief_lt (c : ℝ) : broadRelief c < 0.071 := by
  unfold broadRelief extraRelief
  split
  · rename_i h
    rw [relief,ite_eq_left (show 0.28299968382075 < c ∧ c < 0.4 from ⟨h.1,by linarith only [h.2]⟩)]
    linarith only [h.2]
  linarith only [relief_lt c]

theorem broad_relief_le {c : ℝ} (hc : 0 ≤ c) : broadRelief c ≤ c/4 := by
  unfold broadRelief extraRelief
  split
  · rename_i h
    rw [relief,ite_eq_left (show 0.28299968382075 < c ∧ c < 0.4 from ⟨h.1,by linarith only [h.2]⟩)]
    linarith only [h.1]
  rw [add_zero]
  exact relief_le hc

private theorem crossing_fee {c r b : ℝ} (hr : 0 ≤ r) :
    r/4-0.001165 ≤ HeadPole.extra c r b := by
  rw [HeadPole.extra]
  split_ifs with high large
  · linarith only [high]
  · linarith only [hr]
  have nn : 0 ≤ HeadPole.unused b := le_max_left _ _
  exact le_max_of_le_left (by linarith only [high,mul_nonneg nn hr])

theorem broad_crossing {c a r b : ℝ} (hc : 2*a < c) (hr : 0 ≤ r)
    (h : c/4 + HeadPole.extra c r b < a/2 + broadRelief c) :
    r < 2*a := by
  unfold broadRelief extraRelief at h
  split at h
  · rename_i low
    rw [relief,ite_eq_left (show 0.28299968382075 < c ∧ c < 0.4 from ⟨low.1,by linarith only [low.2]⟩)] at h
    linarith only [low.1,h,crossing_fee (c:=c) (b:=b) hr]
  rw [add_zero] at h
  exact (small_crossing hc hr h).2.2.2

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.broad_crossing
