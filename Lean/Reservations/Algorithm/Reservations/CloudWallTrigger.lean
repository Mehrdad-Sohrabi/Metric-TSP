import Reservations.CloudWallTwoPoles
import Reservations.CloudWallBoost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Broaden the debt trigger precisely where a mixed target charge
occurs in the lower interval. -/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open HeadPole (unused headCoeff)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)
  {U V : Piece (n+1)} {z : ℝ}

private theorem charge_support {b : ℝ} (h : surcharge b ≠ 0) : 0.335 < b ∧ b ≤ 0.53 := by
  rw [surcharge_cases] at h
  split_ifs at h with hi hi
  · exact ⟨hi.1,by linarith only [hi.2]⟩
  · exact ⟨by linarith only [hi.1],hi.2⟩
  exact (h rfl).elim

theorem low_pole_sizes
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) (hu : z ≤ 0.295) :
    0.70 ≤ P.outer U ∧ 0.70 ≤ P.outer V := by
  unfold unused at hz
  constructor <;> linarith only [hz,hu,
    le_max_right (0:ℝ) (1-P.outer U),le_max_right (0:ℝ) (1-P.outer V),
    le_max_left (0:ℝ) (1-P.outer U),le_max_left (0:ℝ) (1-P.outer V)]


def allowBoost := if L.mixedTargets P = 0 then 0 else HeadTripod.Cell.extraRelief (Grid.excess x P.P)

theorem boost_nn : 0 ≤ allowBoost L P := by
  unfold allowBoost HeadTripod.Cell.extraRelief
  split_ifs <;> norm_num

theorem boost_upper : allowBoost L P ≤ HeadTripod.Cell.extraRelief (Grid.excess x P.P) := by
  unfold allowBoost HeadTripod.Cell.extraRelief
  split_ifs <;> norm_num

theorem boost_zero (lo : 0.312 ≤ Grid.excess x P.P) : allowBoost L P = 0 := by
  unfold allowBoost
  split
  · rfl
  rw [HeadTripod.Cell.extraRelief,ite_eq_right (fun h => lo.not_gt h.2)]

theorem boost_lower (lo : (Column.y:ℝ) < Grid.excess x P.P) (hi : Grid.excess x P.P < 0.312)
    (ht : L.mixedTargets P ≠ 0) : allowBoost L P = 0.06035 := by
  have h : 0.28299968382075 < Grid.excess x P.P := by norm_num [Column.y] at lo ⊢;exact lo
  rw [allowBoost,ite_eq_right ht,HeadTripod.Cell.extraRelief,ite_eq_left ⟨h,hi⟩]

theorem boost_support (h : eligibleRegion P) (pos : allowBoost L P ≠ 0)
    (hu : U ∈ P.children) (hv : V ∈ P.children) (ne : U ≠ V)
    (hz : unused (P.outer U) + unused (P.outer V) ≤ z) (hi : z ≤ 0.295) :
    0.335 < Grid.excess x P.P + z := by
  have nil : L.mixedTargets P ≠ 0 := fun h => pos (ite_eq_left h)
  let S := P.children \ {U,V}
  have off : ∑ i ∈ S, P.outer i ≤ Grid.excess x P.P + z := off_mass P h hu hv ne hz
  obtain ⟨pu,pv⟩ := low_pole_sizes P hz hi
  have inside (i) (hi : i ∈ (L.localPlan P).candidates) (b : surcharge (P.outer i) ≠ 0) :
      i ∈ S := by
    refine mem_sdiff.mpr ⟨L.candidate_child P hi,?_⟩
    have cap := (charge_support b).2
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> linarith
  unfold Bands.Schedules.mixedTargets at nil
  obtain ⟨i,mi,ni⟩ := exists_ne_zero_of_sum_ne_zero nil
  have mem := inside i mi ni
  have bi := (charge_support ni).1
  have cost := (single_le_sum (f:=P.outer) (fun j _ => P.outer_nn hx j) mem).trans off
  exact bi.trans_le cost

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.boost_support
