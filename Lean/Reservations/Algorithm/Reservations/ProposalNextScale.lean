import Reservations.ProposalNextGrid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Converting the exact integer cells to their real-valued interval bounds -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200

def val (i : ℤ) : ℝ := i/5242880000

def upper (k K b r : ℝ) := min (k*b) (b+(1+r)*(1-1/K))

def part (k c l u t : ℝ) :=
  (0.356-t)*(2+l/2-c) + u * max 0 (0.356*k-c)

def lower (k K a b l r : ℝ) :=
  let u := heavyCut a
  let v := heavyCut b
  let c := upper k K b r
  max 0 (min (part k c l u u) (part k c l u v))

theorem mark_eq (a : ℤ) : (mark a:ℝ) = 2*5242880000*heavyCut (val a) := by
  unfold mark heavyCut val
  push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  congr 1 <;> ring

theorem upper_eq (k K b r : ℤ) (hK : 0 < (K:ℝ)) :
    (↑(min (K*k*b) (K*b+(scale+r)*(K-1))) : ℝ) =
      K*5242880000*upper k K (val b) (val r) := by
  unfold scale upper val
  push_cast
  rw [mul_min_of_nonneg _ _ (by positivity)]
  congr 1
  · ring
  field_simp

theorem z_eq (k K c : ℝ) (hK : 0 < K) :
    max 0 (3732930560*K*k-2*(K*5242880000*c)) =
      2*K*5242880000 * max 0 (0.356*k-c) := by
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]
  congr 1
  ring

theorem cell_eq (k K a b l r : ℤ) (hK : 0 < (K:ℝ)) :
    (cell k K a b l r:ℝ) =
      4*K*5242880000^2*lower k K (val a) (val b) (val l) (val r) := by
  have hu := upper_eq k K b r hK
  unfold scale at hu
  push_cast at hu
  unfold cell lower
  dsimp only
  unfold scale
  push_cast
  rw [hu,mark_eq,mark_eq,z_eq _ _ _ hK]
  conv_rhs => rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,
    mul_min_of_nonneg _ _ (by positivity)]
  unfold part
  simp only [val]
  congr 2 <;> ring

theorem rebate_eq (l : ℤ) (hl : val l ≤ 2) :
    (rebate l:ℝ) = 10000*5242880000*Child.localRebate (val l) := by
  rw [rebate,Child.localRebate]
  have h : l ≤ scale ↔ val l ≤ 1 := by
    norm_num [scale,val,div_le_iff₀]
    norm_cast
  by_cases he : l ≤ scale
  · rw [ite_eq_left he,ite_eq_left (h.mp he)]
    unfold scale val
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    congr 1 <;> ring
  rw [ite_eq_right he,ite_eq_right (mt h.mpr he),max_eq_right (sub_nonneg.mpr hl)]
  unfold scale val
  push_cast
  ring

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.cell_eq
#print axioms Reservations.Laminar.HeadSite.HighGrid.rebate_eq
