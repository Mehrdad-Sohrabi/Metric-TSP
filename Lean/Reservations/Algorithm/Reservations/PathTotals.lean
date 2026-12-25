import Reservations.PathFields

/-!
# Weighted totals in the path bound
The terminal, bridge and high-child terms use the actual schedule and
the original regional prices. No free upper bound on costs at children
is used in the elimination.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Paths.Global Region.Schedule
set_option maxHeartbeats 1900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx)

def sumFinal (f : d.Region → Piece n → ℝ) :=
  ∑ R : d.Region, R.price * ∑ U ∈ (P.localPlan R).final, f R U

def QC := ∑ R, R.price * (P.localPlan R).QC
def termRank := ∑ R, R.price * (P.localPlan R).terminalRank
def bridgeCredit := ∑ R, R.price * (P.localPlan R).bridgeCredit
def HO := P.sumFinal (fun R => (P.localPlan R).heavyInc)
def HT := P.sumFinal (fun R => (P.localPlan R).directInc)
def extra := hiRate * P.sumFinal (fun R => (P.localPlan R).directExtra)
def childE := P.sumFinal (fun _ V => excessFee (cutSum x V - 2))
def art := P.sumFinal netArt
def pathChildren := P.atFinal childPrice

theorem path_nonneg :
    0 ≤ P.QO ∧ P.QC ≤ P.QO ∧ 0 ≤ P.QX ∧ 0 ≤ P.bridgeCredit ∧ 0 ≤ P.HO ∧ 0 ≤ P.HT := by
  refine ⟨sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
    ((P.localPlan R).compare_Q hx).1,
    sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ((P.localPlan R).compare_Q hx).2.1
    (d.positive R.level).le,
    sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le ((P.localPlan R).compare_Q hx).2.2,
    sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
      (sum_nonneg fun _ _ => le_max_right _ _),?_,?_⟩
  · exact sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => surcharge_nn _)
  · exact sum_nonneg fun R _ => mul_nonneg (d.positive R.level).le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => surcharge_nn _)

theorem child_budget (hc : IsMetric c) (hq : ∀ R, (P.localPlan R).Full) :
    P.childE-(Column.R:ℝ)*P.art+hiRate*(P.HO+P.HT)+P.extra ≤
      Grid.bill hc d.u P.removals P.pathChildren := by
  rw [pathChildren,P.atFinal_bill hc]
  unfold childE art HO HT extra sumFinal
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun R _ => sum_le_sum fun V hV => ?_
  linear_combination mul_le_mul_of_nonneg_left ((P.localPlan R).fee_paid hx (hq R) hV)
    (show 0 ≤ R.price from (d.positive R.level).le)

end Reservations.Bands.Schedules
