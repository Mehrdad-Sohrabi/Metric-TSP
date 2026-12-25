import Reservations.MixedHeadDeductions

/-!
# The regional term after all child fees
Splitting the penalty at zero child tolls leaves the scalar term at
the parent. This holds for all three choices of the mixing weight.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Column Grid Bands.Schedules Assembly HeadPole
open Exterior.Controls.Region (Stage)
open scoped Classical
set_option maxHeartbeats 3800000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)
  (M : d.Region → Stage.Split)

def tariffBase (P : d.Region) :=
  (M P).penalty (Grid.excess x P.P) 0 0 (L.mixedTargets P)

theorem tariff_penalty (P : d.Region) :
    L.splitBill M P ≤ tariffBase L M P + (cStar:ℝ)*L.childToll true P := by
  have h := toll_plain_le L P
  unfold Bands.Schedules.splitBill tariffBase
  cases M P <;> simp only [Stage.Split.penalty] <;> linarith only [h]

theorem tariff_sum :
    L.mixedTotal M + Grid.bill hc d.u L.removals (L.atFinal jointDue) ≤
      (∑ P : d.Region, P.price*tariffBase L M P) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U) +
        Child.joint (Grid.excess x U)) := by
  rw [Bands.Schedules.mixedTotal,L.atFinal_bill hc,L.final_bill hc,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  linarith only [tariff_penalty L M P,toll_joint L P]

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.tariff_sum
