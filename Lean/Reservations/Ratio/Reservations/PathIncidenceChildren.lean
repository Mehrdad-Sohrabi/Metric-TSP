import Reservations.PathPaperIncidence
import Reservations.PathInterpolation
import Reservations.HeadJointChild

/-!
# Proposition 6.1 and the joint payment in Section 8

The path cost used in the joint budget excludes exactly R times the
net sum B_w + p_w - t_w relative to the displayed child price in
Proposition 6.1. This identity is on the actual surviving children.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP Region.Schedule Paths.Global Grid
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {P : d.Region} {U : Piece n}
  {hx : x ∈ subtourLP n} (L : d.Schedules hx)

theorem paper_child (hu : U ∈ P.children) :
    childPrice P U = Child.path (Grid.excess x U) - (Column.R:ℝ)*netArt P U := by
  have h₁ : (Paths.Price.w₀:ℝ) = (Column.k:ℝ)-Column.ded := by
    rw [Paths.Price.w₀,Rat.cast_sub]
  have h₂ : wi-(Paths.Price.w₀:ℝ) = (Column.sig:ℝ)+Column.ded := by
    rw [wi_eq,h₁]
    ring
  have h₃ : Incidence.paperPolicy.threshold (cutSum x U - 2) =
      Child.terminalRate (cutSum x U - 2) := rfl
  have h₄ : floor x U = 1 - Child.terminalRate (cutSum x U - 2) - (Column.theta:ℝ) := by
    rw [Region.Schedule.floor,h₃]
    change 1 - (Column.theta:ℝ) - _ = _
    ring
  rw [HeadPole.child_excess_eq P hu,childPrice,Child.path,excessFee,Child.base,
    Paths.Direct.rate_eq,h₂,h₁,Child.terminal,h₄,Region.Schedule.surcharge,h₃]
  rw [show Incidence.paperPolicy.f = (Column.f:ℝ) from rfl]
  rw [max_comm (cutSum x U - 2 - (Column.cT:ℝ)) 0,
    max_comm (cutSum x U - 2 - (0.20:ℝ)) 0]
  ring_nf

theorem paper_children (hc : IsMetric c) :
    Grid.bill hc d.u L.removals L.pathChildren =
      Grid.bill hc d.u L.removals (fun U => Child.path (Grid.excess x U)) -
        (Column.R:ℝ)*L.art := by
  rw [pathChildren,L.atFinal_bill hc,L.final_bill hc,art,sumFinal,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_left_comm (Column.R:ℝ),← mul_sub,mul_sum _ _ (Column.R:ℝ),← sum_sub_distrib]
  exact congrArg (P.price * ·) (sum_congr rfl fun U hu =>
    paper_child ((L.localPlan P).final_sub hu))

theorem paper_child_bound (hc : IsMetric c) (full : ∀ R, (L.localPlan R).Full) :
    L.childE + hiRate*(L.HO + L.HT) + L.extra ≤
      Grid.bill hc d.u L.removals (fun U => Child.path (Grid.excess x U)) := by
  linarith only [L.child_budget hc full,L.paper_children hc]

end Reservations.Bands.Schedules
