import Reservations.LastThree
import Reservations.JointMargins

/-!
# Five pair comparisons with the available surplus

Replay of the positive list produces a realized witness and retains
its slack. Any other realized list can also be tested against this
threshold. The larger score simultaneously pays all five coefficients.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {P : Schedules d hx} {K T : Labels n}

namespace Realized
variable (Q : Realized P T)

theorem positive_witness (hn : 3 ≤ n) (hc : IsMetric c) :
    ∃ P' : Schedules d hx, ∃ T', ∃ W : Realized P' T',
      Greedy P'.priorityKey T' ∧
      (∑ i, max 0 (Q.gain i)) + P.joint hc ≤ (∑ i, W.gain i) + P'.joint hc := by
  let p (R : d.Region) := ((P.localPlan R).thin _ hx ((P.localPlan R).positive_subset R)).some
  let P' : Schedules d hx := ⟨fun R => (p R).plan⟩
  obtain ⟨A,hA⟩ := exists_greedy (by omega : 1 ≤ n) P'.priorityKey
  obtain ⟨B⟩ := P'.construct hA
  have h : (∑ i, max 0 (Q.gain i)) ≤ ∑ i, B.gain i := by
    simp_rw [Q.step_gain,B.step_gain]
    rw [P.by_region (fun R s => max 0 (R.value s)),P'.by_region (fun R s => R.value s)]
    exact sum_le_sum fun R _ => (P.localPlan R).positive_sum R (p R)
  have ns : (∑ i, P'.price i) ≤ ∑ i, P.price i := by
    unfold price
    rw [P'.by_region (fun R _ => d.s R.level),P.by_region (fun R _ => d.s R.level)]
    refine sum_le_sum fun R _ => ?_
    change (∑ _s ∈ (p R).plan.steps, d.s R.level) ≤ _
    rw [(p R).steps,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans
      (card_le_card ((P.localPlan R).positive_subset R)))) (d.positive R.level).le
  have hb : P.joint hc ≤ P'.joint hc := by
    unfold joint
    apply add_le_add le_rfl
    apply max_le_max le_rfl
    refine sub_le_sub ?_ le_rfl
    unfold capBonus
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ns (by
      norm_num [Column.ds,Column.rho,Column.u,Column.hp]))
  exact ⟨P',A,B,hA,add_le_add h hb⟩

end Realized
end Reservations.Bands.Schedules

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Column Bands Bands.Schedules
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L L' : D.Schedules hx} {T T' K₀ : Finset (Label n)}
  (Q : Realized L T) (W : Realized L' T')

def surplusAgainst (hc : IsMetric c) :=
  max 0 ((∑ i, W.gain i) + L'.joint hc + W.bonus -
    ((∑ i, max 0 (Q.gain i)) + L.joint hc))

theorem surplus_tour (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hw : Greedy L'.priorityKey T') :
    let m := metricData hn hc hx unit ht
    TourAt c (3/2 + m.D D.u - totalScore Q hc (m.H D.u) - surplusAgainst Q W hc) := by
  intro m
  unfold surplusAgainst
  rw [max_def]
  split
  · apply (W.joint_tour hn hc unit ht hw).mono
    dsimp only [m,totalScore,LinkReduction.score]
    exact le_of_eq (by ring)
  rw [sub_zero]
  exact by_score Q hn hc unit ht

theorem replay_surplus (hn : 3 ≤ n) (hc : IsMetric c) :
    ∃ L' : D.Schedules hx, ∃ T', ∃ W : Realized L' T',
      Greedy L'.priorityKey T' ∧ 0 ≤ W.bonus ∧ W.bonus ≤ surplusAgainst Q W hc := by
  obtain ⟨R,A,B,hA,h⟩ := Q.positive_witness hn hc
  refine ⟨R,A,B,hA,B.bonus_nn hc hA,le_trans ?_ (le_max_right _ _)⟩
  linarith only [h]

def withBonus (hc : IsMetric c) (b : ℝ) : Additional :=
  let a := guaranteed Q hc
  ⟨a.split + b,a.later + b,a.spokes + b⟩

theorem paid_modifications {hc : IsMetric c} {H D₀ b : ℝ}
    (best : TourAt c (3/2+D₀-totalScore Q hc H-b)) :
    Modified Q hc H D₀ (withBonus Q hc b) := by
  dsimp only [Modified,improvement,withBonus,guaranteed,baseline,totalScore,LinkReduction.score,
    freed, Bands.Schedules.joint,floorPrice,windowBalance] at *
  exact ⟨fun _ => best.mono (le_of_eq (by ring)), fun _ => best.mono (le_of_eq (by ring)),
    fun _ => best.mono (le_of_eq (by ring))⟩

def shared (hc : IsMetric c) (b : ℝ) : PairBudget.Gains :=
  let j := L.joint hc + b
  let f := j + freed Q
  ⟨j,f,f,f,f⟩

theorem shared_advances {hc : IsMetric c} {H D₀ b : ℝ}
    (best : TourAt c (3/2+D₀-totalScore Q hc H-b)) :
    Advances Q H D₀ (shared Q hc b) := by
  refine ⟨fun _ => best.mono ?_,fun _ => best.mono ?_,fun _ => best.mono ?_,
    fun _ => best.mono ?_,fun _ => best.mono ?_⟩ <;>
    dsimp only [baseline,totalScore,shared,LinkReduction.score,freed] <;>
    exact le_of_eq (by ring)

def sharedCredit (b : ℝ) := atSites L (retained Q) + 24.55*freed Q + (P:ℝ)*b

theorem shared_cover (hc : IsMetric c) (b : ℝ) :
    Coverage Q hc (shared Q hc b) (sharedCredit Q b) := by
  dsimp only [Coverage,PairBudget.Gains.sum,shared,sharedCredit]
  linear_combination common_credit hc L

theorem shared_financed (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hw : Greedy L'.priorityKey T') :
    let m := metricData hn hc hx unit ht
    let b := surplusAgainst Q W hc
    Advances Q (m.H D.u) (m.D D.u) (shared Q hc b) ∧
      Coverage Q hc (shared Q hc b) (sharedCredit Q b) :=
  ⟨shared_advances Q (surplus_tour Q W hn hc unit ht hw),shared_cover Q hc _⟩
end Reservations.Grid
