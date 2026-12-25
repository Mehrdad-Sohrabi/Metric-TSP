import Reservations.PathCoveringComparison

/-! The numerical value of the exchange is the same for all optimizers,
including a computed optimum with a different tie rule. -/
noncomputable section
namespace Reservations.Grid.Blocks
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Bands Region.Schedule
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} (B A : Blocks L)

def Achieves : Prop := ∀ R, (B R).Optimizes (A R)

theorem locked_agree (h : ∀ R, ∀ J ∈ (L.localPlan R).blocks.blocks,
    (B R).locked J = (A R).locked J) (ha : ∀ R, (A R).Optimizes (A R)) :
    B.Achieves A := by
  intro R
  constructor
  · intro J hj
    rw [h R J hj]
    exact (ha R).preserve J hj
  · intro J hj H hf hs
    rw [h R J hj] at hs
    exact (ha R).best J hj H hf hs

theorem exact_loss (h : B.Achieves A) : L.fixedLoss A = L.fixedLoss B.optimized := by
  have h₁ := B.exchangeGain_ge A (fun R => (h R).preserve)
  refine le_antisymm ?_ (by unfold exchangeGain at h₁; linarith only [h₁])
  rw [Schedules.fixedLoss,Schedules.fixedLoss]
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  rw [Schedules.specified,Schedules.specified,(A R).fixed_sum,(B.optimized R).fixed_sum]
  exact sum_le_sum fun J hj => (h R).exchanged hj ((B.optimized R).basis J hj) (B.preserves R hj)

theorem exact_gain (h : B.Achieves A) :
    L.fixedLoss B - L.fixedLoss A = B.exchangeGain := by
  rw [B.exact_loss A h]
  rfl

end Reservations.Grid.Blocks
#print axioms Reservations.Grid.Blocks.exact_gain
