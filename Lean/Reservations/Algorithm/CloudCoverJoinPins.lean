import CloudCoverJoinBinary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A large negative coefficient enforces the zero constraints
without computing a graph minor or a quotient representation.
Every optimum on the original multigraph respects all pins. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP Reservations.Parity
open scoped Classical symmDiff
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
variable {V E I W : Type} [Fintype V] [Fintype E] [Fintype I]
  [AddCommGroup W] [Module F W] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : I → ℚ} {edge : E ↪ I} {r : I → W}

def pinCost (w : I → ℝ) := 1 + 2 * ∑ i, |w i|

def pinnedWeights (S : Finset I) (w : I → ℝ) (i : I) :=
  w i - if i ∈ S then pinCost w else 0

theorem score_bounds (r : I → W) (w : I → ℝ) (y : W →ₗ[F] F) :
    |score r w y| ≤ ∑ i, |w i| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun i _ => ?_
  by_cases h : y (r i) = 1 <;> simp [bit,h]

theorem pinned_score (r : I → W) (w : I → ℝ) (y : W →ₗ[F] F) (S : Finset I) :
    score r (pinnedWeights S w) y =
      score r w y - ∑ i ∈ S, pinCost w * bit (y (r i)) := by
  simp [score,pinnedWeights,sub_mul,ite_mul,sum_sub_distrib,Finset.sum_ite_mem]

theorem pin_optimization (r : I → W) (w : I → ℝ) (y z : W →ₗ[F] F) (S : Finset I)
    (hz : ∀ i ∈ S, z (r i) = 0)
    (h : score r (pinnedWeights S w) z ≤ score r (pinnedWeights S w) y) :
    (∀ a ∈ pins r S, y a = 0) ∧ score r w z ≤ score r w y := by
  rw [pinned_score,pinned_score,sum_eq_zero (s:=S)
    (f:=fun i => pinCost w * bit (z (r i))) (fun i hi => by simp [bit,hz i hi]),sub_zero] at h
  have nn (i : I) (_ : i ∈ S) : 0 ≤ pinCost w * bit (y (r i)) := by
    unfold pinCost bit
    split <;> positivity
  refine ⟨?_,h.trans (sub_le_self _ (sum_nonneg nn))⟩
  suffices pins r S ≤ LinearMap.ker y from fun a ha => LinearMap.mem_ker.mp (this ha)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  apply LinearMap.mem_ker.mpr
  rcases binary (y (r i)) with he|he
  · exact he
  have one := single_le_sum nn hi
  rw [show bit (y (r i)) = 1 by simp [bit,he],mul_one] at one
  have upper := (abs_le.mp (score_bounds r w y)).2
  have lower := (abs_le.mp (score_bounds r w z)).1
  unfold pinCost at one h
  linarith only [one,h,upper,lower]

theorem select_pinned {solve : JoinSolver} (hs : Solves solve)
    (h : Lists A (B.item (fun e => d (edge e))))
    (hg : Cographic G edge r) (z : W →ₗ[F] F)
    (S : Finset I) (hz : ∀ i ∈ S, z (r i) = 0)
    (w : I → ℝ) (hd : ∀ i, (d i:ℝ) = pinnedWeights S w i) :
    let X := B.picked (select solve (n,A))
    ∃ y : W →ₗ[F] F,
      (∀ e, y (r (edge e)) = 1 ↔ e ∈ X) ∧
      (∀ i, (∀ e, edge e ≠ i) → (y (r i) = 1 ↔ 0 < d i)) ∧
      (∀ a ∈ pins r S, y a = 0) ∧ score r w z ≤ score r w y := by
  obtain ⟨y,hy,hf,hv⟩ := dominates hs h hg z
  rw [funext hd] at hv
  exact ⟨y,hy,hf,pin_optimization r w y z S hz hv⟩

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.select_pinned
