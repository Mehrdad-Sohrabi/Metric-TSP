import Reservations.ProposalNextScale
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The two accepted real tests for each high cell -/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access
set_option maxHeartbeats 3500000
set_option maxRecDepth 6200

def Pass (k K a b l r : ℝ) : Prop :=
  let W := lower k K a b l r
  (1.60 ≤ l ∧ 0.653 ≤ 2.5*a+3.9*W) ∨
    ((Child.localRebate l-a)*(0.356-heavyCut a) ≤ W ∧
     Child.localRebate l-a ≤ 9*W ∧
     (Child.localRebate l-a)*(4+r) ≤ 23.4*(2-r)*W)

def den (k : ℕ) : ℤ := max 1 k

theorem den_pos (k : ℕ) : 1 ≤ (den k:ℝ) := by
  exact_mod_cast (show (1:ℤ) ≤ den k from le_max_left _ _)

theorem pass_of_accepts {k : ℕ} {a b l r : ℤ} (hl : val l ≤ 2)
    (h : accepts k a b l r = true) :
    Pass k (den k) (val a) (val b) (val l) (val r) := by
  let K := den k
  have hk : 0 < (K:ℝ) := zero_lt_one.trans_le (den_pos k)
  have hW := cell_eq k K a b l r hk
  push_cast at hW
  have hB := rebate_eq l hl
  have hU := mark_eq a
  unfold Pass
  dsimp only
  change (if 5*l ≥ 8*scale then
    decide (653*4*K*scale*scale ≤ 2500*a*(4*K*scale)+3900*cell k K a b l r)
    else decide (((rebate l-10000*a)*4*K*scale)*(3732930560-mark a) ≤
      20000*scale*cell k K a b l r ∧
      ((rebate l-10000*a)*4*K*scale) ≤ 90000*cell k K a b l r ∧
      ((rebate l-10000*a)*4*K*scale)*(4*scale+r) ≤ 234000*(2*scale-r)*cell k K a b l r)) = true at h
  split at h
  next hlarge =>
    left
    constructor
    · have hi := (Int.cast_le (R:=ℝ)).mpr hlarge
      unfold scale at hi
      push_cast at hi
      unfold val
      linarith only [hi]
    have hi := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true h)
    unfold scale at hi
    push_cast at hi
    rw [hW] at hi
    apply le_of_mul_le_mul_left _ hk
    unfold val at hi ⊢
    dsimp only [K] at hi ⊢
    linarith only [hi]
  right
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true h
  have p₁ := (Int.cast_le (R:=ℝ)).mpr h₁
  have p₂ := (Int.cast_le (R:=ℝ)).mpr h₂
  have p₃ := (Int.cast_le (R:=ℝ)).mpr h₃
  unfold scale at p₁ p₂ p₃
  push_cast at p₁ p₂ p₃
  rw [hB,hW,hU] at p₁
  rw [hB,hW] at p₂ p₃
  unfold val at p₁ p₂ p₃ ⊢
  dsimp only [K] at p₁ p₂ p₃ hk
  refine ⟨le_of_mul_le_mul_left ?_ hk,le_of_mul_le_mul_left ?_ hk,le_of_mul_le_mul_left ?_ hk⟩
  · linarith only [p₁]
  · linarith only [p₂]
  linarith only [p₃]

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.pass_of_accepts
