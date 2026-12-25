import Reservations.Rates
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Sections 14 and 15
The hypotheses here are real inequalities for a common choice of grid and
the cheapest completed tour. The residual may have either sign.
-/
noncomputable section
namespace Reservations
open Column
set_option maxHeartbeats 1500000

/-- Eight disjoint weights, with factors two for internal and root. -/
structure Weights where
  e0 : ℝ
  e1 : ℝ
  e2 : ℝ
  e3 : ℝ
  removed : ℝ
  internal : ℝ
  root : ℝ
  gap : ℝ
  nn0 : 0 ≤ e0
  nn1 : 0 ≤ e1
  nn2 : 0 ≤ e2
  nn3 : 0 ≤ e3
  nnrem : 0 ≤ removed
  nnint : 0 ≤ internal
  nnroot : 0 ≤ root
  nngap : 0 ≤ gap

def Weights.sum (w : Weights) : ℝ :=
  w.e0 + w.e1 + w.e2 + w.e3 + w.removed + w.internal + w.root + w.gap

def Weights.prices (w : Weights) (p0 p1 p2 p3 : ℝ) : ℝ :=
  p0*w.e0 + p1*w.e1 + p2*w.e2 + p3*w.e3 + (Prem:ℝ)*w.removed +
    (Pint:ℝ)*w.internal + (Proot:ℝ)*w.root + (Pgap:ℝ)*w.gap

/-- P₀ through P₃ enter as bounds on the four continuous ranges.
The remaining four prices are evaluated by the kernel. -/
theorem Weights.cap (w : Weights) {p0 p1 p2 p3 H : ℝ}
    (r0 : p0 ≤ (peak:ℝ)) (r1 : p1 ≤ (peak:ℝ))
    (r2 : p2 ≤ (peak:ℝ)) (r3 : p3 ≤ (peak:ℝ)) (grid : w.sum ≤ 2*H) :
    (d:ℝ)*chi*w.sum + w.prices p0 p1 p2 p3 ≤ (d:ℝ)*chi*(2*H) + (peak:ℝ)*(2*H) := by
  obtain ⟨rm,ri,rr,rg⟩ := otherPricesPeak
  have m : (Prem:ℝ) ≤ peak := by exact_mod_cast rm.le
  have i : (Pint:ℝ) ≤ peak := by exact_mod_cast ri.le
  have r : (Proot:ℝ) ≤ peak := by exact_mod_cast rr.le
  have g' : (Pgap:ℝ) ≤ peak := by exact_mod_cast rg.le
  have dc : 0 ≤ (d:ℝ) * chi := by exact_mod_cast (by decide +kernel : (0:Rat) ≤ d*chi)
  have pc : 0 ≤ (peak:ℝ) := by exact_mod_cast (by decide +kernel : (0:Rat) ≤ peak)
  refine add_le_add (mul_le_mul_of_nonneg_left grid dc)
    (le_trans ?_ (mul_le_mul_of_nonneg_left grid pc))
  unfold Weights.sum Weights.prices
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right r0 w.nn0) (mul_le_mul_of_nonneg_right r1 w.nn1))
    (mul_le_mul_of_nonneg_right r2 w.nn2)) (mul_le_mul_of_nonneg_right r3 w.nn3))
    (mul_le_mul_of_nonneg_right m w.nnrem)) (mul_le_mul_of_nonneg_right i w.nnint))
    (mul_le_mul_of_nonneg_right r w.nnroot)) (mul_le_mul_of_nonneg_right g' w.nngap)

/-- Remaining hypotheses on the normalized tour of cost 3/2 - ε. -/
structure Comparison (ε : ℝ) where
  w : Weights
  p0 : ℝ
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  H : ℝ
  D : ℝ
  residual : ℝ
  Δ : ℝ
  F : ℝ
  retention : ℝ
  small : p0 ≤ (peak:ℝ)
  middle : p1 ≤ (peak:ℝ)
  large : p2 ≤ (peak:ℝ)
  high : p3 ≤ (peak:ℝ)
  grid : w.sum ≤ 2*H
  mst : Δ ≤ ε
  collected : F ≤ (base:ℝ)*ε + ((extCost:ℝ)+poleCost)*(ε+precision) +
    (d:ℝ)*chi*w.sum + w.prices p0 p1 p2 p3 + (P:ℝ)*(D-(u:ℝ)*H) - residual
  shift : (Q:ℝ)*H + (P:ℝ)*D - residual ≤ (Hrho:ℝ)*((Q:ℝ)*Δ+(P:ℝ)*(u:ℝ)^2/2)
  moment : retention ≤ (avg:ℝ)
  cover : 3/2 - ε ≤ 2 - (p:ℝ) + debit + 2*(p:ℝ)*retention + (t:ℝ)*F

theorem Comparison.sum_bound {ε : ℝ} (a : Comparison ε) :
    a.F ≤ (base:ℝ)*ε + ((extCost:ℝ)+poleCost)*(ε+precision) +
      (Q:ℝ)*a.H + (P:ℝ)*a.D - a.residual := by
  have h := a.w.cap a.small a.middle a.large a.high a.grid
  have q : (Q:ℝ) = 2*(d:ℝ)*chi + 2*(peak:ℝ) - (P:ℝ)*u := by
    unfold Q
    push_cast
    rfl
  rw [q]
  linear_combination a.collected + h

theorem Comparison.cost_bound {ε : ℝ} (a : Comparison ε) :
    a.F ≤ (total:ℝ)*ε + (loss:ℝ) := by
  have hq : 0 ≤ (Hrho:ℝ)*(Q:ℝ) := by exact_mod_cast regroup.2.2.2.2.le
  have sm := mul_le_mul_of_nonneg_left a.mst hq
  unfold total loss
  push_cast
  linear_combination a.sum_bound + a.shift + sm

theorem Comparison.dividend {ε : ℝ} (a : Comparison ε) : (S:ℝ) ≤ (denom:ℝ)*ε := by
  have tp : 0 ≤ (t:ℝ) := by exact_mod_cast positive.2.1.le
  have pp : 0 ≤ (p:ℝ) := by exact_mod_cast positive.1.le
  have hd : (denom:ℝ) = 1+(t:ℝ)*total := by exact_mod_cast regroup.1.symm
  have hs : (S:ℝ) = (p:ℝ)-1/2-debit-2*(p:ℝ)*avg-(t:ℝ)*loss := by
    have z1 := congrArg (fun q : Rat => (q:ℝ)) regroup.2.1.symm
    push_cast at z1
    exact z1
  rw [hs,hd]
  have hm := mul_le_mul_of_nonneg_left a.moment (show 0 ≤ 2*(p:ℝ) by positivity)
  have hf := mul_le_mul_of_nonneg_left a.cost_bound tp
  linear_combination a.cover + hm + hf

theorem Comparison.strict {ε : ℝ} (a : Comparison ε) : (margin:ℝ) < ε := by
  have hs : (lower:ℝ) < S := by exact_mod_cast computation.1
  have hd : 0 < (denom:ℝ) := by exact_mod_cast computation.2.1
  have hu : (denom:ℝ) < upper := by exact_mod_cast computation.2.2
  have hl : 0 < (lower:ℝ) := by exact_mod_cast regroup.2.2.1
  have he := hs.trans_le a.dividend
  have ep := pos_of_mul_pos_right (hl.trans he) hd.le
  rw [margin, Rat.cast_div, div_lt_iff₀ (hd.trans hu)]
  rw [mul_comm] at he
  exact he.trans (mul_lt_mul_of_pos_left hu ep)

/-- A uniform non-strict bound for limits, followed by a strict decimal. -/
theorem Comparison.normalized {ε : ℝ} (a : Comparison ε) :
    3/2 - ε ≤ 3/2 - (margin:ℝ) ∧ 3/2 - (margin:ℝ) < (ratio:ℝ) := by
  refine ⟨sub_le_sub_left a.strict.le _, ?_⟩
  have z1 := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : (3:Rat)/2 - margin < ratio)
  push_cast at z1
  exact z1

end Reservations
