import Reservations.GridChoice

/-!
# The exterior comparison with varying mixed weights

The sum over tested regions, the root correction and the summed
regional penalties are separate terms. At an untested region the
assignment must be nonmixed.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx) (M : Region d → Stage.Split)

def mixedTotal := ∑ R : Region d, R.price * H.splitBill M R

def mixedOutside := ∑ R : Region d, (M R).fraction * R.price * H.outsideD R

theorem split_local (ok : EligibleSplit M) (R : Region d) :
    (Column.cQ:ℝ)*(R.price*(H.localPlan R).componentFee) +
      (Column.mu:ℝ)*Column.gamma*((M R).fraction * R.price * H.outsideD R) ≤
      (Column.extCost:ℝ)*H.mixedAward M R + R.price*H.splitBill M R +
      (2*(Column.cQ:ℝ))*(R.price*Grid.rootFee (Fin.last n) R.P) := by
  have hs : 0 < R.price := d.positive _
  by_cases h : eligibleRegion R
  · have hext : 0 < (Column.extCost:ℝ) := by
      exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
    rw [mixedAward,ite_eq_left h,Grid.rootFee,ite_eq_right (fun hv => h.1 hv.1),splitDemand]
    exact le_of_eq (by field_simp; ring)
  · have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.untested R h) hs.le) hq
    rw [mixedAward,ite_eq_right h,splitBill,(ok R).2 h]
    dsimp only [Stage.Split.fraction,Stage.Split.penalty]
    unfold paperBill at hh
    linarith only [hh]

theorem split_sum (hc : IsMetric c) (ok : EligibleSplit M) :
    (Column.cQ:ℝ)*H.candidateFee + (Column.mu:ℝ)*Column.gamma*H.mixedOutside M ≤
      (Column.extCost:ℝ)*H.mixedScore M + H.mixedTotal M +
      (2*(Column.cQ:ℝ))*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n)) := by
  have hr := mul_le_mul_of_nonneg_left (Grid.sum_rootFee hc (Fin.last n) d)
    (by norm_num [Column.cQ] : 0 ≤ 2*(Column.cQ:ℝ))
  refine le_trans ?_ (add_le_add_right hr _)
  rw [candidateFee,mixedOutside,mixedScore,mixedTotal,mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun R _ => H.split_local M ok R

theorem mixed_ledger (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (ok : EligibleSplit M) (test : H.Needs ν M) :
    (Column.cQ:ℝ)*H.candidateFee + (Column.mu:ℝ)*Column.gamma*H.mixedOutside M ≤
      (Column.extCost:ℝ)*(3/2-tourOpt c + Column.precision +
        (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u) + H.mixedTotal M +
      (2*(Column.cQ:ℝ))*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n)) := by
  have h := H.exterior_ledger hn hc unit (H.mixed_priced ν hν M ok test)
  exact (H.split_sum M hc ok).trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left h
      (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.extCost) : 0 ≤ (Column.extCost:ℝ))) _) _)

end Reservations.Bands.Schedules
