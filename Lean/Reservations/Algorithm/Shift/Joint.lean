import Shift.Full
import Shift.Rebuild
import Reservations.JointPayment

/-!
# Joint skipped-cell and capped-integral credits

The stronger price estimate applies directly to each computed priority
tree. The transfer to the positive list uses the actual replay together
with the same counting argument as Reservations.JointTours.
-/
namespace Reservations.ShiftMachine
open MetricTSP Finset Bands Classical
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {d : Bands (realCost c) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b b' : Bundle} {m : ℕ}
  {K : Prim.Links n} {v : Built d hx b} {v' : Built d hx b'}

noncomputable def jointLimit (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :=
  pairLimit hn hc hu hK v - v.P.joint (metric_gap hc)

noncomputable def positiveLimit (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :=
  let g := Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) hu hK
  1 + g.D d.u - Grid.totalScore v.Q (metric_gap hc) (g.H d.u)

theorem Built.net_joint (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :
    net v (fun e => d.adjusted (realCost c e)) ≤ jointLimit hn hc hu hK v := by
  have h := v.Q.price_count_joint hn (metric_gap hc) hu hK v.greedy
  rw [v.Q.full] at h
  have hs := sum_le_sum (s := univ) fun i _ => v.debit_le i
  rw [sum_sub_distrib] at hs
  unfold net jointLimit pairLimit
  dsimp only
  linarith only [h,hs]

theorem Decoded.joint (t : Decoded v m) (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) :
    expense c (edgeVec n xs) v.choice.kept t.profile ≤ jointLimit hn hc hu hK v :=
  (t.expense_le (w := fun e => d.adjusted (realCost c e))
    (fun _ => d.adjusted_ge _)).trans (v.net_joint hn hc hu hK)

lemma gain_transfer (hr : Replays v.P (positives v.P) v'.P) :
    (∑ i, max 0 (v.Q.gain i)) ≤ ∑ i, v'.Q.gain i := by
  simp_rw [v.Q.step_gain,v'.Q.step_gain]
  rw [v.P.by_region (fun R s => max 0 (R.value s)),v'.P.by_region (fun R s => R.value s)]
  refine sum_le_sum fun R _ => ?_
  obtain ⟨p,hp⟩ := hr R
  rw [← hp]
  exact (v.P.localPlan R).positive_sum R p

lemma joint_transfer (hc : Metric c) (hr : Replays v.P (positives v.P) v'.P) :
    v.P.joint (metric_gap hc) ≤ v'.P.joint (metric_gap hc) := by
  have ns : (∑ i, v'.P.price i) ≤ ∑ i, v.P.price i := by
    unfold Schedules.price
    rw [v'.P.by_region (fun R _ => d.s R.level),v.P.by_region (fun R _ => d.s R.level)]
    refine sum_le_sum fun R _ => ?_
    obtain ⟨p,hp⟩ := hr R
    rw [← hp,p.steps,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_image_le.trans
      (card_le_card (positives_subset v.P R)))) (d.positive R.level).le
  unfold Schedules.joint
  apply add_le_add le_rfl
  apply max_le_max le_rfl
  refine sub_le_sub ?_ le_rfl
  unfold Schedules.capBonus
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ns (by
    norm_num [Column.ds,Column.rho,Column.u,Column.hp]))

theorem Decoded.positive (t : Decoded v' m) (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K)
    (hr : Replays v.P (positives v.P) v'.P) :
    expense c (edgeVec n xs) v'.choice.kept t.profile ≤ positiveLimit hn hc hu hK v := by
  refine (t.joint hn hc hu hK).trans ?_
  unfold jointLimit pairLimit positiveLimit Grid.totalScore LinkReduction.score
  dsimp only
  linarith only [gain_transfer hr,joint_transfer hc hr]

end Reservations.ShiftMachine
