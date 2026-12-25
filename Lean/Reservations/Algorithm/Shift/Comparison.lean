import Shift.Expense
import Reservations.PairTour

/-!
# The full-list comparison for the actual machine output

The inequality is the one in Reservations.PairTour. The left side is
the price of the particular tour returned by this program. The shift,
ordered schedules, tree, and realization all come from the same run.
-/
namespace Reservations.ShiftMachine
open MetricTSP Finset Bands
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {d : Bands (realCost c) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b : Bundle} {m : ℕ}
  {K : Prim.Links n} {v : Built d hx b}

lemma Built.debit_le (v : Built d hx b) (i : Fin v.P.m) :
    v.Q.gain i ≤
      Incidence.both (v.P.trial i).z (d.adjusted (realCost c (v.Q.plan.alt i)))
        (d.adjusted (realCost c (v.Q.plan.a i))) (d.adjusted (realCost c (v.Q.plan.b i))) -
        v.Q.debit i := by
  have hh := Incidence.integrated_price (s := v.P.price i)
    (u := (Column.u:ℝ)) (width := (Column.ds:ℝ)) (ratio := ratio)
    (z := (v.P.trial i).z) (excess := v.P.excess i) (pairPrice := v.Q.pairPrice i)
    (v.Q.covered i)
  rw [Incidence.premium,v.Q.rate,add_sub_cancel] at hh
  exact hh

noncomputable def pairLimit (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :=
  let g := Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) hu hK
  1 + g.D d.u - (Column.u:ℝ)*g.H d.u - ∑ i, v.Q.gain i

theorem Built.net_le (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :
    net v (fun e => d.adjusted (realCost c e)) ≤ pairLimit hn hc hu hK v := by
  have h := v.Q.price_count hn (metric_gap hc) hu hK v.greedy
  rw [v.Q.full] at h
  have hs := sum_le_sum (s := univ) fun i _ => v.debit_le i
  rw [sum_sub_distrib] at hs
  unfold net pairLimit
  dsimp only
  linarith only [h,hs]

theorem Decoded.comparison (t : Decoded v m) (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) :
    expense c (edgeVec n xs) v.choice.kept t.profile ≤ pairLimit hn hc hu hK v :=
  (t.expense_le (w := fun e => d.adjusted (realCost c e))
    (fun _ => d.adjusted_ge _)).trans (v.net_le hn hc hu hK)

theorem comparison (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :
    ∃ ht : IsTour n (finishTour (input c,b)),
      cycleCost c ht ≤ pairLimit hn hc hu hK v + 1/2 := by
  obtain ⟨_,⟨t⟩⟩ := decode_tests hc v
  obtain ⟨ht,h⟩ := t.finish hn hc
  rw [hu] at h
  exact ⟨ht,h.trans (add_le_add_left (t.comparison hn hc hu hK) _)⟩

end Reservations.ShiftMachine
