import Shift.Restore
import Shift.ShoreTime

/-!
# The exact price paid by the computed reservation tests

The inequality holds for every dominating price function. The program
runs solely on the original rational prices and never evaluates this
auxiliary function.
-/
namespace Reservations.ShiftMachine
open MetricTSP Finset Bands Incidence
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {d : Bands (realCost c) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b : Bundle} {m : ℕ}
  {v : Built d hx b} {w : Vec n}

noncomputable def expense (c : Prices n) (x : Vec n) (F : Multiset (Sym2 (Fin n)))
    (a : Price.TestsAt n m) :=
  cost (realCost c) F + ∑ i, realCost c (a.rules.label i) * (∑ e ∈ a.rules.B i, x e)

noncomputable def net (v : Built d hx b) (w : Vec n) :=
  cost w v.T.val - ∑ i, both (v.P.trial i).z (w (v.Q.plan.alt i))
    (w (v.Q.plan.a i)) (w (v.Q.plan.b i))

noncomputable def fee (v : Built d hx b) (i : Fin v.P.m) :=
  realCost c (chosenLabel v.choice i) *
    ∑ e ∈ TSPGap.cutEdges (v.Q.plan.U i) \ v.Q.plan.S i, edgeVec n xs e

lemma Decoded.expense_eq (t : Decoded v m) :
    expense c (edgeVec n xs) v.choice.kept t.profile =
      cost (realCost c) v.choice.kept + ∑ i, fee v i := by
  unfold expense
  rw [← Equiv.sum_comp t.idx (fee v)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [fee,t.labels,t.profile.bad_exact,t.shores,t.allowed]

lemma fee_le (v : Built d hx b) (hw : ∀ e, realCost c e ≤ w e) (i : Fin v.P.m) :
    both (v.P.trial i).z (w (v.Q.plan.alt i)) (w (v.Q.plan.a i)) (w (v.Q.plan.b i)) ≤
      w (v.choice.R i) - fee v i := by
  have hx' := Near.feasible_gap hx
  have hm := mul_le_mul_of_nonneg_right (chosen_bound v.choice i hw)
    (sum_nonneg (s := TSPGap.cutEdges (v.Q.plan.U i) \ v.Q.plan.S i)
      (f := edgeVec n xs) (fun e _ => hx'.1 e))
  rw [← v.Q.rate]
  apply le_trans _ (sub_le_sub_left hm (w (v.choice.R i)))
  have he : w (v.choice.R i) - min (w (v.choice.R i)) (w (v.Q.plan.alt i)) *
      (∑ e ∈ TSPGap.cutEdges (v.Q.plan.U i) \ v.Q.plan.S i, edgeVec n xs e) =
        save (v.Q.plan.rate (edgeVec n xs) i) (w (v.Q.plan.alt i)) (w (v.choice.R i)) := by
    unfold Plan.rate save
    ring
  rw [he]
  rcases v.choice.swapped i with ⟨_,h⟩|⟨_,h⟩
  · rw [h]; exact min_le_right _ _
  · rw [h]; exact min_le_left _ _

theorem Decoded.expense_le (t : Decoded v m) (hw : ∀ e, realCost c e ≤ w e) :
    expense c (edgeVec n xs) v.choice.kept t.profile ≤ net v w := by
  have hs := sum_le_sum (s := univ) fun i _ => fee_le v hw i
  rw [sum_sub_distrib] at hs
  rw [t.expense_eq,net,← v.choice.split_tree,cost_add,OddChoice.held,cost_copies]
  linarith only [hs,Plan.cost_mono (realCost c) w hw v.choice.kept]

lemma Decoded.finish (t : Decoded v m) (hn : 3 ≤ n) (hc : Metric c) :
    ∃ ht : IsTour n (finishTour (input c,b)),
      cycleCost c ht ≤ expense c (edgeVec n xs) v.choice.kept t.profile +
        TSPGap.lpCost (realCost c) (edgeVec n xs) / 2 := by
  dsimp only [finishTour]
  rw [t.raw,t.profile.run_input]
  obtain ⟨ht,hb⟩ := Price.solve_spec hn hc (Near.feasible_gap hx)
    v.forest t.conditions.admissible
  refine ⟨ht,?_⟩
  rw [expense,add_right_comm]
  exact hb

theorem finishTour_spec (hn : 3 ≤ n) (hc : Metric c) (v : Built d hx b) :
    ∃ ht : IsTour n (finishTour (input c,b)), ∀ w : Vec n, (∀ e, realCost c e ≤ w e) →
      cycleCost c ht ≤ net v w + TSPGap.lpCost (realCost c) (edgeVec n xs) / 2 := by
  obtain ⟨_,⟨t⟩⟩ := decode_tests hc v
  obtain ⟨ht,h⟩ := t.finish hn hc
  exact ⟨ht,fun _ hw => h.trans (add_le_add_left (t.expense_le hw) _)⟩

end Reservations.ShiftMachine
