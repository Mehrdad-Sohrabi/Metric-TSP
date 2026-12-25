import CloudWallMixed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Charge the emitted parity program for both mixed-order and
multilevel schedules, using only the costs of its actual tours. -/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing Paper.Cable
set_option maxHeartbeats 2400000
set_option maxRecDepth 12500
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}
  {q : Reservations.Prices n} {es : Rows} {rows : List Paper.Cable.Source}

namespace MixedSwitches
variable (S : MixedSwitches E)

theorem core_charged {x : Vec n} (hn : 3 ≤ n) (hc : Reservations.Metric q)
    (hx : x ∈ subtourLP n) (d : Vec n) (hd : ∀ e, realCost q e ≤ d e)
    (u h s : Fin k → ℝ) (g : ∀ i, S.SeqScheduled i x d (u i) (h i) (s i))
    (w : S.Printed (realCost q) es rows)
    (hjoin : ∀ F, seqLegal E S.step F → ∀ i,
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i))
    (hparts : ∀ F, seqLegal E S.step F → ∀ j : Fin m,
      let M := seqCur E S.step F k +
        copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ (cost d (beforeRepairs E) - ordinarySavings P x d -
      treeCorrection E x S.atTest u h + lpCost (realCost q) x / 2 - switchBonus u h s) := by
  obtain ⟨hw,ht⟩ := S.seq_charged hn hc hx d hd w hjoin hparts
  have pay := sum_le_sum (s := univ) (fun i _ => S.core_reward hx (g i) w.legal)
  have perm : (∑ i, d (E.edge (S.atTest i))) = ∑ i, d (E.edge i) :=
    Equiv.sum_comp S.atTest (fun i => d (E.edge i))
  rw [sum_add_distrib,sum_add_distrib,perm] at pay
  have full : cost d P.full = cost d (beforeRepairs E) + ∑ i, d (E.edge i) := by
    rw [Plan.full,E.base,beforeRepairs]
    simp only [cost_add,cost_copies]
    ring
  refine ⟨hw,ht.trans ?_⟩
  unfold ordinarySavings treeCorrection switchBonus
  linarith only [full,pay]

end MixedSwitches

namespace MultilevelSchedule
variable (D : MultilevelSchedule E)

theorem core_charged {x : Vec n} (hn : 3 ≤ n) (hc : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, realCost q e ≤ d e)
    (u h s : Fin k → ℝ) (b : ∀ i, D.Budget x d i (u i) (h i) (s i)) (r : D.Restoration)
    (w : D.switches.Printed (realCost q) es rows) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ (cost d (beforeRepairs E) - ordinarySavings P x d -
      treeCorrection E x D.atTest u h + lpCost (realCost q) x / 2 - switchBonus u h s) := by
    have valid (i) := D.scheduled (b i).test (b i).sep (b i).allow (b i).bad (b i).excess
      (b i).width (b i).lower (b i).upper (b i).price (b i).repair (b i).window
    exact D.switches.core_charged hn hc hx d hd u h s valid w
      (fun _ hF i => by
        simpa only [SpokeSchedule.pieceFrame,add_assoc,switches] using
          And.intro (D.ready_join hF (r.piece i).1) (D.ready_join hF (r.piece i).2))
      (fun _ hF j => by
        simpa only [SpokeSchedule.ordinaryFrame,add_assoc,switches] using
          And.intro (D.ready_join hF (r.ordinary j).1) (And.intro
            (D.ready_join hF (r.ordinary j).2.1) (D.ready_join hF (r.ordinary j).2.2)))

end MultilevelSchedule
end Reservations.Incidence.Plan.Interleaved

#print axioms Reservations.Incidence.Plan.Interleaved.MultilevelSchedule.core_charged
