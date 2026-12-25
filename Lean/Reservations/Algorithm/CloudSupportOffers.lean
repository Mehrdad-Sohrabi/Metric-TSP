import CloudSupportResult
import Reservations.CloudSupportAchieved
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Replacing the output estimate by an interval-wise construction

The residual construction does not inspect the winning tour or its price.
For every start of the retention table it needs a valid list among the
outputs at the indicated original-cost price. All other comparisons use
the fixed coefficient before conversion to the advertised decimal.
-/
noncomputable section
namespace Reservations.Paper.Spread
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def offers (more : More) {k : ℕ} (d : Prices k) (a : List ℚ) (b : ℝ) : Prop :=
  ∃ t ∈ more (batch (input d,a)), ∃ ht : IsTour k t, cycleCost d ht ≤ b

def Construction (more : More) : Prop :=
  ∀ {n : ℕ} (hn : 3 ≤ n+1) (d : Prices (n+1)), Metric d → ∀ a : List ℚ,
    a.length = (edgePairs (n+1)).length → ∀ hx : IsHeldKarpFeasible (edgeVec (n+1) a),
    (∀ e, ¬ e.IsDiag → 0 < edgeVec (n+1) a e) →
    let p := (input d,a)
    let L := TSPGap.lpCost (realCost d) (edgeVec (n+1) a)
    let result := constructForest p
    let shiftValue := result.1.2.2.2.2
    StageSpec hn ⟨0,by omega⟩ d a hx (stages 0 p) →
    ¬ Christofides.CheapTree d (edgeVec (n+1) a) →
    ∀ (z : ℚ), 0 < z → (z:ℝ) = L → result.1.2.2.1 = input (divided d z) →
    ∀ (hd : Metric (divided d z))
      (hu : TSPGap.lpCost (realCost (divided d z)) (edgeVec (n+1) a) = 1)
      (K : Prim.Links (n+1)), Prim.Optimal d result.1.2.2.2.1 K →
    ∀ (hK : TSPGap.IsKruskal (-(realCost (divided d z))) K)
      (ok : Qualifies hn hd hx hu hK shiftValue),
    let D := Bands.fromShift (realCost (divided d z)) (edgeVec (n+1) a) shiftValue ok.1
    ∀ (v : Built D hx result.2), (∀ R, (v.P.localPlan R).Full) →
    (∀ i, 0 < (v.P.trial i).x) →
    1-(Column.margin:ℝ) < ∑ e ∈ K, realCost (divided d z) e →
    ¬ ScoreTest hn hd hu hK v →
    uniform < jointLimit hn hd hu hK v + 1/2 →
    uniform < positiveLimit hn hd hu hK v + 1/2 →
    offers more d a (uniform * L) ∨ Nonempty (Assembly.FiniteRows L hn (metric_gap hd) hu hK v.Q (offers more d a))

theorem narrow {k : ℕ} {d : Prices k} {a : List ℚ} {z : ℚ} {K : Prim.Links k}
    (cheap : ¬ Christofides.CheapTree d (edgeVec k a)) (hz : 0 < z)
    (hl : (z:ℝ) = TSPGap.lpCost (realCost d) (edgeVec k a))
    (hK : TSPGap.IsKruskal (-(realCost (divided d z))) K) :
    1-(Column.margin:ℝ) < ∑ e ∈ K, realCost (divided d z) e := by
  have hs : (∑ e ∈ K, realCost (divided d z) e) = (∑ e ∈ K, realCost d e) / (z:ℝ) := by
    simp only [realCost,divided,Rat.cast_div,← Finset.sum_div]
  have num : (Column.margin:ℝ) = 4350669 / 43317200000 := by
    norm_num [Column.margin,Column.lower,Column.upper]
  rw [hs,num,lt_div_iff₀ (Rat.cast_pos.mpr hz),hl]
  exact lt_of_not_ge fun h => cheap ⟨K,hK.1.2.2,h⟩

attribute [local irreducible] bothSolve stages constructForest positiveBundle

theorem of_construction {more : More} (build : Construction more) : Outstanding more := by
  intro k hn
  cases k with
  | zero => omega
  | succ n =>
    intro d hd a ha hx pos
    dsimp only
    intro stage cheap z hz hL hout hd' hu K hopt hK ok
    intro v full test y hj hp hmin
    apply Or.inl
    by_cases low : y ≤ uniform * TSPGap.lpCost (realCost d) (edgeVec (n+1) a)
    · exact low
    have high := lt_of_not_ge low
    have hscale : 0 < TSPGap.lpCost (realCost d) (edgeVec (n+1) a) := by
      rw [←hL]
      exact Rat.cast_pos.mpr hz
    have hjoin := lt_of_mul_lt_mul_right (high.trans_le hj) hscale.le
    have hpositive := lt_of_mul_lt_mul_right (high.trans_le hp) hscale.le
    have trials := Manuscript.positive_trials_offdiag v.P pos
    rcases build hn d hd a ha hx pos stage cheap z hz hL hout hd' hu K hopt hK ok v
      full trials (narrow cheap hz hL hK) test hjoin hpositive with
      ⟨t,ht,hvalid,hb⟩ | got
    · exact (hmin t ht hvalid).trans hb
    obtain ⟨rows⟩ := got
    apply le_of_lt
    apply rows.paid hscale
    rintro b ⟨t,ht,hvalid,hb⟩
    exact (hmin t ht hvalid).trans hb

theorem answer_of_construction {more : More} (build : Construction more) :
    PositiveGuarantee (answer more) :=
  answer_uniform (of_construction build)

theorem achieves_of_construction {more : More} (build : Construction more)
    {n : ℕ} (hn : 3 ≤ n) (d : Prices n) (hd : Metric d) :
    Poly.Achieves d (solveMetric more (input d)) :=
  realizes (of_construction build) hn d hd

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.of_construction
#print axioms Reservations.Paper.Spread.achieves_of_construction
