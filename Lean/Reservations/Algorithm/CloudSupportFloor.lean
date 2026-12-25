import CloudSupportSpecialize
import Reservations.RegionalCreditTarget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Comparing every emitted list on the normalized input

The final contest uses the original rational metric. If it does not
already contain a tour under the target, every valid list it tests has
normalized cost at least the unrounded coefficient. This supplies a
common lower bound for all branches, including repeated candidates.
-/
namespace Reservations.Paper.Spread
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset Bands.Schedules
open Reservations.Assembly
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def combine (f g : More) : More := fun p => f p ++ g p

theorem combine_poly {f g : More}
    (hf : ComputableInPolyTime f batchEncoding toursEncoding)
    (hg : ComputableInPolyTime g batchEncoding toursEncoding) :
    ComputableInPolyTime (combine f g) batchEncoding toursEncoding :=
  (ComputableInPolyTime.listAppend natEncoding).comp (hf.prod hg)

noncomputable section
variable {n : ℕ} {d : Prices n} {z : ℚ} {a : List ℚ} {more f g : More}

def Floor (more : More) (d : Prices n) (a : List ℚ) (z : ℚ) :=
  ∀ t ∈ more (batch (input d,a)), ∀ ht : IsTour n t, uniform ≤ cycleCost (divided d z) ht

theorem Floor.left (h : Floor (combine f g) d a z) : Floor f d a z :=
  fun t ht => h t (List.mem_append.mpr (.inl ht))

theorem Floor.right (h : Floor (combine f g) d a z) : Floor g d a z :=
  fun t ht => h t (List.mem_append.mpr (.inr ht))

theorem rescaled {t : List ℕ} (ht : IsTour n t) (d : Prices n) (z : ℚ) :
    cycleCost (divided d z) ht = cycleCost d ht / (z:ℝ) := by
  simp only [cycleCost,realCost,divided,Rat.cast_div,Finset.sum_div]

theorem floor_of_absent {r : ℝ} (hz : 0 < z) (eq : (z:ℝ) = r)
    (no : ¬ offers more d a (uniform*r)) : Floor more d a z := by
  intro t mem ht
  rw [rescaled,le_div_iff₀ (Rat.cast_pos.mpr hz),eq]
  exact le_of_not_gt fun h => no ⟨t,mem,ht,h.le⟩

def ExcludesFloor (more : More) : Prop :=
  ∀ [_choice : Provider], ∀ {n : ℕ} (hn : 3 ≤ n+1) (d : Prices (n+1)),
    Metric d → ∀ a : List ℚ, a.length = (edgePairs (n+1)).length →
    ∀ hx : IsHeldKarpFeasible (edgeVec (n+1) a),
    (∀ e, ¬ e.IsDiag → 0 < edgeVec (n+1) a e) →
    let p := (input d,a)
    let scale := TSPGap.lpCost (realCost d) (edgeVec (n+1) a)
    let result := constructForest p
    let shiftValue := result.1.2.2.2.2
    StageSpec hn ⟨0,by omega⟩ d a hx (stages 0 p) →
    ¬ Christofides.CheapTree d (edgeVec (n+1) a) →
    ∀ (z : ℚ), 0 < z → (z:ℝ) = scale → result.1.2.2.1 = input (divided d z) →
    ∀ (hd : Metric (divided d z))
      (hu : TSPGap.lpCost (realCost (divided d z)) (edgeVec (n+1) a) = 1)
      (K : Prim.Links (n+1)), Prim.Optimal d result.1.2.2.2.1 K →
    ∀ (hK : TSPGap.IsKruskal (-(realCost (divided d z))) K)
      (ok : Qualifies hn hd hx hu hK shiftValue),
    let D := Bands.fromShift (realCost (divided d z)) (edgeVec (n+1) a) shiftValue ok.1
    let L := provided D (Near.feasible_gap hx)
    let g := Grid.metricData hn (metric_gap hd) (Near.feasible_gap hx) hu hK
    ∀ (v : Built D hx result.2), (∀ R, (v.P.localPlan R).Full) →
    1-(Column.margin:ℝ) < ∑ e ∈ K, realCost (divided d z) e →
    RationalData (realCost (divided d z)) → RationalData (edgeVec (n+1) a) →
    ∀ T, ∀ W : Realized L T, Execution.mk L T W = Execution.mk v.P v.T v.Q →
      (∀ R, (L.localPlan R).Full) → (∀ i, 0 < (L.trial i).x) →
      Bands.Greedy L.priorityKey T →
      Grid.totalScore W (metric_gap hd) (g.H D.u) ≤ 3/2 + g.D D.u - uniform →

      0 ≤ Grid.shiftRoom (g.H D.u) (g.D D.u) (g.residual D.u) →
      Floor more d a z → False

private theorem room {v H D δ : ℝ} (tight : 1 - (Column.margin:ℝ) < v)
    (good : (Column.Q:ℝ)*H + (Column.P:ℝ)*D - δ < shiftLimit (1-v)) :
    0 ≤ Grid.shiftRoom H D δ :=
  Grid.shiftRoom_nonneg (Δ:=1-v) (by linarith only [tight]) good.le

private theorem score {v D : ℝ} (h : v < (Column.margin:ℝ) + D) :
    v ≤ 3/2 + D - uniform := by
  unfold uniform
  linarith only [h]

attribute [local irreducible] bothSolve stages constructForest positiveBundle

theorem ExcludesFloor.construction (proof : ExcludesFloor more) :
    ProvidedConstruction more := by
  intro provider n hn d hd a len hx pos
  dsimp only
  intro stage cheap z hz scale normalized hd' unit K opt hK ok v full tight rc rx T W replay
    hfull trials greedy small
  left
  by_contra no
  exact proof hn d hd a len hx pos stage cheap z hz scale normalized hd' unit K opt hK ok
    v full tight rc rx T W replay hfull trials greedy (score small) (room tight ok.2.2)
    (floor_of_absent hz scale no)

theorem ExcludesFloor.outstanding (proof : ExcludesFloor more) : Outstanding more :=
  priced proof.construction

end
end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.ExcludesFloor.outstanding
#print axioms Reservations.Paper.Spread.combine_poly
