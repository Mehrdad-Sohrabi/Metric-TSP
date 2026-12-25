import CloudExteriorRoots
import CloudExteriorListing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact conditional expense of the tree and the ordered root pair. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees
open MetricTSP (edgeVec edgePairs)
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8000
variable {n : ℕ} {counter : Counter}

def branchCost (counter : Counter) (n : ℕ) (costs : List ℚ) (l : List Pair)
    (E : Event) (e : Pair) :=
  entry n costs e * (E.restrict n (fun g => decide (g = e)) 1).mass counter n l

def expense (counter : Counter) (n : ℕ) (costs : List ℚ) (l : List Pair) (E : Event)
    (a b : Pair) :=
  ((edgePairs n).map (branchCost counter n costs l E)).sum +
    (entry n costs a + entry n costs b + 1/2) * E.mass counter n l

theorem branchCost_eq (spec : Counts counter) (hn : 2 ≤ n) (costs : List ℚ)
    (l : List (Edge n)) (E : Event) (e : Edge n) :
    (branchCost counter n costs (l.map code) E (code e):ℝ) =
      treeMean l E (fun T => if e ∈ T.val then internal (edgeVec (n+1) costs) e else 0) := by
  rw [branchCost,Rat.cast_mul,treeMean.const spec]
  change treeMean _ _ (fun _ => (target costs e:ℝ)) = _
  rw [target_cast,treeMean,treeMean]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : e ∈ T.val <;> simp [Event.restrict_iff hn,has_iff,ht]

theorem internal_eq (spec : Counts counter) (hn : 2 ≤ n) (costs : List ℚ)
    (l : List (Edge n)) (E : Event) :
    (((edgePairs n).map (branchCost counter n costs (l.map code) E)).sum:ℝ) =
      treeMean l E (fun T => ∑ e ∈ T.val, internal (edgeVec (n+1) costs) e) := by
  rw [sum_edges,Rat.cast_sum]
  simp only [branchCost_eq spec hn,treeMean]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : E.Holds T
  · simp only [ht,ite_true,←mul_sum]
    rw [← sum_filter]
    have sub : T.val ⊆ edgeFinset n := fun e he => mem_filter.mpr
      ⟨mem_univ _,(mem_treeFamily.mp T.property).1 _ he⟩
    rw [show (edgeFinset n).filter (fun e => e ∈ T.val) = T.val by
      ext e; simp only [mem_filter,and_iff_right_of_imp (fun h => sub h)]]
  simp [ht]

theorem expense_eq (spec : Counts counter) (hn : 2 ≤ n) (costs : List ℚ)
    (l : List (Edge n)) (E : Event) (a b : RootLabel n) :
    (expense counter n costs (l.map code) E (code a.val) (code b.val):ℝ) =
      treeMean l E (fun T => sampleCost (edgeVec (n+1) costs) T a b + 1/2) := by
  rw [expense,Rat.cast_add,internal_eq spec hn,Rat.cast_mul,treeMean.const spec,treeMean.add]
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,entry_real,sampleCost,add_assoc]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.expense_eq
