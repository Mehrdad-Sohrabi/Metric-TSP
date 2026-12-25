import CloudKeepMinimum
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Paper.Flex
open Finset TSPGap RecursiveTSP Bands Grid MetricTSP
open scoped Classical
variable {n : ℕ} {c x : Vec n}

theorem firstMinimum (d : Bands c x) : FirstMinimum d := by
  intro A u v h
  apply A.first_minimum u v
  refine Eq.trans ?_ h
  apply congrArg (fun Q : List Ordered => Q.headD (0,0))
  unfold orderedMinima
  rw [show edgePairs n = Adjacency.rankedPairs n from rfl]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  rfl

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.firstMinimum
