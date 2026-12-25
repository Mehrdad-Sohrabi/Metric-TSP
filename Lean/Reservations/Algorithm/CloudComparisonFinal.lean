import CloudAwardSingleBoth
import CloudSecondAwardJoint
import CloudSecondUnrep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback


namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

theorem represented_bound : RepresentedBound := by
  intro I J A _ _ _ _ _ D g hb hh P L μ H cnt
  let C : Source D := ⟨hh, P.descend⟩
  have zero : ZeroFacts C μ := ⟨fun {j} b {d} hd h exc => Award.zero_mass H g hb b hd h exc⟩
  exact H.represented_rates g hb (readable_of_regular C g)
    (Award.accepted H g hb) zero (Award.category H g hb) L cnt

theorem comparison_bound : ComparisonBound :=
  comparison_of_facts represented_bound unrepresented_bound

end Reservations.Paper.Fair.Search.Select

#print axioms Reservations.Paper.Fair.Search.Select.represented_bound
#print axioms Reservations.Paper.Fair.Search.Select.comparison_bound
