import CloudCoverCanonicalAggregate
import CloudCoverCanonicalRouteSum
import CloudCoverCanonicalLayout
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The charged coefficients give exactly the linear objective of
the grouped purchase. This also establishes the hypotheses for
allocation and all three comparison theorems. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open Fair.Search Fair.Search.Routing
namespace Record
variable (P : Record G u)

def tag (i : P.Ids) := (P.physical i).1

theorem tag_inj : Function.Injective P.tag :=
  fun i j h => P.injective ((P.physical_id i).symm.trans (h.trans (P.physical_id j)))

def allocated (d : Prices n) := charge P.D P.tag (P.W d)
def free (d : Prices n) := isolate P.D (P.allocated d)
def high (d : Prices n) := P.allocated d ∘ P.D.p
def secondSlot (d : Prices n) := P.allocated d ∘ P.D.v
def markCost (d : Prices n) := P.W d ∘ P.D.mark

theorem bill_ordinary (d : Prices n) :
    P.D.ordinary (P.free d) (P.high d) (P.secondSlot d) = P.allocated d :=
  isolate_eq P.D (P.allocated d)

theorem single (d : Prices n) : P.D.Single (P.free d) :=
  isolate_single P.D P.tag_inj (P.W d)

theorem allowed (d : Prices n) : P.D.UnmarkedSupport (P.free d) :=
  isolate_support P.D P.distinct P.regular P.verified.slots (fun _ => P.below _) P.tag (P.W d)

theorem outside (a : P.A.Chord → F) (ha : ¬P.D.Ordinary a) : ¬ P.R.Ordinary a :=
  fun ho => ha (ordinary_in P.A P.f a ho)

theorem zero_off (d : Prices n) (a : P.A.Chord → F)
    (ha : ¬ P.D.Ordinary a) (hm : ∀ j, P.D.mark j ≠ a) : P.W d a = 0 := by
  apply G.off_support (realCost d) P.R a (P.outside a ha)
  intro i he
  have hg : groupSum P.A.basis P.f i = a := (sum_eq P.A P.f i).trans he
  let j : P.OwnersOf := ⟨a,⟨i,hg⟩,fun k hk => ha ⟨k,hk⟩⟩
  exact hm j (P.ordered.mark j)

theorem mark_nonneg (d : Prices n) (hc : IsMetric (realCost d)) (j : P.OwnersOf) :
    0 ≤ P.markCost d j :=
  G.off_ordinary (realCost d) hc P.R _ (P.outside _ fun ⟨i,hi⟩ => P.regular.off j i hi.symm)

theorem value_eq (d : Prices n) (f : (P.A.Chord → F) → ℝ) :
    P.D.evaluation (P.free d) (P.high d) (P.secondSlot d) (P.markCost d) f =
      ∑ a ∈ univ.erase 0, P.W d a * f a :=
  route_value P.D P.distinct P.regular P.tag_inj (P.W d) (P.zero_off d) f

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.value_eq
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.allowed
