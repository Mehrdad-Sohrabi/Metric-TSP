import CloudSecondMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}


structure RepresentedFacts (C : Source D) (μ : Mean J A)
    (a : (C.δ.scan C.hh).Allocation) : Prop where
  loss : ∀ j, D.Represented (D.mark j) → C.collapse μ j ≤ lossCap a j
  gain : ∀ j b, D.Represented (D.mark j) → gainMin a j ≤ C.gain μ j b

structure ComparisonFacts (C : Source D) (μ : Mean J A)
    (a : (C.δ.scan C.hh).Allocation) : Prop where
  loss : ∀ j, C.collapse μ j ≤ lossCap a j
  gain : ∀ j b, gainMin a j ≤ C.gain μ j b

def ComparisonBound : Prop :=
  ∀ {I J A : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    {D : System I J A}, D.Regular → (∀ i,D.Below D.n (D.raw i)) →
    ∀ (hh : D.Distinct) (P : D.Projection) (a : (P.descend.scan hh).Allocation)
    (μ : Mean J A), FairLaw (D:=D) ⟨hh,P.descend⟩ μ →
      (P.descend.scan hh).SlotCounts a.Z a.gains.numbers →
      ComparisonFacts (D:=D) ⟨hh,P.descend⟩ μ a

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.ComparisonBound

