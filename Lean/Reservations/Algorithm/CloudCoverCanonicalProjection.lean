import CloudCoverFairProgram
import CloudCoverFairAmountTime
import CloudCoverFairAllocation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Interface between reconstruction of the descending projection
and use of its two tests in the second comparison. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open Turing Turing.MultiTapeTM Flex
open scoped Classical

abbrev Reduction := List ((ℕ × Bool) × Bits)
abbrev reductionEnc := encList (encPair (encPair encNat encBool) nodeCode)

variable {I J A : Type} [AddCommGroup A] [Module F A]

def Reflects (π : Reduction) (D : System I J A) (own : J → Owner) (δ : D.Descending) : Prop :=
  ∀ j b r, (((own j).1.1,b),r) ∈ π ↔ ∃ a ∈ δ.red j b, r = queryAt D D.n a

def ProjectionMaker (make : Book → Reduction) : Prop :=
  ∀ {I J A V : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    {D : System I J A} {l : I → V × V} {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m k : ℕ} {B : Layout G n k}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner},
    Reads p D e B edge w r row own →
    Cover.CycleTree.Represents l D.raw univ →
    ∀ (hh : D.Distinct), D.Regular → D.EarlierGenerators →
    (∀ i, D.Below D.n (D.raw i)) →
    ∃ P : D.Projection, Reflects (make p) D own P.descend ∧
      ∀ {Z : D.Family} {N : J → Totals}, SelectiveScan.RawCounts Z N →
        (P.descend.scan hh).SlotCounts Z N

def ProjectionPoly (make : Book → Reduction) : Prop :=
  ComputableInPolyTime make bookEnc reductionEnc

end Reservations.Paper.Fair.Search
