import CloudFlexSetup
import Reservations.CloudGuide
import Reservations.CloudProvider
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Discharging the deterministic selector assumptions of the raw route algorithm. -/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
open scoped Classical
set_option maxHeartbeats 650000

theorem canonical_first {n : ℕ} (L : Laminar.Family n) : FirstRule L := by
  intro w q hc
  rw [Laminar.Family.freeNext,dite_eq_left hc]

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {r : Fin n}
    {hx : x ∈ subtourLP n} {hc : IsMetric c}
    {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}

local notation "ℱ" => portionAt (T:=T) C (HeadSite.everyEdge d hx) hc hK

theorem setup_exact {J : List Link} (hj : OriginalsEither C J)
    {X : Cells} (hx' : ListsFamily (ofBands d hn) X)
    {Z : Cells} (hz : ∀ B, B ∈ (Bands.Schedules.provided d hx).removals ↔
      ∃ q ∈ Z, members n q = B) :
    Routed hn C (ℱ) r (setup n r.val (true,Z) X J) := by
  refine setup_spec hj hx' (Z:=omittedChildren d) ?_ ?_ (canonical_first _)
  · rw [omittedChildren,dite_eq_left hx]
    exact hz
  · intro i A
    rfl

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.setup_exact
