import CloudFlexEither
import CloudFlexOrder
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ordered, origin-independent assembly of the route data

The original links may be written in either order. The candidate
takes a raw hierarchy list and the list of omitted children, not
per-node successor tables or per-threshold directions.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite
set_option maxHeartbeats 650000

def setup (n r : ℕ) (M : Priority) (X : Cells) (J : List Link) :=
  rawRoutes n r M (byCity n X) (J.map (clearRoot r))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {r : Fin n}
    {hx : x ∈ subtourLP n} {hc : IsMetric c}
    {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {M : Priority} {Z : Finset (Finset (Fin n))}

local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK

theorem setup_spec {J : List Link} (hj : OriginalsEither C J)
    {X : Cells} (hx' : ListsFamily (ofBands d hn) X)
    (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B)
    (hmode : Convention hn C (ℱ) r M Z) (hr : FirstRule (ofBands d hn)) :
    Routed hn C (ℱ) r (setup n r.val M X J) :=
  hj.routed hz hmode (byCity_lists hx') (fun _ => first_order hx' hr _ _)

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.setup_spec
