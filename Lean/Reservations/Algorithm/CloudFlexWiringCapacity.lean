import CloudFlexWiringMenu
import CloudKeepIdentify
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Rational capacities of admissible attachment directions

The request data lists only the admissible ordered pairs. The price
comes from their common parent. The capacity is evaluated directly
from the original cost and subtour vectors.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly SmallCut Flex MetricTSP HeadSite
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

abbrev RateBook := Vectors × List Cluster
abbrev Choices := ℚ × Sides

def priceCandidate (B : RateBook) (e : Cell × Cell) : Candidate :=
  (e,true,originalMass (materialize B.1 (lookup B.1.1 B.2 e)))

def priceDemand (B : RateBook) (a : Choices) : Demand :=
  (a.1,a.2.map (priceCandidate B))

def attachAt (B : RateBook) (O : List Choices × List Backbone) :=
  attach B.1.1 (O.1.map (priceDemand B),O.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {A : Adjacency d}
  {cs xs : List ℚ} {B : List Cluster} {e : Cell × Cell}
  {r : ℝ} {good : Adjacency d → Prop} {a : Choices}

theorem price_spec (hc : edgeVec n cs = c) (hx : edgeVec n xs = x) (hb : Clusters d B)
    (h : ReadsEdge A e) :
    ((priceCandidate ((n,cs,xs),B) e).2.2 : ℝ) = min 1 (A.parent.link A.U A.V) := by
  have eq := (materialize_spec (lookup_spec hb h) hc hx).total
  rw [← allPortion_mass A]
  exact eq

structure ListsChoices (good : Adjacency d → Prop) (r : ℝ) (a : Choices) : Prop where
  amount : 0 < a.1 ↔ 0 < r
  sound : ∀ e ∈ a.2, ∃ A, good A ∧ members n e.1 = A.U ∧ members n e.2 = A.V
  complete : ∀ A, good A → Identifies n a.2 A.U A.V

theorem ListsChoices.offered (h : ListsChoices good r a)
    (hc : edgeVec n cs = c) (hx : edgeVec n xs = x) (hb : Clusters d B) :
    Offered good r (priceDemand ((n,cs,xs),B) a) := by
  refine ⟨h.amount,?_,?_⟩
  · intro b hm _
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨A,hg,hu,hv⟩ := h.sound e he
    exact ⟨A,hg,hu,hv,price_spec hc hx hb (A:=A) (e:=e) (.inl ⟨hu,hv⟩)⟩
  intro A hg
  obtain ⟨e,he,hu,hv⟩ := h.complete A hg
  exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,rfl,hu,hv,price_spec hc hx hb (A:=A) (e:=e) (.inl ⟨hu,hv⟩)⟩

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.ListsChoices.offered
