import CloudCoverFairChart
import CloudCoverFairAdjacent
import CloudCoverFairCharge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All paid equal-level edges are covered by the fixed-support
type-zero flow and the at-most-two path neighbors. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer Transfer.ZeroData
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8500
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {T : ZeroData Z}

def peerLimit : ℕ := Grid.scaleGrid * 3 + 2

theorem sparse_table (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (geo : FixedShares.PathFacts Z) (R : T.routeData.Route)
    (small : ∀ a, (Grid.Support R a).card ≤ Grid.scaleGrid * 3)
    (c : PathHall.Room J) (p : ((T.fixed R).schedule c).scheme.Route) :
    Sparse (tableOf R c p) peerLimit := by
  intro j mj
  refine ⟨Grid.Support R j ∪ sharedEdges Z j,
    (card_union_le _ _).trans (Nat.add_le_add (small j) (shared_card hh geo j)),?_⟩
  rintro ⟨k,i,b⟩ x s pos
  exact payment_support R c p reg hh ex mj pos

end Reservations.Paper.Fair

namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity Selection.System Selection.System.Transfer Paper.Fair
open scoped Classical
set_option maxHeartbeats 1600000
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]
    (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    {Z : o.system.Family} (T : StateTable Z)

theorem route_follows : Follows T (o.route law reg hh Z T.split) := by
  intro j k i b tie x u y v he
  simp only [route,DrawShares.dropDouble_σ,dropTwoD_σ,Split.draw,T.tied_value tie,he]

theorem request_bound (small : Sparse T peerLimit)
    (a : Tickets o.system) (j : Owners B s) :
    Depends o.system (999 + peerLimit * 2154) ((o.route law reg hh Z T.split).due a j) :=
  due_bound reg hh (o.route_follows law reg hh T)
    (fun _ _ tie nf => o.table_share law reg hh _ _ _ tie nf) small a j

end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Paper.Fair.sparse_table
#print axioms Reservations.Cover.CycleTree.Order.request_bound
