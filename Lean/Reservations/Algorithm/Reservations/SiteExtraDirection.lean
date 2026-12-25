import Reservations.SiteStopBridge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Extra final and mate contacts at either end of a site
The extra incoming portions from final blocks share their labels with
outgoing portions. Mate requests may be made at either or both ends.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 2000000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (C : ChildTrees d)
local notation "𝕣" => Fin.last n

def pairFound (en : Fin L.m → Piece (n+1) → Prop) (pair : Fin L.m → Piece (n+1) → ℝ) : Prop :=
  ∀ i, 0 < pair i (L.U i) ∨ 0 < pair i (L.V i) →
    ∃ e : ↥(C.tree (L.site i)), let A := C.adj (L.site i) e
      s(A.U,A.V) = s(L.U i,L.V i) ∧
      pair i (L.U i) ≤ min 1 (lowAllMass A) ∧
      pair i (L.V i) ≤ min 1 (lowAllMass A) ∧
      (0 < pair i (L.U i) → en i (L.V i)) ∧
      (0 < pair i (L.V i) → en i (L.U i))

variable {L}

def lowBonus (r : Fin L.m → Piece (n+1) → ℝ) (Z : SiteRequests L)
    (inc pair : Fin L.m → Piece (n+1) → ℝ) (i : Fin L.m) (U : Piece (n+1)) :=
  gain (Grid.excess x U) (Z.incoming i U + inc i U + pair i U) (r i U)

namespace SiteRequests.Selection
variable {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (far inc : Fin L.m → Piece (n+1) → ℝ) (en : Fin L.m → Piece (n+1) → Prop)
  (pair : Fin L.m → Piece (n+1) → ℝ)

def LowAdditional (_en : Fin L.m → Piece (n+1) → Prop) (pair : Fin L.m → Piece (n+1) → ℝ) : Prop :=
  ∀ i {U}, U ∈ (L.step i).ends →
    0 ≤ inc i U ∧ inc i U ≤ far i U ∧ 0 ≤ far i U ∧
    H.outgoing i U + far i U ≤ HeadSite.outgoingCredit C L (L.site i) U ∧
    0 ≤ pair i U ∧ pair i U ≤ 1 ∧
    (Z.incoming i U + inc i U + pair i U = 0 ∨
      HeadSite.ordinaryRange (Grid.excess x U) (Z.incoming i U + inc i U + pair i U)) ∧
    H.outgoing i U + far i U + (Z.incoming i U + inc i U) +
      (pair i (L.U i) + pair i (L.V i)) ≤ 4

def lowAt (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∉ U ∧ geometricStop L U ∧ (en i U ∨ H.outgoing i U + far i U ≠ 0)
  then (gamma:ℝ)*HeadT1.restore (Grid.excess x U) else 0

def lowRefund (i : Fin L.m) :=
  H.lowAt far en i (L.U i) + H.lowAt far en i (L.V i)

theorem lowAt_nonneg (i : Fin L.m) (U : Piece (n+1)) : 0 ≤ H.lowAt far en i U := by
  unfold lowAt
  split
  · exact mul_nonneg gamma_nn (HeadT1.restore_nn _)
  exact le_rfl

theorem lowRefund_nonneg (i : Fin L.m) : 0 ≤ H.lowRefund far en i :=
  add_nonneg (H.lowAt_nonneg far en i _) (H.lowAt_nonneg far en i _)

end SiteRequests.Selection
end Reservations.Assembly
#print axioms Reservations.Assembly.SiteRequests.Selection.lowRefund_nonneg
