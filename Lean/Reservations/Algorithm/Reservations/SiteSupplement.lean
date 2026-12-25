import Reservations.SiteParentDebt
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Supplementary outgoing credits
An additional contact may be counted when the tree contains enough
outgoing volume. A removed tail with no assigned outgoing volume has
its primary copies suppressed.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite
set_option maxHeartbeats 3900000
set_option maxRecDepth 5600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (far : Fin L.m → Piece (n+1) → ℝ)

def Additional : Prop :=
  ∀ i {U}, U ∈ (L.step i).ends → 0 ≤ far i U ∧
    H.outgoing i U + far i U ≤ outgoingCredit C L (L.site i) U ∧
    H.outgoing i U + far i U + Z.incoming i U/2 ≤ 4

def suppressedAdd (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if H.outgoing i U + far i U = 0 then 0 else Z.rootAdd i U

def suppressedNet (i : Fin L.m) : ℝ :=
  H.suppressedAdd far i (L.U i) + H.suppressedAdd far i (L.V i) -
    Z.ordinary i - (gamma:ℝ) * (far i (L.U i) + far i (L.V i))

def stopAt (U : Piece (n+1)) : Prop :=
  ∃ i, U ∈ (L.step i).ends ∧ H.outgoing i U + far i U = 0

theorem no_extra {C : ChildTrees d} (E : H.plan.Placed C) : H.Additional C (fun _ _ => 0) := by
  intro i U hU
  obtain ⟨_,_,_,hn,_,_,hcap,_⟩ := H.eligible E i hU
  rw [add_zero]
  exact ⟨le_rfl,H.outgoing_paid E i U,by linarith only [hn,hcap]⟩

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.no_extra
