import Reservations.CloudRestoreBill
import Reservations.SiteAccessLedger
import Reservations.SiteInterior
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Payment of the capped tail at a removed member. A muted member
recovers its outbound allocation, leaving at most the inbound volume
from other removed members. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands HeadT1
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (C : ChildTrees d) (L : d.Schedules hx) (root : Fin n) (en stop : Piece n → Prop)

def paidDelta (U : Piece n) :=
  paidField C L root U - afterField C L root en stop U -
    (outbound C L U - unspent C L root en stop U)

theorem paidDelta_root {U : Piece n} (hr : root ∈ U) : paidDelta C L root en stop U = 0 := by
  simp [paidDelta,paidField,afterField,unspent,muted,hr]

theorem paidDelta_live (i : Fin L.m) {U : Piece n} (hu : U ∈ (L.step i).ends)
    (hr : root ∉ U) (hl : ¬ muted L root en stop U) :
    paidDelta C L root en stop U + restore (Grid.excess x U) =
      min (restore (Grid.excess x U)) (capAtSite C L i U) := by
  rw [paidDelta,paidField,ite_eq_right hr,afterField,ite_eq_right hr,uncharged,ite_eq_right hl,
    unspent,ite_eq_right hl,sub_self,sub_zero,sub_add_cancel,paidTail_removed C L root i hu hr]

theorem paidDelta_muted (i : Fin L.m) {U : Piece n} (hu : U ∈ (L.step i).ends)
    (hm : muted L root en stop U) :
    paidDelta C L root en stop U ≤ min (restore (Grid.excess x U))
      (min (principalExcess L i U) (atChild C (fun _ V => V ∈ L.removals) U)) := by
  rw [paidDelta,paidField,ite_eq_right hm.2.1,afterField,ite_eq_right hm.2.1,uncharged,ite_eq_left hm,
    unspent,ite_eq_left hm,sub_zero,sub_zero,paidTail_removed C L root i hu hm.2.1,capAtSite,
    ← inbound_other C L U]
  have sub := sub_le_self (min (restore (Grid.excess x U))
    (min (principalExcess L i U) (inbound C U))) (outgoing_floor C L U)
  exact le_min (sub.trans (min_le_left ..))
    (le_min (sub.trans ((min_le_right ..).trans (min_le_left ..)))
      (sub_le_sub ((min_le_right ..).trans (min_le_right ..)) le_rfl))

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.paidDelta_muted
