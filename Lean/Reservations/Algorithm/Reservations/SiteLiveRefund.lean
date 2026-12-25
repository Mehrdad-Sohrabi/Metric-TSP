import Reservations.SiteFarCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Restoration only at endpoints with a positive outgoing assignment
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {a : Fin L.m → ℝ}

theorem far_split (L : D.Schedules hx) (a : Fin L.m → ℝ) (i : Fin L.m) :
    farPortion L a i (L.U i) + farPortion L a i (L.V i) = a i := by
  change farPortion L a i (L.step i).U + farPortion L a i (L.step i).V = a i
  unfold farPortion smallerEnd
  by_cases h : (L.trial i).left ≤ (L.trial i).right <;>
    simp [h,(L.avail i).adj.ne,(L.avail i).adj.ne.symm]

theorem far_nonnegative (ha : FarDirections L a) (i : Fin L.m) (U : Piece (n+1)) :
    0 ≤ farPortion L a i U := by
  rw [farPortion]
  split
  · exact (ha i).1
  exact le_rfl

theorem far_other (ha : FarDirections L a) {i : Fin L.m}
    (hi : ¬ highSingle L i) (U : Piece (n+1)) : farPortion L a i U = 0 := by
  have h0 := le_antisymm (not_lt.mp (fun h => hi (((ha i).2.1 h).1.1))) (ha i).1
  simp [farPortion,h0]

namespace SiteRequests.Selection
variable (H : Z.Selection)

def liveRefund (a : Fin L.m → ℝ) (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if H.outgoing i U + farPortion L a i U = 0 then 0
  else (gamma:ℝ)*HeadT1.refund x (Fin.last n) U

def activeRefund (a : Fin L.m → ℝ) (i : Fin L.m) :=
  H.liveRefund a i (smallerEnd L i) + H.liveRefund a i (largerEnd L i)

theorem liveRefund_le (a : Fin L.m → ℝ) (i : Fin L.m) (U : Piece (n+1)) :
    H.liveRefund a i U ≤ (gamma:ℝ)*HeadT1.refund x (Fin.last n) U := by
  rw [liveRefund]
  split
  · refine mul_nonneg gamma_nn ?_
    rw [HeadT1.refund]
    split
    · exact le_rfl
    exact HeadT1.restore_nn _
  exact le_rfl

theorem activeRefund_eq (a : Fin L.m → ℝ) (i : Fin L.m) :
    H.activeRefund a i = H.liveRefund a i (L.U i) + H.liveRefund a i (L.V i) := by
  unfold activeRefund smallerEnd largerEnd
  split
  · rfl
  rw [add_comm]
  rfl

theorem suppressed_refund (ha : FarDirections L a) (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) :
    H.suppressedAdd (farPortion L a) i U + (gamma:ℝ)*HeadT1.refund x (Fin.last n) U =
      Z.rootAdd i U + H.liveRefund a i U := by
  rw [suppressedAdd,liveRefund]
  split
  next h0 =>
    have hp := (Z.incoming_bounds i U).2.trans
      (max_le (H.outgoing_nn i U) (H.assigned_le i hu))
    have hn : Z.incoming i U ≤ 0 := by linarith only [hp,h0,far_nonnegative ha i U]
    unfold rootAdd headAdd HeadT1.rootOrRestore HeadT1.refund HeadSite.surcharge
    rw [ite_eq_right hn.not_gt]
    split_ifs <;> ring
  rfl

theorem suppressed_net_eq (ha : FarDirections L a) (i : Fin L.m) :
    H.suppressedNet (farPortion L a) i =
      Z.rootNet i + H.activeRefund a i - rootRestoration L i - (gamma:ℝ)*a i := by
  have hu := H.suppressed_refund ha i (show L.U i ∈ (L.step i).ends from mem_insert_self _ _)
  have hv := H.suppressed_refund ha i (show L.V i ∈ (L.step i).ends from
    mem_insert_of_mem (mem_singleton_self _))
  rw [suppressedNet,rootNet,rootRestoration,H.activeRefund_eq,far_split]
  linarith only [hu,hv]

theorem suppressed_net_le (ha : FarDirections L a) (i : Fin L.m) :
    H.suppressedNet (farPortion L a) i + (gamma:ℝ)*a i ≤ Z.rootNet i := by
  rw [H.suppressed_net_eq ha,H.activeRefund_eq,rootRestoration]
  linarith only [H.liveRefund_le a i (L.U i),H.liveRefund_le a i (L.V i)]

end SiteRequests.Selection
end Reservations.Assembly
