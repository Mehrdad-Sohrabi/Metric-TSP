import Reservations.WallTerminalRows
import Reservations.HeadT1Continuation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Retaining the original head preserves the entire uncleared
direction. Its gain at that threshold therefore pays the total
expected loss of that direction in the old comparison. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
  (en stop : Piece (n+1) → Prop) (rule : RetRule (n+1)) (z : ℝ)
local notation "root" => Fin.last n
local notation "sched" => everyEdge d hx
local notation "K" => procKeep x (root) rule z
local notation "M" => shares C (sched) hc ht (T:=T) (root)
local notation "W" => siteWeights C L hc ht (T:=T) (root)
local notation "takeAt" => terminalShare hn C (hx:=hx) hc ht (T:=T) (root) rule z
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop rule z
local notation "usedAt" => spent hn C L hc ht (T:=T) (root)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))

variable (r : HeadTripod.Rows C)

theorem spent_cap : usedAt r ≤ HeadSite.volume (adjOf C r.1) := by
  unfold spent
  split
  · exact volume_nn hx _
  rename_i alive
  let f := fun k => M r.1 r.2 (cellOf hn C (W) r.1 r.2 k).val
  calc
    _ ≤ ∑ k ∈ range (destination C r).card, (f k - f (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      exact mul_le_of_le_one_right
        (stepLoss_nonneg hn C (sched) hc ht (T:=T) (W) (root) r.1 r.2 k) (min_le_left _ _)
    _ ≤ f 0 := by
      rw [sum_range_sub' f]
      exact sub_le_self _ (shares_nn C (sched) hc ht (root) _ _ _)
    _ = _ := by
      change massIn (adjOf C r.1) (clearedPor (T:=T) C (sched) hc ht (root) r.1)
        (root) r.2 (sideOf (adjOf C r.1) r.2) = _
      rw [massIn_side_eq C (sched) hc ht (root) r.1 r.2 alive,
        paid_volume,ite_eq_left (every_accept _)]

theorem direct_price :
    ((C.fullPrescription T).links (sched) hc ht).s (castPd r.1) =
      arrival hc d.u (destination C r) := by
  rw [paid_price]
  exact (child_info hc _ (destination_mem C r)).2.symm

theorem direct_full (kept : K (destination C r)) (alive : ¬Cleared C (root) r.1) :
    takeAt r = HeadSite.volume (adjOf C r.1) := by
  have endCell := starOf_eq_of_keep hn (hsingle:=procKeep_single x (root) rule z)
    (adjOf C r.1) (clearedPor (T:=T) C (sched) hc ht (root) r.1) (root) r.2 (k:=0) kept
  change M r.1 r.2 (starOf hn (keep:=K) (adjOf C r.1)
    (clearedPor (T:=T) C (sched) hc ht (root) r.1) (root) r.2).val = _
  rw [endCell]
  change massIn (adjOf C r.1) (clearedPor (T:=T) C (sched) hc ht (root) r.1)
    (root) r.2 (sideOf (adjOf C r.1) r.2) = _
  rw [massIn_side_eq C (sched) hc ht (root) r.1 r.2 alive,paid_volume,ite_eq_left (every_accept _)]

theorem direct_gain (kept : K (destination C r)) :
    arrival hc d.u (destination C r) * usedAt r ≤ gain r := by
  rw [← direct_price (T:=T) (hx:=hx) C hc ht r]
  have pos := ((C.fullPrescription T).links (sched) hc ht).pos (castPd r.1)
  by_cases clear : Cleared C (root) r.1
  · rw [spent,if_pos clear,mul_zero]
    refine le_trans ?_ (cleared_gain hn C L hc ht (T:=T) (root) en stop rule z r clear)
    exact mul_nonneg pos (shares_nn C (sched) hc ht (root) r.1 r.2 _)
  have full := direct_full (T:=T) (hx:=hx) hn C hc ht rule z r kept clear
  by_cases er : eraseAt (T:=T) C L (root) en stop (castPd r.1,r.2)
  · refine le_trans ?_ (erased_gain hn C L hc ht (T:=T) (root) en stop rule z r er)
    exact mul_le_mul_of_nonneg_left
      ((spent_cap hn C L hc ht (T:=T) r).trans_eq full.symm) pos
  have h := kept_gain hn C L hc ht (T:=T) (root) en stop rule z r er clear
  rw [full,sub_sub_cancel] at h
  exact h

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.direct_gain
