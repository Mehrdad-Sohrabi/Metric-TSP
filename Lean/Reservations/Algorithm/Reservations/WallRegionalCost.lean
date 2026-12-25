import Reservations.WallDirectGain
import Reservations.ProposalSites
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
The regional loss matrix only charges the total expected loss of
the original directions plus transit entering from outside the
parent. A removed cell has no such transit under the site score.
-/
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

variable (P : d.Region)
local notation "activeCell" => actual hn C L hc ht (T:=T) en P
local notation "J" => site_rowShare hn C L hc ht (T:=T) (root) P
local notation "κ" => site_rowTake hn C L hc ht (T:=T) (root) P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "sp" => arrival hc d.u P.P
local notation "liveRows" => HeadTripod.remaining L P


theorem local_spent (r : HeadTripod.Rows C) : J r P.P - κ r ≤ usedAt r := by
  unfold site_rowShare site_rowTake site_visitRow spent destination
  split
  · simp
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have nn : 0 ≤ lost hn C (sched) hc ht (T:=T) (W) (root) r.1 r.2 i :=
    mul_nonneg (stepLoss_nonneg hn C (sched) hc ht (W) (root) _ _ _)
      (le_min zero_le_one (le_max_left _ _))
  split
  · rename_i hi
    rw [← sub_mul]
    change _ ≤ (M r.1 r.2 (cellOf hn C (W) r.1 r.2 i).val -
      M r.1 r.2 (cellOf hn C (W) r.1 r.2 (i+1)).val) * _
    rw [hi]
    exact le_rfl
  simpa only [sub_self] using nn

def localTransit :=
  ∑ r ∈ (activeCell).live, if destination C r = P.P then 0 else J r P.P

def directCredit :=
  ∑ r : HeadTripod.Rows C, if destination C r = P.P then gain r else 0

def originalLoss :=
  sp * ∑ r : HeadTripod.Rows C, if destination C r = P.P then usedAt r else 0

local notation "flow" => localTransit hn C L hc ht (T:=T) en P
local notation "credit" => directCredit hn C L hc ht (T:=T) en stop rule z P
local notation "initial" => originalLoss hn C L hc ht (T:=T) P

theorem localTransit_removed (rem : P.P ∈ L.removals) : flow = 0 := by
  unfold localTransit
  refine sum_eq_zero fun r _ => ?_
  split
  · exact rfl
  rename_i nd
  have h := share_cap hn C L hc ht (T:=T) (root) P rem r
  rw [if_neg nd,zero_mul] at h
  exact le_antisymm h (site_share_nn hn C L hc ht (root) P r _)

theorem local_cost :
    F * (activeCell).loss ≤
      (∑ r : HeadTripod.Rows C, if destination C r = P.P then usedAt r else 0) + flow := by
  have sub : (∑ r ∈ (activeCell).live, if destination C r = P.P then usedAt r else 0) ≤
      ∑ r : HeadTripod.Rows C, if destination C r = P.P then usedAt r else 0 := by
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun r _ _ => ite_nonneg (spent_nn hn C L hc ht (root) r) le_rfl)
  refine le_trans ?_ (add_le_add sub (le_refl (flow)))
  unfold localTransit HeadTripod.Cell.loss
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  have mass : (∑ v ∈ (activeCell).rem, (activeCell).share r v) =
      (∑ v ∈ liveRows, J r (P.kid v) / F) := by
    unfold actual
    split <;> rfl
  have take : (activeCell).kept r = κ r / F := by
    unfold actual
    split <;> rfl
  rw [mass,take,← sum_div,rem_sum L P (J r),← sub_div]
  by_cases hf : F = 0
  · rw [hf,zero_mul]
    exact add_nonneg (ite_nonneg (spent_nn hn C L hc ht (root) r) le_rfl)
      (ite_nonneg le_rfl (site_share_nn hn C L hc ht (root) P r _))
  rw [mul_div_cancel₀ _ hf]
  refine (sub_le_sub (share_whole hn C L hc ht (T:=T) (root) P r) le_rfl).trans ?_
  by_cases hd : destination C r = P.P
  · rw [if_pos hd,if_pos hd,add_zero]
    exact local_spent hn C L hc ht (T:=T) P r
  rw [if_neg hd,if_neg hd,zero_add]
  exact sub_le_self _ (site_take_nn hn C L hc ht (root) P r)

theorem original_bound (hr : (root) ∉ P.P) :
    sp * (F * (activeCell).loss - flow) ≤ initial := by
  have base := ChainWalls.base_nn hc (root) P hr
  have bound := sub_le_iff_le_add.mpr (local_cost hn C L hc ht (T:=T) en P)
  exact mul_le_mul_of_nonneg_left bound base

theorem original_paid (kept : K P.P) : initial ≤ credit := by
  unfold directCredit originalLoss
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  by_cases h : destination C r = P.P
  · rw [if_pos h,if_pos h]
    have g := direct_gain hn C L hc ht (T:=T) en stop rule z r (by rwa [h])
    rw [h] at g
    exact g
  rw [if_neg h,if_neg h,mul_zero]

theorem held_cost (hr : (root) ∉ P.P) (kept : K P.P) :
    sp * (F * (activeCell).loss - flow) ≤ credit :=
  (original_bound hn C L hc ht (T:=T) en P hr).trans
    (original_paid hn C L hc ht (T:=T) en stop rule z P kept)

theorem held_removed_cost (hr : (root) ∉ P.P) (kept : K P.P) (rem : P.P ∈ L.removals) :
    sp * (F * (activeCell).loss) ≤ credit := by
  have bound := held_cost hn C L hc ht (T:=T) en stop rule z P hr kept
  rw [localTransit_removed hn C L hc ht (T:=T) en P rem,sub_zero] at bound
  exact bound

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.held_removed_cost
#print axioms Reservations.Laminar.HeadSite.Access.held_cost
