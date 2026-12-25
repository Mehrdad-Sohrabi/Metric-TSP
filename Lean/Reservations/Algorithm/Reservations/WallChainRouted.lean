import Reservations.WallChainTraffic
import Reservations.WallChainPreserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Keep the previous traffic on rows whose original routed
budget only paid for actual losses. Every other uncleared row
can charge the full continuation at the joint threshold. -/

noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (r : HeadTripod.Rows C)
local notation "rt" => Fin.last n
local notation "edges" => everyEdge d hx
local notation "M" => shares C (edges) hc ht (T:=T) (rt)
local notation "W" => siteWeights C L hc ht (T:=T) (rt)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "node" => cellOf hn C (W) (Prod.fst r) (Prod.snd r)
local notation "capAt" => cutoffOf hn C (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "lostAt" => stepLoss hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "sp" => arrival hc d.u
local notation "localP" => birth hc d.u
local notation "initN" => sideNode hn (adjOf C (Prod.fst r)) (Prod.snd r)
local notation "size" => Finset.card (destination C r)
local notation "sched" => ofBands d hn

local notation "lostStep" => lost hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "used" => spent hn C L hc ht (T:=T) (rt) r
local notation "gap" => skipped hc d.u
local notation "share" => fun i => M (Prod.fst r) (Prod.snd r) (Subtype.val (node i))

local notation "carry" => onward (T:=T) hn C L hc ht r
local notation "Y" => localMass hn C (edges) hc ht (T:=T) (W) (rt)
local notation "oldLoss" => reachedLoss hn C (edges) hc ht (T:=T) (W) (rt)
local notation "extraPrice" => schedCost (T:=T) hn C L hc ht
local notation "nrows" => Fin (Fintype.card C.Edge)

local notation "Q" => augmented (T:=T) hn C L hc ht
local notation "arrive" => augmentedRow (T:=T) hn C L hc ht r
local notation "drop" => drops hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "Hd" => linkOut C (edges) hc ht (T:=T)
local notation "F" => Child.distribution
local notation "E" => Grid.excess x
local notation "prefers" => site_prefers C L hc ht (T:=T) (rt)

variable (en : Piece (n+1) → Prop)
local notation "holdRow" => fun q => preserve C L q en
local notation "entered" => enters hn C (edges) hc ht (T:=T) (W) (rt)
local notation "arrivals" => augmentedRow (T:=T) hn C L hc ht
local notation "adjExtra" => paidExtra (T:=T) hn C L hc ht en

def routedRow (A : (ofBands d hn).Node) :=
  if (holdRow) r then entered r.1 r.2 A else arrive A

def adjusted (A : (ofBands d hn).Node) :=
  ∑ j : nrows, if Cleared C (rt) j then 0 else
    ∑ b : Bool, routedRow (T:=T) hn C L hc ht (j,b) en A

local notation "Qr" => routedRow (T:=T) hn C L hc ht r en
local notation "Qa" => adjusted (T:=T) hn C L hc ht en

theorem routed_row_le (A : (ofBands d hn).Node) : Qr A ≤ arrive A := by
  unfold routedRow
  split
  swap
  · exact le_rfl
  unfold enters augmentedRow destination
  refine sum_le_sum fun i hi => ?_
  split
  swap
  · exact le_rfl
  rw [suffix_step _ (mem_range.mp hi)]
  exact add_le_add le_rfl (sub_nonneg.mp (additional_nn (T:=T) hn C L hc ht r i))

theorem adjusted_le (A : (ofBands d hn).Node) : Qa A ≤ Q A := by
  unfold adjusted augmented
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact sum_le_sum fun b _ => routed_row_le (T:=T) hn C L hc ht (j,b) en A

theorem adjusted_zero (A : (ofBands d hn).Node)
    (h : (rt) ∈ A.val ∨ ∃ v, A.val = {v}) : Qa A = 0 := by
  refine le_antisymm ((adjusted_le (T:=T) hn C L hc ht en A).trans_eq
    (augmented_zero (T:=T) hn C L hc ht A h)) ?_
  unfold adjusted
  refine sum_nonneg fun j _ => ite_nonneg le_rfl (sum_nonneg fun b _ => ?_)
  unfold routedRow
  split
  · refine sum_nonneg fun i _ => ite_nonneg (sum_nonneg fun k _ => ite_nonneg ?_ le_rfl) le_rfl
    exact mul_nonneg (stepLoss_nonneg hn C (edges) hc ht (W) (rt) j b k) (frequency_nn _)
  refine sum_nonneg fun i _ => ite_nonneg (add_nonneg ?_ ?_) le_rfl
  · exact mul_nonneg (stepLoss_nonneg hn C (edges) hc ht (W) (rt) j b i) (frequency_nn _)
  exact mul_nonneg (shares_nn C (edges) hc ht (rt) j b _) (frequency_nn _)

theorem routed_nodes (live : ¬ Cleared C (rt) r.1) :
    (adjOf C r.1).parent.price * used +
      (if (holdRow) r then 0 else surcharge (T:=T) hn C L hc ht r) =
    ∑ A : (sched).Node, three hc A.val d.u (drop A) (Qr A) := by
  by_cases h : (holdRow) r
  · simp only [routedRow,if_pos h,add_zero,spent,if_neg live]
    have old := direction_chain hn C (edges) hc ht (T:=T) (W) (rt) r.1 r.2 live
    rw [paid_price] at old
    exact old.trans (direction_nodes hn C (edges) hc ht (T:=T) (W) (rt) r.1 r.2)
  simp only [routedRow,if_neg h]
  rw [← row_charge_eq (T:=T) hn C L hc ht r,chainCharge,if_neg live]
  exact augmented_direction (T:=T) hn C L hc ht r

theorem adjusted_cost :
    oldLoss + adjExtra = ∑ A : (sched).Node, three hc A.val d.u (Y A) (Qa A) := by
  unfold localMass adjusted paidExtra reachedLoss
  simp_rw [three_sum]
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases cl : Cleared C (rt) j
  · simp [cl,three,surcharge]
  simp only [if_neg cl,three_sum,paid_price,← sum_add_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  have h := routed_nodes (T:=T) hn C L hc ht (j,b) en cl
  rw [spent,if_neg cl] at h
  exact h

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.adjusted_cost
