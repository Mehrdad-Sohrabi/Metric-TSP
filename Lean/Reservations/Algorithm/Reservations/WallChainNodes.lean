import Reservations.WallChainCap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The node form of the discounted price identity uses exactly
the original local losses. Only the volume counted as entering
each cell has changed. -/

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


def augmentedRow (A : (ofBands d hn).Node) :=
  ∑ i ∈ range size, if node i = A then lostStep i + carry i else 0

def augmented (A : (ofBands d hn).Node) :=
  ∑ j : nrows, if Cleared C (rt) j then 0 else
    ∑ b : Bool, augmentedRow (T:=T) hn C L hc ht (j,b) A

local notation "Q" => augmented (T:=T) hn C L hc ht
local notation "arrive" => augmentedRow (T:=T) hn C L hc ht r
local notation "drop" => drops hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)

theorem augmented_direction :
    (∑ i ∈ range size, chainStep (T:=T) hn C L hc ht r frequency i) =
      ∑ A : (sched).Node, three hc A.val d.u (drop A) (arrive A) := by
  unfold three drops augmentedRow destination
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (node i) (mem_univ _)]
  · have hp : sp (node i).val =
        (Column.mu:ℝ)*localP (node i).val + (rho:ℝ)*gap (node i).val := by
      unfold skipped
      rw [mul_div_cancel₀ _ (by norm_num [rho] : (rho:ℝ) ≠ 0)]
      ring
    simp only [↓reduceIte,chainStep,onward,hp,Grid.mu_eq,HeadT1.lost,frequency]
    ring
  intro B _ h
  simp [Ne.symm h]

theorem all_row_costs :
    oldLoss + extraPrice =
      ∑ q : HeadTripod.Rows C, chainCharge (T:=T) hn C L hc ht q frequency := by
  simp_rw [row_charge_eq,sum_add_distrib]
  refine congrArg (· + extraPrice) ?_
  rw [Fintype.sum_prod_type]
  unfold reachedLoss
  refine sum_congr rfl fun j _ => ?_
  by_cases cl : Cleared C (rt) j
  · simp [cl,spent]
  simp only [if_neg cl,spent,paid_price]
  rfl

theorem augmented_cost :
    oldLoss + extraPrice = ∑ A : (sched).Node, three hc A.val d.u (Y A) (Q A) := by
  rw [all_row_costs,Fintype.sum_prod_type]
  unfold localMass augmented
  simp_rw [three_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases cl : Cleared C (rt) j
  · simp [cl,three,chainCharge]
  simp only [chainCharge,if_neg cl,three_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => augmented_direction (T:=T) hn C L hc ht (j,b)

theorem augmented_zero (A : (ofBands d hn).Node)
    (h : (rt) ∈ A.val ∨ ∃ v, A.val = {v}) : Q A = 0 := by
  unfold augmented
  refine sum_eq_zero fun j _ => ?_
  split
  · exact rfl
  rename_i live
  refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  split
  swap
  · exact rfl
  rename_i visit
  change cellOf hn C (W) j b i = A at visit
  have low : cutoffOf hn C (W) (rt) j b i ≤ 0 := by
    refine le_of_not_gt fun active => ?_
    have free := reached_free hn C (W) (rt) j b live i
    have ns := positive_node (hx:=hx) hn C (W) (rt) j b live active
    rw [visit] at free ns
    exact h.elim free ns
  have low' : cutoffOf hn C (W) (rt) j b (i+1) ≤ 0 :=
    (cap_decreases (T:=T) hn C L hc ht (j,b) (Nat.le_succ i)).trans low
  simp only [HeadT1.lost,onward,frequency,max_eq_left low,max_eq_left low',min_eq_right zero_le_one,
    mul_zero,add_zero]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.augmented_cost
