import Reservations.WallChainFlow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
The full routed payment of §8 absorbs the extra premium.
This retains the no-flow award at root-containing parents
as well as the existing activated and interior pair rates.
-/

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

local notation "Qr" => routedRow (T:=T) hn C L hc ht r en
local notation "Qa" => adjusted (T:=T) hn C L hc ht en
local notation "rtReturn" => HeadSite.Access.routedReturn (T:=T) hn C L hc ht (rt) en
open HeadPole


theorem adjusted_total :
    (∑ B : (sched).Node, localP B.val * Qa B) =
    ∑ P : d.Region, P.price * Qa (regionNode hn P) := by
  have hz : ∀ B : (sched).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Qa B = 0 := by
    intro B h
    exact adjusted_zero (T:=T) hn C L hc ht en B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ (rt)) id h)
  have hu : onGrid d hn (Qa) univ = 0 :=
    onGrid_off hn hc hz (fun h => (member_info h).2 rfl)
  rw [sum_grid hn hc _ _ hz,sum_birth hc d _ hu]
  refine sum_congr rfl fun P _ => ?_
  have hp : P.P ∈ (sched).sets := (regionNode hn P).property
  rw [onGrid,dite_eq_left hp]
  rfl

theorem adjusted_saved_flow :
    contCoeff * (∑ B : (sched).Node, localP B.val * (Qa B - Y B)) +
      L.sumFinal (noFlow (rt)) ≤ contCoeff * L.sumFinal shift := by
  simp_rw [mul_sub (localP _)]
  rw [sum_sub_distrib,adjusted_total,HeadT1.sum_local]
  rw [← sum_sub_distrib,Bands.Schedules.sumFinal,Bands.Schedules.sumFinal,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_sub,mul_left_comm,mul_left_comm contCoeff P.price,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  by_cases h : (rt) ∈ P.P
  · have h₁ := adjusted_zero (T:=T) hn C L hc ht en (regionNode hn P) (.inl h)
    have h₂ := (zero_node hn C (edges) hc ht (T:=T) (W) (rt) (regionNode hn P) (.inl h)).2
    rw [h₁,h₂,sub_zero,mul_zero,zero_add,mul_sum]
    refine sum_le_sum fun U hU => ?_
    unfold noFlow
    split
    · exact le_rfl
    exact mul_nonneg cont_nn (shift_nn P hx ((L.localPlan P).final_sub hU))
  have he : ∑ U ∈ (L.localPlan P).final, noFlow (rt) P U = 0 := by
    refine sum_eq_zero fun U hU => ?_
    exact ite_eq_right (fun hr => h ((P.mem_children.mp ((L.localPlan P).final_sub hU)).2 hr))
  rw [he,add_zero]
  exact mul_le_mul_of_nonneg_left
    (adjusted_flow_region (T:=T) hn C L hc ht en P) cont_nn

theorem adjusted_payment :
    (gamma:ℝ)*(oldLoss + adjExtra) + L.sumFinal (noFlow (rt)) ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price *
        site_secondCost hn C L hc ht (T:=T) (W) (rt) P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(gap U * capQ L (rt) U)) +
      (∑ U ∈ members c ∩ L.removals, rtReturn U) +
      contCoeff * L.sumFinal (fun P U => P.outer U * F (min (E P.P) (E U))) := by
  have h₁ := adjusted_saved_flow hn C L hc ht (T:=T) en
  have h₂ := adjusted_skipped hn C L hc ht (T:=T) en
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc ht (T:=T) (rt)) head_nn
  rw [adjusted_cost]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff shift Bands.Schedules.sumFinal at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.adjusted_payment
