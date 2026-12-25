import Reservations.WallChainMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Replace the suffix of later losses by the volume that can
continue to the next child at the common threshold. The only
increase in price is the unused continuation multiplied by
the drop in grid price at the current cell.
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

def onward (i : ℕ) := (share) (i+1) * frequency (capAt (i+1))

local notation "carry" => onward (T:=T) hn C L hc ht r

def additional (i : ℕ) := carry i - suffixMass size (lostStep) (i+1)

local notation "extra" => additional (T:=T) hn C L hc ht r

def surcharge :=
  if Cleared C (rt) r.1 then 0 else
    ∑ i ∈ range size, (sp (node i).val - localP (node i).val) * extra i

def schedCost :=
  ∑ q : HeadTripod.Rows C, surcharge (T:=T) hn C L hc ht q

theorem frequency_nn (v : ℝ) : 0 ≤ frequency v := le_min zero_le_one (le_max_left _ _)

theorem frequency_anti : Antitone fun i => frequency (capAt i) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (cap_decreases (T:=T) hn C L hc ht r h))

theorem additional_nn (i : ℕ) : 0 ≤ extra i := by
  apply sub_nonneg.mpr
  exact suffix_le (frequency_nn (capAt (i+1)))
    (fun k => show 0 ≤ (share) k from shares_nn C (edges) hc ht (rt) r.1 r.2 _)
    (fun k hk => mul_le_mul_of_nonneg_left
      (frequency_anti (T:=T) hn C L hc ht r hk)
      (stepLoss_nonneg hn C (edges) hc ht (W) (rt) r.1 r.2 k))

theorem total_cap (i : ℕ) :
    lostStep i + carry i ≤ (share) i * frequency (capAt i) := by
  have le := mul_le_mul_of_nonneg_left
    (frequency_anti (T:=T) hn C L hc ht r (Nat.le_succ i))
    (shares_nn C (edges) hc ht (T:=T) (rt) r.1 r.2 (node (i+1)).val)
  change ((share) i - (share) (i+1)) * frequency (capAt i) +
    (share) (i+1) * frequency (capAt (i+1)) ≤ _
  rw [sub_mul]
  linarith only [le]

theorem surcharge_nn : 0 ≤ surcharge (T:=T) hn C L hc ht r := by
  unfold surcharge
  split
  · exact le_rfl
  rename_i live
  refine sum_nonneg fun i _ => ?_
  have nn := additional_nn (T:=T) hn C L hc ht r i
  by_cases active : 0 < capAt i
  · have p := prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live active)
    exact mul_nonneg (sub_nonneg.mpr p.2.2.2) nn
  have low : capAt (i+1) ≤ 0 :=
    (cap_decreases (T:=T) hn C L hc ht r (Nat.le_succ i)).trans (le_of_not_gt active)
  have zero : carry i = 0 := by
    rw [onward,frequency,max_eq_left low,min_eq_right zero_le_one,mul_zero]
  have hs : 0 ≤ suffixMass size (lostStep) (i+1) := by
    refine sum_nonneg fun k _ => ite_nonneg ?_ le_rfl
    exact mul_nonneg (stepLoss_nonneg hn C (edges) hc ht (W) (rt) r.1 r.2 k)
      (frequency_nn _)
  have eq : extra i = 0 :=
    le_antisymm ((sub_le_self _ hs).trans_eq zero) nn
  rw [eq,mul_zero]

theorem row_charge_eq :
    chainCharge (T:=T) hn C L hc ht r frequency =
    (adjOf C r.1).parent.price * used + surcharge (T:=T) hn C L hc ht r := by
  by_cases clear : Cleared C (rt) r.1
  · simp [chainCharge,surcharge,spent,clear]
  have old := direction_chain hn C (edges) hc ht (T:=T) (W) (rt) r.1 r.2 clear
  rw [paid_price] at old
  simp only [chainCharge,spent,surcharge,if_neg clear]
  have eq : (adjOf C r.1).parent.price * (∑ i ∈ range size, lostStep i) =
      ∑ i ∈ range size, chainPrice hn C (edges) hc ht (T:=T) (W) (rt) r.1 r.2 i := old
  rw [eq,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hp : sp (node i).val =
      (Column.mu:ℝ) * localP (node i).val + (rho:ℝ) * gap (node i).val := by
    unfold skipped
    rw [mul_div_cancel₀ _ (by norm_num [rho] : (rho:ℝ) ≠ 0)]
    ring
  change sp (node i).val * lostAt i * frequency (capAt i) +
    (sp (node i).val - localP (node i).val) * (share) (i+1) * frequency (capAt (i+1)) =
    ((Column.mu:ℝ) * localP (node i).val * lostStep i +
      (rho:ℝ) * gap (node i).val * suffixMass size (lostStep) i +
      (rho:ℝ) * localP (node i).val * suffixMass size (lostStep) (i+1)) +
      (sp (node i).val - localP (node i).val) * extra i
  rw [suffix_step (lostStep) (mem_range.mp hi),additional,onward,hp,Grid.mu_eq]
  unfold HeadT1.lost frequency
  ring

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.row_charge_eq
#print axioms Reservations.Laminar.ChainWalls.surcharge_nn
