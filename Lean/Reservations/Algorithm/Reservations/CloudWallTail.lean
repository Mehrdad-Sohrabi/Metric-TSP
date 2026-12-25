import Reservations.CloudWallStop
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reserve only losses of directions never reaching a discarded region. Their sum in each preserved direction fits under the price at the first unmatched node. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls.Pruned
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 3200000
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

variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (edges) hc ht (rt) enable (other) pick
local notation "K" => procKeep x (rt) (rule) z
local notation "Ws" => procWalls x (rt) (rule) z
local notation "init" => initKeep x (rt) (Retention.eta z)
local notation "X" => siteHead (T:=T) hn C L hc ht enable pick z r
local notation "refP" => referencePremium (T:=T) hn C L hc ht enable pick z r
local notation "rawP" => terminalPremium (T:=T) hn C L hc ht enable pick z r
local notation "steps" => chainCharge (T:=T) hn C L hc ht r (binary z)
local notation "chg" => switchRow hn C L hc ht (T:=T) (rt) z (Prod.fst r) (Prod.snd r)


local notation "raw" => cellOf hn C (M) (Prod.fst r) (Prod.snd r)
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (rt) (rule) z r
local notation "dst" => landing (T:=T) hn C L hc ht enable pick z r
local notation "value" => pricedMass (T:=T) C hc ht (hx:=hx) r z
local notation "mass" => M (Prod.fst r) (Prod.snd r)
local notation "seen" => exposed (T:=T) hn C L hc ht r enable pick
local notation "common" => shared (T:=T) hn C L hc ht r enable pick z

local notation "lostStep" => lost hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)

def bankUnit (i : ℕ) :=
  if seen (node i).val then (0:ℝ) else sp (node i).val * lostStep i

local notation "part" => bankUnit (T:=T) hn C L hc ht r enable pick

def bankRow :=
  if Cleared C (rt) r.1 then 0 else ∑ i ∈ range size, part i

local notation "bank" => bankRow (T:=T) hn C L hc ht r enable pick

theorem lost_nn (i : ℕ) : 0 ≤ lostStep i :=
  mul_nonneg (stepLoss_nonneg hn C (edges) hc ht (W) (rt) r.1 r.2 i) (frequency_nn _)

theorem lost_zero {i : ℕ} (off : ¬ 0 < capAt i) : lostStep i = 0 := by
  change lostAt i * frequency (capAt i) = 0
  rw [frequency,max_eq_left (le_of_not_gt off),min_eq_right zero_le_one,mul_zero]

theorem bankUnit_nn (live : ¬ Cleared C (rt) r.1) (i : ℕ) : 0 ≤ part i := by
  unfold bankUnit
  split
  · exact le_rfl
  by_cases on : 0 < capAt i
  · exact mul_nonneg
      (prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live on)).1
      (lost_nn (T:=T) hn C L hc ht r i)
  rw [lost_zero (T:=T) hn C L hc ht r on,mul_zero]

private theorem price_tail (live : ¬ Cleared C (rt) r.1) {k i : ℕ}
    (hi : k ≤ i) (on : 0 < capAt i) : sp (node i).val ≤ sp (node k).val := by
  induction hi with
  | refl => exact le_rfl
  | @step j _ ih =>
    have pos : 0 < capAt j := on.trans_le (min_le_left _ _)
    rw [paid_descent (T:=T) hn C L hc ht r live on]
    exact (prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live pos)).2.2.2.trans (ih pos)

theorem bank_tail (live : ¬ Cleared C (rt) r.1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {k : ℕ} (h : common k) : bank ≤ value (node k).val := by
  let p := if init (node k).val then ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) else sp (node k).val
  have nn : 0 ≤ p := by
    unfold p
    split
    · exact ((C.fullPrescription T).links (edges) hc ht).pos _
    rename_i off
    exact (prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live
      (hz.1.trans (last_cap (T:=T) hn C L hc ht r enable pick z live h off)))).1
  have total : suffixMass size (lostStep) k ≤ mass (node k).val := by
    refine le_trans ?_ (mul_one (mass (node k).val)).le
    refine suffix_le zero_le_one
      (fun i => show 0 ≤ mass (node i).val from shares_nn C (edges) hc ht (T:=T) (rt) r.1 r.2 _) ?_
    exact fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _)
      (stepLoss_nonneg hn C (edges) hc ht (W) (rt) r.1 r.2 i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total nn)
  rw [bankRow,ite_eq_right live,suffixMass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : k ≤ i
  · rw [ite_eq_left hi,bankUnit]
    split
    · exact mul_nonneg nn (lost_nn (T:=T) hn C L hc ht r i)
    by_cases on : 0 < capAt i
    · refine mul_le_mul_of_nonneg_right ?_ (lost_nn (T:=T) hn C L hc ht r i)
      split
      · exact paid_below (T:=T) hn C L hc ht r live on
      exact price_tail (T:=T) hn C L hc ht r live hi on
    rw [lost_zero (T:=T) hn C L hc ht r on,mul_zero,mul_zero]
  rw [ite_eq_right hi,mul_zero,bankUnit,ite_eq_left
    (shared_exposed (T:=T) hn C L hc ht r enable pick z hz h (lt_of_not_ge hi))]

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.bank_tail
