import Reservations.WallPremiumRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
When a cutoff can charge a chain step, its cell is proper and
nonsingleton. On successive chargeable steps the arrival equals
the preceding birth, even if the actual chain has already stopped.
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
local notation "initial" => sideNode hn (adjOf C (Prod.fst r)) (Prod.snd r)
local notation "size" => Finset.card (destination C r)
local notation "sched" => ofBands d hn


theorem cap_decreases : Antitone (capAt) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

variable (live : ¬ Cleared C (Fin.last n) r.1)
include live

theorem paid_node {i : ℕ} (active : 0 < capAt i) :
    (node i).val ∈ members c := by
  have away := reached_free hn C (W) (rt) r.1 r.2 live i
  have proper : (node i).val ≠ univ := fun eq => away (eq ▸ mem_univ _)
  have ns := positive_node (hx:=hx) hn C (W) (rt) r.1 r.2 live active
  obtain ⟨j,hj⟩ := ((mem_ofBands d hn).mp (node i).property).resolve_right
    (fun h => h.elim proper ns)
  exact ((shifted_cell hc d proper).mp hj).1

theorem paid_descent {i : ℕ} (active : 0 < capAt (i+1)) :
    sp (node (i+1)).val = localP (node i).val := by
  have hcut : 0 < capAt i := active.trans_le (min_le_left _ _)
  have ns := positive_node (hx:=hx) hn C (W) (rt) r.1 r.2 live hcut
  have next := positive_node (hx:=hx) hn C (W) (rt) r.1 r.2 live active
  obtain ⟨u,hu⟩ := (sched).ne _ (node i).property
  obtain ⟨B,hb,_⟩ := (sched).point_child hu (fun h => ns ⟨u,h⟩)
  have child : node (i+1) ∈ (sched).children (node i) := by
    unfold cellOf
    rw [Family.freeSeq_succ]
    exact Family.freeNext_child ⟨B,hb⟩
  have away := reached_free hn C (W) (rt) r.1 r.2 live i
  exact child_price hn hc child (fun eq => away (eq ▸ mem_univ _)) next

theorem paid_below {i : ℕ} (active : 0 < capAt i) :
    sp (node i).val ≤ ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) := by
  induction i with
  | zero => exact (initial_price hn C (edges) hc ht (T:=T) (W) r.1 r.2).ge
  | succ i ih =>
    have hcut : 0 < capAt i := active.trans_le (min_le_left _ _)
    rw [paid_descent (T:=T) hn C L hc ht r live active]
    exact (prices_nn hc (shift_ok d)
      (paid_node (T:=T) hn C L hc ht r live hcut)).2.2.2.trans (ih hcut)
omit live

def chainStep (f : ℝ → ℝ) (i : ℕ) :=
  sp (node i).val * lostAt i * f (capAt i) +
  (sp (node i).val - localP (node i).val) * M r.1 r.2 (node (i+1)).val * f (capAt (i+1))

def chainCharge (f : ℝ → ℝ) :=
  if Cleared C (rt) r.1 then 0 else
    ∑ i ∈ range size, chainStep (T:=T) hn C L hc ht r f i

def binary (z v : ℝ) : ℝ := if z < v then 1 else 0

def frequency (v : ℝ) : ℝ := min 1 (max 0 v)

include live in
theorem step_coefficients {i : ℕ} (active : 0 < capAt i) :
    0 ≤ sp (node i).val * lostAt i ∧
    0 ≤ (sp (node i).val - localP (node i).val) * M r.1 r.2 (node (i+1)).val := by
  have p := prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live active)
  exact ⟨mul_nonneg p.1 (stepLoss_nonneg hn C (edges) hc ht (W) (rt) r.1 r.2 i),
    mul_nonneg (sub_nonneg.mpr p.2.2.2) (shares_nn C (edges) hc ht (rt) r.1 r.2 _)⟩

include live in
theorem charged_step_nn {z : ℝ} (hz : 0 ≤ z) (i : ℕ) :
    0 ≤ chainStep (T:=T) hn C L hc ht r (binary z) i := by
  by_cases ht' : z < capAt i
  · obtain ⟨a,b⟩ := step_coefficients (T:=T) hn C L hc ht r live (hz.trans_lt ht')
    exact add_nonneg (mul_nonneg a (ite_nonneg zero_le_one le_rfl))
      (mul_nonneg b (ite_nonneg zero_le_one le_rfl))
  have low : ¬ z < capAt (i+1) :=
    fun high => ht' (high.trans_le (min_le_left _ _))
  rw [chainStep,binary,binary,if_neg ht',if_neg low,mul_zero,mul_zero,add_zero]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.paid_below
