import Reservations.CloudWallRow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Integrate only exposed steps. Their set is independent of the integration variable. -/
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

variable (en stop : Piece (n+1) → Prop)
local notation "gain" => rowGain hn C L hc ht (T:=T) (rt) en stop (rule) z r
local notation "used" => spent hn C L hc ht (T:=T) (rt) r
local notation "part" => bankUnit (T:=T) hn C L hc ht r enable pick
local notation "bank" => bankRow (T:=T) hn C L hc ht r enable pick
local notation "cost" => chainStep (T:=T) hn C L hc ht r
local notation "slack" => surcharge (T:=T) hn C L hc ht r

local notation "ixs" => exposedSteps (T:=T) hn C L hc ht r enable pick

local notation "pathCost" => trail (T:=T) hn C L hc ht r enable pick en

private theorem step_average {v s : ℝ} (active : 0 < v → 0 ≤ s) :
    (∫ t in (0:ℝ)..1, s * binary t v) ≤ s * frequency v := by
  rw [intervalIntegral.integral_const_mul]
  have cap : (∫ t in (0:ℝ)..1, binary t v) ≤ frequency v := step_integral_le _
  by_cases pos : 0 < v
  · exact mul_le_mul_of_nonneg_left cap (active pos)
  have zero : frequency v = 0 := by rw [frequency,max_eq_left (le_of_not_gt pos),min_eq_right zero_le_one]
  have nn : 0 ≤ ∫ t in (0:ℝ)..1, binary t v :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun t => ite_nonneg zero_le_one le_rfl
  rw [le_antisymm (cap.trans_eq zero) nn,zero]

theorem trail_average :
    IntervalIntegrable (fun t => pathCost (binary t)) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, pathCost (binary t)) ≤ pathCost frequency := by
  unfold trail
  by_cases no : Cleared C (rt) r.1 ∨ preserve C L r en
  · simp only [ite_eq_left no]
    exact ⟨intervalIntegrable_const,by simp⟩
  simp only [ite_eq_right no]
  have clear := (not_or.mp no).1
  have hi := step_integrable (T:=T) hn C L hc ht r
  constructor
  · have h := IntervalIntegrable.sum (ixs) fun i _ => hi i
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun i _ => hi i]
  refine sum_le_sum fun i _ => ?_
  unfold chainStep binary
  rw [intervalIntegral.integral_add
    ((stepFn_integrable (capAt i)).const_mul (sp (node i).val * lostAt i))
    ((stepFn_integrable (capAt (i+1))).const_mul
      ((sp (node i).val - localP (node i).val) * M r.1 r.2 (node (i+1)).val))]
  exact add_le_add (step_average (v:=capAt i) (s:=sp (node i).val * lostAt i) fun pos =>
    (step_coefficients (T:=T) hn C L hc ht r clear pos).1)
    (step_average (v:=capAt (i+1))
      (s:=(sp (node i).val - localP (node i).val) * M r.1 r.2 (node (i+1)).val)
      fun pos => (step_coefficients (T:=T) hn C L hc ht r clear
      (i:=i) (pos.trans_le (min_le_left _ _))).2)

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.trail_average
