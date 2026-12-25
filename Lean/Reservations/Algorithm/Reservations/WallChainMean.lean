import Reservations.WallChainLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Average the discounted path by the two consecutive prefix
cutoffs. Each direction can change its choice at most once
before being charged the independent switch allowance.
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


variable (en stop : Piece (n+1) → Prop)
local notation "gain" => rowGain hn C L hc ht (T:=T) (rt) en stop (rule) z r
local notation "used" => spent hn C L hc ht (T:=T) (rt) r

theorem chain_row_balance (hz : 0 < z) :
    (adjOf C r.1).parent.price * used - steps + rawP ≤ gain + chg := by
  by_cases clear : Cleared C (rt) r.1
  · have zero : terminalShare hn C (hx:=hx) hc ht (T:=T) (rt) (rule) z r = 0 := by
      unfold terminalShare shares massIn clearedPor clearAt
      simp [show (rt) ∈ (adjOf C r.1).U ∨ (rt) ∈ (adjOf C r.1).V from clear]
    rw [spent,if_pos clear,chainCharge,if_pos clear,terminalPremium,zero]
    simp only [mul_zero,zero_mul,ite_self,sub_zero,add_zero]
    have nn := cleared_gain hn C L hc ht (T:=T) (rt) en stop (rule) z r clear
    rw [zero,mul_zero] at nn
    exact add_nonneg nn (switchRow_nn hn C L hc ht (T:=T) (rt) z r.1 r.2)
  have path := discounted_path (T:=T) hn C L hc ht r enable pick z clear hz
  rw [initial_value (T:=T) C hc ht (hx:=hx) r z clear] at path
  have endVal := terminal_value (T:=T) hn C L hc ht r enable pick z
  have move := premium_shift (T:=T) hn C L hc ht enable pick z r
  rw [paid_price] at path endVal move
  rw [rowGain,HeadSite.Access.prefix_spent hn C L hc ht (T:=T) (rt) r,if_neg clear,paid_price]
  linarith only [path,endVal,move,recover_nn hn C L hc ht (T:=T) en stop r]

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

local notation "cost" => chainStep (T:=T) hn C L hc ht r
local notation "total" => chainCharge (T:=T) hn C L hc ht r

theorem step_integrable (i : ℕ) :
    IntervalIntegrable (fun t => cost (binary t) i) MeasureTheory.volume 0 1 :=
  ((stepFn_integrable (capAt i)).const_mul (sp (node i).val * lostAt i)).add
    ((stepFn_integrable (capAt (i+1))).const_mul
      ((sp (node i).val - localP (node i).val) * M r.1 r.2 (node (i+1)).val))

theorem chain_average :
    IntervalIntegrable (fun t => total (binary t)) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, total (binary t)) ≤ total frequency := by
  unfold chainCharge
  by_cases clear : Cleared C (rt) r.1
  · simp only [if_pos clear]
    exact ⟨intervalIntegrable_const,by simp⟩
  simp only [if_neg clear]
  have hi := step_integrable (T:=T) hn C L hc ht r
  constructor
  · have h := IntervalIntegrable.sum (range size) fun i _ => hi i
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

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.chain_row_balance
#print axioms Reservations.Laminar.ChainWalls.chain_average
