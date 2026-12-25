import Reservations.CloudWallTail
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Decompose a direction into an exposed prefix and a reserve. The prefix alone pays for the drop before the two chains part. In an erased direction the whole reserve is available from the terminal value. -/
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

def exposedSteps := (range size).filter fun i => seen (node i).val

local notation "ixs" => exposedSteps (T:=T) hn C L hc ht r enable pick

def trail (f : ℝ → ℝ) :=
  if Cleared C (rt) r.1 ∨ preserve C L r en then 0 else ∑ i ∈ (ixs), cost f i

local notation "pathCost" => trail (T:=T) hn C L hc ht r enable pick en

theorem exposed_drop (live : ¬ Cleared C (rt) r.1) (keep : ¬ preserve C L r en)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) {k : ℕ} (bound : k ≤ size) (h : common k) :
    value (destination C r) - value (node k).val ≤ pathCost (binary z) := by
  have sub : range k ⊆ ixs := by
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le bound),
      shared_exposed (T:=T) hn C L hc ht r enable pick z hz h (mem_range.mp hi)⟩
  rw [trail,ite_eq_right (not_or.mpr ⟨live,keep⟩)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    charged_step_nn (T:=T) hn C L hc ht r live hz.1.le i))
  have first : destination C r = (node 0).val := rfl
  rw [first,← sum_range_sub' (fun i => value (node i).val)]
  refine sum_le_sum fun i hi => discounted_step (T:=T) hn C L hc ht r enable pick z
    live hz.1 i (fun j hj => (h j (hj.trans_lt (mem_range.mp hi))).2)

private theorem unit_bound (live : ¬ Cleared C (rt) r.1) (i : ℕ) :
    part i + (if seen (node i).val then cost frequency i else 0) ≤ cost frequency i := by
  by_cases yes : seen (node i).val
  · rw [bankUnit,ite_eq_left yes,ite_eq_left yes,zero_add]
  rw [bankUnit,ite_eq_right yes,ite_eq_right yes,add_zero,chainStep]
  have nn : 0 ≤ (sp (node i).val - localP (node i).val) * mass (node (i+1)).val *
      frequency (capAt (i+1)) := by
    by_cases active : 0 < capAt i
    · exact mul_nonneg (step_coefficients (T:=T) hn C L hc ht r live active).2 (frequency_nn _)
    have low : capAt (i+1) ≤ 0 :=
      (cap_decreases (T:=T) hn C L hc ht r (Nat.le_succ i)).trans (le_of_not_gt active)
    rw [frequency,max_eq_left low,min_eq_right zero_le_one,mul_zero]
  refine le_trans ?_ (le_add_of_nonneg_right nn)
  rw [mul_assoc]
  exact le_rfl

theorem exposed_cap (live : ¬ Cleared C (rt) r.1) (keep : ¬ preserve C L r en) :
    bank + pathCost frequency ≤ (adjOf C r.1).parent.price * used + slack := by
  rw [← row_charge_eq (T:=T) hn C L hc ht r,chainCharge,ite_eq_right live,
    bankRow,ite_eq_right live,trail,ite_eq_right (not_or.mpr ⟨live,keep⟩),exposedSteps,sum_filter,
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => unit_bound (T:=T) hn C L hc ht r enable pick live i

theorem bank_balance (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    bank + pathCost frequency + rawP ≤
      gain + chg + (if preserve C L r en then 0 else slack) + pathCost (binary z) := by
  by_cases clear : Cleared C (rt) r.1
  · have old := cleared_gain hn C L hc ht (T:=T) (rt) en stop (rule) z r clear
    have no : Cleared C (rt) r.1 ∨ preserve C L r en := .inl clear
    simp only [bankRow,ite_eq_left clear,trail,ite_eq_left no,zero_add,add_zero]
    have premium := terminal_net (T:=T) hn C L hc ht r enable pick z
    have nn := terminal_nonneg (T:=T) hn C L hc ht r enable pick z
    have toll : 0 ≤ (if preserve C L r en then 0 else slack) :=
      ite_nonneg le_rfl (surcharge_nn (T:=T) hn C L hc ht r)
    linarith only [old,premium,nn,toll,switchRow_nn hn C L hc ht (T:=T) (rt) z r.1 r.2]
  obtain ⟨k,bound,h,cap⟩ := common_end (T:=T) hn C L hc ht r enable pick z clear hz.1
  have endVal := terminal_net (T:=T) hn C L hc ht r enable pick z
  by_cases saved : preserve C L r en
  · have erased : eraseAt (T:=T) C L (rt) en stop (castPd r.1,r.2) :=
      (HeadSite.Access.erased_iff C L (T:=T) (rt) en stop r).mpr (.inl saved)
    have high := erased_gain hn C L hc ht (T:=T) (rt) en stop (rule) z r erased
    have no : Cleared C (rt) r.1 ∨ preserve C L r en := .inr saved
    have tail := bank_tail (T:=T) hn C L hc ht r enable pick z clear hz h
    simp only [trail,ite_eq_left no,ite_eq_left saved,add_zero]
    linarith only [cap,tail,high,endVal]
  have path := exposed_drop (T:=T) hn C L hc ht r enable pick z en clear saved hz bound h
  have upper := exposed_cap (T:=T) hn C L hc ht r enable pick en clear saved
  rw [initial_value (T:=T) C hc ht (hx:=hx) r z clear,paid_price] at path
  rw [paid_price] at endVal
  rw [ite_eq_right saved,rowGain,HeadSite.Access.prefix_spent hn C L hc ht (T:=T) (rt) r,
    ite_eq_right clear,paid_price]
  linarith only [path,upper,cap,endVal,recover_nn hn C L hc ht (T:=T) en stop r]

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.bank_balance
