import Reservations.CloudWallRegion
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! At a retained threshold, the previously exposed rows can refund the
entire step loss, up to the direction cutoff. The indices before the
first unmatched node are never eligible for this refund. -/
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


def instant (i : ℕ) :=
  if seen (node i).val ∧ K (node i).val ∧ z < capAt i
  then sp (node i).val * lostAt i else 0

local notation "cash" => instant (T:=T) hn C L hc ht r enable pick z

def instantRow :=
  if Cleared C (rt) r.1 then 0 else ∑ i ∈ range size, cash i

local notation "refund" => instantRow (T:=T) hn C L hc ht r enable pick z

theorem instant_nn (live : ¬ Cleared C (rt) r.1) (hz : 0 ≤ z) (i : ℕ) : 0 ≤ cash i := by
  unfold instant
  split
  · rename_i yes
    exact (step_coefficients (T:=T) hn C L hc ht r live (hz.trans_lt yes.2.2)).1
  exact le_rfl

private theorem ineligible {k : ℕ} (h : common k) {i : ℕ} (hi : i < k) : cash i = 0 :=
  ite_eq_right (fun p => (h i hi).2 p.2.1)

private theorem arrival_tail (live : ¬ Cleared C (rt) r.1) {k i : ℕ}
    (hi : k ≤ i) (on : 0 < capAt i) : sp (node i).val ≤ sp (node k).val := by
  induction hi with
  | refl => exact le_rfl
  | @step j _ ih =>
    have pos : 0 < capAt j := on.trans_le (min_le_left _ _)
    rw [paid_descent (T:=T) hn C L hc ht r live on]
    exact (prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live pos)).2.2.2.trans (ih pos)


theorem recovered_tail (live : ¬ Cleared C (rt) r.1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {k : ℕ} (h : common k) : bank + refund ≤ value (node k).val := by
  let p := if init (node k).val then ((C.fullPrescription T).links (edges) hc ht).s (castPd r.1) else sp (node k).val
  have nn : 0 ≤ p := by
    unfold p
    split
    · exact ((C.fullPrescription T).links (edges) hc ht).pos _
    rename_i off
    exact (prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live
      (hz.1.trans (last_cap (T:=T) hn C L hc ht r enable pick z live h off)))).1

  have total : suffixMass size (lostAt) k ≤ mass (node k).val := by
    refine le_trans ?_ (mul_one (mass (node k).val)).le
    refine suffix_le zero_le_one
      (fun i => show 0 ≤ mass (node i).val from shares_nn C (edges) hc ht (T:=T) (rt) r.1 r.2 _) ?_
    intro i _
    rw [mul_one]
    exact le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total nn)
  rw [bankRow,instantRow,ite_eq_right live,ite_eq_right live,← sum_add_distrib,suffixMass,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : k ≤ i
  case neg =>
    rw [ite_eq_right hi,mul_zero,ineligible (T:=T) hn C L hc ht r enable pick z h
      (lt_of_not_ge hi),add_zero,bankUnit,ite_eq_left
      (shared_exposed (T:=T) hn C L hc ht r enable pick z hz h (lt_of_not_ge hi))]
  rw [ite_eq_left hi]
  have lostPos := stepLoss_nonneg (T:=T) hn C (edges) hc ht (W) (rt) r.1 r.2 i
  have rawPos := mul_nonneg nn lostPos
  have upper (on : 0 < capAt i) : sp (node i).val * lostAt i ≤ p * lostAt i := by
    refine mul_le_mul_of_nonneg_right ?_ lostPos
    unfold p
    split
    · exact paid_below (T:=T) hn C L hc ht r live on
    exact arrival_tail (T:=T) hn C L hc ht r live hi on
  unfold bankUnit instant
  by_cases yes : seen (node i).val
  · rw [ite_eq_left yes,zero_add]
    split
    · rename_i pay
      exact upper (hz.1.trans pay.2.2)
    exact rawPos
  rw [ite_eq_right yes,ite_eq_right (fun a => yes a.1),add_zero]
  by_cases on : 0 < capAt i
  · refine le_trans ?_ (upper on)
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right lostPos (min_le_left _ _))
      (prices_nn hc (shift_ok d) (paid_node (T:=T) hn C L hc ht r live on)).1
  rw [lost_zero (T:=T) hn C L hc ht r on,mul_zero]
  exact rawPos

theorem reclaimed_drop (live : ¬ Cleared C (rt) r.1) (keep : ¬ preserve C L r en)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) {k : ℕ} (bound : k ≤ size) (h : common k) :
    value (destination C r) - value (node k).val + refund ≤ pathCost (binary z) := by
  have first : destination C r = (node 0).val := rfl
  rw [first,← sum_range_sub' (fun i => value (node i).val),instantRow,ite_eq_right live,
    trail,ite_eq_right (not_or.mpr ⟨live,keep⟩),exposedSteps,sum_filter]
  have eq : ∑ i ∈ range k, (value (node i).val - value (node (i+1)).val) =
      ∑ i ∈ range size, if i < k then value (node i).val - value (node (i+1)).val else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [mem_range,mem_filter]
    exact ⟨fun hi => ⟨hi.trans_le bound,hi⟩,And.right⟩
  rw [eq,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i < k
  · rw [ite_eq_left hi,ineligible (T:=T) hn C L hc ht r enable pick z h hi,add_zero,
      ite_eq_left (shared_exposed (T:=T) hn C L hc ht r enable pick z hz h hi)]
    exact discounted_step (T:=T) hn C L hc ht r enable pick z live hz.1 i
      (fun j hj => (h j (hj.trans_lt hi)).2)
  rw [ite_eq_right hi,zero_add,instant]
  split
  · rename_i pay
    rw [ite_eq_left pay.1,chainStep,binary,ite_eq_left pay.2.2,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg
      (step_coefficients (T:=T) hn C L hc ht r live (hz.1.trans pay.2.2)).2
      (ite_nonneg zero_le_one le_rfl))
  exact ite_nonneg (charged_step_nn (T:=T) hn C L hc ht r live hz.1.le i) le_rfl

theorem recovered_balance (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    bank + refund + pathCost frequency + rawP ≤
      gain + chg + (if preserve C L r en then 0 else slack) + pathCost (binary z) := by
  by_cases clear : Cleared C (rt) r.1
  · have old := cleared_gain hn C L hc ht (T:=T) (rt) en stop (rule) z r clear
    have no : Cleared C (rt) r.1 ∨ preserve C L r en := .inl clear
    simp only [bankRow,instantRow,ite_eq_left clear,trail,ite_eq_left no,zero_add,add_zero]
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
    have tail := recovered_tail (T:=T) hn C L hc ht r enable pick z clear hz h
    simp only [trail,ite_eq_left no,ite_eq_left saved,add_zero]
    linarith only [cap,tail,high,endVal]
  have path := reclaimed_drop (T:=T) hn C L hc ht r enable pick z en clear saved hz bound h
  have upper := exposed_cap (T:=T) hn C L hc ht r enable pick en clear saved
  rw [initial_value (T:=T) C hc ht (hx:=hx) r z clear,paid_price] at path
  rw [paid_price] at endVal
  rw [ite_eq_right saved,rowGain,HeadSite.Access.prefix_spent hn C L hc ht (T:=T) (rt) r,
    ite_eq_right clear,paid_price]
  linarith only [path,upper,cap,endVal,recover_nn hn C L hc ht (T:=T) en stop r]

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.recovered_balance

