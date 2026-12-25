import Reservations.CloudGatedRecovery
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Allocate the extra refunds and combine them with the fixed purse at any special wall whose exposed rows are all active. -/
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

variable (P : d.Region)
local notation "part" => bankUnit (T:=T) hn C L hc ht r enable pick
local notation "bank" => bankRow (T:=T) hn C L hc ht r enable pick
local notation "region" => regionNode hn

local notation "cash" => instant (T:=T) hn C L hc ht r enable pick z
local notation "refund" => instantRow (T:=T) hn C L hc ht r enable pick z

def creditNow :=
  if Cleared C (rt) r.1 then 0 else
    ∑ i ∈ range size, if node i = region P then cash i else 0

local notation "paid" => creditNow (T:=T) hn C L hc ht r enable pick z

def fundNow := ∑ q : HeadTripod.Rows C, creditNow (T:=T) hn C L hc ht q enable pick z P

local notation "pool" => fundNow (T:=T) hn C L hc ht enable pick z

theorem creditNow_nn (hz : 0 ≤ z) : 0 ≤ paid P := by
  unfold creditNow
  split
  · exact le_rfl
  rename_i live
  exact sum_nonneg fun i _ =>
    ite_nonneg (instant_nn (T:=T) hn C L hc ht r enable pick z live hz i) le_rfl

theorem fundNow_nn (hz : 0 ≤ z) : 0 ≤ pool P :=
  sum_nonneg fun q _ => creditNow_nn (T:=T) hn C L hc ht q enable pick z P hz

private theorem creditNow_sum (hz : 0 ≤ z) : (∑ Q, paid Q) ≤ refund := by
  unfold creditNow instantRow
  by_cases clear : Cleared C (rt) r.1
  · simp only [ite_eq_left clear,sum_const_zero,le_refl]
  simp only [ite_eq_right clear]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases found : ∃ Q : d.Region, node i = region Q
  · obtain ⟨Q,hQ⟩ := found
    rw [sum_eq_single Q,ite_eq_left hQ]
    · intro R _ neq
      exact ite_eq_right (fun eq => neq (Bands.Region.P_injective
        (congrArg Subtype.val (eq.symm.trans hQ))))
    exact fun no => False.elim (no (mem_univ _))
  have zero : ∀ Q : d.Region, node i ≠ region Q := fun Q eq => found ⟨Q,eq⟩
  simp only [ite_eq_right (zero _),sum_const_zero]
  exact instant_nn (T:=T) hn C L hc ht r enable pick z clear hz i

theorem fundNow_sum (hz : 0 ≤ z) :
    (∑ Q, pool Q) ≤ instantAll (T:=T) hn C L hc ht enable pick z := by
  unfold fundNow instantAll
  rw [sum_comm]
  exact sum_le_sum fun q _ => creditNow_sum (T:=T) hn C L hc ht q enable pick z hz

variable (en : Piece (n+1) → Prop)
local notation "D" => actual hn C L hc ht (T:=T) en P
local notation "J" => site_rowShare hn C L hc ht (T:=T) (rt) P
local notation "κ" => site_rowTake hn C L hc ht (T:=T) (rt) P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "liveRows" => HeadTripod.remaining L P

theorem creditNow_lower (hz : 0 ≤ z) (on : seen P.P) (held : K P.P)
    (cut : ∀ i, ¬ Cleared C (rt) r.1 → node i = region P → z < capAt i) :
    sp P.P * (J r P.P - κ r) ≤ F * paid P := by
  unfold site_rowShare site_rowTake site_visitRow creditNow destination
  by_cases clear : Cleared C (rt) r.1
  · simp [clear]
  simp only [ite_eq_right clear]
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : node i = region P
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,← sub_mul]
    have eq : (node i).val = P.P := congrArg Subtype.val hi
    have cap := cut i clear hi
    have yes : seen (node i).val ∧ K (node i).val ∧ z < capAt i := by
      exact ⟨by rwa [eq],by rwa [eq],cap⟩
    have lower := reach_le (hx:=hx) hn C (W) (rt) r.1 r.2 clear (le_refl i)
    rw [eq] at lower
    rw [instant,ite_eq_left yes,mul_comm (Child.distribution _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lower
      (step_coefficients (T:=T) hn C L hc ht r clear (hz.trans_lt cap)).1)
    unfold stepLoss
    rw [eq,mul_assoc]
    exact le_rfl
  rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,sub_zero,mul_zero,mul_zero]

theorem creditNow_covers (hr : (rt) ∉ P.P) (hz : 0 ≤ z) (on : seen P.P)
    (held : K P.P) (cut : ∀ i, ¬ Cleared C (rt) r.1 → node i = region P → z < capAt i) :
    sp P.P * (F * ((∑ v ∈ (D).rem, (D).share r v) - (D).kept r)) ≤ F * paid P := by
  have sharesEq : (∑ v ∈ (D).rem, (D).share r v) =
      (∑ v ∈ liveRows, J r (P.kid v) / F) := by
    unfold actual
    split <;> rfl
  have take : (D).kept r = κ r / F := by
    unfold actual
    split <;> rfl
  rw [sharesEq,take,← sum_div,rem_sum L P (J r),← sub_div]
  by_cases hf : F = 0
  · rw [hf,zero_mul,mul_zero,zero_mul]
  rw [mul_div_cancel₀ _ hf]
  refine le_trans ?_ (creditNow_lower (T:=T) hn C L hc ht r enable pick z P hz on held cut)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (share_whole hn C L hc ht (T:=T) (rt) P r) le_rfl) (base_nn hc (rt) P hr)


theorem refund_covers (hr : (rt) ∉ P.P) (hz : 0 ≤ z)
    (held : K P.P)
    (cut : ∀ q : HeadTripod.Rows C,
      exposed (T:=T) hn C L hc ht q enable pick P.P →
      ∀ i, ¬ Cleared C (rt) q.1 → cellOf hn C (W) q.1 q.2 i = region P →
        z < cutoffOf hn C (W) (rt) q.1 q.2 i) :
    sp P.P * (F * (D).loss) ≤ purse (T:=T) hn C L hc ht enable pick P + F * pool P := by
  unfold purse fundNow HeadTripod.Cell.loss
  conv_rhs => rw [mul_sum,← sum_add_distrib]
  have nn := HeadPole.F_nn (HeadPole.parent_excess_nn P hx)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (D).live)
    (fun q _ _ => add_nonneg (deposit_nn (T:=T) hn C L hc ht q enable pick P)
      (mul_nonneg nn (creditNow_nn (T:=T) hn C L hc ht q enable pick z P hz))))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun q _ => ?_
  by_cases on : exposed (T:=T) hn C L hc ht q enable pick P.P
  · exact (creditNow_covers (T:=T) hn C L hc ht q enable pick z P en hr hz on held
      (cut q on)).trans (le_add_of_nonneg_left (deposit_nn (T:=T) hn C L hc ht q enable pick P))
  exact (deposit_covers (T:=T) hn C L hc ht q enable pick P en hr on).trans
    (le_add_of_nonneg_right (mul_nonneg nn (creditNow_nn (T:=T) hn C L hc ht q enable pick z P hz)))

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.refund_covers

