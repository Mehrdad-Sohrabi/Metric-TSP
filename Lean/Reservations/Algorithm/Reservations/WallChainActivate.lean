import Reservations.WallChainPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The threshold estimate on each non-erased direction is
strong enough to keep the full activation reserve. -/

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

variable (m a : Piece (n+1) → ℝ) (ok : HeadSite.Access.FinalCredit C L m en)
  (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok

local notation "activePay" => HeadSite.Access.activeReturn (T:=T) hn C L hc ht en m a

theorem adjusted_marked {A : (ofBands d hn).Node} (rm : A.val ∈ L.removals) :
    Qa A ≤ HeadSite.Access.routed (T:=T) hn C L hc ht (rt) en A.val - m A.val +
      m A.val * F (E A.val) := by
  have hi := adjusted_removed (T:=T) hn C L hc ht en rm
  obtain ⟨hm,hq,_,hr⟩ := ok _ rm
  by_cases root : (rt) ∈ A.val
  · rw [hr root,sub_zero,zero_mul,add_zero]
    exact hi
  have hf := F_nn (excess_nonneg x hx A.val ((sched).ne _ A.property))
  have hbound := HeadSite.Access.routed_floor hn C L hc ht (T:=T) (rt) en A.val root
  have hstep := mul_le_of_le_one_right (sub_nonneg.mpr hq) (F_le (E A.val))
  obtain ⟨v,hv⟩ := (sched).ne _ A.property
  by_cases hs : ∃ v, A.val = {v}
  · rw [adjusted_zero (T:=T) hn C L hc ht en A (.inr hs)]
    exact add_nonneg (sub_nonneg.mpr (hq.trans hbound)) (mul_nonneg hm hf)
  obtain ⟨B,hb,_⟩ := (sched).point_child hv (fun h => hs ⟨v,h⟩)
  refine le_trans (b:=support C L (rt) en A.val * F (E A.val) +
    HeadSite.Access.interior hn C L hc ht (T:=T) (rt) en A.val) ?_ ?_
  swap
  · rw [HeadSite.Access.routed,if_neg root]
    linarith only [hstep]
  have he : Qa A =
      ∑ q : HeadTripod.Rows C, if Cleared C (rt) q.1 then 0 else
        routedRow (T:=T) hn C L hc ht q en A := by
    rw [adjusted,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by by_cases h : Cleared C (rt) j <;> simp [h]
  rw [he,support_rows,sum_mul,
    HeadSite.Access.interior,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases hm : withoutPair L (rt) en (source C q)
  · simp only [hm,not_true_eq_false,and_false,ite_false,zero_mul,zero_add,and_true]
    by_cases hd : destination C q = A.val
    · have h : preserve C L q en := ⟨hm,by rwa [hd]⟩
      rw [routedRow,if_pos h]
      exact enters_spent hn C L hc ht (T:=T) (rt) rm ⟨B,hb⟩ q
    rw [if_neg hd]
    split
    · exact le_rfl
    rename_i live
    refine (routed_row_le (T:=T) hn C L hc ht q en A).trans ?_
    have h := (augmented_row_cap (T:=T) hn C L hc ht q A live ⟨B,hb⟩).trans
      (start_bound hn C L hc ht (T:=T) (W) prefers rm q.1 q.2)
    rw [if_neg (show sideOf (adjOf C q.1) q.2 ≠ A.val from hd),zero_mul] at h
    exact h
  simp only [hm,not_false_eq_true,and_false,ite_false,add_zero,and_true]
  split
  · split
    · exact mul_nonneg (volume_nn hx _) hf
    rw [zero_mul]
  rename_i live
  refine (routed_row_le (T:=T) hn C L hc ht q en A).trans ?_
  have h := (augmented_row_cap (T:=T) hn C L hc ht q A live ⟨B,hb⟩).trans
    (start_bound hn C L hc ht (T:=T) (W) prefers rm q.1 q.2)
  exact h


include ha

theorem marked_skip {U : Piece (n+1)} (hU : U ∈ members c) :
    (gamma:ℝ)*rho*(gap U * onGrid d hn (Qa) U) ≤ (gamma:ℝ)*rho*(gap U * capQ L (rt) U) +
      if U ∈ L.removals then activePay U else 0 := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have he := Grid.excess_nn hx hU
  have hg : 0 ≤ (gamma:ℝ)*rho := mul_nonneg gamma_nn (by norm_num [rho])
  have base : 0 ≤ (gamma:ℝ)*rho*(gap U * capQ L (rt) U) +
      if U ∈ L.removals then activePay U else 0 :=
    add_nonneg (mul_nonneg hg (mul_nonneg hk (capQ_nn L (rt) (member_info hU).1)))
      (by
        split
        · exact activeReturn_nn hn C L hc ht en m a ok ha hU (by assumption)
        exact le_rfl)
  unfold onGrid
  split
  swap
  · rw [mul_zero,mul_zero]
    exact base
  rename_i hu
  let A : (sched).Node := ⟨U,hu⟩
  by_cases root : (rt) ∈ U
  · rw [adjusted_zero (T:=T) hn C L hc ht en A (.inl root),mul_zero,mul_zero]
    exact base
  have hcut : Qa A ≤ (2+E U)*F (E U) :=
    (adjusted_le (T:=T) hn C L hc ht en A).trans (cut_cap (T:=T) hn C L hc ht A root)
  by_cases rm : U ∈ L.removals
  · have hi := adjusted_marked (T:=T) hn C L hc ht en m ok (A:=A) rm
    rw [capQ,if_pos (.inr rm),mul_zero,mul_zero,zero_add,if_pos rm]
    obtain ⟨hq,h2⟩ := mark_bounds hn C L hc ht (T:=T) en m ok rm
    exact skip_reserve hk he (ok U rm).1 hq h2 (ha U rm).2 hcut hi
  rw [capQ,if_neg (not_or.mpr ⟨root,rm⟩),if_neg rm,add_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut hk) hg

theorem marked_skipped :
    (gamma:ℝ)*rho*(∑ A : (sched).Node, gap A.val * Qa A) ≤
    (∑ U ∈ members c, (gamma:ℝ)*rho*(gap U * capQ L (rt) U)) +
    (∑ U ∈ members c ∩ L.removals, activePay U) := by
  have hz : ∀ B : (sched).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Qa B = 0 := by
    intro B h
    exact adjusted_zero (T:=T) hn C L hc ht en B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ (rt)) id h)
  rw [sum_grid hn hc _ _ hz,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun U hU => marked_skip (T:=T) hn C L hc ht en m a ok ha hU


end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.marked_skipped
