import Reservations.WallMiddleLive
import Reservations.WallLowRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The returning mass at a positive middle cell pays all absent
directions. Use the lesser shares of the live matrix for the rest. -/
noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "J" => site_rowShare 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "F" => Child.distribution E
variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P
local notation "𝔸" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P

local notation "β" => incomingOuter (𝔇) P.P
local notation "M" => liveCell hc hx C ht en P K
local notation "Fees" => HeadTripod.poleFee P

theorem missing_second_paid (hr : 𝕣 ∉ P.P) : absentSecond hc hx C ht en P K ≤ β := by
  obtain ⟨R,hR⟩ := parent_region P hc hr
  have bound := transit_le hc hx C ht en P K hR univ
  rw [univ_inter] at bound
  rw [incomingOuter_eq hR]
  refine le_trans ?_ bound
  rw [absentSecond,transit,missingRows,sum_filter,sum_filter]
  refine sum_le_sum fun i hi => ?_
  have base := ((D).row i hi).trans (mass_le hc hx C ht en P i)
  have due := (sub_le_self _ ((D).keep_nn i hi)).trans base
  simp only [subset_univ,true_and]
  by_cases on : i ∈ 𝔸
  · simp [on]
  by_cases positive : 0 < J i P.P / F
  · simpa [positive,on] using due
  simp [positive,on]
  exact sub_nonpos.mp (due.trans (le_of_not_gt positive))

local notation "orig" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "due" => regionBalance hc hx C ht en m a P
local notation "paid" => fundedAt hc hx C ht en m a P
local notation "bill" => gross_openBill hc hx C ht en m a P
local notation "listing" => gross_selectedList hc hx C ht en (enlarged C 𝕃 en m) (mixedRate C 𝕃 en m a)

private theorem region_pay (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < due)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) :
    due + paid ≤ P.price * (headCoeff * ((D).loss - (D).extraDebit Fees -
        HeadTripod.Cell.allowance E + (D).targetCost - β)) := by
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  have uncapped := middle_uncapped hc hx C ht en m a P hp pos lo hi
  have owing := sub_pos.mp (pos.trans_le (regionBalance_le hc hx C ht en m a P))
  have positive : 0 < jointOpenBill hc hx C ht en m a P := pos_of_mul_pos_right
    ((fundedAt_nonneg hc hx C ht en m a P).trans_lt owing) ((𝔇).positive P.level).le
  obtain ⟨off,res⟩ := open_data hc hx C ht en m a P positive
  have b := gross_residual_le hc hx C ht en (enlarged C 𝕃 en m) (mixedRate C 𝕃 en m a) (listing) P
  rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hm h.1),add_zero,
    gross_freeDebt,ite_eq_right (not_or_intro hr hm)] at b
  have full : F = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [Column.y] at lo
    linarith only [lo]
  have raw : bill ≤ headCoeff * ((D).loss - (D).extraDebit Fees -
      HeadTripod.Cell.allowance E + (D).targetCost) := by
    have active := (lt_max_iff.mp (res.trans_le b)).resolve_left (lt_irrefl _)
    rw [gross_parentGap,max_eq_right active.le,siteDelta,site_loss_eq,
        full,one_mul,parent_middle lo hi] at b
    rw [gross_openBill,ite_eq_right off,actual,ite_eq_right hm,HeadTripod.Cell.allowance]
    have size := site_extra 𝕟 C 𝕃 hc ht (T:=K₀) P
    rw [full,one_mul,one_mul] at size
    linarith only [b,size,middle_targets 𝕟 C 𝕃 hc ht (T:=K₀) P,best_middle 𝕃 P hr hm lo hi]
  have transfer := merge_return hc (𝔇) (childReturn_nn 𝕃) (childReturn_root 𝕃) P
  rw [childReturn_high (𝕃) hm lo (hi.le.trans (by norm_num)),ite_eq_left uncapped] at transfer
  unfold regionBalance
  linarith only [transfer,mul_le_mul_of_nonneg_left raw (show 0 ≤ P.price from ((𝔇).positive P.level).le)]

theorem middle_live_pay (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < due)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) :
    due + paid ≤ P.price * (headCoeff * ((M).loss - (M).extraDebit Fees -
        HeadTripod.Cell.allowance E + (M).targetCost)) := by
  refine (region_pay hc hx C ht en m a P hp pos lo hi).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ head_nn) ((𝔇).positive P.level).le)
  change _ ≤ (M).loss - (D).extraDebit Fees - HeadTripod.Cell.allowance E + (D).targetCost
  linarith only [split_second hc hx C ht en P K,missing_second_paid hc hx C ht en P K hp.1.1.1]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.middle_live_pay
