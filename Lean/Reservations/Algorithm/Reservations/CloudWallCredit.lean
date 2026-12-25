import Reservations.CloudWallUnspent
import Reservations.MixedHeadMiddle
import Reservations.MixedHeadLedger
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The selected split cancels exactly when the strongest mixed row is used. -/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open HeadPole (unused headCoeff)
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)
  {U V : Piece (n+1)} {z : ℝ}

local notation "S" => Bands.rootFree P.P
local notation "E" => Grid.excess x P.P
local notation "M" => bestSplit L

/-- The exact head adjustment, before bounding by the mixed surcharge. -/
def selectedChange := priceChange L M P + headCoeff * candidateD L P

/-- This additional regional award uses the tariff rebate once, at P. -/
def regionalAdd (g : ℝ) :=
  P.price*(selectedChange L P + (Column.cStar:ℝ)*(g-L.mixedTargets P)) - unspent L M P

theorem regional_identity (h : eligibleRegion P) (hs : P.P ∉ L.removals)
    (hy : (Column.y:ℝ) < E) (hu : E < 0.4) (g : ℝ) :
    P.price * (L.splitDemand M P - L.splitBill M P) + regionalAdd L P g =
      P.price * ((Column.cStar:ℝ)*(Stage.demandAt L.regionList .combined S + g -
        (mixedBill E + L.mixedTargets P + L.childToll true P))) := by
  unfold regionalAdd unspent selectedChange priceChange
  rw [mixedRoom,ite_eq_right hs,remaining_middle hy hu]
  have eq := L.scheduled_demand P h
  rw [← outside_eq]
  unfold splitDemand HeadPole.headCoeff
  linarith only [congrArg (P.price * ·) eq]

theorem regional_row (mixed : Exterior.MixedChart.Endpoints)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : eligibleRegion P) (hs : P.P ∉ L.removals)
    (hy : (Column.y:ℝ) < E) (hu : E < 0.4)
    (hp : 0 < ν.probEvent (InducesTreeOn S)) {g : ℝ}
    (price : Stage.demandAt L.regionList .combined S + g ≤
      (Column.r0:ℝ)*(3/4*cr .mixed*Stage.scoreAt L.regionList hx ν .combined S hp) +
      mixedBill E + L.mixedTargets P + L.childToll true P) :
    L.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν P.P
      (L.mixedAward M P + regionalAdd L P g/(Column.extCost:ℝ)) := by
  obtain ⟨he,hP,hE,hi⟩ := scheduled_P P h
  have el := L.scheduled_eligible P h
  have small : Exterior.Trees.excess x S ≤ 0.4 := hE.symm.trans_le hu.le
  have ok : Stage.combined.allowed (Exterior.Trees.excess x S) := small
  have t := Stage.dense_of_bin L.regionList hx ν hν el.1 hP hi hp
    (Stage.mixed_testBin_of_endpoints L.regionList hx ν mixed hν el.1 hP small hp)
  have test := Stage.dense_suffices L.regionList hx ν hν el.1 hP hp hi ok t
  have ext : 0 < (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have hc : 0 ≤ (Column.cStar:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cStar)
  have cost : P.price * (L.splitDemand M P - L.splitBill M P) + regionalAdd L P g ≤
      P.price * ((Column.extCost:ℝ)*Stage.scoreAt L.regionList hx ν .combined S hp) := by
    rw [regional_identity L P h hs hy hu]
    refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
    have h0 := Stage.score_nn L.regionList hx ν hν el hP hp hi ok
    linarith only [mul_le_mul_of_nonneg_left price hc,mul_le_mul_of_nonneg_right common_rate.2.2 h0]
  have row : L.regionList.Row hx lam_nn δ ν (Stage.castShore S)
      (L.mixedAward M P + regionalAdd L P g/(Column.extCost:ℝ)) := by
    refine .inr ⟨S,rfl,hP,hi,hp,_,_,_,Stage.threshold_valid L.regionList hx .combined _ el.1,test,?_⟩
    refine le_trans ?_ (Stage.charge_form L.regionList hx ν hν el.1 hP hp el.2.1 .combined).le
    rw [he,L.region_price,mixedAward,ite_eq_left h,← mul_div_assoc,← add_div,
      div_le_iff₀ ext]
    exact cost.trans_eq (by ring)
  rw [he] at row
  have changeLam (a : ℝ) (ha : 0 ≤ a) (eq : Λ = a) :
      L.regionList.Row hx ha δ ν P.P (L.mixedAward M P + regionalAdd L P g/(Column.extCost:ℝ)) := by
    subst a
    exact row
  rw [← parameters.2.2.1]
  exact changeLam _ lambdaExt_nonneg parameters.1

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.regional_row
