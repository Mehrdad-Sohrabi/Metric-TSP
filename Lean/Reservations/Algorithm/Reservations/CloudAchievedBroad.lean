import Reservations.CloudWallBroad
import Reservations.CloudWallSavings
import Reservations.CloudAchievedGross
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The joint listing is evaluated on one specified law. -/
noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5000000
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
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓)
local notation "Gross" => gross_openBill hc hx C ht en m a

local notation "Base" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy
local notation "Bonus" => fun P => thresholdBonus hc hx C ht en m a P Base
local notation "debt" => regionBalance hc hx C ht en m a
local notation "credit" => fundedAt hc hx C ht en m a
local notation "claimAt" => fun P => δ P - (Gross P - (Bonus) P)
local notation "E" => Grid.excess x
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "𝕦" => Laminar.HeadSite.Access.width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣
local notation "covered" => thresholdBonus_earns hc hx C ht en m a

local notation "wanted" => middleDue hc hx C ht en m a
local notation "request" => Bid hc hx C ht en m a
local notation "middle" => MiddleBid hc hx C ht en m a
local notation "dataAt" => ProposalData hc hx C ht
local notation "oldLow" => fun P => P ∈ Listing.regions (Old) ∨ 0 < (Bonus) P
local notation "rowData" => Bands.Region (𝔇) → Finset (HeadTripod.Rows C)

variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)} (H : BroadListing hc hx C ht en m a B rows)
    (μ : TreeDist n (internal x))
local notation "reward" => middleScore hc hx C ht en m a B μ
local notation "paid" => middleTotal hc hx C ht en m a B μ
local notation "remain" => fun P => Gross P - (Bonus) P + leakCap hx m a P - reward P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (choices : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals,
      Small.Survivor.Choice (Grid.excess x U) (a U))

private theorem broad_measured_away (P) (off : ¬ (oldLow) P) : δ P ≤ Gross P - (Bonus) P + leakCap hx m a P := by
  have prev : P ∉ (Old).regions := fun h => off (.inl h)
  have hb : (Bonus) P ≤ 0 := le_of_not_gt fun h => off (.inr h)
  rw [gross_openBill,ite_eq_right prev,gross_residual,ite_eq_right prev]
  linarith only [hb,leakCap_nn hx m a P]

include H ok ha choices

theorem broad_measured_joint_balance (hμ : IsMaxEntropyLimit μ)
    (measured : (∑ P ∈ B.regions, P.price * score hx μ B.regions B.first B.second B.inner P) ≤
      3 * (3/2-uniform+(precision:ℝ))) :
    grossBalance hc hx C ht en (𝕀) (𝕓) uniform ≤
      (∑ P : (𝔇).Region, P.price * ((remain) P)) := by
  refine measured_local_balance hc hx C ht en (𝕀) (𝕓)
    (broad_valid hc hx C ht en m a H) μ (remain) measured ?_ ?_
  · intro P hP
    change δ P ≤ (K:ℝ) * headCoeff * score hx μ B.regions B.first B.second B.inner P +
      (Gross P - (Bonus) P + leakCap hx m a P - reward P)
    by_cases mid : wanted P
    · rw [middleScore,ite_eq_left mid,add_comm _ (_ - _),sub_add_cancel]
      exact broad_measured_away hc hx C ht en m a P (middle_disjoint hc hx C ht en m a P mid)
    by_cases low : (oldLow) P
    case neg =>
      rw [middleScore,ite_eq_right mid,sub_zero]
      refine le_add_of_nonneg_of_le ?_ (broad_measured_away hc hx C ht en m a P low)
      exact mul_nonneg (mul_nonneg (by norm_num [K]) head_nn) (B.score_nn hx μ P)
    have leak := broad_leak hc hx C ht en m a H P hP
    have earned := bid_price hc hx C ht en m a P ok ha choices B (H.lowBid P low) leak μ hμ
    change δ P - (Gross P - (Bonus) P) ≤
      (K:ℝ)*headCoeff * score hx μ B.regions B.first B.second B.inner P + leakCap hx m a P at earned
    rw [middleScore,ite_eq_right mid,sub_zero]
    linarith only [earned]
  intro P hP
  have off := not_or.mp (mt (H.active P) hP)
  change δ P ≤ Gross P - (Bonus) P + leakCap hx m a P - reward P
  rw [middleScore,ite_eq_right off.2,sub_zero]
  exact broad_measured_away hc hx C ht en m a P off.1

theorem broad_measured_joint_saving (hμ : IsMaxEntropyLimit μ)
    (measured : (∑ P ∈ B.regions, P.price * score hx μ B.regions B.first B.second B.inner P) ≤
      3 * (3/2-uniform+(precision:ℝ))) :
    (∑ P : (𝔇).Region, P.price * (Bonus) P) + paid ≤
      gross_openTotal hc hx C ht en m a + siteAdjustments hx C en m a -
        changeTotal hc hx C en m a - grossBalance hc hx C ht en (𝕀) (𝕓) uniform + (poleCost:ℝ)*precision := by
  have prices := broad_measured_joint_balance hc hx C ht en m a H μ ok ha choices hμ measured
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at prices
  rw [gross_openTotal,middleTotal]
  linarith only [prices,cap_sites hc hx C en m a]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_measured_joint_balance
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_measured_joint_saving
