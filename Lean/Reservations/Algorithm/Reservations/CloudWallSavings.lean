import Reservations.CloudWallListing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Spend the proposal-tour bound once. Every middle score used here is the actual score on the updated listing, measured under the same tree law as all the low scores. -/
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

def middleScore (B : Listing 𝔇) (μ : TreeDist n (internal x)) (P : (𝔇).Region) :=
  if wanted P then (K:ℝ)*headCoeff * score hx μ B.regions B.first B.second B.inner P else 0

def middleTotal (B : Listing 𝔇) (μ : TreeDist n (internal x)) :=
  ∑ P : (𝔇).Region, P.price * middleScore hc hx C ht en m a B μ P

variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)} (H : JointListing hc hx C ht en m a B rows)
    (μ : TreeDist n (internal x))
local notation "reward" => middleScore hc hx C ht en m a B μ
local notation "paid" => middleTotal hc hx C ht en m a B μ
local notation "remain" => fun P => Gross P - (Bonus) P + leakCap hx m a P - reward P

theorem middleTotal_nn : 0 ≤ paid := by
  refine sum_nonneg fun P _ => mul_nonneg ((𝔇).positive P.level).le ?_
  unfold middleScore
  exact ite_nonneg (mul_nonneg (mul_nonneg (by norm_num [K]) head_nn) (B.score_nn hx μ P)) le_rfl

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (choices : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals,
      Small.Survivor.Choice (Grid.excess x U) (a U))

private theorem away (P) (off : ¬ (oldLow) P) : δ P ≤ Gross P - (Bonus) P + leakCap hx m a P := by
  have prev : P ∉ (Old).regions := fun h => off (.inl h)
  have hb : (Bonus) P ≤ 0 := le_of_not_gt fun h => off (.inr h)
  rw [gross_openBill,ite_eq_right prev,gross_residual,ite_eq_right prev]
  linarith only [hb,leakCap_nn hx m a P]

include H ok ha choices

theorem joint_balance (hμ : IsMaxEntropyLimit μ) (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) ≤
      (∑ P : (𝔇).Region, P.price * ((remain) P)) - (poleCost:ℝ)*precision := by
  refine gross_local_balance hc hx C ht en (𝕀) (𝕓) hn2 unit
    (joint_valid hc hx C ht en m a H) μ (remain) ?_ ?_
  · intro P hP
    change δ P ≤ (K:ℝ) * headCoeff * score hx μ B.regions B.first B.second B.inner P +
      (Gross P - (Bonus) P + leakCap hx m a P - reward P)
    by_cases mid : wanted P
    · rw [middleScore,ite_eq_left mid,add_comm _ (_ - _),sub_add_cancel]
      exact away hc hx C ht en m a P (middle_disjoint hc hx C ht en m a P mid)
    have low := ((H.active P).mp hP).resolve_right mid
    have leak := joint_leak hc hx C ht en m a H P hP
    have earned := bid_price hc hx C ht en m a P ok ha choices B (H.lowBid P low) leak μ hμ
    change δ P - (Gross P - (Bonus) P) ≤
      (K:ℝ)*headCoeff * score hx μ B.regions B.first B.second B.inner P + leakCap hx m a P at earned
    rw [middleScore,ite_eq_right mid,sub_zero]
    linarith only [earned]
  intro P hP
  have off := not_or.mp (mt (H.active P).mpr hP)
  change δ P ≤ Gross P - (Bonus) P + leakCap hx m a P - reward P
  rw [middleScore,ite_eq_right off.2,sub_zero]
  exact away hc hx C ht en m a P off.1

theorem joint_saving (hμ : IsMaxEntropyLimit μ) (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    (∑ P : (𝔇).Region, P.price * (Bonus) P) + paid ≤
      gross_openTotal hc hx C ht en m a + siteAdjustments hx C en m a -
        changeTotal hc hx C en m a - grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) := by
  have prices := joint_balance hc hx C ht en m a H μ ok ha choices hμ hn2 unit
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at prices
  rw [gross_openTotal,middleTotal]
  linarith only [prices,cap_sites hc hx C en m a]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.joint_balance
#print axioms Reservations.Review.Initial.Access.LowWalls.joint_saving
