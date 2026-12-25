import Reservations.WallMiddleScope
import Reservations.WallLowReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! After the best threshold rebate, any remaining low charge has a
permanently absent row with positive second loss. -/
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
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy
local notation "debt" => regionBalance hc hx C ht en m a P
local notation "credit" => fundedAt hc hx C ht en m a P
local notation "Bonus" => thresholdBonus hc hx C ht en m a P Base
local notation "Ever" => sometimesActive hc hx C ht en m a P Base
local notation "Missing" => neverSecond hc hx C ht en m a P Base
local notation "F" => Child.distribution E
local notation "Bill" => jointOpenBill hc hx C ht en m a P

def settledRegion : Prop :=
  pricedRegion hc hx C ht en m a P ∧
  (E ≤ (Column.y:ℝ) → ∀ z, ¬ Keep z P.P →
    Missing ≤ incomingOuter (𝔇) P.P ∧
    debt + credit - P.price*Bonus ≤ P.price*(headCoeff * (F * Missing)) ∧
    (P.price*Bonus < debt + credit →
      ∃ i ∈ (D).live, i ∉ Ever ∧ (D).kept i < ∑ v ∈ (D).rem, (D).share i v))

theorem positive_settledRegion
    (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < debt) : settledRegion hc hx C ht en m a P := by
  refine ⟨positive_pricedRegion hc hx C ht en m a P ok ha pos,?_⟩
  intro he z hd
  have nn : 0 ≤ P.price := ((𝔇).positive P.level).le
  have bal := regionBalance_le hc hx C ht en m a P
  have owes : 0 < Bill := pos_of_mul_pos_right
    ((fundedAt_nonneg hc hx C ht en m a P).trans_lt (sub_pos.mp (pos.trans_le bal))) nn
  have hr := (gate hc hx C ht en m a P ok ha owes pos he).1
  obtain ⟨w,_,eq⟩ := all_visible hc hx C ht en m a P Base hd
  have cap := missing_second_paid hc hx C ht en P (Keep w) hr
  unfold absentSecond at cap
  change HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (Keep w) P = Ever at eq
  rw [eq] at cap
  have pay : debt + credit - P.price*Bonus ≤ P.price*(headCoeff * (F * Missing)) := by
    have saved := permanent_bound hc hx C ht en m a P Base owes pos he hd
    linarith only [bal,mul_le_mul_of_nonneg_left saved nn]
  refine ⟨cap,pay,?_⟩
  intro big
  have positive := pos_of_mul_pos_right
    (pos_of_mul_pos_right (pos_of_mul_pos_right ((sub_pos.mpr big).trans_le pay) nn) head_nn)
    (F_nn (parent_excess_nn P hx))
  by_contra none
  apply positive.not_ge
  unfold neverSecond
  apply sum_nonpos
  intro i hi
  obtain ⟨live,absent⟩ := mem_filter.mp hi
  exact sub_nonpos.mpr (le_of_not_gt fun lt => none ⟨i,live,absent,lt⟩)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.positive_settledRegion
