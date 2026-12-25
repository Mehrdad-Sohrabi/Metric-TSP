import Reservations.WallMiddleRate
import Reservations.WallMiddleScore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Apply the two scalar comparisons to the original shortfall witness. -/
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
variable (z : ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy z
local notation "M" => liveCell hc hx C ht en P Keep
local notation "Fees" => HeadTripod.poleFee P
local notation "debt" => regionBalance hc hx C ht en m a P
local notation "credit" => fundedAt hc hx C ht en m a P
local notation "charge" => P.price * (headCoeff * HeadTripod.Cell.targetCost (D))
local notation "t₁" => fun v w => (1+E)/2 - HeadTripod.Cell.lesser (M) v w +
  HeadTripod.Cell.target (M) Fees v w

open HeadTripod.Middle

def pricedAt : Prop :=
  (Column.y:ℝ) < E → E < 0.4 → ¬Keep P.P → charge < debt + credit →
  ∃ v w I, v ≠ w ∧ (D).large = {v,w} ∧ (M).Eligible Fees v w ∧
    HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
    HeadTripod.Witness.shortfall (x:=x) P.P
      (fun A => 2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (M).live v w A) I ∧
    0 ≤ (M).target Fees v w ∧ (M).target Fees v w ≤ (t₁) v w ∧ (t₁) v w < 0.227 ∧
    regional E ((t₁) v w) ((M).target Fees v w) ∈ Set.Icc (0:ℝ) 0.08 ∧
    debt + credit - charge ≤ P.price * (headCoeff *
      (saving E ((t₁) v w) ((M).target Fees v w) - (t₁) v w))

def pricedRegion : Prop :=
  liveRegion hc hx C ht en m a P ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1, pricedAt hc hx C ht en m a P t

theorem positive_pricedRegion
    (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < debt) : pricedRegion hc hx C ht en m a P := by
  have h := positive_liveRegion hc hx C ht en m a P ok ha pos
  refine ⟨h,?_⟩
  intro t _ lo hi hd big
  obtain ⟨v,w,I,vw,large,el,adm,short,nn,le,lt,pay⟩ :=
    middle_offer hc hx C ht en m a P t h.1.1 pos lo hi hd big
  refine ⟨v,w,I,vw,large,el,adm,short,nn,le,lt,capped _ _ _,?_⟩
  have low : 0.282 ≤ E := by norm_num [Column.y] at lo; linarith only [lo]
  have price := both_cases low hi.le nn le lt.le
  refine pay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sub_le_sub ?_ le_rfl) head_nn) ((𝔇).positive P.level).le)
  unfold HeadTripod.Middle.D at price
  rw [← add_assoc]
  exact price

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.positive_pricedRegion
