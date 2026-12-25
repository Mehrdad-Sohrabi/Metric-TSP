import Reservations.CloudWallPhysical
import Reservations.CloudWallSavings
import Reservations.ProposalTodayLeak
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pay each middle bid with the actual score on the joint listing. The incoming exterior covers the omitted ancestor amount. Only permanently unseen rows and the stated regional reduction remain. -/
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

local notation "target" => targetBill hc hx C ht en
local notation "missing" => missingMiddle hc hx C ht en m a
variable {B : Listing (ProjectionBound.band c x s hs)}
    {rows : (ProjectionBound.band c x s hs).Region → Finset (HeadTripod.Rows C)} (H : JointListing hc hx C ht en m a B rows)
    (μ : TreeDist n (internal x))
local notation "reward" => middleScore hc hx C ht en m a B μ
local notation "rate" => HeadTripod.Middle.regional

theorem reward_nn (P : (𝔇).Region) : 0 ≤ reward P := by
  unfold middleScore
  exact ite_nonneg (mul_nonneg (mul_nonneg (by norm_num [K]) head_nn) (B.score_nn hx μ P)) le_rfl

include H
theorem middle_realized (hμ : IsMaxEntropyLimit μ) (P : (𝔇).Region) (on : wanted P) :
    ∃ q z : ℝ, 0 ≤ z ∧ z ≤ q ∧ q < 0.287 ∧
      𝕦 P (rows P) (B.left P) (B.right P) = 1/2-q+z ∧
      z = Small.reserve x P.P (B.first P) (B.second P) + Small.fees x P.P (B.first P) (B.second P) ∧
      rate (E P.P) q z ∈ Set.Icc (0:ℝ) 0.08 ∧
      debt P + credit P - target P ≤ P.price * reward P +
        P.price * (headCoeff * (rate (E P.P) q z + missing P)) := by
  have hp := (H.active P).mpr (.inr on)
  have h := H.middleBid P on
  obtain ⟨q,z,hz,zle,ht',_,_,mass,price,reg,paid⟩ := h.earned
  refine ⟨q,z,hz,zle,ht',mass,price,reg,?_⟩
  have eq : ex x P.P = E P.P := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => h.input.free (e ▸ mem_univ _))]
    rfl
  have cut : Small.Mid.Domain x 𝕣 P.P (B.inner P) (B.first P) (B.second P) :=
    ⟨h.input.free,h.input.side,h.input.upperExcess,
      (P.mem_children.mp (P.kid_mem _)).2,(P.mem_children.mp (P.kid_mem _)).2,
      (P.mem_children.mp (P.kid_mem _)).1.nonempty,(P.mem_children.mp (P.kid_mem _)).1.nonempty,
      HeadTripod.child_separation P _ _ h.input.distinct⟩
  have low : 0.282 ≤ ex x P.P := by
    rw [eq]
    have hl := on.2.1
    norm_num [Column.y] at hl
    linarith only [hl]
  rcases lt_or_ge q 0.227 with narrow|far
  case inr =>
    have select := selected_le_target hc hx C ht en P h.input.free h.remains on.2.1 on.2.2.1
    have w : 0 ≤ P.price := ((𝔇).positive P.level).le
    have good : HeadTripod.Middle.D (E P.P) ≤ q := by
      unfold HeadTripod.Middle.D
      linarith only [low.trans_eq eq,far]
    refine (sub_le_sub le_rfl select).trans (paid.trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ head_nn) w).trans
      (le_add_of_nonneg_left (mul_nonneg w (reward_nn hc hx C ht en m a (B:=B) μ P)))
    linarith only [good,reg.1,incomingOuter_nn (d:=𝔇) hx P.P]
  have earn := Small.Mid.physical_bound hx μ hμ cut low mass price zle narrow.le
    (joint_cases hc hx C ht en m a H P hp)
  rw [eq] at earn
  have leak : pairSum x P.P (B.inner P \ B.parent P) ≤ incomingOuter (𝔇) P.P := by
    obtain ⟨R,hR⟩ := parent_region P hc h.input.free
    rw [incomingOuter_eq hR]
    exact B.outside_le P R hx hR
  have select := selected_le_target hc hx C ht en P h.input.free h.remains on.2.1 on.2.2.1
  have rate₀ := HeadTripod.Middle.both_cases (low.trans_eq eq) on.2.2.1.le hz zle narrow.le
  have amount : HeadTripod.Middle.D (E P.P) - q + missing P - incomingOuter (𝔇) P.P ≤
      (K:ℝ) * score hx μ B.regions B.first B.second B.inner P + (rate (E P.P) q z + missing P) := by
    unfold Exterior.Proposals.score
    unfold Listing.parent at earn leak
    linarith only [rate₀,earn,leak]
  rw [middleScore,ite_eq_left on]
  refine (sub_le_sub le_rfl select).trans (paid.trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left amount head_nn)
    ((𝔇).positive P.level).le) ?_
  exact le_of_eq (by ring)

theorem middle_realized_cap (hμ : IsMaxEntropyLimit μ) (P : (𝔇).Region) (on : wanted P) :
    debt P + credit P - target P ≤ P.price * reward P +
        P.price * (headCoeff * (0.08 + missing P)) := by
  obtain ⟨_,_,_,_,_,_,_,h,p⟩ := middle_realized hc hx C ht en m a H μ hμ P on
  exact p.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h.2 le_rfl) head_nn) ((𝔇).positive P.level).le))

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.middle_realized
#print axioms Reservations.Review.Initial.Access.LowWalls.middle_realized_cap
