import Reservations.WallMiddleLive
import Reservations.WallDebit
import Reservations.WallRegionalTransit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The child return pays the entire transit term at each positive high cell.
In particular it can be used together with the original direct-row gain,
without a second deduction from the joint budget. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1
open Reservations.Exterior.Proposals Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
  {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "debt" => regionBalance hc hx C ht en m a P
local notation "offset" => fundedAt hc hx C ht en m a P

local notation "rate" => retainedAllowance hc hx C ht en P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

local notation "outer" => incomingOuter (𝔇) P.P
local notation "via" => regionalTransit (𝕃) P
local notation "refund" => childReturn (𝕃) P.P

private theorem clean_transit (pos : 0 < debt)
    (kind : P.P ∈ (𝕃).removals ∨ (y:ℝ) < E) :
    (gamma:ℝ) * (F * via) ≤ refund := by
  by_cases rem : P.P ∈ (𝕃).removals
  · rw [regionalTransit,ite_eq_left rem,mul_zero,mul_zero]
    exact childReturn_nn (𝕃) _
  have hy := kind.resolve_left rem
  have data : E < 2 ∧ outer ≤ 1 := by
    rcases lt_or_ge E 0.4 with mid|high
    · have hp := positive_balance hc hx C ht en m a P ok ha pos
      exact ⟨mid.trans (by norm_num),middle_uncapped hc hx C ht en m a P hp pos hy mid⟩
    have h := (positive_balance hc hx C ht en m a P ok ha pos).1.1.2
    obtain ⟨_,_,u⟩ := h.resolve_left (fun t => hy.not_ge t.1)
    obtain ⟨_,small,fees,_⟩ := u.resolve_left (fun t => high.not_gt t.1)
    have cap : Child.localRebate E ≤ 0.7115 := by
      rw [Child.localRebate]
      split
      · exact min_le_left _ _
      next he =>
        have le : max 0 (2-E) ≤ 1 := max_le zero_le_one (by linarith only [he])
        linarith only [le]
    have ho : outer ≤ 1 := by linarith only [fees,outsideCandidates_nn (𝕃) P,cap]
    exact ⟨small,ho⟩
  obtain ⟨small,ho⟩ := data
  have paid := childReturn_high (𝕃) rem hy small.le
  rw [ite_eq_left ho,headCoeff,mul_assoc] at paid
  have eq := mul_left_cancel₀ (by norm_num [mu,rho] : (mu:ℝ) ≠ 0) paid
  rw [eq,regionalTransit,ite_eq_right rem]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (incomingOuter_nn hx _) (F_le E)) gamma_nn

variable (stop : Piece (n+1) → Prop) (rule : RetRule (n+1)) (z : ℝ)
local notation "paid" => directCredit 𝕟 C 𝕃 hc ht (T:=K₀) en stop rule z P
local notation "keptAt" => procKeep x 𝕣 rule z P.P

theorem held_region_cost (pos : 0 < debt) (kept : keptAt) :
    debt + offset + arrival hc (𝔇).u P.P * refund + (gamma:ℝ)*(arrival hc (𝔇).u P.P * rate) ≤
      (gamma:ℝ)*paid + (gamma:ℝ)*(arrival hc (𝔇).u P.P * localTransit 𝕟 C 𝕃 hc ht (T:=K₀) en P) := by
  have hr := (positive_balance hc hx C ht en m a P ok ha pos).1.1.1
  have cost := held_cost 𝕟 C 𝕃 hc ht (T:=K₀) en stop rule z P hr kept
  linarith only [region_loss_credit hc hx C ht en m a P ok ha pos,
    mul_le_mul_of_nonneg_left cost gamma_nn]

theorem held_clean_debit (pos : 0 < debt) (kept : keptAt)
    (kind : P.P ∈ (𝕃).removals ∨ (y:ℝ) < E) :
    debt + offset + (gamma:ℝ)*(arrival hc (𝔇).u P.P * rate) ≤ (gamma:ℝ)*paid := by
  have hr := (positive_balance hc hx C ht en m a P ok ha pos).1.1.1
  have cost := held_margin 𝕟 C 𝕃 hc ht (T:=K₀) en stop rule z P hr kept
  have clean := clean_transit hc hx C ht en m a P ok ha pos kind
  linarith only [region_loss_credit hc hx C ht en m a P ok ha pos,
    mul_le_mul_of_nonneg_left cost gamma_nn,
    mul_le_mul_of_nonneg_left clean (ChainWalls.base_nn hc 𝕣 P hr)]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.held_region_cost
#print axioms Reservations.Review.Initial.Access.held_clean_debit
