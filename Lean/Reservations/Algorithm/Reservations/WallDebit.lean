import Reservations.WallGate
import Reservations.RegionalCreditBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8. Return each positive regional balance to the price of its incoming
directions. Retain the child return and the entire allowance at that price. -/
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
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "listed" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓) P
local notation "bill" => gross_openBill hc hx C ht en m a P
local notation "debt" => regionBalance hc hx C ht en m a P
local notation "offset" => fundedAt hc hx C ht en m a P

def retainedAllowance :=
  if P.P ∈ (𝕃).removals then F * ((D).extraDebit (HeadTripod.poleFee P) + 1.5*E)
  else parentRate E

local notation "rate" => retainedAllowance hc hx C ht en P

theorem remaining_parent_debit (hr : 𝕣 ∉ P.P) (hm : P.P ∉ (𝕃).removals) (h : 0 < δ) :
    δ ≤ headCoeff * (F * (D).loss - rate) := by
  rw [actual,ite_eq_right hm,retainedAllowance,ite_eq_right hm]
  simp only [gross_perRegion,gross_freeDebt,hr,hm,or_self,ite_false,activeDebt,
    false_and,add_zero,gross_parentGap] at h ⊢
  have pos := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [max_eq_right pos.le,siteDelta,site_loss_eq]
  linarith only [localExtra_sum 𝕃 P,best_nonpos 𝕃 P]

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem removed_parent_debit (hr : 𝕣 ∉ P.P) (hm : P.P ∈ (𝕃).removals)
    (he : E ≤ 0.24) (h : 0 < δ) :
    δ ≤ headCoeff * (F * (D).loss - rate) := by
  have mix := mixed_ok C 𝕃 en m a ok ha
  obtain ⟨gap,limit⟩ := gross_outstanding 𝕟 C 𝕃 hc ht (T:=K₀) en (𝕀) (𝕓) P hr he
    (fun U hu => (mix U hu).1) h
  let t := (D).loss - ((D).extraDebit (HeadTripod.poleFee P) + 1.5*E)
  have bound := limit t (by unfold t; exact le_of_eq (by ring))
  rw [Laminar.HeadSite.Access.charge,ite_eq_left hm] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ head_nn)
  have nn : 0 ≤ F * t := mul_nonneg (F_nn (parent_excess_nn P hx)) (sub_nonneg.mpr gap.le)
  refine (mul_le_of_le_one_left nn (mix _ hm).2).trans ?_
  rw [retainedAllowance,ite_eq_left hm]
  exact le_of_eq (mul_sub _ _ _)

/-- `arrival` is at least μ times the regional grid price. Positivity
of the balance makes the direction of this substitution legitimate. -/
theorem region_loss_credit (pos : 0 < debt) :
    debt + offset + arrival hc (𝔇).u P.P * childReturn 𝕃 P.P + (gamma:ℝ) * (arrival hc (𝔇).u P.P * rate) ≤
      (gamma:ℝ) * (arrival hc (𝔇).u P.P * (F * (D).loss)) := by
  have hr := (positive_balance hc hx C ht en m a P ok ha pos).1.1.1
  have h := regionBalance_le hc hx C ht en m a P
  have due := pos_of_mul_pos_right
    ((fundedAt_nonneg hc hx C ht en m a P).trans_lt (sub_pos.mp (pos.trans_le h)))
    ((𝔇).positive P.level).le
  obtain ⟨off,res⟩ := LowWalls.open_data hc hx C ht en m a P due
  have open_le : bill ≤ δ := by
    rw [gross_openBill,ite_eq_right off]
    exact gross_residual_le hc hx C ht en (𝕀) (𝕓) listed P
  have hp : 0 < δ := res.trans_le (gross_residual_le hc hx C ht en (𝕀) (𝕓) listed P)
  have price : δ ≤ headCoeff * (F * (D).loss - rate) := by
    by_cases hm : P.P ∈ (𝕃).removals
    · have he := (LowWalls.strict_activation hc hx C ht en m a P ok ha due hm).1.le
      exact removed_parent_debit hc hx C ht en m a P ok ha hr hm he hp
    exact remaining_parent_debit hc hx C ht en m a P hr hm hp
  let t := F * (D).loss - rate
  have nn : 0 ≤ t := (pos_of_mul_pos_right (hp.trans_le price) head_nn).le
  have scaled : P.price * (mu:ℝ) ≤ arrival hc (𝔇).u P.P := by
    have x₁ := merge_return hc (𝔇) (f:=fun U => if U = univ then 0 else 1)
      (fun _ => by split <;> norm_num) (by simp) P
    have nt : P.P ≠ univ := fun e => hr (e ▸ mem_univ _)
    rwa [ite_eq_right nt,mul_one,mul_one] at x₁
  have left := mul_le_mul_of_nonneg_left (open_le.trans price) (show 0 ≤ P.price from ((𝔇).positive P.level).le)
  have right := mul_le_mul_of_nonneg_right scaled (mul_nonneg gamma_nn nn)
  unfold regionBalance
  dsimp only [t,headCoeff] at left right
  linarith only [left,right]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.region_loss_credit
