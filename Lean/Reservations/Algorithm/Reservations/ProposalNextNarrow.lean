import Reservations.ProposalNextCandidates
import Reservations.ProposalNextSupportEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The precise open cases after testing the parent directions -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6900
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "D" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "E" => Grid.excess x P.P

local notation "G" => edgeGraph (C.tree P)
local notation "𝕓" => incomingOuter d P.P

local notation "𝒬" => L.localPlan P
local notation "B" => Child.localRebate (Grid.excess x P.P)
local notation "M" => (HeadTripod.Cell.peak (D) + 𝕓)

/-- The high regime left for the nonmixed marginal estimate. -/
def highOpen : Prop :=
  outsideCandidates L P + M < B ∧
  (∃ i ∈ (D).live, 2+E < (((D).supportRow i).card:ℝ)*(B-𝕓)) ∧
  heavyCut M ≤ 0.35575 ∧ (heavySet L P M).card ≤ 19 ∧
  heavyTotal L P M ≤ min (((heavySet L P M).card:ℝ)*M)
      (M + (1+E)*(1-1/((heavySet L P M).card:ℝ))) ∧
  1 - B + (1+E)/((heavySet L P M).card:ℝ) < lightTotal L P M ∧
  0.2885 < lightTotal L P M ∧
  ∃ U ∈ (𝒬).candidates, 0 < P.outer U ∧ P.outer U ≤ heavyCut M

theorem high_cases (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    testedWall hn C L hc hK (T:=T) P ∨ highOpen hn C L hc hK (T:=T) P := by
  by_cases off : testedWall hn C L hc hK (T:=T) P
  · exact .inl off
  right
  have he := (high_after_return hn C L hc hK P hr hs hl hp).1
  obtain ⟨hb,small⟩ := small_candidate hn C L hc hK P hr hs hl hp off
  refine ⟨?_,diffuse_after_return hn C L hc hK P hr hs hl hp,hb,
    heavy_count hn C L hc hK (T:=T) P hr he _,heavyCap hn C L hc hK P hr off,
    light_mass hn C L hc hK P hr hs hl hp off,small⟩
  rw [← add_assoc]
  exact peak_after_return hn C L hc hK P hr hs hl hp

/-- A two-pole shortage below the activation of the high row. -/
def middlePair : Prop :=
  ∃ v w, v ≠ w ∧ (D).large = {v,w} ∧ E + ((D).topDef v + (D).topDef w) + 𝕓 < 0.577 ∧
    (D).targetCost ≤ 0.06179 ∧
    2*(HeadTripod.Cell.allowance E + 𝕓 + ((D).topDef v + (D).topDef w) - 0.06179) <
      (D).hitMass ((D).hitsBoth v w)

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.high_cases
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5200000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P

local notation "𝕄" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "G" => edgeGraph (C.tree P)
local notation "𝕦" => incomingOuter (𝔇) P.P
local notation "𝒬" => Bands.Schedules.localPlan (𝕃) P
local notation "B" => Child.localRebate (Grid.excess x P.P)


def narrowSupport : Prop :=
  unlistedSupport hc hx C ht en P ∧
    (E ≤ (y:ℝ) ∨ testedWall 𝕟 C 𝕃 hc ht (T:=K₀) P ∨
      (E < 0.4 ∧ (¬(𝕄).NoSplit G ∨ middlePair 𝕟 C 𝕃 hc ht (T:=K₀) P)) ∨
      (0.4 ≤ E ∧ highOpen 𝕟 C 𝕃 hc ht (T:=K₀) P))

theorem joint_narrow_support (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < jointOpenBill hc hx C ht en m a P) :
    narrowSupport hc hx C ht en P := by
  have support := joint_positive_support hc hx C ht en m a P ok ha hp
  refine ⟨support,?_⟩
  obtain ⟨hr,h⟩ := support
  rcases h with h|⟨hs,hl,_⟩
  · exact .inl h.1
  right
  have due : stillOwes 𝕟 C 𝕃 hc ht (T:=K₀) P := by
    have hn := sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
    rw [gross_openBill] at hn
    split at hn
    · exact (hn.not_ge (mul_nonneg (by norm_num [mu,rho]) (childReturn_nn 𝕃 P.P))).elim
    have hh := hn.trans_le (gross_residual_le hc hx C ht en (𝕀) (𝕓) (𝔹) P)
    rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hs h.1),
      add_zero,gross_freeDebt,ite_eq_right (not_or_intro hr hs)] at hh
    exact hh
  rcases lt_or_ge E 0.4 with hu|hu
  · rcases middle_retention 𝕟 C 𝕃 hc ht P hr hs hl hu due with h|h|h
    · exact .inr (.inl ⟨hu,.inl h⟩)
    · exact .inl h
    exact .inr (.inl ⟨hu,.inr h⟩)
  exact (high_cases 𝕟 C 𝕃 hc ht P hr hs hu due).imp_right fun h => .inr ⟨hu,h⟩
def narrowTotal :=
  (∑ P ∈ univ.filter (narrowSupport hc hx C ht en),
    P.price * jointOpenBill hc hx C ht en m a P) - (poleCost:ℝ)*precision

theorem joint_narrow_eq (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    jointOpenTotal hc hx C ht en m a = narrowTotal hc hx C ht en m a := by
  rw [jointOpenTotal,narrowTotal]
  congr 1
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro Q hQ h
  have z : jointOpenBill hc hx C ht en m a Q ≤ 0 :=
    le_of_not_gt (fun hp => h (mem_filter.mpr
      ⟨hQ,joint_narrow_support hc hx C ht en m a Q ok ha hp⟩))
  rw [le_antisymm z (le_max_left _ _),mul_zero]


end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.joint_narrow_support
#print axioms Reservations.Review.Initial.Access.joint_narrow_eq
