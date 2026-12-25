import Reservations.ProposalRegions
import Reservations.SiteBonusEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Individual proposal deficits at the scale charged in the manuscript -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

def perRegion (P : (𝔇).Region) :=
  freeDebt 𝕟 C 𝕃 hc ht (T := K₀) P + activeDebt 𝕟 C 𝕃 hc ht (T := K₀) m en a P

theorem activation_as_sum (β : ℝ) :
    activationBalance hc hx C ht en m a β =
    (∑ P : (𝔇).Region, P.price * perRegion hc hx C ht en m a P) -
      (poleCost:ℝ)*(3/2-β+precision) := by
  simp only [activationBalance,proposalBalance,perRegion,mul_add,sum_add_distrib]
  ring

theorem local_balance (hn2 : 2 ≤ n) (unit : lpCost c x = 1)
    {S : Finset (𝔇).Region} {U V I : (𝔇).Region → Piece (n+1)}
    (list : RegionList S U V I 𝕣) (μ : TreeDist n (internal x)) (J : (𝔇).Region → ℝ)
    (ons : ∀ P ∈ S, perRegion hc hx C ht en m a P ≤
      (K:ℝ)*headCoeff * score hx μ S U V I P + J P)
    (off : ∀ P ∉ S, perRegion hc hx C ht en m a P ≤ J P) :
    activationBalance hc hx C ht en m a (tourOpt c) ≤
      (∑ P : (𝔇).Region, P.price * J P) - (poleCost:ℝ)*precision := by
  have hp : (poleCost:ℝ) = 3 * ((K:ℝ)*headCoeff) := by
    unfold poleCost headCoeff
    push_cast
    ring
  have hK : 0 ≤ (K:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ K by decide +kernel)
  have h₁ := mul_le_mul_of_nonneg_left (list.limit hx μ hn2 hc unit) (mul_nonneg hK head_nn)
  have h₂ : (∑ P : (𝔇).Region, P.price * perRegion hc hx C ht en m a P) ≤
      (K:ℝ)*headCoeff * (∑ P ∈ S, P.price * score hx μ S U V I P) +
      (∑ P : (𝔇).Region, P.price * J P) := by
    have he : univ.filter (· ∈ S) = S := by ext; simp
    rw [mul_sum]
    conv_rhs =>
      lhs
      arg 1
      rw [← he]
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    have hpos := ((𝔇).positive P.level).le
    by_cases h : P ∈ S
    · rw [if_pos h, mul_left_comm ((K:ℝ)*headCoeff), ← mul_add]
      exact mul_le_mul_of_nonneg_left (ons P h) hpos
    rw [if_neg h,zero_add]
    exact mul_le_mul_of_nonneg_left (off P h) hpos
  rw [activation_as_sum,hp]
  linarith only [h₁,h₂]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.local_balance
