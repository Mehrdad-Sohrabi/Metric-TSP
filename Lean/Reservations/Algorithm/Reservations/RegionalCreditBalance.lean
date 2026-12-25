import Reservations.RegionalCreditRows
import Reservations.RegionalCreditArrivals
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Regional charges after the actual incoming payment and the exterior
award. Negative balances remain available to other regions and sites. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed
open Laminar.HeadSite.Access Laminar.HeadSite
set_option maxHeartbeats 530000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "F" => fundedAt hc hx C ht en m a
local notation "J" => jointOpenBill hc hx C ht en m a
local notation "B" => gross_openBill hc hx C ht en m a
local notation "r" => childReturn 𝕃

def regionBalance (P : (𝔇).Region) := P.price * B P - arrival hc (𝔇).u P.P * r P.P - F P

theorem regionBalance_le (P : (𝔇).Region) :
    regionBalance hc hx C ht en m a P ≤ P.price * J P - F P := by
  unfold regionBalance jointOpenBill
  refine sub_le_sub ?_ le_rfl
  have h := merge_return hc (𝔇) (childReturn_nn 𝕃) (childReturn_root 𝕃) P
  refine (sub_le_sub le_rfl h).trans ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) ((𝔇).positive P.level).le

def pendingRegion (P : (𝔇).Region) : Prop :=
    narrowSupport hc hx C ht en P ∧
      (Grid.excess x P.P < 0.4 ∨ overloadedWall (Nat.succ_pos n) C 𝕃 hc ht (T:=K₀) P) ∧
      max (-((extCost:ℝ)*(𝕃).mixedAward (HeadT1.bestSplit 𝕃) P))
        (if eligibleRegion P then P.price*(𝕃).securedPrice P else 0) <
        P.price * B P - arrival hc (𝔇).u P.P * r P.P

theorem positive_balance (P : (𝔇).Region) (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < regionBalance hc hx C ht en m a P) :
    pendingRegion hc hx C ht en m a P := by
  have owing := sub_pos.mp (pos.trans_le (regionBalance_le hc hx C ht en m a P))
  have hp := (fundedAt_nonneg hc hx C ht en m a P).trans_lt owing
  have hj : 0 < J P := pos_of_mul_pos_right hp ((𝔇).positive P.level).le
  have residual : F P < P.price * B P - arrival hc (𝔇).u P.P * r P.P := by
    unfold regionBalance at pos
    exact sub_pos.mp pos
  unfold fundedAt at residual
  refine ⟨joint_narrow_support hc hx C ht en m a P ok ha hj,?_,
    (le_max_right _ _).trans_lt residual⟩
  exact or_iff_not_imp_left.mpr fun h =>
    not_not.mp fun off => owing.not_ge (high_funded hc hx C ht en m a P (le_of_not_gt h) off)

theorem balance_sum :
    gross_openTotal hc hx C ht en m a - grossSavings (c:=c) (s:=s) (hs:=hs) hx - (∑ P, F P) =
    (∑ P, regionBalance hc hx C ht en m a P) -
      firstReturns hc (𝔇) (r) - (poleCost:ℝ)*precision := by
  rw [gross_openTotal,grossSavings,savings_eq_arrivals 𝕃 hc,
    split_arrivals hc (𝔇) (r) (childReturn_root 𝕃)]
  simp only [regionBalance,sum_sub_distrib]
  ring

theorem regional_balance_bound (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    gross_sumHeads hc hx C ht en m a + changeTotal hc hx C en m a -
      grossSavings (c:=c) (s:=s) (hs:=hs) hx - (∑ P, F P) ≤
    siteAdjustments hx C en m a + (∑ P, regionBalance hc hx C ht en m a P) -
      firstReturns hc (𝔇) (r) - (poleCost:ℝ)*precision := by
  linarith only [balance_sum hc hx C ht en m a, gross_to_sites hc hx C ht en m a ok ha]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.positive_balance
#print axioms Reservations.Review.Initial.Access.regional_balance_bound
