import Reservations.CloudExteriorChoice
import Reservations.CloudWallRepricing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Apply a single choice of the two root labels and the exterior tree
to all rows, with half the total tolerance. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed
open Laminar.HeadSite.Access Reservations.Exterior.Exchange Reservations.Exterior.Trees
open Reservations.Exterior.Controls.Region (Stage)
set_option maxHeartbeats 6500000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "Ɑ" => jointOpenBill hc hx C ht en m a
local notation "𝕎" => overloadedWall (Nat.succ_pos n) C 𝕃 hc ht (T:=K₀)


local notation "offset" => fundedAt hc hx C ht en m a
variable (ν : TreeDist n (internal x))

theorem chosen_exterior (hν : IsMaxEntropyLimit ν) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    {find : List (Edge n) → Option (Edge n)}
    (detect : ∀ μ : TreeDist n (internal x), Detects hn μ find)
    {T : Sample n} {i j : RootLabel n}
    (chosen : (𝕃).singleExit T i j ≤ splitMean hx (fitted hn find) (𝕃).singleExit)
    (high : uniform ≤ (𝕃).singleExit T i j)
    (add : (𝔇).Region → ℝ)
    (measured : ∀ Q : (𝔇).Region,
      (𝕃).regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν Q.P
        ((𝕃).mixedAward 𝕄 Q + (offset Q + add Q)/(extCost:ℝ))) :
    (𝕃).mixedScore 𝕄 + ((∑ Q, offset Q) + ∑ Q, add Q)/(extCost:ℝ) +
      (Column.precision:ℝ)/2 ≤
      3/2-uniform + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x (𝔇).u := by
  let award := fun Q => (𝕃).mixedAward 𝕄 Q + (offset Q + add Q)/(extCost:ℝ)
  have priced : (𝕃).Priced (∑ Q, award Q) := ⟨ν,hν,award,measured,le_rfl⟩
  have bound := ((𝕃).single_exit_choice hn hc unit detect priced chosen).resolve_right
    (fun cheap => high.not_gt cheap.1)
  simpa only [mixedScore,award,sum_add_distrib,← sum_div] using bound

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.chosen_exterior
