import Reservations.RegionalCreditRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Retain a fixed tree distribution in the choice of the high and plain
awards. A second row with a larger award may replace each of them. -/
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

theorem funded_rows (hν : IsMaxEntropyLimit ν) (plain : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (Q : (𝔇).Region) :
    (𝕃).regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν Q.P
      ((𝕃).mixedAward 𝕄 Q + offset Q/(extCost:ℝ)) := by
  have old := (𝕃).mixed_rows ν hν 𝕄 (HeadT1.best_ok 𝕃)
    ((𝕃).needs_of_both plain mixed ν hν 𝕄 (HeadT1.best_ok 𝕃))
  unfold fundedAt
  rcases max_choice (highRefund hc hx C ht en m a Q)
      (max (-((extCost:ℝ)*(𝕃).mixedAward 𝕄 Q))
        (if eligibleRegion Q then Q.price*(𝕃).securedPrice Q else 0)) with h|h <;> rw [h]
  · unfold highRefund
    split
    · rename_i on
      let r := Stage.nonmixed (Grid.excess x Q.P)
      have nr : r ≠ .combined := by unfold r Stage.nonmixed; split <;> simp
      obtain ⟨el,hp,price⟩ := conditioned_with_change hc hx C ht en m a Q
        on.1 on.2.1 on.2.2 ν hν r nr
      refine (𝕃).credited_row Q plain ν hν el hp (le_max_of_le_left ?_)
      unfold r at price
      linarith only [price]
    simpa only [zero_div,add_zero] using old Q
  rcases max_choice (-((extCost:ℝ)*(𝕃).mixedAward 𝕄 Q))
      (if eligibleRegion Q then Q.price*(𝕃).securedPrice Q else 0) with hh|hh <;> rw [hh]
  · have ext : 0 < (extCost:ℝ) := by
      exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
    exact .inl (by rw [neg_div,mul_div_cancel_left₀ _ ext.ne',add_neg_cancel])
  split
  · exact (𝕃).secured_row Q plain ν hν (by assumption)
  simpa only [zero_div,add_zero] using old Q

theorem incremental_exterior (hν : IsMaxEntropyLimit ν) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (add : (𝔇).Region → ℝ)
    (measured : ∀ Q : (𝔇).Region,
      (𝕃).regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν Q.P
        ((𝕃).mixedAward 𝕄 Q + (offset Q + add Q)/(extCost:ℝ))) :
    (𝕃).mixedScore 𝕄 + ((∑ Q, offset Q) + ∑ Q, add Q)/(extCost:ℝ) +
      (Column.precision:ℝ) ≤
      3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x (𝔇).u := by
  let award := fun Q => (𝕃).mixedAward 𝕄 Q + (offset Q + add Q)/(extCost:ℝ)
  have hcost := tourOpt_le hc ((𝕃).grid_cost hn hc lambdaExt_nonneg
    (show 0 ≤ (Column.delta:ℝ) by norm_num [Column.delta]) (by norm_num [Column.delta])
    ν hν award measured)
  simp only [award,unit,sum_add_distrib,← sum_div] at hcost
  rw [Bands.Schedules.multiplier,mixedScore]
  linarith only [hcost]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.funded_rows
#print axioms Reservations.Review.Initial.Access.incremental_exterior
