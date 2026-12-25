import Reservations.RouteRegionalCost

/-! # Global comparison between the actual prices and the selected credits -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

open Grid Paths.Search
open Paths.Graphic

abbrev BasisList := ∀ R, (L.localPlan R).BlockTrees
abbrev ForestList := ∀ R, Labels (L.localPlan R).final.card

structure Uses (B : L.BasisList) (T : L.ForestList) : Prop where
  spans : ∀ R, Forest (T R) (L.localPlan R).F
  contains : ∀ R, (B R).fixed ⊆ T R

def fixedLoss (B : L.BasisList) := ∑ R, R.price*L.specified R (B R)

def awardTotal (T : L.ForestList) :=
  ∑ R, R.price*(L.localPlan R).target ((L.localPlan R).portion (T R))

def profitTotal := ∑ R, R.price*L.pairProfit R

def drag (K : Labels n) :=
  1.573*Grid.overprice c x d.u + 2.573*toll*L.QO +
    ((Column.rho:ℝ)+2*toll)*(L.missing/2) - Grid.mergeGap c x K d.u

def excessCost (K : Labels n) (B : L.BasisList) (T : L.ForestList) :=
  L.drag K + (Column.rho:ℝ)*L.fixedLoss B - L.profitTotal - rate*L.awardTotal T

theorem net_total (hc : IsMetric c) {K : Labels n} (ht : IsKruskal (-c) K)
    (B : L.BasisList) (T : L.ForestList) :
    (∑ R, L.netPrice R (B R) (T R)) ≤ lpCost c x + L.excessCost K B T := by
  have h := L.budget_total hc ht
  have hi : (∑ R : d.Region, limitPrice R*((L.localPlan R).D/2)) =
      ((Column.rho:ℝ)+2*toll)*(L.missing/2) := by
    rw [missing,sum_div,mul_sum]
    exact sum_congr rfl fun R _ => by unfold limitPrice; ring
  unfold netPrice excessCost drag fixedLoss profitTotal awardTotal
  simp only [sum_sub_distrib,sum_add_distrib] at h ⊢
  simp only [mul_assoc (Column.rho:ℝ),mul_assoc rate,← mul_sum]
  linarith only [h,hi]

theorem searched_tour (hn : 3 ≤ n) (hc : IsMetric c) {K : Labels n}
    (ht : IsKruskal (-c) K) (full : ∀ R, (L.localPlan R).Full) (B : L.BasisList) :
    ∃ T, L.Uses B T ∧ TourAt c (3/2*lpCost c x + L.excessCost K B T) := by
  choose T hT hB h using fun R => L.charged_region R hn hc (full R) (B R)
  refine ⟨T,⟨hT,hB⟩,(L.marked_tour hn hc h).mono ?_⟩
  linarith only [L.net_total hc ht B T]

end Schedules

end Reservations.Bands
