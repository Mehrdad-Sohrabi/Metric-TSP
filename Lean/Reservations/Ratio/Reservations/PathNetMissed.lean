import Reservations.PathNetIncidence

/-!
# Net comparison using the actual numbers of missed and grouped tests
The signed incidence saving and all graph completions stay in the bound.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem missed_rates : untestedRate ≤ 0.209 ∧
    1-(Column.R:ℝ) ≤ -0.160 ∧ 1+cs-2*(Column.R:ℝ) ≤ -1.204 ∧
    (Column.f:ℝ)+0.0419 ≤ untestedRate ∧ 0.491*(Column.theta:ℝ) ≤ 0.18 := by
  unfold untestedRate cs Paths.Global.T Paths.Price.T
  norm_num [Paths.Price.η,Column.R,Column.B,Column.f,Column.zeta,Column.v,
    Column.theta,Column.rho,Column.mu]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def failures (J : Finset (Piece n)) : ℕ :=
  (B.heavy J \ q.trialEdges (q.portion P.tree J) J).card

theorem actual_count (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.openCost A G J + B.completionCap J + qE*q.hardLoss J + q.directBudget J +
      untestedRate*P.groupsAt A J ≤ 2*(Column.f:ℝ)*q.skipSlots (B.heavy J) J +
      0.209*(P.failures J:ℝ) + 0.365*((q.marked J).card:ℝ) -
      0.160*((q.isolates J).card:ℝ) - 1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have hb := (mem_filter.mp hj.1).1
  have hh := (A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G
  have hd : ((P.discounted J).card:ℝ) + 1 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) :=
    by exact_mod_cast P.discount_count hs hj.1 hj.2.1
  have h₁ : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj.1 (B.basis J hb) (q.relevant_two hj))
  have h₂ : 0 ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast q.classes_positive hj.2.1 (B.heavy J))
  obtain ⟨hc,ht,_,hm,_⟩ := tariff_values
  obtain ⟨hu,hp,hk,_⟩ := missed_rates
  have hmark := mark_cost_le hx hq hj.1
  unfold allMarks markValue at hmark
  rw [openCost,gross,B.active_net hj.1 hj.2.1,credits,failures,
    RegionalDirections.blockBill,dite_eq_left hj.1,groupsAt,dite_eq_left hj.1]
  rw [q.rank_decomposition (B.heavy J) hj]
  unfold untestedRate at hu ⊢
  have hv := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (P.failures J))
  unfold failures at hv
  linarith only [mul_le_mul_of_nonneg_left hh ht,mul_le_mul_of_nonneg_left hd hc,hmark,hv,
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) (q.marked J).card),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card),
    mul_le_mul_of_nonneg_right hp h₁,mul_le_mul_of_nonneg_right hk h₂]

theorem net_failures (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + B.completionCap J + qE*q.hardLoss J +
      (q.hardLoss J - P.secondUse A J) + q.directBudget J + 0.0419*P.groupsAt A J ≤
      0.209*(P.failures J:ℝ) + 0.365*((q.marked J).card:ℝ) -
      0.160*((q.isolates J).card:ℝ) - 1.160*(q.spare (B.heavy J) J:ℝ) -
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have h₀ : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  rw [blockNet]
  linarith only [P.actual_count A G hx hq hs hsat hj,P.unused_incidence A G hx hq hj.1,
    min_le_left (P.openCost A G J) (P.countCost A J),
    mul_le_mul_of_nonneg_right missed_rates.2.2.2.1 h₀]

theorem net_marked_fails (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + qE*q.hardLoss J +
      (q.hardLoss J - P.secondUse A J) + q.directBudget J + 0.0419*P.groupsAt A J +
      0.063*directCount B J ≤
      0.209*(P.failures J:ℝ) + 0.365*q.endPenalty J -
      0.160*((q.isolates J).card:ℝ) - 0.795*(q.spare (B.heavy J) J:ℝ) -
      0.839*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have h₃ : ((q.marked J).card:ℝ) - (q.spare (B.heavy J) J:ℝ) -
      (((q.heavyClasses (B.heavy J) J).card:ℝ)-1) - q.endPenalty J ≤ directCount B J :=
    le_max_right _ _
  linarith only [P.net_failures A G hx hq hs hsat hj,captured_direct (B:=B) hx hq hj,h₃]

theorem incidence_missed_bound (hx : x ∈ subtourLP n) (hsat : A.Saturated) (hj : q.relevant J) :
    3*(Paths.Price.w₀:ℝ)*q.hardLoss J ≤ qE*q.hardLoss J +
      (q.hardLoss J - P.secondUse A J) + 0.18*(P.failures J:ℝ) := by
  have ha : P.secondUse A J ≤ (Column.theta:ℝ)*P.failures J := by
    rw [secondUse,dite_eq_left hj.1]
    exact HeavyDirections.used_le_missed _ hx (hsat J hj.1)
  linarith only [mul_le_mul_of_nonneg_right CycleSet.pressure_prices.2.2.2 (q.hard_nn hx J),
    ha,mul_le_mul_of_nonneg_right missed_rates.2.2.2.2 (Nat.cast_nonneg (α:=ℝ) (P.failures J)),
    P.second_le A hx hj]

theorem net_failures_hard (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + 3*(Paths.Price.w₀:ℝ)*q.hardLoss J +
      q.directBudget J + 0.0419*P.groupsAt A J + 0.063*directCount B J ≤
      0.389*(P.failures J:ℝ) + 0.365*q.endPenalty J -
      0.160*((q.isolates J).card:ℝ) - 0.795*(q.spare (B.heavy J) J:ℝ) -
      0.839*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  linarith only [P.net_marked_fails A G hx hq hs hsat hj,P.incidence_missed_bound A hx hsat hj]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.net_failures_hard
