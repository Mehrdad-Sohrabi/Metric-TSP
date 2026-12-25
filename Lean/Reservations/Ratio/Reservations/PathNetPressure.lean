import Reservations.PathNetComponents
import Reservations.PathCycleSet

/-!
# Full incidence pressure for complex blocks
Count all exposed terminal endpoints before applying the numerical prices.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem all_hits (hj : q.relevant J) :
    (∑ U ∈ q.terminals J, q.valence (q.heavyPool J) U) = 2*(q.strings J).card := by
  have hi := q.pool_incidence (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl)
  rw [inter_eq_right.mpr (show q.insideLinks J ⊆ q.heavyPool J from filter_subset _ _)] at hi
  obtain ⟨H,hh⟩ := q.first_basis J
  have hc := q.inside_count hj.1 hh
  rw [inter_eq_right.mpr (q.no_internal_cycle hj hh)] at hc
  have he := q.valence_sum (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,hi,← terminals] at he
  have := q.pool_count hj
  omega

namespace CycleSet
variable (C : q.CycleSet J)
theorem hits_le_strings (hj : q.relevant J) : C.hits ≤ 2*(q.strings J).card := by
  rw [← all_hits hj]
  exact sum_le_sum fun U _ => card_le_card (q.linksAt_mono C.sub U)

theorem pressure_strings (hj : q.relevant J) :
    2*(q.cycles J:ℝ) - (2*(Column.f:ℝ))*(q.strings J).card ≤ C.pressure := by
  have h₁ : (C.hits:ℝ) + 2*C.interior.card = 2*C.pool.card :=
    by exact_mod_cast C.hits_eq (mem_filter.mp hj.1).1
  have h₂ : (q.cycles J:ℝ) + C.tree.card ≤ C.pool.card := by exact_mod_cast C.captures hj
  have h₃ : (C.hits:ℝ) ≤ 2*(q.strings J).card := by exact_mod_cast C.hits_le_strings hj
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  rw [pressure]
  change _ ≤ (1-(Column.f:ℝ))*C.hits + 2*(C.interior.card:ℝ) - 2*C.tree.card
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hf]

theorem pressure_prices :
    0 ≤ (Paths.Price.w₀:ℝ) ∧ 0.414 ≤ 2*(Paths.Price.w₀:ℝ) ∧
    2*(Paths.Price.w₀:ℝ)*(Column.f:ℝ) ≤ 0.069 ∧
    3*(Paths.Price.w₀:ℝ) ≤ qE + 0.491 := by
  norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
    Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
    Column.theta,Column.R]

theorem pressure_price (B : q.BlockTrees) (hj : q.relevant J) :
    0.345*(q.cycles J:ℝ) - 0.069*((q.spare (B.heavy J) J:ℝ) +
      (q.heavyClasses (B.heavy J) J).card) ≤ (Paths.Price.w₀:ℝ)*C.pressure := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis J hb
  have he := B.best J hb
  have h₁ : (((B.tree J \ B.heavy J).card:ℝ) + (q.strings J).card) + 1 =
      (q.terminals J).card + (q.cycles J:ℝ) := by
    exact_mod_cast q.rank_excess hj hh he.toForest he.keeps
  have h₂ : (((B.tree J \ B.heavy J).card:ℝ) + 1) =
      (q.heavyClasses (B.heavy J) J).card + ((q.isolates J).card:ℝ) := by
    exact_mod_cast q.completion_count hj.1 hh he.toForest he.keeps
  obtain ⟨hw,hz,hs,_⟩ := pressure_prices
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.pressure_strings hj) hw)
  unfold spare
  push_cast
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) (q.strings J).card)]

end CycleSet

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem net_pressure (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + qE*q.hardLoss J + q.directBudget J +
      0.04*P.groupsAt A J + 0.063*directCount B J ≤
      (Paths.Price.w₀:ℝ)*(q.circuit J).pressure +
      0.072*(q.cycles J:ℝ) + 0.256*((q.isolates J).card:ℝ) +
      0.365*q.endPenalty J - 0.310*(q.spare (B.heavy J) J:ℝ) +
      0.062*((q.heavyClasses (B.heavy J) J).card:ℝ) + 0.007 := by
  linarith only [P.net_component A G hx hq hj,(q.circuit J).pressure_price B hj]

theorem net_pressure_hard (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + 3*(Paths.Price.w₀:ℝ)*q.hardLoss J + q.directBudget J +
      0.04*P.groupsAt A J + 0.063*directCount B J ≤
      (Paths.Price.w₀:ℝ)*(q.circuit J).pressure +
      0.072*(q.cycles J:ℝ) + 0.256*((q.isolates J).card:ℝ) +
      0.365*q.endPenalty J - 0.310*(q.spare (B.heavy J) J:ℝ) +
      0.062*((q.heavyClasses (B.heavy J) J).card:ℝ) + 0.007 + 0.491*q.hardLoss J := by
  linarith only [P.net_pressure A G hx hq hj,
    mul_le_mul_of_nonneg_right CycleSet.pressure_prices.2.2.2 (q.hard_nn hx J)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.net_pressure_hard
