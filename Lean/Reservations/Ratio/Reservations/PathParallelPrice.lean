import Reservations.PathParallelMarks
import Reservations.PathPressureFunded

/-!
# Paying every two-terminal block with at least three strings

The base weight alone pays the net covering and mark charges. The
repaired basis gives one full incidence rebate and the two interior
cut estimates charge that incidence only twice. No restriction on
high-price tests or on either terminal's excess is needed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem parallel_values : 0.08 ≤ 2*(Paths.Price.w₀:ℝ) - 2*(Column.f:ℝ) ∧
    0.71 ≤ 1+qE - 2*(Paths.Price.w₀:ℝ) := by
  norm_num [Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
    Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
    Column.theta,Column.R]

theorem parallel_budget (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hm : 3 ≤ (q.strings J).card) :
    q.allMarks J ≤ 0.16 + 0.71*q.hardLoss J := by
  have h := (mark_cost_le hx hq hj.1).trans
    (mul_le_mul_of_nonneg_right tariff_values.2.2.2.1 (Nat.cast_nonneg _))
  have h₁ := card_le_card (q.mark_terminal_base J)
  rcases (by omega : (q.marked J).card = 0 ∨ (q.marked J).card = 1 ∨
      (q.marked J).card = 2) with m|m|m
  · rw [m,Nat.cast_zero] at h
    linarith only [h,q.hard_nn hx J]
  · obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (q.marked J).card by omega)
    rw [m,Nat.cast_one] at h
    linarith only [h,q.parallel_one_mark hx hq hj ht hm hv]
  rw [m,Nat.cast_ofNat] at h
  linarith only [h,q.parallel_all_marks hx hj ht hm m]

theorem parallel_rank (B : q.BlockTrees) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) : (q.strings J).card = q.cycles J + 1 := by
  have hb := (mem_filter.mp hj.1).1
  have h := B.basis _ hb
  have he := q.rank_excess hj h (B.best _ hb).toForest (B.best _ hb).keeps
  have hk := q.completion_rank hj.1 hj.2.1 h (B.best _ hb).toForest (B.best _ hb).keeps
  omega

theorem PriceRun.parallel_paid (P : PriceRun S B) (A : RegionalDirections B P.tree)
    (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hs : A.Saturated) (hp : A.Parallel) (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have ha := P.parallel_price A G hx hq hS hs hp hj ht hm
  have hc := (mul_le_mul_of_nonneg_left (parallel_pressure hx hj ht hm)
    weight_limits.1).trans (q.base_credit J)
  have hz : (2:ℝ) ≤ q.cycles J := by
    have := parallel_rank B hj ht
    exact_mod_cast (show 2 ≤ q.cycles J by omega)
  have h₁ := mul_le_mul_of_nonneg_right parallel_values.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J))
  have h₂ := mul_le_mul_of_nonneg_right parallel_values.2 (q.hard_nn hx J)
  linarith only [ha,hc,hz,h₁,h₂,parallel_budget hx hq hj ht hm,q.direct_nonneg hx hq hj.1]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.parallel_paid
