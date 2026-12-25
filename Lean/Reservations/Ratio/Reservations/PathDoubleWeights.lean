import Reservations.PathParallelPrice
import Reservations.PathNetPressure
import Reservations.PathPremiumGap

/-!
# Section 6.7, two strings and one skipped edge

For a small missing-incidence total H the covering exchange needs only
H/2 once the premium credit supplies T H. At larger H the zero-weight
cut comparison is sufficient. This avoids a further replacement by a
chord outside the heavy pool.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
open Paths.Polygon.Problem (ρ)
set_option maxHeartbeats 4100000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

def PriceRun.xp (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n) (J) :=
  A.premiumGap G S.book P.labels J / (Column.v:ℝ)

def PriceRun.remainingPrice (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J) := P.blockNet A G J - P.xp A G J - q.pressureCredit J

theorem double_values :
    2*(Column.f:ℝ) ≤ wi*(2-4*Column.f) - (wi-Paths.Price.w₀)*Column.cT*2 ∧
    3*wi ≤ 0.75 + qE ∧ (0.13:ℝ) ≤ qE ∧ 0.25*(Column.v:ℝ) ≤ ρ ∧
    2*(Column.f:ℝ) ≤ 0.75*0.45 ∧ 1-(Column.fH:ℝ)-2*Column.f ≥ 0.42 ∧
    2*(Column.f:ℝ) ≤ (0.75+0.13)*0.42 := by
  norm_num [wi,Paths.Price.wi,Paths.Price.w₀,Column.k,Column.f,Column.ded,qE,
    Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,
    Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.sig,Column.cT,ρ]

theorem double_scalar {h p r e : ℝ} (hn : 0 ≤ h) (hn' : 0 ≤ p)
    (hp : 2*(Column.f:ℝ) - 3*wi*h ≤ p) (hr : h/2 ≤ r)
    (he : ρ*min h 0.42 ≤ e) :
    2*(Column.f:ℝ) ≤ p + qE*h + r + e/(Column.v:ℝ) := by
  obtain ⟨_,h₁,h₂,h₃,_,_,h₄⟩ := double_values
  have hs : 0.25*min h 0.42 ≤ e/(Column.v:ℝ) := by
    rw [le_div_iff₀ v_pos,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h₃ (le_min hn (by norm_num))).trans he
  rcases le_total h 0.42 with ha|ha
  · rw [min_eq_left ha] at hs
    linarith only [hp,hr,hs,mul_le_mul_of_nonneg_right h₁ hn]
  rw [min_eq_right ha] at hs
  linarith only [hn',hr,hs,h₄,ha,mul_le_mul_of_nonneg_right h₂ hn]

theorem double_credit (B : q.BlockTrees) (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : q.relevant J) (ht : (q.terminals J).card = 2) (hs : (q.strings J).card = 2) :
    2*(Column.f:ℝ) - 3*wi*q.hardLoss J ≤ q.pressureCredit J := by
  have hz : q.cycles J = 1 := by have := parallel_rank B hj ht; omega
  have hp := (q.circuit J).pressure_strings hj
  rw [hs,hz,Nat.cast_one,Nat.cast_ofNat] at hp
  have hw := weight_limits.1.trans weight_limits.2.1
  have he := q.terminal_credit J hw le_rfl
  rw [ht,Nat.cast_ofNat,max_eq_left (sub_nonneg.mpr weight_limits.2.1)] at he
  linarith only [double_values.1,he,mul_le_mul_of_nonneg_left hp hw,
    mul_le_mul_of_nonneg_left (q.exposure hx hq hj.1) hw]

theorem PriceRun.double_reduction (P : PriceRun S B) (A : RegionalDirections B P.tree)
    (G : Edges n) (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hp : A.Parallel) (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hs : (q.strings J).card = 2) (hu : q.marked J = ∅)
    (hr : q.hardLoss J/2 ≤ A.unused G J + B.refund J)
    (he : ρ*min (q.hardLoss J) 0.42 ≤ A.premiumGap G S.book P.labels J) :
    P.remainingPrice A G J ≤ 0 := by
  have hz : q.cycles J = 1 := by have := parallel_rank B hj ht; omega
  have h := P.parallel_net A G hS hp hj ht
  rw [allMarks,hu,sum_empty,mul_zero,hz,Nat.cast_one] at h
  have hc := double_scalar (q.hard_nn hx J) (q.pressureCredit_nn J)
    (double_credit B hx hq hj ht hs) hr he
  unfold remainingPrice xp
  linarith only [h,hc,q.direct_nonneg hx hq hj.1]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.double_reduction
