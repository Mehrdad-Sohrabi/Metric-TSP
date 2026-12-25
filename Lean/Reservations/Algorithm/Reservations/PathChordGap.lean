import Reservations.PathWeightGains

/-!
# Section 6.3, the premium shortfall of the thirds choice

The outstanding predecessor term on a clean block is at most the
difference between ζ and one third times its eligible weight. The
two-color choice can absorb the difference whenever the outward
chords have at most 28 percent of that weight.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}

theorem third_difference : (1:ℝ)/3 ≤ ζ ∧ ζ ≤ 0.36 ∧
    2*(Column.f:ℝ) ≤ ζ*(2*(Column.f:ℝ)+Column.fH+Column.theta) := by
  norm_num [ζ,Column.zeta,Column.mu,Column.rho,Column.f,Column.fH,Column.theta]

theorem test_eligible_nn (q : Schedule R R.children) (T J G) : 0 ≤ q.eligibleSum T J G :=
  sum_nonneg fun _ _ => ite_nonneg (q.prize_nn _ _ _) le_rfl

theorem OrientedBlock.premium_gap (b : q.OrientedBlock J H T) (G : Edges n)
    (Q : Book q.F q.U) (l : Label q.final.card → Label n)
    (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    b.premiumRemainder G Q l ≤ (ζ - 1/3)*q.eligibleSum T J G := by
  have hn := sub_nonneg.mpr third_difference.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.positive_le G hx hj) hn)
  rw [b.positive_total G hx hj,mul_comm,sum_mul]
  refine sum_le_sum fun e _ => ?_
  have hw : 0 ≤ b.predecessorWeight G e := ite_nonneg (le_max_left _ _) le_rfl
  exact mul_le_mul_of_nonneg_left (max_le hn
    (by linarith only [min_le_left ρ (Q.premium (l e))])) hw

theorem edited_gap {M C g : ℝ} (hm : 0 ≤ M) (hg : 0 ≤ g) (hc : C ≤ 0.28*M) :
    ζ*(M-(2*(Column.f:ℝ)+Column.fH+Column.theta))-g ≤
      (M-4*(Column.f:ℝ)-C)/2 := by
  linarith only [mul_le_mul_of_nonneg_right third_difference.2.1 hm,
    third_difference.2.2,hg,hc]

theorem unedited_gap {E Z C u : ℝ} (he : 0 ≤ E) (hz : 0 ≤ Z)
    (hc : C ≤ 0.28*E) (hu : u ≤ (ζ-1/3)*E) :
    u-ζ*Z + E/3 ≤ (E-C)/2 := by
  linarith only [hu,hc,mul_le_mul_of_nonneg_right third_difference.2.1 he,mul_nonneg zeta_nn hz]

end Reservations.Bands.Region.Schedule
