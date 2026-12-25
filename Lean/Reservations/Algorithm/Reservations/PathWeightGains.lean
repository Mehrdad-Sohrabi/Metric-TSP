import Reservations.PathDecisionExists

/-!
# Lemma 6.3, allocating the credit and the predecessor saving

The third-share schedule suffices on a test whenever its actual
predecessor premium is at most ρ + 1/3 − ζ. The remaining surcharge
is paid only on positive unblocked tests above that price. Center
edits pay the exact manuscript allowance less two blocked ends.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}

theorem zeta_nn : 0 ≤ ζ :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.zeta)

theorem bypass_floor : ζ*(2*(Column.f:ℝ)+Column.fH+Column.theta)+3*(Column.B:ℝ)
    ≤ 1-(Column.theta:ℝ)-Column.rho := by
  have h := (Rat.cast_le (K := ℝ)).mpr Paths.Price.blocked.2.1
  push_cast at h
  unfold ζ Column.B
  push_cast
  linarith only [h]

namespace OrientedBlock
variable (b : q.OrientedBlock J H T) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n)

theorem positive_total (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    (b.bill G).unblocked = ∑ e ∈ H, b.predecessorWeight G e := by
  let F := fun U V => if Even (crossings U G) ∧ V ∈ b.dirs.tests U
    then max 0 (q.testCredit U V) else 0
  rw [b.weight_total G hx hj]
  change _ = ∑ e ∈ H, F (b.dirs.owner e) (b.dirs.peer e)
  rw [← b.dirs.sum_held F]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : Even (crossings U G)
  · simp only [F,h,true_and,HeavyDirections.weight,ite_true,testWeight]
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show b.dirs.tests U ⊆ b.dirs.held U from inter_subset_left)]
  simp [F,h,HeavyDirections.weight]

theorem positive_le (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    (b.bill G).unblocked ≤ q.eligibleSum T J G := by
  rw [b.weight_total G hx hj,eligibleSum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (inter_subset_left (s₂:=q.ordinary))
    fun U _ _ => ite_nonneg (q.prize_nn T J U) le_rfl)
  refine sum_le_sum fun U _ => ?_
  rw [HeavyDirections.weight]
  split
  · exact sum_le_sum_of_subset_of_nonneg (b.dirs.tests_sub U) (fun _ _ _ => le_max_left _ _)
  exact le_rfl

theorem bypass_nonnegative : 0 ≤ (b.bill G).dPlus :=
  sum_nonneg fun U _ => b.dirs.bypass_nn G b.bypass U

theorem pre_nonnegative : 0 ≤ b.preSaving G Q l :=
  sum_nonneg fun _ _ => mul_nonneg (ite_nonneg (le_max_left _ _) le_rfl)
    (sub_nonneg.mpr (min_le_left _ _))

def premiumRemainder := ∑ e ∈ H, b.predecessorWeight G e *
  max 0 (min ρ (Q.premium (l e)) - (ρ + 1/3 - ζ))

theorem no_premium (h : ∀ e ∈ H, 0 < b.predecessorWeight G e →
    Q.premium (l e) ≤ ρ+1/3-ζ) : b.premiumRemainder G Q l = 0 := by
  refine sum_eq_zero fun e he => ?_
  by_cases hp : 0 < b.predecessorWeight G e
  · rw [max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (h e he hp))),mul_zero]
  have hw : 0 ≤ b.predecessorWeight G e := ite_nonneg (le_max_left _ _) le_rfl
  rw [le_antisymm (le_of_not_gt hp) hw,zero_mul]

theorem regular_gain (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    ζ*((b.bill G).unblocked-(b.bill G).dPlus) ≤
      q.eligibleSum T J G / 3 + b.preSaving G Q l +
      (b.premiumRemainder G Q l - ζ*(b.bill G).dPlus) := by
  have h : ζ*(b.bill G).unblocked ≤ (b.bill G).unblocked / 3 +
      b.preSaving G Q l + b.premiumRemainder G Q l := by
    rw [b.positive_total G hx hj,mul_sum,sum_div,preSaving,premiumRemainder,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have hw : 0 ≤ b.predecessorWeight G e := ite_nonneg (le_max_left _ _) le_rfl
    unfold priorGain
    linarith only [mul_le_mul_of_nonneg_left
      (le_max_right (0:ℝ) (min ρ (Q.premium (l e)) - (ρ+1/3-ζ))) hw]
  linarith only [h,b.positive_le G hx hj]

end OrientedBlock
end Reservations.Bands.Region.Schedule
