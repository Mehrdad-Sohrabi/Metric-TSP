import Reservations.PathDescendants

/-!
# Section 6.2, the exact premium of a label in original units

The coefficients are 1/h - 1 on the excess and B/h on ordinary
incidence. Each selected adjacency uses one common premium fund
for both prescriptions and the subsequent search.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region.Schedule Grid Paths.Global Paths.Search Route
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) {R : d.Region} {e : Label n}

def exactPremium (e : Label n) :=
  c e - basePrice d.u (meetPrice c e) +
    (1/Paths.Search.threshold-1)*max 0 (c e-(Column.mu:ℝ)*basePrice d.u (meetPrice c e)) +
    (1/Paths.Search.threshold)*L.incidenceFee e

def exactFunds (e : Label n) := L.exactPremium e * x e

theorem exactFunds_nn (hc : IsMetric c) (he : e ∈ edgeFinset n) : 0 ≤ L.exactFunds e := by
  have h : 0 ≤ 1/Paths.Search.threshold-1 := sub_nonneg.mpr ((one_le_div threshold_pos).mpr
    (threshold_gap.trans (sub_le_self _ eta_nn)))
  exact mul_nonneg (add_nonneg (add_nonneg
    (sub_nonneg.mpr ((base_bounds (shift_ok d) (meet_nn hc he)).1.trans (meet_le c he)))
    (mul_nonneg h (le_max_left _ _)))
    (mul_nonneg (one_div_nonneg.mpr threshold_pos.le) (L.incidenceFee_nn e))) (hx.1 e)

theorem exactFunds_total (K : Labels n) :
    (∑ e ∈ edgeFinset n, L.exactFunds e) = lpCost c x - mergeGap c x K d.u -
      (∑ e ∈ K, basePrice d.u (c e)) + (1/Paths.Search.threshold-1)*overprice c x d.u +
      (Column.B:ℝ)/Paths.Search.threshold * L.QO := by
  unfold exactFunds exactPremium
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib]
  rw [← mul_sum,← mul_sum,← mul_sum,L.incidenceFee_total]
  unfold mergeGap lpCost overprice
  ring

variable (chords : ∀ R, Labels (L.localPlan R).final.card)

theorem quoted_available (hc : IsMetric c) (he : Internal R.children e) :
    let Q := (L.quoted chords R).book
    R.price*(Q.a e+Q.u e/Paths.Search.threshold) ≤ L.exactPremium e := by
  let S := L.quoted chords R
  let Q := S.book
  have hp : 0 < R.price := d.positive _
  have hu : R.price * Q.u e = max 0 (c e - (Column.mu:ℝ)*R.price) + R.price*S.tracking e := by
    change R.price * (max 0 (c e / R.price - (Column.mu:ℝ)) + S.tracking e) = _
    rw [mul_add,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_sub,mul_div_cancel₀ _ hp.ne',mul_comm R.price (Column.mu:ℝ)]
  have h : R.price*(1+Q.a e+Q.u e) = c e + R.price*S.tracking e :=
    (L.localPlan R).label_price S.chords S.tracking S.nonneg e
  have ht : R.price*S.tracking e ≤ L.incidenceFee e := L.descendant_limit he
  change R.price*(Q.a e+Q.u e/Paths.Search.threshold) ≤ _
  rw [exactPremium,(mem_filter.mp (Schedules.owner hc he)).2.1]
  have ht' := mul_le_mul_of_nonneg_left ht (one_div_nonneg.mpr threshold_pos.le)
  have hu' := congrArg (fun r : ℝ => 1/Paths.Search.threshold*r) hu
  simp only [div_eq_mul_inv] at hu' ht' ⊢
  linarith only [h,hu,hu',ht']

theorem final_available (hc : IsMetric c) {i : Label (L.localPlan R).final.card}
    (hi : i ∈ (L.localPlan R).F) :
    R.price*(L.quoted chords R).book.available x i ≤
      ∑ e ∈ labels (L.localPlan R).U i, L.exactFunds e := by
  rw [Book.available,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [mul_left_comm,exactFunds,mul_comm _ (x e)]
  exact mul_le_mul_of_nonneg_left (L.quoted_available chords hc
    (((L.localPlan R).final_internal hi he).weaken (L.localPlan R).final_sub)) (hx.1 e)

end Reservations.Bands.Schedules
