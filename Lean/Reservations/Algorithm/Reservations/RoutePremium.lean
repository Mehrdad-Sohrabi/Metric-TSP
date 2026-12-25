import Reservations.RouteTaxGeometry

/-! # Premium and mark payments in original LP units -/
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

open Grid

def increment (e : Label n) :=
  c e - basePrice d.u (meetPrice c e) +
    1.573 * max 0 (c e - (Column.mu:ℝ)*basePrice d.u (meetPrice c e)) + 2.573 * L.tax e

def funds (e : Label n) := L.increment e * x e

def budget (R : d.Region) := ∑ e ∈ owners R, L.funds e

def rankBill (R : d.Region) := ((R.children.card-1:ℕ):ℝ)*R.price

theorem increment_nn (hc : IsMetric c) (he : e ∈ edgeFinset n) : 0 ≤ L.increment e :=
  add_nonneg (add_nonneg
    (sub_nonneg.mpr ((base_bounds (shift_ok d) (meet_nn hc he)).1.trans (meet_le c he)))
    (mul_nonneg (by norm_num) (le_max_left _ _))) (mul_nonneg (by norm_num) (L.tax_nn _))

theorem funds_nn (hc : IsMetric c) (he : e ∈ edgeFinset n) : 0 ≤ L.funds e :=
  mul_nonneg (L.increment_nn hc he) (hx.1 e)

theorem funds_total (K : Labels n) :
    (∑ e ∈ edgeFinset n, L.funds e) = lpCost c x - mergeGap c x K d.u -
      (∑ e ∈ K, basePrice d.u (c e)) + 1.573*overprice c x d.u + 2.573*toll*L.QO := by
  unfold funds increment
  simp only [add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib]
  rw [← mul_sum,← mul_sum,L.tax_total]
  unfold mergeGap lpCost overprice
  ring

theorem budget_total (hc : IsMetric c) {K : Labels n} (hK : IsKruskal (-c) K) :
    (∑ R : d.Region, (rankBill R + L.budget R)) ≤ lpCost c x - mergeGap c x K d.u +
      1.573*overprice c x d.u + 2.573*toll*L.QO := by
  have ht : (∑ R : d.Region, L.budget R) ≤ ∑ e ∈ edgeFinset n, L.funds e := by
    unfold budget
    rw [← sum_biUnion separated_owners]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ he _ => L.funds_nn hc he)
    intro e he
    obtain ⟨R,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  unfold rankBill
  rw [sum_add_distrib,d.merger_total hK hc]
  rw [L.funds_total K] at ht
  linarith only [ht]

theorem owner (hc : IsMetric c) (he : Internal R.children e) : e ∈ owners R := by
  obtain ⟨U,hu,V,hv,ne,h⟩ := he
  refine mem_filter.mpr ⟨off_label (R.children_disjoint hu hv ne) h,
    sibling_merge hc hu hv ne h,fun i hi => ?_⟩
  exact (endpoints h hi).elim (fun h => (R.mem_children.mp hu).2 h)
    (fun h => (R.mem_children.mp hv).2 h)

theorem left_payment (he : e ∈ owners R) :
    c e - R.price + L.tax e ≤ L.increment e := by
  rw [increment,(mem_filter.mp he).2.1]
  linarith only [L.tax_nn e,le_max_left (0:ℝ) (c e - (Column.mu:ℝ)*R.price)]

theorem upper_payment (he : e ∈ owners R) :
    (Column.rho:ℝ)*R.price +
      2.573 * (c e - R.price + L.tax e - (Column.rho:ℝ)*R.price) ≤ L.increment e := by
  rw [increment,(mem_filter.mp he).2.1]
  have h := le_max_right (0:ℝ) (c e - (Column.mu:ℝ)*R.price)
  rw [Grid.mu_eq] at h ⊢
  linarith only [h]

end Schedules

end Reservations.Bands
