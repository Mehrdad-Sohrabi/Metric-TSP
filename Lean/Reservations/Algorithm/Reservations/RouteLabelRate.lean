import Reservations.RoutePairFunds
import Reservations.PathRestrict

/-! # Actual label prices on the prescribed and searched adjacencies -/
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
variable (R : d.Region)
  {i : Label (L.localPlan R).final.card}

def addOn (i : Label (L.localPlan R).final.card) :=
  Bands.least (L.pathTariff R) (labels (L.localPlan R).U i) - R.price

def creditAt (i : Label (L.localPlan R).final.card) :=
  ∑ e ∈ labels (L.localPlan R).U i, L.funds e

def limitPrice (R : d.Region) := ((Column.rho:ℝ)+2*toll)*R.price

theorem limitPrice_nn (R : d.Region) : 0 ≤ limitPrice R :=
  mul_nonneg (add_nonneg rho_pos.le (mul_nonneg (by norm_num) toll_pos.le)) (d.positive R.level).le

theorem addOn_bounds (hi : i ∈ (L.localPlan R).F) :
    0 ≤ L.addOn R i ∧ L.addOn R i ≤ limitPrice R := by
  let q := L.localPlan R
  obtain ⟨b,hb,hm⟩ := q.label_upper hi
  refine ⟨sub_nonneg.mpr (Region.Step.least_lower ⟨b,hb⟩
    (fun _ he => (q.final_internal hi he).weaken q.final_sub) (L.path_tag R)),?_⟩
  have hh : c b < R.price*(Column.mu:ℝ) := hm
  rw [Grid.mu_eq] at hh
  have hu := (least_le (c := L.pathTariff R) hb).trans ((L.path_tag R).low b)
  unfold addOn limitPrice
  linarith only [hh,hu]

theorem label_sum (hi : i ∈ (L.localPlan R).F) :
    (∑ e ∈ labels (L.localPlan R).U i, x e) = Incidence.mass x (L.localPlan R).U i := by
  induction i using Sym2.ind
  exact sum_betweenEdges x ((L.localPlan R).adjacency_apart _ _ hi)

theorem label_owned (hc : IsMetric c) (hi : i ∈ (L.localPlan R).F) :
    labels (L.localPlan R).U i ⊆ owners R :=
  fun _ h => Schedules.owner hc (((L.localPlan R).final_internal hi h).weaken
    (L.localPlan R).final_sub)

theorem price_floor (hi : i ∈ (L.localPlan R).F) (e) (he : e ∈ labels (L.localPlan R).U i) :
    L.addOn R i ≤ c e - R.price + L.tax e := by
  have hv := L.track_label (((L.localPlan R).final_internal hi he).weaken (L.localPlan R).final_sub)
  unfold addOn
  linarith only [(least_le he).trans hv]

theorem funded_search (hc : IsMetric c) (hi : i ∈ (L.localPlan R).F) :
    L.addOn R i * Incidence.mass x (L.localPlan R).U i ≤ L.creditAt R i := by
  rw [← L.label_sum R hi]
  exact L.fund_linear (L.label_owned R hc hi) (L.price_floor R hi)

theorem funded_fixed (hc : IsMetric c) (hq : (L.localPlan R).Full)
    (hi : i ∈ (L.localPlan R).heavyEdges) :
    L.addOn R i ≤ L.creditAt R i +
      (Column.rho:ℝ)*R.price*(1-(L.localPlan R).cap i) := by
  have he := (mem_filter.mp hi).1
  have hm : (Column.h:ℝ) ≤ ∑ e ∈ labels (L.localPlan R).U i, x e := by
    rw [L.label_sum R he]
    exact (L.localPlan R).prescribed_bound hx hq _ (mem_union.mpr (.inl hi))
  have h := L.fund_full (L.label_owned R hc he) (L.price_floor R he) (L.addOn_bounds R he).1 hm
  rw [L.label_sum R he] at h
  exact h

end Schedules

end Reservations.Bands
