import Reservations.PairPremium

/-!
# Common portions before clearing

A single ledger determines the common deficit, the mid-link credit,
the fixed credit and the sum of cheapest prices. Portions are pointwise
bounded by the original LP, with zero use on every reserved pair bundle.
-/
noncomputable section
namespace Reservations.Grid
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Column Bands.Schedules
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)}

structure Portions (L : D.Schedules hx) (K₀ : Finset (Label n)) where
  count : ℕ
  s : Fin count → ℝ
  π : Fin count → ℝ
  least : Fin count → Label n
  portions : Fin count → Vec n
  mid : Finset (Fin count)
  pos : ∀ i, 0 ≤ s i
  price : ∀ i, c (least i) = s i + s i * π i
  cap : ∀ i, π i ≤ (rho:ℝ)
  tree : (∑ i, s i) = ∑ e ∈ K₀, basePrice D.u (c e)
  nn : ∀ i e, 0 ≤ portions i e
  used : ∀ e, (∑ i, portions i e) ≤ mass x e
  each : ∀ i, (∑ e, portions i e) ≤ 1
  allowed : ∀ i e, 0 < portions i e → labelPrice c D.u e = s i ∧ c (least i) ≤ c e
  free : ∀ i, ∀ e ∈ pairLabels L i, ∀ j, portions j e = 0

namespace Portions
variable (a : Portions L K₀)

def m (j : Fin a.count) := ∑ e, a.portions j e
def F := Completion.missing a.s a.m
def fix := Completion.fixedLoss a.s a.m a.π (mass x) c (labelPrice c D.u) a.portions
def midLoss := ∑ i ∈ a.mid, a.s i*(1-a.m i)*((rho:ℝ)-a.π i)
def cheapest := ∑ i, c (a.least i)

theorem fixed (W : Realized L T) (hc : IsMetric c) :
    a.midLoss + atSites L W.fixedLabel ≤ a.fix := by
  unfold fix Completion.fixedLoss midLoss
  apply add_le_add
  · refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
    exact mul_nonneg (mul_nonneg (a.pos i) (sub_nonneg.mpr (a.each i)))
      (sub_nonneg.mpr (a.cap i))
  · exact fixed_premium W hc _ a.used (fun i e he => sum_eq_zero fun j _ => a.free i e he j)
      (fun e => sum_nonneg fun j _ => a.nn j e)

theorem common (unit : lpCost c x = 1) :
    a.cheapest ≤ 1 - mergeGap c x K₀ D.u + (rho:ℝ)*a.F - a.fix := by
  refine Completion.cheapest_total a.s a.m a.π (fun i => c (a.least i))
    (mass x) c (labelPrice c D.u) a.portions a.price (fun _ => rfl) a.nn a.allowed ?_ ?_
  · rw [weighted_mass,a.tree,mergeGap]
    unfold labelPrice
    ring
  · exact (weighted_mass _).trans unit

theorem upper (hc : IsMetric c) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K₀) :
    a.cheapest ≤ Cover.mu := by
  have hs : (∑ e ∈ K₀, c e) ≤ 1 := by
    rcases K₀.eq_empty_or_nonempty with eq|⟨e,he⟩
    · simp [eq]
    exact (le_add_of_nonneg_right (hc.nonneg e)).trans
      ((mst_edge_bound ht hc.nonneg hx he).trans_eq unit)
  have hh : ∑ i, a.s i ≤ 1 := by
    rw [a.tree]
    exact (sum_le_sum fun e _ => (base_bounds (shift_ok D) (hc.nonneg e)).1).trans hs
  have hm : (mu:ℝ) = Cover.mu := by norm_num [mu,rho,Cover.mu]
  calc
    _ ≤ ∑ i, (mu:ℝ)*a.s i := by
      refine sum_le_sum fun i _ => ?_
      rw [a.price,mu_eq]
      linear_combination mul_le_mul_of_nonneg_left (a.cap i) (a.pos i)
    _ ≤ _ := by
      rw [← mul_sum,← hm]
      exact mul_le_of_le_one_right (one_pos.trans mu_gt).le hh

end Portions
end Reservations.Grid
