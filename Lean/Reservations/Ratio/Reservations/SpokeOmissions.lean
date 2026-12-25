import Reservations.SpokeCake

/-!
# Turning a scheduled switch tour into the comparison (S5)

The benchmark charges represented sites and pays one displaced
link for each spoke beyond the first at these sites. All counts
refer to the same network.
-/
noncomputable section
namespace Reservations.Spokes.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence
set_option maxHeartbeats 1600000
variable {ι κ : Type*} {n m k : ℕ} {h u : ℝ} {c x d : Vec n}
variable (N : Network ι κ k h) (S : Grid.SpokePlan x d m k)

/-- This expression removes the premium assigned to each actual spoke
and the excess increase of the altered internal trees. -/
def remaining (u : ℝ) :=
  let M := S.template
  cost d M.full - (∑ i, both (M.rate x i) (d (M.alt i)) (d (M.a i)) (d (M.b i))) -
    u*(∑ e ∈ N.forest, (1+N.premium e)) -
    u*(∑ j, h/2*S.replace.excessRise j x)

def reference (u : ℝ) (removed represented : ℕ) (charges : ℝ) :=
  N.remaining S u + u*(removed*(1+h) + represented - charges)

def contribution (selected : ℕ) (charges : ℝ) := N.needed - selected*h - charges

theorem gain (hu : 0 ≤ u) (time : S.s = N.time)
    (hs : N.Timely) (hc : N.Bounded) (price : ∀ j, S.unit j = u)
    (level : ∀ j, S.h j = h)
    {removed represented selected : ℕ} (count : removed + represented = N.forest.card)
    (smaller : represented ≤ selected) (charges : ℝ) :
    S.net + u*N.contribution selected charges ≤ N.reference S u removed represented charges := by
  have nd := N.schedule_bound hs hc
  have cnt : (removed:ℝ) + represented = N.forest.card := by exact_mod_cast count
  have sn : (represented:ℝ) ≤ selected := by exact_mod_cast smaller
  have small := mul_le_mul_of_nonneg_right sn N.width
  have widths : (∑ e ∈ N.forest, (1+N.premium e)) + N.room =
      (N.forest.card:ℝ)*(1+h) := by
    rw [room,← sum_add_distrib]
    rw [show (∑ e ∈ N.forest, (1+N.premium e+(h-N.premium e))) =
        ∑ _ ∈ N.forest, (1+h) by exact sum_congr rfl fun _ _ => by ring]
    rw [sum_const,nsmul_eq_mul]
  have calc₀ : (∑ e ∈ N.forest, (1+N.premium e)) + (N.needed - selected*h - charges)
      ≤ (removed*(1+h) + represented - charges) + N.bonus := by
    rw [← cnt] at widths
    linarith only [widths,nd,small]
  have eq : (∑ j, S.unit j * (S.h j / 2 * S.replace.excessRise j x +
        (2-0.734)*(S.h j-S.s j)/0.734)) =
      u*((∑ j, h/2*S.replace.excessRise j x) + N.bonus) := by
    simp only [price,level,time,← mul_sum,sum_add_distrib,bonus]
  dsimp only [Grid.SpokePlan.net,contribution,reference,remaining]
  rw [eq]
  linear_combination mul_le_mul_of_nonneg_left calc₀ hu

theorem s5 (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    (hd : ∀ e, c e ≤ d e)
    (hu : 0 ≤ u) (time : S.s = N.time)
    (hs : N.Timely) (cap : N.Bounded) (price : ∀ j, S.unit j = u)
    (level : ∀ j, S.h j = h)
    {removed represented selected : ℕ} (count : removed + represented = N.forest.card)
    (smaller : represented ≤ selected) (charges : ℝ) :
    TourAt c (N.reference S u removed represented charges + 1/2 - u*N.contribution selected charges) :=
  (S.tour hn hc hx unit hd).mono (by
    linarith only [N.gain S hu time hs cap price level count smaller charges])

end Reservations.Spokes.Network
