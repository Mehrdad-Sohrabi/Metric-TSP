import Reservations.Realization

/-!
# Auditing the statement of the integrality ratio

The ratio uses an infimum in the denominator and includes only positive LP
optima. This file proves a two-way equivalence with a bound on Hamiltonian
cycles at every feasible subtour point, including the case of cost zero.
-/
noncomputable section
namespace Reservations.Review
open TSPGap RecursiveTSP

/-- The tour estimate before rounding the factor to twelve decimal places. -/
def AllSizes : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (c x : Vec n), IsMetric c → x ∈ subtourLP n →
    TourAt c (uniform * lpCost c x)

private theorem ratioSetBounded : BddAbove (ratios Set.univ) := by
  refine ⟨3 / 2, ?_⟩
  rintro _ ⟨n, _, hn, c, hc, hp, rfl⟩
  exact (div_le_iff₀ hp).mpr ((size_opt hn hc).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hp.le))

/-- At positive LP cost we use the ratio bound. A zero optimum is handled
by the size-dependent tour estimate, without dividing by zero. -/
theorem ratio_iff_all (r : ℝ) (hr : 0 < r) :
    integralityRatio Set.univ ≤ r ↔
      ∀ {n : ℕ}, 3 ≤ n → ∀ (c x : Vec n), IsMetric c → x ∈ subtourLP n →
        TourAt c (r * lpCost c x) := by
  constructor
  · intro bound n hn c x hc hx
    have hnn : ∀ y ∈ lpValues c, 0 ≤ y := by
      rintro _ ⟨z,hz,rfl⟩
      exact lp_nn hc hz
    have hopt : lpOpt c ≤ lpCost c x :=
      csInf_le (show BddBelow (lpValues c) from ⟨0,hnn⟩)
        (show lpCost c x ∈ lpValues c from ⟨x,hx,rfl⟩)
    have optimum : tourOpt c ≤ r * lpOpt c := by
      rcases (show 0 ≤ lpOpt c from le_csInf (lp_nonempty hn c) hnn).eq_or_lt with hz|hp
      · have t := size_opt hn hc
        rw [← hz, mul_zero] at t ⊢
        exact t
      · have mem : tourOpt c / lpOpt c ∈ ratios Set.univ :=
          ⟨n,Set.mem_univ _,hn,c,hc,hp,rfl⟩
        exact (div_le_iff₀ hp).mp ((le_csSup ratioSetBounded mem).trans bound)
    obtain ⟨v,w,hw,eq⟩ := attained hn hc hx
    exact ⟨v,w,hw,eq.le.trans (optimum.trans (mul_le_mul_of_nonneg_left hopt hr.le))⟩
  · intro bound
    exact ratio_le hr.le (fun _ _ hn c hc =>
      RoundsAt.opt (fun x hx => bound hn c x hc hx) hn hc hr)

theorem ratio_iff : integralityRatio Set.univ ≤ uniform ↔ AllSizes :=
  ratio_iff_all uniform uniform_pos

end Reservations.Review

#print axioms Reservations.Review.ratio_iff_all
#print axioms Reservations.Review.ratio_iff
