import Reservations.RouteLabelRate

/-! # Extending an arbitrary chosen core forest at controlled total cost -/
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
open Paths.Graphic
variable (R : d.Region)

def specified (B : (L.localPlan R).BlockTrees) :=
  ∑ i ∈ B.fixed, (1 - (L.localPlan R).cap i)

theorem augment (hc : IsMetric c) (B : (L.localPlan R).BlockTrees) :
    let q := L.localPlan R
    ∃ T, Forest T q.F ∧ B.fixed ⊆ T ∧
      (∑ i ∈ T \ B.fixed, L.addOn R i) +
        limitPrice R*(∑ s ∈ q.steps, (s.increase R:ℝ)) ≤
      limitPrice R*(q.D/2) + ∑ i ∈ q.F \ B.fixed, L.creditAt R i := by
  intro q
  let p := fun i => if i ∈ B.fixed then 0 else L.addOn R i
  have hp (i) (hi : i ∈ q.F) : 0 ≤ p i ∧ p i ≤ limitPrice R := by
    unfold p
    split
    · exact ⟨le_rfl,limitPrice_nn _⟩
    exact L.addOn_bounds R hi
  obtain ⟨g,T,ht,hk,hb⟩ := q.price_search hx (limitPrice_nn R) hp
    (empty_subset B.fixed) (by simp) (B.fixed_sub.trans B.sub)
    (fun _ hi => ite_eq_left hi) B.fixed_independent
  refine ⟨T,⟨ht.sub,ht.forest,ht.complete⟩,hk,?_⟩
  have sum : (∑ i ∈ T \ B.fixed, p i) = ∑ i ∈ T \ B.fixed, L.addOn R i :=
    sum_congr rfl fun _ hi => ite_eq_right (mem_sdiff.mp hi).2
  have reach : (∑ i ∈ q.F \ B.fixed, Incidence.mass x q.U i * g.connection i) ≤
      ∑ i ∈ q.F \ B.fixed, L.creditAt R i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hi
    have h := g.bound hf
    rw [show p i = L.addOn R i from ite_eq_right hn] at h
    have h0 : 0 ≤ Incidence.mass x q.U i :=
      le_trans (q.cap_nn hx i) (min_le_right _ _)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h h0).trans (L.funded_search R hc hf)
  rw [sum,Region.Schedule.prescribedDeficit,sum_empty,sub_zero] at hb
  linarith only [hb,reach]

theorem forest_price (hc : IsMetric c) (hq : (L.localPlan R).Full)
    (B : (L.localPlan R).BlockTrees) :
    let q := L.localPlan R
    ∃ T, Forest T q.F ∧ B.fixed ⊆ T ∧
      (∑ i ∈ T, L.addOn R i) +
        limitPrice R*(∑ s ∈ q.steps, (s.increase R:ℝ)) ≤
      (∑ i ∈ q.F, L.creditAt R i) +
        (Column.rho:ℝ)*R.price*L.specified R B + limitPrice R*(q.D/2) := by
  intro q
  obtain ⟨T,hT,hk,hc'⟩ := L.augment R hc B
  have h := sum_le_sum (s := B.fixed) fun _ hi => L.funded_fixed R hc hq (B.fixed_supported hi)
  rw [sum_add_distrib,← mul_sum] at h
  refine ⟨T,hT,hk,?_⟩
  rw [← sum_sdiff hk,← sum_sdiff (B.fixed_sub.trans B.sub),specified]
  linarith only [hc',h]

end Schedules

end Reservations.Bands
