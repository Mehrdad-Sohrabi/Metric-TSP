import Reservations.PathScore

/-!
# The selected path comparison
The same selected set pays the recovered triangle inequality, the soft
exclusions and the graph repair bill for the original metric.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1600000

variable {n : ℕ} {P : Problem} {L : Layout P} {B : Line L n} {g : Geometry P}
  {s : ℝ} {c x : Vec n} {A : Finset ℕ} {i : P.Vertex}

namespace Prices
variable (H : Prices B g s c x)

theorem all_fees (g : Geometry P) (A : Finset ℕ) :
    (∑ i, activeFee g A i) =
    ∑ e : P.Soft, if e.val.1 ∈ A ∧ e.val.2 ∈ A then P.penalty e.val.1 e.val.2 else 0 := by
  unfold activeFee
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (g.owner e)]
  · simp [both,fee]
  · intro i _ hi
    exact ite_eq_right fun h => hi h.2.symm
  · simp

theorem selected_sum (h : P.stable A) (f : ℕ → ℝ) :
    (∑ i : P.Vertex, if i.val ∈ A then f i.val else 0) = ∑ i ∈ A, f i := by
  rw [← sum_subtype P.vertices (fun _ => Iff.rfl) (fun i => if i ∈ A then f i else 0),
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h.1]

def spent (A : Finset ℕ) :=
  ∑ i : P.Vertex, if i.val ∈ A then H.tracking i else 0

theorem score_covered (hc : IsMetric c) (hx : x ∈ subtourLP n) (h : P.stable A) :
    s*P.score A ≤ (∑ i ∈ A, (B.strings h).saving c x i) + H.spent A := by
  rw [score,← all_fees g A,← sum_sub_distrib,mul_sum,
    ← selected_sum h ((B.strings h).saving c x),spent,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact H.local_score hc hx h hi
  · rw [add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos H.positive.le (sub_nonpos.mpr (fee_nn _ _ _))

def bound (A : Finset ℕ) :=
  cost c B.whole + lpCost c x/2 + H.spent A +
    s*((∑ i, g.reserve i) + (∑ e, g.covered e) - ζ * (∑ i, g.w i))

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (he : ∀ i ∈ P.vertices, Even (crossings (B.cell i) B.fixed))
    (hf : ∀ e ∈ B.whole, ¬ e.IsDiag) (hconn : (support B.whole).Connected) :
    ∃ A, P.stable A ∧ (∀ A', P.stable A' → P.score A' ≤ P.score A) ∧ TourAt c (H.bound A) := by
  obtain ⟨A,h,hmax,ht⟩ := g.selection
  obtain ⟨v,w,hw,hprice⟩ := B.visit hn hc hx h (fun i hi => he i (h.1 hi)) hf hconn
  refine ⟨A,h,hmax,v,w,hw,?_⟩
  unfold bound
  linarith only [hprice,H.score_covered hc hx h,mul_le_mul_of_nonneg_left ht H.positive.le]

end Prices
end Reservations.Paths.Polygon.Problem
