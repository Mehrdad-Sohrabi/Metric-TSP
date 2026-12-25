import Reservations.PathTerminalAccount

/-! # No above-interval pair is used by two principal witnesses -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def pointsTo (U V : Piece n) := ∃ s ∈ q.steps, s.U = U ∧ V ∈ s.C
def forward (U V : Piece n) := if q.pointsTo U V then R.above U V else 0

theorem pointsTo_antisymm (h : q.pointsTo U V) : ¬q.pointsTo V U := by
  obtain ⟨s,hs,rfl,hv⟩ := h
  rintro ⟨t,ht,rfl,hu⟩
  have h₁ := Step.rest_iff.mp ((q.selected _ hs).toAvailable.C_sub hv)
  have h₂ := Step.rest_iff.mp ((q.selected _ ht).toAvailable.C_sub hu)
  by_cases hn : s = t
  · subst t
    exact h₁.2 (mem_insert_self _ _)
  rcases q.order s hs t ht hn with h|h
  · exact (Step.rest_iff.mp (h h₂.1)).2 (mem_insert_self _ _)
  exact (Step.rest_iff.mp (h h₁.1)).2 (mem_insert_self _ _)

theorem forward_nn (hx : x ∈ subtourLP n) (hu : U ∈ R.children) (hv : V ∈ R.children) :
    0 ≤ q.forward U V := ite_nonneg (R.above_nn hx hu hv) le_rfl

theorem forward_pair (hx : x ∈ subtourLP n) (hu : U ∈ R.children) (hv : V ∈ R.children) :
    q.forward U V + q.forward V U ≤ R.above U V := by
  unfold forward
  rw [R.above_symm V U]
  by_cases h : q.pointsTo U V
  · rw [ite_eq_left h,ite_eq_right (q.pointsTo_antisymm h),add_zero]
  rw [ite_eq_right h,zero_add]
  split
  · exact le_rfl
  exact R.above_nn hx hu hv

theorem frontier_at (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    frontier R s ≤ ∑ V ∈ R.children, q.forward s.U V := by
  have h := q.selected s hs
  have sub := h.toAvailable.C_sub.trans (s.rest_sub.trans h.sub)
  refine (le_of_eq ?_).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ hv _ => q.forward_nn hx (h.sub h.left) hv))
  exact sum_congr rfl fun V hv =>
    (ite_eq_left (show q.pointsTo s.U V from ⟨s,hs,rfl,hv⟩)).symm

theorem frontier_once (hx : x ∈ subtourLP n) :
    q.frontierCost ≤ ∑ U ∈ R.children, ∑ V ∈ R.children, q.forward U V := by
  rw [q.decompose]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ hu =>
    sum_nonneg fun _ hv => q.forward_nn hx (q.final_sub hu) hv) ?_
  refine sum_le_sum fun s hs => le_add_of_le_of_nonneg (q.frontier_at hx hs) ?_
  have h := q.selected s hs
  exact sum_nonneg fun _ hv => q.forward_nn hx (h.sub h.right) hv

theorem frontier_twice (hx : x ∈ subtourLP n) : 2*q.frontierCost ≤ R.twice := by
  refine le_trans (mul_le_mul_of_nonneg_left (q.frontier_once hx) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have he : (∑ U ∈ R.children, ∑ V ∈ R.children, q.forward U V) =
      ∑ U ∈ R.children, ∑ V ∈ R.children, q.forward V U := sum_comm
  rw [two_mul]
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun V hv => q.forward_pair hx hu hv

end Reservations.Bands.Region.Schedule
