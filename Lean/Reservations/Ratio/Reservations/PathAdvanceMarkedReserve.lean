import Reservations.PathAdvanceMarkedTip
import Reservations.PathAdvanceMarkedIncidence

/-! # The marked-end deduction on the same assignment as the reverse tests -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)

theorem marked_far (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ M.traceSingles, A.cost U) +
      0.1*(∑ W ∈ q.marked J \ q.isolates J, (cutSum x W - 2)) ≤
    ∑ V ∈ J \ q.isolates J, unitVa x V := by
  have sub (U) (hu : U ∈ M.traceSingles) : A.far U ∈ J \ q.isolates J :=
    mem_sdiff.mpr ⟨A.far_mem hu,(A.segment U hu).apart⟩
  have eq : (J \ q.isolates J).filter (fun W => W ∈ q.marked J) = q.marked J \ q.isolates J := by
    ext W
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(mem_filter.mp h.1).1,h.2⟩,h.1⟩⟩
  rw [← sum_fiberwise_of_maps_to (g:=A.far) sub A.cost,←eq,sum_filter,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  split
  next marked =>
    have vanish (U) (hu : U ∈ M.traceSingles.filter fun U => A.far U = W) : A.cost U = 0 := by
      obtain ⟨us,eq'⟩ := mem_filter.mp hu
      exact (A.arrow us).marked_debit (A.segment U us) zero hx hq (A.clear U us) (eq'.symm ▸ marked)
    rw [sum_eq_zero vanish,zero_add]
    have he := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp marked).2.1).1).2.2.2.2.1
    have nn := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp M.path.rel.1).1
      (mem_sdiff.mp hw).1))
    unfold unitVa
    change cutSum x W - 2 ≤ (Column.y:ℝ) at he
    apply le_min <;> norm_num [Paths.Price.eps,Column.f,Column.y] at he ⊢ <;> linarith only [he,nn]
  rw [mul_zero,add_zero]
  exact A.far_cap zero hx (mem_sdiff.mp hw).1

theorem marked_allowance (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full) :
    0.038*q.endHeight J + 0.2*(Paths.Price.bp:ℝ)*(∑ U ∈ A.reversals, q.loss (A.peer U)) +
      0.8*(∑ U ∈ M.traceSingles, A.cost U) ≤
    qE*q.hardLoss J + 0.8*(∑ V ∈ J \ q.isolates J, unitVa x V) := by
  choose! p hp using fun W (hw : W ∈ q.marked J \ q.isolates J) => end_first hw
  have hj := M.path.rel
  have bill := (q.ends_paid hx hq hj.1 (q.marked J \ q.isolates J) p
    (fun W hw => ⟨(mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2
      (mem_filter.mpr ⟨q.mark_terminal_base J (mem_sdiff.mp hw).1,h⟩),hp W hw⟩)).1
  rw [← sum_div,← mul_sum,sum_add_distrib,← mul_sum] at bill
  have rates : (0.131:ℝ) ≤ qE ∧ 0.2*(Paths.Price.bp:ℝ) ≤ 0.0655 := by
    norm_num [qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,
      Column.v,Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.f,Paths.Price.bp,Paths.Price.eps]
  have rev : 0 ≤ ∑ U ∈ A.reversals, q.loss (A.peer U) :=
    sum_nonneg fun _ hu => q.loss_nn hx (q.ordinary_final (mem_inter.mp (A.reverse hu).owner).2)
  have ex : 0 ≤ ∑ W ∈ q.marked J \ q.isolates J, (cutSum x W-2) :=
    sum_nonneg fun _ hw => R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj.1).1
      (mem_filter.mp (mem_sdiff.mp hw).1).1))
  unfold endHeight
  linarith only [bill,ex,A.marked_loss hx p hp,A.marked_far zero hx hq,
    mul_le_mul_of_nonneg_right rates.1 (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right rates.2 rev]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.marked_allowance
