import Reservations.PathAdvancePairSavings

/-! # The higher end payment for distinct first ordinary neighbors -/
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

def stackedEnds : Prop :=
  ∃ U ∈ A.skipped, A.peer U ∈ q.marked J ∧ U ∈ A.reversals.image A.peer

theorem distinct_losses (hx : x ∈ subtourLP n) (p : Piece n → Piece n)
    (hp : ∀ W ∈ q.marked J \ q.isolates J, p W ∈ A.skipped ∧ A.peer (p W) = W)
    (apart : ¬A.stackedEnds) :
    2*(∑ W ∈ q.marked J \ q.isolates J, q.loss (p W)) +
      (∑ U ∈ A.reversals, q.loss (A.peer U)) ≤ 2*q.hardLoss J := by
  let E := q.marked J \ q.isolates J
  let I := A.reversals.image A.peer
  have sub : I ⊆ J ∩ q.ordinary := image_subset_iff.mpr fun _ hu => (A.reverse hu).owner
  have le : (∑ U ∈ A.reversals, q.loss (A.peer U)) ≤ 2 * ∑ W ∈ I, q.loss W := by
    rw [mul_sum,←sum_fiberwise_of_maps_to (g:=A.peer)
      (show ∀ U ∈ A.reversals, A.peer U ∈ I from fun _ hu => mem_image_of_mem _ hu)
      (fun U => q.loss (A.peer U))]
    refine sum_le_sum fun L hl => ?_
    have eq (V) (hv : V ∈ A.reversals.filter fun U => A.peer U = L) :
        q.loss (A.peer V) = q.loss L := congrArg _ (mem_filter.mp hv).2
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.tip_degree (sub hl))
      (q.loss_nn hx (q.ordinary_final (mem_inter.mp (sub hl)).2))
  have disj : Disjoint (E.image p) I := by
    refine disjoint_left.mpr fun V hv h => ?_
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hv
    exact apart ⟨p W,(hp W hw).1,(hp W hw).2.symm ▸ (mem_sdiff.mp hw).1,h⟩
  have inj : Set.InjOn p (↑E : Set (Piece n)) :=
    fun W hw V hv eq => (hp W hw).2.symm.trans ((congrArg A.peer eq).trans (hp V hv).2)
  have total : (∑ W ∈ E.image p ∪ I, q.loss W) ≤ q.hardLoss J := by
    rw [q.hard_eq M.path.rel,blockLosses]
    refine sum_le_sum_of_subset_of_nonneg (union_subset (image_subset_iff.mpr ?_) sub)
      (fun _ hw _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hw).2))
    exact fun W hw => (A.picked (mem_sdiff.mp (hp W hw).1).1).owner
  rw [sum_union disj,sum_image inj] at total
  unfold E at total
  linarith only [le,total]

theorem high_reserve (zero : q.cycles J = 0) (hx : x ∈ subtourLP n) (hq : q.Full)
    (tight : A.unusedTurns < 0.00955) (apart : ¬ A.stackedEnds) :
    0.065*q.endHeight J ≤ A.lossReserve := by
  obtain ⟨p,hp⟩ := A.assigned_ends hx hq tight
  have hj := M.path.rel
  have huse (W) (hw : W ∈ q.marked J \ q.isolates J) :
      p W ∈ usable R.graph J W ∧ p W ∈ q.ordinary := by
    have a := A.picked (mem_sdiff.mp (hp W hw).1).1
    have link := usable_symm (mem_inter.mp a.owner).1 a.usable_link
    rw [(hp W hw).2] at link
    exact ⟨link,(mem_inter.mp a.owner).2⟩
  have bill := (q.ends_paid hx hq hj.1 (q.marked J \ q.isolates J) p
    (fun W hw => ⟨(mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2
      (mem_filter.mpr ⟨q.mark_terminal_base J (mem_sdiff.mp hw).1,h⟩),huse W hw⟩)).2
  rw [←mul_sum,sum_add_distrib,←mul_sum] at bill
  have rates : (0.131:ℝ) ≤ qE ∧ 0.2*(Paths.Price.bp:ℝ) ≤ 0.0655 := by
    norm_num [qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,
      Column.v,Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.f,Paths.Price.bp,Paths.Price.eps]
  have rev : 0 ≤ ∑ U ∈ A.reversals, q.loss (A.peer U) :=
    sum_nonneg fun _ hu => q.loss_nn hx (q.ordinary_final (mem_inter.mp (A.reverse hu).owner).2)
  have first : 0 ≤ ∑ W ∈ q.marked J \ q.isolates J, q.loss (p W) :=
    sum_nonneg fun _ hw => q.loss_nn hx (q.ordinary_final (huse _ hw).2)
  have ex : 0 ≤ ∑ W ∈ q.marked J \ q.isolates J, (cutSum x W-2) :=
    sum_nonneg fun _ hw => R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj.1).1
      (mem_filter.mp (mem_sdiff.mp hw).1).1))
  unfold lossReserve endHeight
  linarith only [bill,ex,first,A.distinct_losses hx p hp apart,A.marked_far zero hx hq,
    mul_le_mul_of_nonneg_right rates.1 (q.hard_nn hx J),
    mul_le_mul_of_nonneg_right rates.2 rev]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.high_reserve
