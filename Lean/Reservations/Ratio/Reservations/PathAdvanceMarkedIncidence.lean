import Reservations.PathAdvanceEndForest

/-! # Reversed tests and marked ends use distinct ordinary incidences -/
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

theorem marked_loss (hx : x ∈ subtourLP n) (p : Piece n → Piece n)
    (hp : ∀ W ∈ q.marked J \ q.isolates J, p W ∈ usable R.graph J W ∧ p W ∈ q.ordinary) :
    (∑ W ∈ q.marked J \ q.isolates J, q.loss (p W)) +
      (∑ U ∈ A.reversals, q.loss (A.peer U)) ≤ 2*q.hardLoss J := by
  let E := q.marked J \ q.isolates J
  have apart : Disjoint E A.reversals := by
    refine disjoint_left.mpr fun W hw hu => ?_
    exact (mem_sdiff.mp (q.mark_terminal_base J (mem_sdiff.mp hw).1)).2
      (mem_inter.mp (A.picked (mem_filter.mp hu).1).owner).2
  let g := fun W => if W ∈ E then p W else A.peer W
  have data (W) (hw : W ∈ E ∪ A.reversals) : g W ∈ J ∩ q.ordinary ∧ W ∈ usable R.graph J (g W) := by
    rcases mem_union.mp hw with h|h
    · have a := hp W h
      rw [show g W = p W from ite_eq_left h]
      exact ⟨mem_inter.mpr ⟨(mem_usable.mp a.1).1,a.2⟩,
        usable_symm (mem_filter.mp (mem_sdiff.mp h).1).1 a.1⟩
    have n : W ∉ E := fun e => disjoint_left.mp apart e h
    rw [show g W = A.peer W from ite_eq_right n]
    have a := A.picked (mem_filter.mp h).1
    exact ⟨(A.reverse h).owner,usable_symm (mem_inter.mp a.owner).1 a.usable_link⟩
  have account : (∑ W ∈ E ∪ A.reversals, q.loss (g W)) ≤ 2*q.hardLoss J := by
    rw [q.hard_eq M.path.rel,blockLosses,mul_sum,←sum_fiberwise_of_maps_to (g:=g)
      (fun W h => (data W h).1) (fun W => q.loss (g W))]
    refine sum_le_sum fun U hu => ?_
    let F := (E ∪ A.reversals).filter fun W => g W = U
    have sub : F ⊆ usable R.graph J U := by
      intro W hw
      obtain ⟨h,eq⟩ := mem_filter.mp hw
      rw [← eq]
      exact (data W h).2
    have lim := card_le_card sub
    rw [q.ordinary_degree (mem_filter.mp M.path.rel.1).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2] at lim
    have eq : (∑ W ∈ F, q.loss (g W)) = ∑ _ ∈ F, q.loss U :=
      sum_congr rfl fun _ h => congrArg q.loss (mem_filter.mp h).2
    rw [sum_const,nsmul_eq_mul] at eq
    exact eq.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lim)
      (q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)))
  rw [sum_union apart] at account
  refine le_trans (add_le_add (le_of_eq ?_) (le_of_eq ?_)) account
  · exact sum_congr rfl fun W h => congrArg q.loss (show p W = g W from (ite_eq_left h).symm)
  exact sum_congr rfl fun W h => congrArg q.loss
    (show A.peer W = g W from (ite_eq_right (fun e => disjoint_left.mp apart e h)).symm)

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.marked_loss
