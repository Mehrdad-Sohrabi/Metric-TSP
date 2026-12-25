import Reservations.PathAdvanceEndReserve

/-!
# Keep the marked-end heights in the attachment and direct-rank bills

Only unmarked isolates need a ticket outside the direct integral.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem end_mark_total (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (∑ W ∈ q.twoTerminals J, q.turnMark J W) ≤ 1.25*q.endHeight J := by
  have sub := q.mark_terminal_base J
  have eq : (q.twoTerminals J).filter (fun W => W ∈ q.marked J) = q.marked J \ q.isolates J := by
    ext W
    simp only [twoTerminals,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  rw [endHeight,← eq,sum_filter,mul_sum]
  refine sum_le_sum fun W hw => ?_
  rw [turnMark]
  by_cases mark : W ∈ q.marked J
  · have no : ¬(q.active J ∧ q.isolate J W) := fun h =>
      (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨sub mark,h.2⟩)
    simp only [ite_eq_left mark,height,ite_eq_right no,add_zero,
      mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
    exact sub_le_self _ (sum_nonneg fun _ h => q.marked_extra_nn hx hq
      (mem_sdiff.mp (q.marked_source hj mark h)).1)
  simp only [ite_eq_right mark,mul_zero,le_refl]

namespace BranchBatch
variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem end_stars (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.stars U) + q.allMarks J +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
    B.completionCap J + q.directBudget J + 1.25*q.endHeight J := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have f : TurnForest B J (q.isolates J) (B.heavy J) :=
    ⟨(mem_filter.mp hj.1).1,Subset.rfl,basis.sub.trans inter_subset_right,basis.acyclic,Subset.rfl,
      fun _ h _ => q.isolate_no_heavy hj.1 basis h⟩
  have saved := TurnForest.attach_all hj p hp hx hq f
  simp only [BlockTrees.turnCap,Finset.sdiff_self,sum_empty,zero_add,branchCharge,sum_add_distrib] at saved
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul] at saved
  have star : (∑ U ∈ N.owners, N.stars U) ≤ ∑ W ∈ q.isolates J, min 1 (q.bond q.F (p W) W) := by
    let I := N.owners.biUnion (q.pendantSet (B.heavy J) T J)
    have hi : I ⊆ q.isolates J := by
      intro W hw
      obtain ⟨U,_,h⟩ := mem_biUnion.mp hw
      exact q.pendantSet_sub h
    have hd : (N.owners : Set (Piece n)).PairwiseDisjoint (q.pendantSet (B.heavy J) T J) :=
      fun _ _ _ _ ne => q.pendantSet_disjoint ne
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => le_min zero_le_one (q.bond_nn hx ..)))
    unfold I
    rw [sum_biUnion hd]
    exact sum_le_sum fun U hu => sum_le_sum fun W _ => min_le_min le_rfl (top W U (N.sub hu))
  linarith only [star,saved,MissBatch.Intervals.turnMark_total (q:=q) (J:=J),
    end_mark_total hx hq hj.1]

theorem end_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.rate U) + q.allMarks J + 0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
      B.completionCap J + q.directBudget J + 1.25*q.endHeight J +
      0.209*(N.claimants.card:ℝ) +
      0.418*(q.spare (B.heavy J) J:ℝ) +
      0.836*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) + 0.418*(q.cycles J:ℝ) := by
  have lim := sum_le_sum (s:=N.owners) fun U hu => N.owner_price hx hq hu
  have hs : N.claimants ⊆ N.owners := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,sum_const,nsmul_eq_mul] at lim
  have ht := q.classes_bound N.path.rel.1 N.path.base (q.relevant_two N.path.rel)
  have hk := q.classes_positive N.path.rel.2.1 (B.heavy J)
  have count := (Nat.cast_le (α:=ℝ)).mpr N.exception_count
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at count
  push_cast at count
  unfold spare
  push_cast
  linarith only [lim,N.end_stars hx hq,count]


theorem end_tickets (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.tickets U) + q.allMarks J ≤
      B.completionCap J + q.directBudget J +
        (Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
          (q.isolates J).card (q.heavyClasses (B.heavy J) J).card +
        0.205*(((q.isolates J \ q.marked J).card):ℝ) := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have ticket := N.ticket_pool hx p top
  rw [← sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)] at ticket
  obtain ⟨o⟩ := q.orientation (B.heavy J) hx hq hj.1
  have paid := o.integrated hx hq hj.1 (B.best J (mem_filter.mp hj.1).1)
    (empty_setting basis) (fun _ => 0)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (jointFee (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses (B.heavy J) J).card) (fun w _ _ => by
        rw [union_empty]
        exact o.joint_layer_price hj basis w)
  rw [sum_empty,add_zero] at paid
  have off : (∑ W ∈ q.isolates J \ q.marked J, leafTicket (q.bond q.F (p W) W)) ≤
      0.205*(((q.isolates J \ q.marked J).card):ℝ) := by
    have h := sum_le_sum (s:=q.isolates J \ q.marked J)
      (f:=fun W => leafTicket (q.bond q.F (p W) W)) (g:=fun _ => (0.205:ℝ))
      (fun _ _ => min_le_left _ _)
    rwa [sum_const,nsmul_eq_mul,mul_comm] at h
  unfold BlockTrees.completionCap
  linarith only [ticket,paid,off,height_tickets hx hq hj p hp]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.end_rates
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.end_tickets
