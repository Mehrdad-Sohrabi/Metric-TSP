import Reservations.PathAdvanceWeakPair

/-!
# Restricting the charge to cuts with no substantial ordinary neighbor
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

namespace BranchBatch
variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem weak_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.rate U) + q.allMarks J + 0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
      B.completionCap J + q.directBudget J + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
      0.160*(N.claimants.card:ℝ) + 0.049*((q.poorSplits J).card:ℝ) +
      0.209*(∑ U ∈ N.owners, ((N.exceptional U).card:ℝ)) := by
  have hj := N.path.rel
  choose p hp top using fun W => exists_max_image (J ∩ q.ordinary)
    (fun U => q.bond q.F U W) hj.2.1
  have basis := N.path.base
  have f : TurnForest B J (q.isolates J) (B.heavy J) :=
    ⟨(mem_filter.mp hj.1).1,Subset.rfl,basis.sub.trans inter_subset_right,basis.acyclic,Subset.rfl,
      fun _ h _ => q.isolate_no_heavy hj.1 basis h⟩
  have saved := TurnForest.attach_improved hj p hp hx hq f
  simp only [BlockTrees.turnCap,Finset.sdiff_self,sum_empty,zero_add,improvedCharge,sum_add_distrib] at saved
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul] at saved

  have star : (∑ U ∈ N.owners, N.splitStar p U) ≤ ∑ W ∈ q.isolates J, q.splitReceipt J p W := by
    let I := N.owners.biUnion (q.pendantSet (B.heavy J) T J)
    have hi : I ⊆ q.isolates J := by
      intro W hw
      obtain ⟨U,_,h⟩ := mem_biUnion.mp hw
      exact q.pendantSet_sub h
    have hd : (N.owners : Set (Piece n)).PairwiseDisjoint (q.pendantSet (B.heavy J) T J) :=
      fun _ _ _ _ ne => q.pendantSet_disjoint ne
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun W _ _ => splitReceipt_nn hx p W))
    unfold I
    rw [sum_biUnion hd]

    exact le_rfl
  have sub : q.poorSplits J ⊆ q.isolates J :=
    (show q.poorSplits J ⊆ q.weakSplits J from sdiff_subset).trans
      ((show q.weakSplits J ⊆ q.splitIsolates J from filter_subset _ _).trans (filter_subset _ _))
  have receipts := sum_le_sum (s:=q.isolates J) fun W _ => splitReceipt_le (J:=J) (q:=q) hx p W
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul] at receipts
  have lim := sum_le_sum (s:=N.owners) fun U hu => N.owner_split_price p top hx hq hu
  have hs : N.claimants ⊆ N.owners := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,sum_const,nsmul_eq_mul] at lim
  linarith only [lim,star,saved,receipts,MissBatch.Intervals.turnMark_total (q:=q) (J:=J),
    nonisolate_marks hx hq hj.1]

theorem initial_exception_rates :
    (∑ U ∈ N.owners, ((N.exceptional U).card:ℝ)) ≤
      2*(q.spare (B.heavy J) J:ℝ) + 4*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      2*(q.cycles J:ℝ) := by
  have ht := q.classes_bound N.path.rel.1 N.path.base (q.relevant_two N.path.rel)
  have hk := q.classes_positive N.path.rel.2.1 (B.heavy J)
  have count := (Nat.cast_le (α:=ℝ)).mpr N.exception_count
  rw [Nat.cast_sum,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_sub hk] at count
  push_cast at count
  unfold spare
  push_cast

  linarith only [count]

end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem weak_cycle_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.localGap A G J + 0.742*(q.spare (B.heavy J) J:ℝ) +
      0.368*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
        0.049*((q.poorSplits J).card:ℝ) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
        0.418*(q.cycles J:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.isolates J).card:ℝ) := by exact_mod_cast N.claim_count
  linarith only [P.branch_net A G N hx hq hs hsat,N.weak_rates hx hq,N.initial_exception_rates,card,
    mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx hj.1,
    mul_nonneg tariff_values.2.1 (N.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.weak_cycle_limit
