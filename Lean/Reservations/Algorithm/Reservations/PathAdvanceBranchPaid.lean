import Reservations.PathAdvanceBranchCount
import Reservations.PathAdvanceBranchBill
import Reservations.PathAdvanceTurnStar

/-!
# Disjoint pendant receipts and exceptional labels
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
variable (M : q.BranchBatch H T J)

theorem exception_count :
    (∑ U ∈ M.owners, (M.exceptional U).card) ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + 2*q.cycles J := by
  have hd : (M.owners : Set (Piece n)).PairwiseDisjoint M.exceptional := by
    intro U _ V _ ne
    exact disjoint_left.mpr fun e he he' => ne
      ((mem_filter.mp (mem_filter.mp he).1).2.symm.trans (mem_filter.mp (mem_filter.mp he').1).2)
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans M.path.referral_count
  intro e he
  obtain ⟨U,_,h⟩ := mem_biUnion.mp he
  exact (M.assigned (mem_filter.mp h).1).referred (mem_filter.mp h).2

theorem claim_count : M.claimants.card ≤ (q.isolates J).card := by
  have one (U) (hu : U ∈ M.claimants) : (q.pendantSet H T J U).Nonempty := by
    obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
    obtain ⟨W,hw,_⟩ := (M.assigned he).chord ok
    exact ⟨W,hw⟩
  choose! pick hp using one
  refine card_le_card_of_injOn pick (fun U hu => q.pendantSet_sub (hp U hu)) ?_
  intro U hu V hv eq
  by_contra ne
  exact disjoint_left.mp (q.pendantSet_disjoint ne) (hp U hu) (eq ▸ hp V hv)

variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem star_total (hx : x ∈ subtourLP n) :
    (∑ U ∈ N.owners, N.stars U) ≤ B.completionCap J := by
  let I := N.owners.biUnion (q.pendantSet (B.heavy J) T J)
  have own (W) (hw : W ∈ I) : ∃ U ∈ N.owners, W ∈ q.pendantSet (B.heavy J) T J U :=
    mem_biUnion.mp hw
  choose! p hp hm using own
  have hi : I ⊆ q.isolates J := fun W hw => q.pendantSet_sub (hm W hw)
  have hd : (N.owners : Set (Piece n)).PairwiseDisjoint (q.pendantSet (B.heavy J) T J) :=
    fun _ _ _ _ ne => q.pendantSet_disjoint ne
  have hs (W) (hw : W ∈ I) : p W ∈ J \ q.isolates J := by
    obtain ⟨uj,uo⟩ := mem_inter.mp (N.sub (hp W hw))
    exact mem_sdiff.mpr ⟨uj,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 uo⟩
  have hj := N.path.rel.1
  have basis := N.path.base
  have saved := chosen_attachments (B:=B) hx (mem_filter.mp hj).1 p hs hi Subset.rfl
    (basis.sub.trans inter_subset_right) basis.acyclic (fun _ hw _ => q.isolate_no_heavy hj basis (hi hw))
  unfold I at saved
  rw [Finset.sdiff_self,sum_empty,zero_add,sum_biUnion hd] at saved
  refine le_trans (sum_le_sum ?_) saved
  intro U hu
  unfold stars
  refine le_of_eq (sum_congr rfl ?_)
  intro W hw
  have h : W ∈ I := mem_biUnion.mpr ⟨U,hu,hw⟩
  have eq : p W = U := by
    by_contra ne
    exact disjoint_left.mp (hd (hp _ h) hu ne) (hm W h) hw
  rw [eq]

theorem branch_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.rate U) ≤ B.completionCap J + 0.209*(N.claimants.card:ℝ) +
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
  linarith only [lim,N.star_total hx,count]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.branch_rates
