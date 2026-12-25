import Reservations.PathAdvanceCyclePressure
import Reservations.PathAdvanceBranchDense
import Reservations.PathAdvanceBranchMarked

/-!
# A second count of referred labels

Use all terminal labels in the heavy basis. The coefficient on cycle
rank falls from two to one, at an additional cost of two per heavy
component. This is the coefficient covered by the circuit weight.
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

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem terminal_referrals_at (hv : V ∈ J) :
    (q.referralsAt H T J V).card ≤
      (if V ∈ (q.mainEndsJ H T J).image Prod.fst then 2 else 0) +
        (if V ∈ q.terminals J then q.valence H V else 0) := by
  by_cases term : V ∈ q.terminals J
  · have sub : q.referralsAt H T J V ⊆ q.linksAt H V := by
      rw [referralsAt]
      split
      · exact Subset.rfl
      exact empty_subset _
    rw [ite_eq_left term]
    exact (card_le_card sub).trans (Nat.le_add_left _ _)
  have h := b.referrals_at hv
  rw [ite_eq_right term,ite_eq_right (show V ∉ q.terminals J \ q.isolates J from
    fun h => term (mem_sdiff.mp h).1)] at h
  rw [ite_eq_right term]
  simpa using h

theorem all_referrals :
    (q.referrals H T J).card ≤ 2*((q.terminals J).card-(q.isolates J).card-
      2*(q.heavyClasses H J).card) + 4*((q.heavyClasses H J).card-1) +
      2*(q.heavyClasses H J).card + q.cycles J := by
  let E := (q.mainEndsJ H T J).image Prod.fst
  have es : E ⊆ J := by
    intro V hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1
  have f (I : Finset (Piece n)) (hi : I ⊆ J) :
      (∑ V ∈ J, if V ∈ I then (2:ℕ) else 0) = I.card*2 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul]
  have h := sum_le_sum (s:=J) fun V hv => b.terminal_referrals_at (V:=V) hv
  rw [sum_add_distrib,f E es,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (q.terminal_sub J)] at h
  have hh := card_biUnion_le (s:=J) (t:=q.referralsAt H T J)
  have e : E.card ≤ 2*((q.heavyClasses H J).card-1) := card_image_le.trans
    (mainEnds_le b.keeps b.rel.1 b.base b.tree (q.classes_positive b.rel.2.1 H))

  have := b.terminal_count
  have := q.classes_bound b.rel.1 b.base (q.relevant_two b.rel)
  unfold referrals
  omega

end BranchForest

namespace BranchBatch
variable (M : q.BranchBatch H T J)

theorem all_exceptions :
    (∑ U ∈ M.owners, (M.exceptional U).card) ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + 2*(q.heavyClasses H J).card + q.cycles J := by
  have hd : (M.owners : Set (Piece n)).PairwiseDisjoint M.exceptional := by
    intro U _ V _ ne
    exact disjoint_left.mpr fun e he he' => ne
      ((mem_filter.mp (mem_filter.mp he).1).2.symm.trans (mem_filter.mp (mem_filter.mp he').1).2)
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans M.path.all_referrals
  intro e he
  obtain ⟨U,_,h⟩ := mem_biUnion.mp he
  exact (M.assigned (mem_filter.mp h).1).referred (mem_filter.mp h).2

theorem all_exception_rates :
    (∑ U ∈ M.owners, ((M.exceptional U).card:ℝ)) ≤
      2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1) +
      2*((q.heavyClasses H J).card:ℝ) + (q.cycles J:ℝ) := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have count := (Nat.cast_le (α:=ℝ)).mpr M.all_exceptions
  simp only [Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,
    Nat.cast_sub (by omega : 2*(q.heavyClasses H J).card ≤
      (q.terminals J).card-(q.isolates J).card),
    Nat.cast_sub (by omega : (q.isolates J).card ≤ (q.terminals J).card)] at count
  unfold spare
  push_cast at count ⊢
  exact count

variable {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J)

theorem all_ticket_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.rate U) ≤ (∑ U ∈ N.owners, N.tickets U) +
      0.213*(N.claimants.card:ℝ) + 0.418*(q.spare (B.heavy J) J:ℝ) +
      0.836*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.418*((q.heavyClasses (B.heavy J) J).card:ℝ) + 0.209*(q.cycles J:ℝ) := by
  have lim := sum_le_sum (s:=N.owners) fun U hu => N.owner_ticket hx hq hu
  have hs : N.claimants ⊆ N.owners := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,sum_const,nsmul_eq_mul] at lim
  linarith only [lim,N.all_exception_rates]

theorem all_marked_rates (hx : x ∈ subtourLP n) (hq : q.Full) :
    (∑ U ∈ N.owners, N.rate U) + q.allMarks J + 0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
      B.completionCap J + q.directBudget J + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
      0.209*(N.claimants.card:ℝ) + 0.418*(q.spare (B.heavy J) J:ℝ) +
      0.836*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.418*((q.heavyClasses (B.heavy J) J).card:ℝ) + 0.209*(q.cycles J:ℝ) := by
  have lim := sum_le_sum (s:=N.owners) fun U hu => N.owner_price hx hq hu
  have hs : N.claimants ⊆ N.owners := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs,sum_const,nsmul_eq_mul] at lim
  linarith only [lim,N.all_exception_rates,N.stars_marked hx hq]

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.all_ticket_rates
