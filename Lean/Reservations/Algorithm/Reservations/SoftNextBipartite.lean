import Reservations.SoftNextPaths

/-! # Four terminals in two nontrivial classes

The direct edges cross the partition. An unmarked terminal can contribute an
error of one relative to the degree of a marked end. The difference in the
two string multiplicities, counted at both ends, is even.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

namespace LocalPair
variable (g : q.LocalPair H J K)
include g

theorem cross_total (e : q.terminals J \ K = M ∩ q.terminals J) :
    (∑ p ∈ K ∩ q.terminals J, (q.directList J p).card) =
      ∑ r ∈ M ∩ q.terminals J, ∑ p ∈ K ∩ q.terminals J,
        if p ∈ usable R.graph J r then (1:ℕ) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have sub := g.direct_out hp
  rw [e] at sub
  rw [←card_filter]
  apply congrArg Finset.card
  ext r
  rw [mem_filter]
  constructor
  · intro hr
    exact ⟨sub hr,usable_symm (mem_sdiff.mp (mem_inter.mp hp).2).1 (mem_inter.mp hr).1⟩
  exact fun ⟨hr,he⟩ => mem_inter.mpr
    ⟨usable_symm (mem_sdiff.mp (mem_inter.mp hr).2).1 he,(mem_inter.mp hr).2⟩

theorem cross_budget (four : (q.terminals J).card = 4) (hm : 3 ≤ (q.marked J).card) :
    let lost := ((K ∩ q.terminals J) \ q.marked J).card
    let bill := (∑ p ∈ K ∩ q.terminals J, (q.directList J p).card) + 2*(q.inClassStrings J K).card
    6 ≤ bill + lost ∧ bill ≤ 6 + lost := by
  let A := K ∩ q.terminals J
  have small := card_sdiff_add_card_eq_card (q.mark_terminal_base J)
  have cs := card_le_card (sdiff_subset_sdiff (show A ⊆ q.terminals J from inter_subset_right)
    (Subset.refl (q.marked J)))
  have ha : A.card = 2 := g.two
  have inter := card_sdiff_add_card_inter A (q.marked J)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A ∩ q.marked J).card by omega)
  have s := g.incidence_eq (mem_inter.mp hy).1
  rw [(mem_filter.mp (mem_inter.mp hy).2).2.2.2.1] at s
  have uc := card_sdiff_add_card_inter (q.terminals J) K
  rw [inter_comm,g.two] at uc
  have point (v) (hv : v ∈ A) :
      3 ≤ (q.directList J v).card + (q.inClassStrings J K).card +
         (if v ∈ q.marked J then 0 else 1) ∧
      (q.directList J v).card + (q.inClassStrings J K).card ≤
         3 + (if v ∈ q.marked J then 0 else 1) := by
    by_cases h : v ∈ q.marked J
    · rw [ite_eq_left h,g.incidence_eq hv,(mem_filter.mp h).2.2.2.1]
      omega
    rw [ite_eq_right h]
    have := (card_le_card (g.direct_out hv))
    have := card_le_card (g.direct_out (mem_inter.mp hy).1)
    have := g.direct_pos hv
    have := g.direct_pos (mem_inter.mp hy).1
    omega
  have h₁ := sum_le_sum (s:=A) fun v hv => (point v hv).1
  have h₂ := sum_le_sum (s:=A) fun v hv => (point v hv).2
  have eq : (∑ p ∈ A, if p ∈ q.marked J then 0 else 1) = (A \ q.marked J).card := by
    rw [show A \ q.marked J = A.filter (fun v => v ∉ q.marked J) from by ext;simp,card_filter]
    simp
  simp only [sum_add_distrib,sum_const,smul_eq_mul,ha,eq] at h₁ h₂
  exact ⟨h₁,h₂⟩

end LocalPair

namespace PairBlock
variable (g : q.PairBlock H J)
include g

theorem four_even (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (four : (q.terminals J).card = 4) (hm : 3 ≤ (q.marked J).card) :
    q.cycles J ≠ 1 := by
  have hp := g.pairs
  obtain ⟨K,M,ne,cs⟩ := card_eq_two.mp (show (q.heavyClasses H J).card = 2 by omega)
  have hK := g.local_pair (cs.symm ▸ mem_insert_self _ _ : K ∈ q.heavyClasses H J)
  have hM := g.local_pair (cs.symm ▸ mem_insert_of_mem (mem_singleton_self _) : M ∈ q.heavyClasses H J)
  have dis : Disjoint K M := disjoint_left.mpr fun p a b =>
    ne ((component_eq hK.comp a).trans (component_eq hM.comp b).symm)
  have D := disjoint_left.mp dis
  have part {p} (h : p ∈ J) : p ∈ K ∨ p ∈ M := by
    have hc := g.at_point h
    rw [cs,mem_insert,mem_singleton] at hc
    rcases hc with e|e
    · left; rw [←e]; exact cluster_self _ h
    right; rw [←e]; exact cluster_self _ h
  have e₁ : q.terminals J \ K = M ∩ q.terminals J := by
    ext p
    exact ⟨fun h => mem_inter.mpr ⟨(part (q.terminal_sub J (mem_sdiff.mp h).1)).resolve_left
      (mem_sdiff.mp h).2,(mem_sdiff.mp h).1⟩,fun h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun e => D e (mem_inter.mp h).1⟩⟩
  have e₂ : q.terminals J \ M = K ∩ q.terminals J := by
    ext p
    exact ⟨fun h => mem_inter.mpr ⟨(part (q.terminal_sub J (mem_sdiff.mp h).1)).resolve_right
      (mem_sdiff.mp h).2,(mem_sdiff.mp h).1⟩,fun h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).2,D (mem_inter.mp h).1⟩⟩
  have count : ((K ∩ q.terminals J) \ q.marked J).card +
      ((M ∩ q.terminals J) \ q.marked J).card ≤ 1 := by
    have d := dis.mono
      (show (K ∩ q.terminals J) \ q.marked J ⊆ K from sdiff_subset.trans inter_subset_left)
      (show (M ∩ q.terminals J) \ q.marked J ⊆ M from sdiff_subset.trans inter_subset_left)
    rw [←card_union_of_disjoint d]
    refine le_trans (card_le_card (union_subset
      (sdiff_subset_sdiff inter_subset_right (Subset.refl (q.marked J)))
      (sdiff_subset_sdiff inter_subset_right (Subset.refl (q.marked J))))) ?_
    have := card_sdiff_add_card_eq_card (q.mark_terminal_base J)
    omega
  have bills := hK.cross_budget four hm
  have billt := hM.cross_budget four hm
  dsimp only at bills billt
  have eq : (∑ p ∈ K ∩ q.terminals J, (q.directList J p).card) =
      ∑ r ∈ M ∩ q.terminals J, (q.directList J r).card := by
    rw [hK.cross_total e₁]
    refine sum_congr rfl fun r hr => ?_
    rw [←card_filter]
    apply congrArg Finset.card
    ext p
    have sub := hM.direct_out hr
    rw [e₂] at sub
    exact ⟨fun h => mem_inter.mpr ⟨(mem_filter.mp h).2,(mem_inter.mp (mem_filter.mp h).1).2⟩,
      fun h => mem_filter.mpr ⟨sub h,(mem_inter.mp h).1⟩⟩
  rw [eq] at bills
  have stringsum : (q.inClassStrings J K).card + (q.inClassStrings J M).card = (q.strings J).card := by
    have d : Disjoint (q.inClassStrings J K) (q.inClassStrings J M) := by
      refine disjoint_left.mpr fun A ha hb => ?_
      obtain ⟨u,hu⟩ := component_nonempty (mem_filter.mp ha).1
      exact D ((mem_filter.mp ha).2 hu) ((mem_filter.mp hb).2 hu)
    rw [←card_union_of_disjoint d]
    apply congrArg Finset.card
    refine Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _)) ?_
    intro A h
    obtain ⟨u,hu⟩ := component_nonempty h
    rcases part (mem_inter.mp (component_sub h hu)).1 with h₁|h'
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,
        q.string_in_class g.rel.1 g.hh.1 h hK.class_mem hu h₁⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,
        q.string_in_class g.rel.1 g.hh.1 h hM.class_mem hu h'⟩))
  have := g.zero
  have := q.completion_count g.rel.1 g.hh.1 t keep
  have := q.rank_excess g.rel g.hh.1 t keep
  omega

end PairBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PairBlock.four_even
