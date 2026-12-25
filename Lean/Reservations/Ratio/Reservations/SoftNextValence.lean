import Reservations.SoftNextPairs

/-! # Failure allowance reduced by each terminal incidence of a completion link -/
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
namespace PairBlock
variable (g : q.PairBlock H J)
include g

theorem miss_plus_incidence (t : Forest T (q.blockEdges J)) (keep : H ⊆ T) :
    (H \ q.trialEdges T J).card + (∑ e ∈ T \ H, q.touchesIn (q.terminals J) e) ≤
      2*((q.terminals J).card-2+q.cycles J) := by
  have he := (card_le_card (q.missed_flags g.rel.1 g.hh.1 t keep)).trans card_biUnion_le
  have h (v) (hv : v ∈ J) :
      (q.flags H T v).card + 2*(if v ∈ q.ordinary then q.valence H v else 1) +
        (if v ∈ q.terminals J then q.valence T v else 0) ≤ 2*q.valence T v +
        (if v ∈ q.terminals J then q.valence H v else 0) := by
    by_cases ho : v ∈ q.ordinary
    · have no : v ∉ q.terminals J := fun hv => (mem_sdiff.mp hv).2 ho
      rw [ite_eq_right no,ite_eq_right no,add_zero,add_zero]
      exact q.flag_valence g.rel.1 g.hh.1 t keep hv
    have ht : v ∈ q.terminals J := mem_sdiff.mpr ⟨hv,ho⟩
    rw [ite_eq_right ho,ite_eq_left ht,ite_eq_left ht,flags]
    split
    · rename_i h
      have := h.1
      change q.valence H v + _ + _ ≤ _
      omega
    rw [card_empty]
    have := g.positive hv
    have := q.tree_positive g.rel.1 t hv
    omega
  have hh := sum_le_sum (s:=J) h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,q.flag_total g.hh.1,← mul_sum,
    q.valence_sum t.sub,← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (q.terminal_sub J),q.incidence_count,q.incidence_count] at hh
  have hs : (∑ e ∈ T \ H, q.touchesIn (q.terminals J) e) +
      (∑ e ∈ H, q.touchesIn (q.terminals J) e) = ∑ e ∈ T, q.touchesIn (q.terminals J) e :=
    sum_sdiff keep
  have ht := q.basis_card (mem_filter.mp g.rel.1).1 t
  have ci := q.inside_count g.rel.1 g.hh
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  have hK := card_sdiff_add_card_eq_card keep
  have hr := q.rank_excess g.rel g.hh.1 t keep
  have := q.rim_two g.rel
  omega

theorem miss_if_terminal (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (h : ∀ e ∈ T \ H, 1 ≤ q.touchesIn (q.terminals J) e) :
    (H \ q.trialEdges T J).card ≤ 3*((q.heavyClasses H J).card-1) + 2*q.cycles J := by
  have h₁ := g.miss_plus_incidence t keep
  have h₂ := sum_le_sum (s:=T \ H) h
  rw [sum_const,smul_eq_mul,mul_one] at h₂
  have := g.pairs
  have := g.zero
  have := q.completion_count g.rel.1 g.hh.1 t keep
  omega

end PairBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PairBlock.miss_if_terminal
